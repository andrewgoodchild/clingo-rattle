#!/usr/bin/env python3
"""Builds clingo's own program, Python module and C++ tests against build/lib, and runs clingo's own tests with them.

    tests/upstream.py CLINGO_SOURCE [--lua LUA_SOURCE] [--limit SECONDS] [--jobs N] [--build]

CLINGO_SOURCE is a checkout of https://github.com/potassco/clingo at v5.8.0 with its submodules. LUA_SOURCE is an unpacked
and compiled Lua 5.4. Without it, tests that need Lua are left out. Run `./rattle.py capi` first. The Python that runs
this needs the package `cffi`. All that is built goes to build/upstream, and stays there for the next time. With --build,
it only builds.
"""

import argparse
import collections
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import sysconfig
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
LIB = HERE / "build" / "lib"
OUT = HERE / "build" / "upstream"
MODULES = ["application", "aspif", "ast", "atoms", "backend", "conf", "control", "propagator", "solving", "symbol"]
CPP = ["astv2", "clingo", "propagator", "symbol", "variant"]


def compiled(pool, name, source, *flags):
    """Compiles this file unless that was done before."""
    target = OUT / f"{name}.o"
    compiler = ["clang++", "-std=c++17"] if source.suffix in (".cc", ".cpp") else ["clang"]

    def work():
        if not target.exists() or target.stat().st_mtime < source.stat().st_mtime:
            subprocess.run([*compiler, "-O1", "-w", *map(str, flags), "-c", str(source), "-o", str(target)], check=True)
        return target

    return pool.submit(work)


def build(args):
    source = args.source
    (OUT / "inc" / "catch2").mkdir(parents=True, exist_ok=True)
    text = (source / "libpyclingo" / "version.h.in").read_text()
    (OUT / "inc" / "version.h").write_text(re.sub(r"@\w+@", sys.version.split()[0], text))
    (OUT / "inc" / "catch2" / "catch_test_macros.hpp").write_text("#include <catch_amalgamated.hpp>\n")
    catch = source / "third_party" / "catch" / "extras"
    python = sysconfig.get_path("include")
    common = [f"-I{it}" for it in [OUT / "inc", source / "libclingo", source / "libpyclingo", source / "libluaclingo", catch, python]]
    common += ["-DCLINGO_WITH_PYTHON"]
    lua = []
    if args.lua:
        common += ["-DCLINGO_WITH_LUA", f"-I{args.lua / 'src'}"]
        lua = [args.lua / "src" / "liblua.a"]
    with ThreadPoolExecutor(args.jobs) as pool:
        kind = "lua" if args.lua else "plain"
        app = [compiled(pool, f"main-{kind}", source / "app" / "clingo" / "main.cc", *common)]
        app += [compiled(pool, it, source / "libpyclingo" / f"{it}.c", *common) for it in ["_clingo", "pyclingo"]]
        if args.lua:
            app.append(compiled(pool, "luaclingo", source / "libluaclingo" / "luaclingo.cc", *common))
        module = compiled(pool, "_clingo-module", source / "libpyclingo" / "_clingo.c", *common)
        tests = [compiled(pool, "catch", catch / "catch_amalgamated.cpp", *common)]
        tests += [compiled(pool, f"test-{it}", source / "libclingo" / "tests" / f"{it}.cc", *common, f"-I{source / 'libclingo' / 'tests'}") for it in CPP]
        app, tests, module = [it.result() for it in app], [it.result() for it in tests], module.result()
    link = [f"-L{LIB}", "-lclingo", f"-Wl,-rpath,{LIB}"]
    framework = Path(sysconfig.get_config_var("PYTHONFRAMEWORKPREFIX") or "") / (sysconfig.get_config_var("LDLIBRARY") or "")
    subprocess.run(["clang++", *app, *lua, *link, framework, "-o", OUT / "clingo.new"], check=True)
    # Other tests may be running the one that is there.
    (OUT / "clingo.new").replace(OUT / "clingo")
    subprocess.run(["clang++", *tests, *link, "-o", OUT / "tests"], check=True)
    folder = OUT / "py" / "clingo"
    shutil.copytree(source / "libpyclingo" / "clingo", folder, dirs_exist_ok=True)
    # The Python inside of the program doesn't look into the environment that this one runs in.
    backend = importlib.util.find_spec("_cffi_backend")
    if backend is None:
        sys.exit("this Python needs the package `cffi`")
    shutil.copy2(backend.origin, OUT / "py")
    subprocess.run(["clang", "-bundle", "-undefined", "dynamic_lookup", module, *link, "-o", folder / "_clingo.abi3.so"], check=True)


def last(text):
    lines = [it for it in text.strip().split("\n") if it]
    return lines[-1] if lines else ""


def run_module(name, env):
    done = subprocess.run([sys.executable, "-m", "unittest", f"clingo.tests.test_{name}"], env=env, capture_output=True, text=True, timeout=100)
    return done.returncode == 0, f"python {name}: {last(done.stderr)}"


def run_own(env):
    """Our own tests of the module."""
    done = subprocess.run([sys.executable, HERE / "tests" / "callbacks.py"], env=env, capture_output=True, text=True, timeout=100)
    return done.returncode == 0, f"python callbacks: {last(done.stderr)}"


def run_cpp(env):
    done = subprocess.run([OUT / "tests", "-r", "compact"], env=env, capture_output=True, text=True, timeout=100)
    return done.returncode == 0, f"c++: {last(done.stdout)}"


def app_tests(args, env):
    """The programs beside clingo's app, each with what it has to print. clingo's own script says how to compare that."""
    folder = args.source / "app" / "clingo" / "tests"
    script = (folder / "run.py").read_text()
    space = {}
    exec(script[script.index("def normalize") : script.index('if parse_ret.action == "normalize"')], space)

    def one(file):
        name = str(file.relative_to(folder).with_suffix(""))
        if not args.lua and re.search(r"#script[ ]*\(lua\)", file.read_text()):
            return "left out", name, 0.0
        options = file.with_suffix(".cmd")
        words = [OUT / "clingo", "0", file, "-Wnone", *(options.read_text().split() if options.exists() else [])]
        began = time.monotonic()
        try:
            done = subprocess.run(words, env=env, capture_output=True, text=True, timeout=args.limit)
        except subprocess.TimeoutExpired:
            return "too slow", name, args.limit
        is_right = space["normalize"](done.stdout) == file.with_suffix(".sol").read_text()
        return "ok" if is_right else "wrong", name, time.monotonic() - began

    with ThreadPoolExecutor(args.jobs) as pool:
        return list(pool.map(one, sorted(folder.rglob("*.lp"))))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path)
    parser.add_argument("--lua", type=Path)
    parser.add_argument("--limit", type=float, default=60)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    args.source = args.source.resolve()
    build(args)
    if args.build:
        return
    env = dict(os.environ, PYTHONPATH=str(OUT / "py"))
    is_good = True
    with ThreadPoolExecutor(args.jobs) as pool:
        apps = pool.submit(app_tests, args, env)
        for is_right, text in [pool.submit(run_cpp, env).result(), pool.submit(run_own, env).result(), *pool.map(lambda it: run_module(it, env), MODULES)]:
            is_good = is_good and is_right
            print("ok   " if is_right else "WRONG", text, flush=True)
        found = apps.result()
    for kind, name, seconds in found:
        if kind in ("wrong", "too slow") or seconds > 5:
            print(f"{kind}: {name} {seconds:.1f}s")
    counts = collections.Counter(it[0] for it in found)
    print("app: " + ", ".join(f"{count} {kind}" for kind, count in counts.items()))
    sys.exit(0 if is_good and not counts["wrong"] and not counts["too slow"] else 1)


if __name__ == "__main__":
    main()
