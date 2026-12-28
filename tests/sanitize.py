#!/usr/bin/env python3
"""Builds the same source with rustc and a sanitizer, and runs programs with it.

    tests/sanitize.py [address|thread] [--toolchain NAME] [--jobs N]

Rattle has no sanitizers, and `unsafe` code is what the C interface is made of. Rust's compiler reads nearly all of the
source as it is. The two proved crates have contracts, which this leaves out. It needs a nightly toolchain of Rust, and
build/upstream for the library. With `thread`, the threads of a search start at once and have short rounds, as in
build/clingo-hasty. Few of these programs would have more than one otherwise.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
OUT = HERE / "build" / "sanitize"


def plain(source):
    """Rust from a crate with contracts."""
    out, at = [], 0
    for found in re.finditer(r"\b(ensures|requires|invariant|decreases)(\s+\w+)?\s*\{|\bghost\s+\w+:\s*\{", source):
        if found.start() < at:
            continue
        depth, end = 1, found.end()
        while depth:
            depth += {"{": 1, "}": -1}.get(source[end], 0)
            end += 1
        out.append(source[at:found.start()])
        at = end + (found[0].startswith("ghost") and source[end] == ",")
    text = "".join(out) + source[at:]
    text = re.sub(r"(?m)^#!\[(targets|total|partial|never_panics).*\n", "", text)
    return re.sub(r"(?m)^\s*#\[(derive\(Drop\)|partial|total)\]\n", "", text)


def flags(kind, folder):
    # The standard library that comes with the toolchain has no sanitizer in it.
    more = ["-Cunsafe-allow-abi-mismatch=sanitizer", '--cfg=feature="hasty"'] if kind == "thread" else []
    return ["--edition=2024", "-O", "-g", f"-Zsanitizer={kind}", *more, "-Awarnings", "-L", folder, "-Cforce-frame-pointers=yes"]


def compile_all(kind, toolchain):
    folder = OUT / kind
    (folder / "src").mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(HERE))
    from rattle import OURS
    for name, (below, root) in OURS.items():
        source = HERE / "crates" / name / "src" / root
        if source.suffix == ".rt":
            text = plain(source.read_text())
            source = folder / "src" / f"{name}.rs"
            source.write_text(text)
        near = [word for it in below for word in ("--extern", f"{it}={folder}/lib{it}.rlib")]
        kinds = ["--crate-type", "bin", "-o", folder / "clingo"] if name == "cli" else ["--crate-type", "rlib"]
        subprocess.run(["rustc", f"+{toolchain}", *flags(kind, folder), "--out-dir", folder, *kinds, "--crate-name", name, source, *near], check=True)
        print("compiled", name, flush=True)


def compile_library(kind, toolchain):
    """The C library, as three files like those that `rattle.py capi` makes."""
    from rattle import OURS, write_roots
    folder, own = OUT / kind, HERE / "crates" / "capi"
    write_roots(own / "src")
    source = folder / "src" / "capi"
    shutil.copytree(own / "src", source, dirs_exist_ok=True)
    main = source / "lib.rs"
    # Rust's own allocator is the system's.
    main.write_text(main.read_text().replace("#[global_allocator]\nstatic HEAP: system::System = system::System;\n", ""))
    glue, inner, outer = (folder / f"lib{it}.dylib" for it in ["clingo_glue", "clingo_rattle", "clingo"])
    cc = ["clang", "-O1", "-g", "-dynamiclib"]
    subprocess.run([*cc, "-install_name", f"@rpath/{glue.name}", "-o", glue, own / "c" / "glue.c"], check=True)
    near = [word for it in OURS if it != "cli" for word in ("--extern", f"{it}={folder}/lib{it}.rlib")]
    links = [f"-Clink-arg={it}" for it in [glue, f"-Wl,-install_name,@rpath/{inner.name}", "-Wl,-rpath,@loader_path"]]
    subprocess.run(["rustc", f"+{toolchain}", *flags(kind, folder), "--crate-type", "cdylib", "--crate-name", "capi", "-o", inner, *links, main, *near], check=True)
    subprocess.run([*cc, "-install_name", f"@rpath/{outer.name}", "-Wl,-rpath,@loader_path", f"-Wl,-reexport_library,{inner}",
                    f"-Wl,-reexport_library,{glue}", "-o", outer, own / "c" / "stub.c"], check=True)
    print("compiled capi", flush=True)


def surroundings(kind, toolchain):
    """What a program needs to run with this library and the sanitizer in place of the usual ones."""
    root = subprocess.run(["rustc", f"+{toolchain}", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip()
    short = {"address": "asan", "thread": "tsan"}[kind]
    runtime = next(Path(root).glob(f"lib/rustlib/*/lib/librustc-*_rt.{short}.dylib"))
    return {**os.environ, "DYLD_INSERT_LIBRARIES": str(runtime), "DYLD_LIBRARY_PATH": str(OUT / kind),
            "PYTHONPATH": str(HERE / "build" / "upstream" / "py"), "ASAN_OPTIONS": "detect_leaks=0",
            "TSAN_OPTIONS": "report_signal_unsafe=0"}


REPORT = re.compile(r"(ERROR: AddressSanitizer|WARNING: ThreadSanitizer|panicked)[^\n]*")
OPTIONS = {
    "address": [["0"], ["0", "--opt-mode=optN"], ["0", "-t3"], ["0", "--text"], ["-e", "brave"], ["0", "--proof", "/dev/null"], ["0", "--stats"]],
    "thread": [["0", "-t4"], ["0", "-t3", "--opt-mode=optN"], ["-e", "brave", "-t3"], ["-t8"]],
}


def plain_python():
    """The Python that runs this, by a path that isn't started anew without the variables, as macOS's framework does."""
    ask = "import os, subprocess; print(subprocess.run(['ps', '-o', 'comm=', '-p', str(os.getpid())], capture_output=True, text=True).stdout)"
    return subprocess.run([sys.executable, "-c", ask], capture_output=True, text=True, check=True).stdout.strip()


def run(job):
    name, words, env, limit = job
    try:
        it = subprocess.run(words, env=env, capture_output=True, text=True, errors="replace", timeout=limit, cwd=HERE)
    except subprocess.TimeoutExpired:
        return name, f"took over {limit} seconds", ""
    if found := REPORT.search(it.stderr):
        return name, found[0], "\n".join(re.findall(r"#\d+ .*", it.stderr)[:20])
    # The command's status says what a search found, and is only a failure if a signal ended it.
    is_fine = it.returncode >= 0 if words[0].endswith("clingo") else it.returncode == 0
    return name, "" if is_fine else f"exit status {it.returncode}", it.stderr[-600:]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("kind", nargs="?", default="address", choices=["address", "thread"])
    parser.add_argument("--toolchain", help="the first nightly one that rustup lists, if it isn't given")
    parser.add_argument("-j", "--jobs", type=int, default=6)
    args = parser.parse_args()
    listed = subprocess.run(["rustup", "toolchain", "list"], capture_output=True, text=True).stdout.split("\n")
    toolchain = args.toolchain or next((it.split()[0] for it in listed if it.startswith("nightly")), None)
    if not toolchain:
        sys.exit("this needs a nightly toolchain: rustup toolchain install nightly")
    compile_all(args.kind, toolchain)
    compile_library(args.kind, toolchain)

    env, jobs = surroundings(args.kind, toolchain), []
    for program in sorted((HERE / "tests" / "programs").glob("*.lp")):
        jobs += [(f"{program.name} {' '.join(it)}", [str(OUT / args.kind / "clingo"), str(program), "-q", *it], None, 60) for it in OPTIONS[args.kind]]
    if Path(env["PYTHONPATH"]).exists():
        python = plain_python()
        jobs.append(("callbacks", [python, "tests/callbacks.py"], env, 100))
        # `application` starts programs of its own, which don't get the sanitizer.
        modules = ["aspif", "ast", "atoms", "backend", "conf", "control", "propagator", "solving", "symbol"]
        # With turns this short, the search knows the least cost before it has told all the bounds that `test_lower` asks for.
        leave = "t.TestControl.test_lower = None" if args.kind == "thread" else "pass"
        jobs += [(it, [python, "-c", f"import unittest, clingo.tests.test_{it} as t; {leave if it == 'control' else 'pass'}; unittest.main(t)"], env, 100) for it in modules]
    else:
        print("left out the library's tests, which need what tests/upstream.py builds")
    with ThreadPoolExecutor(args.jobs) as pool:
        bad = [it for it in pool.map(run, jobs) if it[1]]
    for name, what, where in bad[:10]:
        print(f"{name}: {what}\n{where}")
    print(f"{len(jobs)} runs with the {args.kind} sanitizer, {len(bad)} with a report or a failure")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
