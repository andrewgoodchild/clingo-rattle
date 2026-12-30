#!/usr/bin/env python3
"""Builds and proves this project with our fork of Rattle, which is beside it in ../rattle (or where RATTLE_FORK says).

    ./rattle.py build           compile build/clingo; no theorem covers this step
    ./rattle.py rust            compile build/rust/clingo with ordinary Rust, on Linux too; it needs no Rattle
    ./rattle.py capi            compile build/lib/libclingo.dylib, which has clingo's C interface
    ./rattle.py setup           check the logic and the library's contracts, once per compiler
    ./rattle.py trial [NAME]    check the proofs of our crates, or of one, or of functions; lists open goals
    ./rattle.py prove [NAME]    check them from an empty cache, and write build/proofs/NAME.theorem
    ./rattle.py library [NAME]  prove that the library's crates, or only this one, keep their contracts
    ./rattle.py test [SUITE]    run the suites in tests/, or only this one, all at once
    ./rattle.py verdict         link all these theorems for tests/verified, compile it and run it

`build` uses the fork's second, optimizing compiler if rattle/bootstrap/macos/optimizing/build.py there has built it. All
else uses build/rattle, as `build --quick` does, and all steps use the compiler that RATTLE names, if it is set.

It passes the steps what Bazel's rules in the fork's rattle/bazel would.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLCHAIN = Path(os.environ.get("RATTLE_FORK", HERE.parent / "rattle")).resolve()
RATTLE = Path(os.environ.get("RATTLE", TOOLCHAIN / "build" / "rattle")).resolve()
LIBRARY = TOOLCHAIN / "rattle" / "library"
# The fork's second compiler makes faster programs, but no libraries for C. RATTLE names the only one to use.
OPTIMIZING = TOOLCHAIN / "rattle" / "bootstrap" / "macos" / "optimizing"
HAS_OPTIMIZING = "RATTLE" not in os.environ and (TOOLCHAIN / "build" / "optimizing" / "rattle").exists()
OUT = HERE / "build" / "proofs"

sys.path.insert(0, str(TOOLCHAIN / "rattle" / "bootstrap" / "macos"))

# Each crate of the library, after those that it uses, and the type depth that its BUILD.bazel gives.
LIBRARY_CRATES = {
    "core": ([], 2),
    "os": (["core"], 1),
    "global": (["core"], None),
    "access": (["core", "os"], 0),
    "alloc": (["core", "global"], 6),
    "heap": (["core", "os", "access", "alloc"], 4),
    "std": (["core", "os", "access", "heap", "global", "alloc"], 9),
}
# What the library itself lists as unproved in its BUILD.bazel. A verdict refuses a program that reaches any of it.
LIBRARY_UNPROVED = {
    "core": ["any-outline-unproved", "mem-unproved", "object-unproved", "slice-disjoint-unproved"],
    "alloc": ["alloc-unproved", "object-unproved", "vec-unproved"],
    "std": ["error-unproved", "object-unproved", "os-linux-unproved", "rc-object-counts-unproved",
            "string-unproved", "sync-arc-object-counts-unproved"],
}
OURS = {
    "stable": ([], "lib.rt"),
    "minimal": (["stable"], "lib.rt"),
    "text": ([], "lib.rs"),
    "tables": ([], "lib.rs"),
    "grounder": (["stable", "minimal", "text", "tables"], "lib.rs"),
    "search": (["stable", "minimal", "tables"], "lib.rs"),
    "engine": (["stable", "minimal", "text", "tables", "grounder", "search"], "lib.rs"),
    "cli": (["engine"], "main.rs"),
}
# Those of ours that are proved, each after those that it uses.
PROVED = ["stable", "minimal"]


def run(words):
    began = time.monotonic()
    done = subprocess.run([str(word) for word in words], cwd=TOOLCHAIN / "rattle")
    if done.returncode != 0:
        sys.exit(f"`rattle {words[1]}` failed with status {done.returncode}")
    print(f"{words[1]} {words[words.index('--crate-name') + 1]}: {time.monotonic() - began:.1f}s", flush=True)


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


def rust(args):
    """The same source with `rustc`, which reads nearly all of it as it is. Rattle and its proofs have no part in this."""
    folder = HERE / "build" / "rust"
    (folder / "src").mkdir(parents=True, exist_ok=True)
    began = time.monotonic()
    for name, (below, root) in OURS.items():
        source = HERE / "crates" / name / "src" / root
        if source.suffix == ".rt":
            text = plain(source.read_text())
            source = folder / "src" / f"{name}.rs"
            source.write_text(text)
        near = [word for it in below for word in ("--extern", f"{it}={folder}/lib{it}.rlib")]
        kinds = ["--crate-type", "bin", "-o", folder / "clingo"] if name == "cli" else ["--crate-type", "rlib", "--out-dir", folder]
        words = ["rustc", "--edition=2024", "-Copt-level=3", "-Awarnings", "-L", folder, *kinds, "--crate-name", name, source, *near]
        try:
            done = subprocess.run([str(it) for it in words])
        except FileNotFoundError:
            sys.exit("this needs Rust: https://rustup.rs")
        if done.returncode != 0:
            sys.exit(f"rustc failed on {name}")
    print(f"built {folder.relative_to(HERE)}/clingo with rustc: {time.monotonic() - began:.1f}s", flush=True)


def hasty_search():
    """A copy of the crate `search` with its feature `hasty` on, since the second compiler's script takes no features."""
    folder = HERE / "build" / "hasty" / "search"
    shutil.rmtree(folder, ignore_errors=True)
    shutil.copytree(HERE / "crates" / "search" / "src", folder / "src")
    file, feature = folder / "src" / "team.rs", 'cfg!(feature = "hasty")'
    text = file.read_text()
    if text.count(feature) != 1:
        sys.exit(f"crates/search/src/team.rs should have `{feature}` once")
    file.write_text(text.replace(feature, "true"))
    return folder


def build_optimized(args, output):
    crates = []
    for name, (below, root) in OURS.items():
        folder = hasty_search() if args.hasty and name == "search" else HERE / "crates" / name
        crates.append(",".join([f"{name}={folder}/src/{root}", "core", "os", "std", *below]))
    began = time.monotonic()
    done = subprocess.run([sys.executable, "-B", str(OPTIMIZING / "compile.py"), "-j", str(args.jobs), str(output), *crates])
    if done.returncode != 0:
        sys.exit(f"{OPTIMIZING / 'compile.py'} failed with status {done.returncode}")
    print(f"build cli with the optimizing compiler: {time.monotonic() - began:.1f}s", flush=True)


def build(args):
    names = list(LIBRARY_CRATES)
    crates = [",".join([f"{name}={LIBRARY / name}/src/lib.rt", *below]) for name, (below, _) in LIBRARY_CRATES.items()]
    for name, (below, root) in OURS.items():
        crates.append(",".join([f"{name}={HERE}/crates/{name}/src/{root}", "core", "os", "std", *below]))
    output = HERE / "build" / ("clingo-hasty" if args.hasty else "clingo")
    output.parent.mkdir(exist_ok=True)
    if HAS_OPTIMIZING and not args.quick:
        return build_optimized(args, output)
    if "RATTLE" not in os.environ and not args.quick:
        print(f"{OPTIMIZING / 'build.py'} makes a compiler whose programs are faster; this uses the usual one", flush=True)
    options = [] if args.quick else ["-O3"]
    if args.hasty:
        options += ["--feature", "search/hasty"]
    run([RATTLE, "build", "--unproved", "--target", "arm64-macos", "--crate-name", "cli", "--output", output,
         "--threads", args.jobs, "--library-crates", ",".join(names), *options, *crates])


def count_params(text, open_paren):
    """Counts top-level parameters inside a balanced `(...)` parameter list."""
    depth = 1
    angle = 0
    bracket = 0
    count = 0
    has_token = False
    i = open_paren + 1
    n = len(text)
    while i < n and depth > 0:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "(":
            depth += 1
            has_token = True
        elif ch == ")":
            depth -= 1
            if depth == 0:
                if has_token:
                    count += 1
                return count
        elif ch == "<":
            angle += 1
            has_token = True
        elif ch == ">" and angle > 0:
            angle -= 1
        elif ch == "[":
            bracket += 1
            has_token = True
        elif ch == "]" and bracket > 0:
            bracket -= 1
        elif ch == "," and depth == 1 and angle == 0 and bracket == 0:
            if has_token:
                count += 1
                has_token = False
        elif not ch.isspace():
            has_token = True
        i += 1
    sys.exit("unbalanced parentheses while scanning extern \"C\" fn exports")


def write_roots(folder):
    """Writes a function that seems to call all that the library exports. The optimizer drops what nothing leads to."""
    calls = []
    fn_pat = re.compile(r'^\s*pub\s+(?:unsafe\s+)?extern\s+"C"\s+fn\s+(\w+)\s*\(', re.M)
    for file in sorted(folder.rglob("*.rs")):
        if file.name == "roots.rs":
            continue
        source = file.read_text()
        rel = file.relative_to(folder).with_suffix("")
        parts = list(rel.parts)
        if parts == ["lib"]:
            place = ""
        else:
            if parts[-1] == "mod":
                parts.pop()
            place = "::".join(parts) + "::"
        for match in fn_pat.finditer(source):
            name = match.group(1)
            count = count_params(source, match.end() - 1)
            calls.append(f"        crate::{place}{name}({', '.join(['zeroed()'] * count)});")
        for size, give in re.findall(r"^\s*text!\(\s*(\w+)\s*,\s*(\w+)\s*,", source, re.M):
            calls += [
                f"        crate::{place}{size}({', '.join(['zeroed()'] * 3)});",
                f"        crate::{place}{give}({', '.join(['zeroed()'] * 4)});",
            ]
    text = "//! Written by `rattle.py capi`.\n\nuse std::mem::zeroed;\n\n"
    text += "/// Never called. It leads to all that the library exports, since the optimizer drops all else.\n"
    text += "pub fn all() {\n    unsafe {\n" + "\n".join(calls) + "\n    }\n}\n"
    file = folder / "roots.rs"
    if not file.exists() or file.read_text() != text:
        file.write_text(text)


def capi(args):
    folder = HERE / "crates" / "capi"
    write_roots(folder / "src")
    out = HERE / "build" / "lib"
    out.mkdir(parents=True, exist_ok=True)
    glue, inner, outer = (out / f"lib{it}.dylib" for it in ["clingo_glue", "clingo_rattle", "clingo"])
    cc = ["clang", "-O2", "-Wall", "-dynamiclib"]
    subprocess.run([*cc, "-install_name", f"@rpath/{glue.name}", "-o", glue, folder / "c" / "glue.c"], check=True)
    names = list(LIBRARY_CRATES)
    crates = [",".join([f"{name}={LIBRARY / name}/src/lib.rt", *below]) for name, (below, _) in LIBRARY_CRATES.items()]
    crates.append(f"system={folder}/system.rt,core")
    for name, (below, root) in OURS.items():
        if name != "cli":
            crates.append(",".join([f"{name}={HERE}/crates/{name}/src/{root}", "core", "os", "std", *below]))
    below = [name for name in OURS if name != "cli"]
    crates.append(",".join([f"capi={folder}/src/lib.rs", "core", "os", "std", "system", *below]))
    options = [] if args.quick else ["-O3"]
    run([RATTLE, "build", "--unproved", "--target", "arm64-macos", "--crate-type", "cdylib", "--crate-name", "capi",
         "--output", inner, "--threads", args.jobs, "--image", glue, "--library-crates", ",".join(names), *options, *crates])
    stub = folder / "c" / "stub.c"
    if not stub.exists():
        sys.exit(f"{stub} is missing; cannot build {outer}")
    # The compiler writes this folder's path into the library. With names instead, all three can be moved together.
    said = subprocess.run(["otool", "-L", inner], check=True, capture_output=True, text=True).stdout
    linked = next(it.split()[0] for it in said.splitlines()[1:] if it.split()[0].endswith("/" + glue.name))
    subprocess.run(["install_name_tool", "-id", f"@rpath/{inner.name}", "-change", linked, f"@rpath/{glue.name}", inner],
                   check=True, stderr=subprocess.DEVNULL)
    subprocess.run(["codesign", "--force", "--sign", "-", inner], check=True, stderr=subprocess.DEVNULL)
    subprocess.run([*cc, "-install_name", f"@rpath/{outer.name}", "-Wl,-rpath,@loader_path",
                    f"-Wl,-reexport_library,{inner}", f"-Wl,-reexport_library,{glue}", "-o", outer, stub], check=True)


def logic_words():
    import generate_sources
    import prove_macos

    libraries = prove_macos.collect_logic_libraries()
    if not (OUT / "logic").exists():
        sys.exit("run `./rattle.py setup` first")
    hashes = OUT / "logic.hashes"
    text = "".join(generate_sources.hash_library(name, folder) for name, folder in libraries)
    if not hashes.exists() or hashes.read_text() != text:
        hashes.write_text(text)
    words = ["--logic-hashes", hashes]
    for name, folder in libraries:
        words += ["--logic", f"{name}={folder}"]
    return words


def interface(name, root, below, library):
    words = [RATTLE, "interface", "--crate-name", name, "--output", fresh(OUT / f"{name}.rti"),
             "--codegen-output", fresh(OUT / f"{name}.rtc")]
    if library:
        words += ["--library-crates", ",".join([*below, name])]
    for it in below:
        words += ["--interface", OUT / f"{it}.rti", "--codegen-interface", OUT / f"{it}.rtc"]
    run([*words, root])


def all_below(name):
    """The crates of the library that this one uses, and those that they use."""
    direct = LIBRARY_CRATES[name][0]
    found = {it for near in direct for it in [near, *all_below(near)]}
    return [it for it in LIBRARY_CRATES if it in found]


def all_ours_below(name):
    """The crates of ours that this one uses, transitively, in dependency order."""
    direct = OURS[name][0]
    found = {it for near in direct for it in [near, *all_ours_below(near)]}
    return [it for it in OURS if it in found]


def antt_files(option, folder):
    """The files of a crate's specs/ or proofs/."""
    return [word for file in sorted(folder.rglob("*.antt")) for word in [option, f"{file.relative_to(folder)}={file}"]]


def contracts(name, logic, threads):
    below, depth = LIBRARY_CRATES[name]
    folder = LIBRARY / name
    words = [RATTLE, "contracts", "--crate-name", name, "--library-crates", ",".join([*all_below(name), name]),
             "--output", fresh(OUT / f"{name}.contracts"), "--threads", threads, "--checked-logic", OUT / "logic", *logic]
    if depth is not None:
        words += ["--max-type-depth", depth]
    for it in below:
        words += ["--interface", OUT / f"{it}.rti", "--codegen-interface", OUT / f"{it}.rtc"]
    for it in all_below(name):
        words += ["--contracts", OUT / f"{it}.contracts"]
    words += antt_files("--antt", folder / "specs")
    impls = [folder / "proofs" / "Impls.antt", *sorted((folder / "proofs" / "Impls").glob("**/*.antt"))]
    for file in impls:
        if file.exists():
            words += ["--antt", f"../{file.relative_to(folder)}={file}"]
    run([*words, "--untracked", folder / "src" / "lib.rt"])


def in_order(step, jobs):
    """Runs a step for each crate of the library once it is done for those below."""
    with ThreadPoolExecutor(jobs) as pool:
        done = {}

        def one(name):
            for it in all_below(name):
                done[it].result()
            step(name)

        for name in LIBRARY_CRATES:
            done[name] = pool.submit(one, name)
        for it in done.values():
            it.result()


def setup(args):
    OUT.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(OUT / "logic", ignore_errors=True)
    (OUT / "logic").mkdir(exist_ok=True)
    logic = logic_words()
    run([RATTLE, "logic", "--crate-name", "logic", "--output", OUT / "logic", "--threads", args.jobs, *logic])
    in_order(lambda name: interface(name, LIBRARY / name / "src" / "lib.rt", LIBRARY_CRATES[name][0], True), min(args.jobs, len(LIBRARY_CRATES)))
    workers = max(1, min(args.jobs, 2))
    in_order(lambda name: contracts(name, logic, max(1, args.jobs // workers)), workers)


def fresh(output):
    """The path of a step's output, without what an earlier run left. AnTT trusts the cache beside it."""
    shutil.rmtree(f"{output}.cache", ignore_errors=True)
    output.unlink(missing_ok=True)
    return output


def typing(name, theorem, below, logic, options, threads):
    """Type checks a theorem's MIR, without which a library isn't proved."""
    words = [RATTLE, "typing", "--crate-name", name, "--output", fresh(OUT / f"{name}.typing"), "--threads", threads,
             "--checked-logic", OUT / "logic", *logic, *options]
    for it in below:
        words += ["--contracts", OUT / f"{it}.contracts"]
    run([*words, theorem])


def library(args):
    if args.name and args.name not in LIBRARY_CRATES:
        sys.exit(f"unknown library crate `{args.name}`; choose one of: {', '.join(LIBRARY_CRATES)}")
    logic = logic_words()
    names = [args.name] if args.name else sorted(LIBRARY_CRATES, key=lambda it: it not in ("core", "std"))
    workers = 1 if len(names) == 1 else min(2, max(1, args.jobs))
    threads = max(1, args.jobs // workers)

    def one(name):
        direct, depth = LIBRARY_CRATES[name]
        folder = LIBRARY / name
        theorem = fresh(OUT / f"{name}.theorem")
        words = [RATTLE, "theorem", "--crate-name", name, "--library-crates", ",".join([*all_below(name), name]),
                 "--output", theorem, "--threads", threads, "--checked-logic", OUT / "logic", *logic, "--sliced"]
        if depth is not None:
            words += ["--max-type-depth", depth]
        for it in direct:
            words += ["--interface", OUT / f"{it}.rti", "--codegen-interface", OUT / f"{it}.rtc"]
        for it in [*all_below(name), name]:
            words += ["--contracts", OUT / f"{it}.contracts"]
        for module in LIBRARY_UNPROVED.get(name, []):
            words += ["--unproved-module", module]
        words += antt_files("--antt", folder / "proofs")
        run([*words, "--untracked", folder / "src" / "lib.rt"])
        typing(name, theorem, all_below(name), logic, ["--sliced"], threads)

    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(one, names))


def proof_words(name, logic, threads):
    """What each step about a crate of ours reads: the logic, and the contracts of what the crate uses."""
    below = OURS[name][0] if name in OURS else PROVED
    words = ["--threads", threads, "--checked-logic", OUT / "logic", *logic]
    for it in ["core", "os", "std", *below]:
        words += ["--interface", OUT / f"{it}.rti", "--codegen-interface", OUT / f"{it}.rtc"]
    for it in [*LIBRARY_CRATES, *below]:
        words += ["--contracts", OUT / f"{it}.contracts"]
    return words


def own_contracts(name, logic, threads):
    """Writes what the crates above this one read of it."""
    folder = HERE / "crates" / name
    interface(name, folder / "src" / "lib.rt", ["core", "os", "std", *OURS[name][0]], False)
    run([RATTLE, "contracts", "--crate-name", name, "--library-crates", ",".join(LIBRARY_CRATES),
         "--output", fresh(OUT / f"{name}.contracts"), *proof_words(name, logic, threads),
         *antt_files("--antt", folder / "specs"), "--untracked", folder / "src" / "lib.rt"])


def prove(args):
    is_trial = args.step == "trial"
    logic = logic_words()
    crates, only = PROVED, args.name
    if only in PROVED:
        crates, only = [only], None
    elif only and not is_trial:
        sys.exit(f"unknown crate `{only}`; choose one of: {', '.join(PROVED)} (use `trial {only}` to filter functions)")
    built_contracts = set()
    for name in crates:
        folder = HERE / "crates" / name
        for it in all_ours_below(name):
            if it not in built_contracts:
                own_contracts(it, logic, args.jobs)
                built_contracts.add(it)
        theorem = OUT / f"{name}.trial" if is_trial else fresh(OUT / f"{name}.theorem")
        words = [RATTLE, "theorem", "--crate-name", name, "--output", theorem, *proof_words(name, logic, args.jobs)]
        if is_trial:
            words += ["--trial"]
            if only:
                words += ["--only", only]
        words += antt_files("--spec", folder / "specs") + antt_files("--antt", folder / "proofs")
        run([*words, "--untracked", folder / "src" / "lib.rt"])
        if not is_trial:
            typing(name, theorem, [*LIBRARY_CRATES, *OURS[name][0]], logic, [], args.jobs)


def verdict(args):
    """Proves a whole program that calls the checkers, so that no contract below it is only assumed."""
    logic = logic_words()
    program = HERE / "tests" / "verified"
    linked = []
    for name in PROVED:
        own_contracts(name, logic, args.jobs)
    for name in PROVED:
        # The linker needs a theorem of the checker made from the contracts that the program reads.
        folder = HERE / "crates" / name
        linked.append(fresh(OUT / f"{name}.linked"))
        run([RATTLE, "theorem", "--crate-name", name, "--output", linked[-1], *proof_words(name, logic, args.jobs),
             "--contracts", OUT / f"{name}.contracts", *antt_files("--antt", folder / "proofs"),
             "--untracked", folder / "src" / "lib.rt"])
    theorem = fresh(OUT / "verified.theorem")
    run([RATTLE, "theorem", "--crate-name", "verified", "--output", theorem, *proof_words("verified", logic, args.jobs),
         *antt_files("--antt", program / "proofs"), "--untracked", program / "src" / "main.rt"])
    output = fresh(OUT / "verified")
    run([RATTLE, "verdict", "--crate-name", "verified", "--output", output, "--threads", args.jobs,
         "--checked-logic", OUT / "logic", *logic, *[OUT / f"{it}.theorem" for it in LIBRARY_CRATES], *linked, theorem])
    status = subprocess.run([output]).returncode
    print(f"{output.relative_to(HERE)} exited with {status}")
    sys.exit(status)


def test(args):
    """tests/all.py has more options."""
    sys.exit(subprocess.run([sys.executable, HERE / "tests" / "all.py", *([args.name] if args.name else [])]).returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("step", choices=["build", "rust", "capi", "setup", "trial", "prove", "library", "verdict", "test"])
    parser.add_argument("name", nargs="?")
    parser.add_argument("-j", "--jobs", type=int, default=6)
    parser.add_argument("--quick", action="store_true", help="build without -O3")
    parser.add_argument("--hasty", action="store_true", help="build build/clingo-hasty for tests/threads.py, whose threads start at once")
    args = parser.parse_args()
    if args.step == "rust":
        return rust(args)
    if not (TOOLCHAIN / "rattle" / "library").exists():
        sys.exit(f"{TOOLCHAIN} isn't there; toolchain/bootstrap.sh makes it")
    if not RATTLE.exists():
        sys.exit(f"{RATTLE} is missing, so run toolchain/bootstrap.sh first")
    {"build": build, "capi": capi, "setup": setup, "trial": prove, "prove": prove, "library": library, "verdict": verdict, "test": test}[args.step](args)


if __name__ == "__main__":
    main()
