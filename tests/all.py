#!/usr/bin/env python3
"""Runs every suite of this folder at once, in less than a minute. `./rattle.py test` does the same.

    tests/all.py [SUITE ...] [--seed S] [--scale N] [--clingo CLINGO] [--python PYTHON] [--source SOURCE] [--lua LUA]

CLINGO is official clingo's command, and PYTHON one that has official clingo's package. SOURCE and LUA are for upstream.py,
which says what they are, and builds what some of the other suites need. If that isn't there yet, as in a new clone, it is
built first. What isn't given is looked for in build/reference, as `clingo-ref`, `ref/bin/python`, `clingo` and `lua/lua-*`.
Suites that lack something are left out, and named at the end. SEED sets all that is random, and N times as many random
programs run with --scale N. What each suite prints goes to build/reference/logs. Build everything first: `build`,
`build --hasty` and `capi` of ./rattle.py.
"""
import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
REFERENCE = HERE / "build" / "reference"
UPSTREAM = HERE / "build" / "upstream"
LINKED = UPSTREAM / "clingo"
# What upstream.py builds last, in the folder for PYTHONPATH.
MODULE = UPSTREAM / "py" / "clingo" / "_clingo.abi3.so"
OURS = HERE / "build" / "clingo"


def suites(args):
    """Each suite's name, what it needs, and its command. Those that need clingo's package run in its Python."""
    clingo, python, seed, here = args.clingo, args.python, args.seed, sys.executable

    def some(count, jobs, more=0):
        return ["--random", count * args.scale, "--seed", seed + more, "-j", jobs]

    return [
        ("compare", [python], [python, "compare.py", OURS, *some(300, 2, 1)]),
        ("compare-2", [python], [python, "compare.py", OURS, *some(300, 2, 2)]),
        ("judge", [], [here, "judge.py", "--random", 1000 * args.scale, "--seed", seed, "--jobs", 2]),
        ("proof", [python], [python, "proof.py", OURS, *some(60, 2)]),
        ("solve", [python], [python, "solve.py", OURS, *some(50, 2)]),
        ("why", [python], [python, "why.py", OURS, *some(104, 2)]),
        ("grounder", [python], [python, "grounder.py", *some(200, 2)]),
        ("kernel", [], [here, "kernel.py"]),
        ("ground", [python], [python, "ground.py", OURS, *some(60, 2)]),
        ("show", [python], [python, "show.py", *some(60, 2)]),
        ("upstream", [python, args.source, args.lua], [python, "upstream.py", args.source, "--lua", args.lua, "--jobs", 4]),
        ("features", [clingo, LINKED], [here, "features.py", clingo, "--ours", LINKED, "--messages", "--jobs", 2]),
        ("threads", [clingo], [here, "threads.py", clingo, *some(60, 2)]),
        ("formats", [clingo], [here, "formats.py", clingo, *some(60, 2)]),
        ("lemmas", [clingo], [here, "lemmas.py", clingo, *some(60, 2)]),
        ("terms", [clingo], [here, "terms.py", clingo, OURS, *some(60, 2)]),
        ("terms-2", [clingo, LINKED], [here, "terms.py", clingo, LINKED, *some(30, 1, 1)]),
        ("options", [clingo, python, LINKED, MODULE], [here, "options.py", clingo, LINKED, python, "--seed", seed, "-j", 2]),
        ("options-2", [clingo, python, MODULE], [here, "options.py", clingo, OURS, python, "--seed", seed + 1, "--values", 5, "-j", 2]),
        # Clingo runs scripts with a file of the package `cffi` that is beside the module.
        ("errors", [clingo, MODULE], [here, "errors.py", clingo, *some(400, 2)]),
        ("trees", [python, MODULE], [here, "trees.py", python, *some(1500, 1)]),
        ("codegen", [], [here, "codegen.py", *some(10, 2)]),
        ("signals", [], [here, "signals.py", "--jobs", 2]),
        ("callbacks", [MODULE], [here, "callbacks.py"]),
        ("cases", [], [here, "cases.py", OURS]),
    ]


def prepare(args, chosen):
    """Has upstream.py build what these suites need, unless it is there or can't be built."""
    built = {LINKED, MODULE}
    is_needed = any(built & set(needs) for _, needs, _ in chosen) and not all(it.exists() for it in built)
    if not is_needed or not all(it.exists() for it in (args.python, args.source, args.lua)):
        return
    print("building build/upstream first", flush=True)
    path = REFERENCE / "logs" / "build.log"
    with open(path, "w") as log:
        command = [str(it) for it in (args.python, HERE / "tests" / "upstream.py", args.source, "--lua", args.lua, "--jobs", 8, "--build")]
        if subprocess.run(command, cwd=HERE, stdout=log, stderr=subprocess.STDOUT).returncode != 0:
            sys.exit(f"that failed; {path} says why")


def run(name, words, limit):
    began = time.monotonic()
    path = REFERENCE / "logs" / f"{name}.log"
    # Official clingo's own Python must not find our module, which has the same name.
    env = {it: value for it, value in os.environ.items() if it != "PYTHONPATH"}
    if words[0] == sys.executable:
        env["PYTHONPATH"] = str(UPSTREAM / "py")
    with open(path, "w") as log:
        command = [str(words[0]), str(HERE / "tests" / words[1]), *map(str, words[2:])]
        try:
            status = subprocess.run(command, cwd=HERE, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=limit).returncode
        except subprocess.TimeoutExpired:
            status = f"over {limit} seconds"
    lines = path.read_text(errors="replace").strip().split("\n")
    print(f"{'ok  ' if status == 0 else 'FAIL'} {name} ({time.monotonic() - began:.0f}s): {lines[-1][:200]}", flush=True)
    return status == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("suite", nargs="*")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--clingo", type=Path, default=REFERENCE / "clingo-ref")
    parser.add_argument("--python", type=Path, default=REFERENCE / "ref" / "bin" / "python")
    parser.add_argument("--source", type=Path, default=REFERENCE / "clingo")
    parser.add_argument("--lua", type=Path, default=next(iter(sorted(REFERENCE.glob("lua/lua-*"))), REFERENCE / "lua"))
    args = parser.parse_args()
    for name in ("clingo", "python", "source", "lua"):
        setattr(args, name, Path(os.path.abspath(getattr(args, name))))

    known = suites(args)
    if wrong := set(args.suite) - {name for name, _, _ in known}:
        sys.exit(f"no suite is called {', '.join(sorted(wrong))}; there are {', '.join(name for name, _, _ in known)}")
    chosen = [it for it in known if not args.suite or it[0] in args.suite]
    (REFERENCE / "logs").mkdir(parents=True, exist_ok=True)
    prepare(args, chosen)
    ready = [it for it in chosen if all(path.exists() for path in it[1])]
    with ThreadPoolExecutor(max(len(ready), 1)) as pool:
        passed = list(pool.map(lambda it: run(it[0], it[2], 110 * args.scale), ready))
    for name, needs, _ in chosen:
        if missing := [str(path) for path in needs if not path.exists()]:
            print(f"left out {name}, which needs {' and '.join(missing)}")
    failed = [it[0] for it, fine in zip(ready, passed) if not fine]
    print(f"{len(ready) - len(failed)} of {len(chosen)} suites passed" + (f"; failed: {', '.join(failed)}" if failed else ""))
    sys.exit(bool(failed) or not ready)


if __name__ == "__main__":
    main()
