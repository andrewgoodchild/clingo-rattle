#!/usr/bin/env python3
"""Solves the case studies in cases/ and has the Lean checker confirm what docs/cases.md says about each.

    tests/cases.py [BINARY] [--long] [--jobs N]

With --long, it also does those that take more than a few seconds, for which it needs about 4 GB of memory.
"""
import argparse
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
CHECKER = HERE / "lean" / ".lake" / "build" / "bin" / "groundcheck"
NONE, BEST = "ACCEPTED: the program has no answer", "ACCEPTED: the proof's answer is optimal, and costs {}@0"
CASES = {"ramsey": NONE, "golomb": BEST.format(17), "jobshop": BEST.format(55), "roster": BEST.format(9), "trains": BEST.format(44)}
LONG = {"schur": NONE}


def check(binary, name, wanted):
    program, began = HERE / "cases" / f"{name}.lp", time.monotonic()
    with tempfile.TemporaryDirectory() as folder:
        proof, ground = Path(folder, "proof"), Path(folder, "ground")
        subprocess.run([binary, "-q", "--proof", proof, program], stdout=subprocess.DEVNULL)
        with open(ground, "w") as out:
            subprocess.run([binary, "--text", program], stdout=out)
        size = proof.stat().st_size if proof.exists() else 0
        done = subprocess.run([CHECKER, program, ground, proof], capture_output=True, text=True)
    said = (done.stdout + done.stderr).strip()
    print(f"{name}: {said}; {size / 1e6:.1f} MB, {time.monotonic() - began:.1f}s", flush=True)
    return done.returncode == 0 and said == wanted


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", nargs="?", type=Path, default=HERE / "build" / "clingo")
    parser.add_argument("--long", action="store_true")
    parser.add_argument("-j", "--jobs", type=int, default=2)
    args = parser.parse_args()
    chosen = CASES | (LONG if args.long else {})
    if missing := {it.stem for it in (HERE / "cases").glob("*.lp")} ^ {*CASES, *LONG}:
        sys.exit(f"cases/ and this list differ: {', '.join(sorted(missing))}")
    with ThreadPoolExecutor(args.jobs) as pool:
        wrong = [it for it in pool.map(lambda it: check(args.binary.resolve(), *it), chosen.items()) if not it]
    print(f"{len(chosen)} case studies: {len(wrong)} wrong")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
