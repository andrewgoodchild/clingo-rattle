#!/usr/bin/env python3
"""Interrupts build/clingo while it does different things, by Ctrl-C's signal, by SIGTERM and by --time-limit.

    tests/signals.py [--ours CLINGO] [--jobs N]

Each time, it has to stop soon, say that it was interrupted, end its output as usual, and give clingo's exit code for that.
"""

import argparse
import json
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OURS = Path(__file__).resolve().parent.parent / "build" / "clingo"
INFO = "*** Info : (clingo): INTERRUPTED by signal!"

SEARCH = "1 {p(X,1..11)} 1 :- X = 1..12. :- p(X,H), p(Y,H), X < Y."
GROUND = "p(1..4000). q(X+Y*Z) :- p(X), p(Y), p(Z), X+Y*Z < 0."
STEPS = "#include <incmode>. #program step(t). {a(t)}. #program check(t). :- query(t)."

# The program, its options, what stops it, and its exit code. Without answers, 20 says that the last step has none.
CASES = [
    (program, options, stop, code)
    for program, options, code in [
        (SEARCH, [], 1), (SEARCH, ["-t3"], 1), (SEARCH, ["--outf=2"], 1), (GROUND, [], 1), (GROUND, ["--outf=2"], 1),
        (GROUND, ["--text"], 1), (STEPS, ["-q2"], 21)]
    for stop in (signal.SIGINT, signal.SIGTERM, "limit")
]


def check(ours, case):
    """What is wrong, if anything is."""
    program, options, stop, code = case
    words = [ours, "-", *options] + (["--time-limit=1"] if stop == "limit" else [])
    # A parent that ignores a signal passes that on, as a shell does to what it runs in the background.
    usual = lambda: [signal.signal(it, signal.SIG_DFL) for it in (signal.SIGINT, signal.SIGTERM)]
    child = subprocess.Popen(words, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=usual)
    child.stdin.write(program)
    child.stdin.close()
    child.stdin = None
    if stop != "limit":
        time.sleep(1)
        child.send_signal(stop)
    try:
        out, error = child.communicate(timeout=8)
    except subprocess.TimeoutExpired:
        child.kill()
        child.communicate()
        return "it goes on"
    if child.returncode != code:
        return f"exit code {child.returncode}, and not {code}: {error}"
    if INFO not in error:
        return f"it doesn't say that it was interrupted: {error}"
    word = "TIME LIMIT" if stop == "limit" else "INTERRUPTED"
    if "--outf=2" in options:
        try:
            return None if json.loads(out).get(word) == 1 else f"no {word} in {out}"
        except ValueError as problem:
            return f"{problem} in {out}"
    if "--text" not in options and (f"\n{word}" not in out or "\nCPU Time" not in out):
        return f"no {word} or no end in {out[-500:]}"
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ours", default=OURS)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        found = list(pool.map(lambda it: check(args.ours, it), CASES))
    for (program, options, stop, _), problem in zip(CASES, found):
        if problem:
            print(f"--- {program} {options} {stop}\n{problem}")
    wrong = sum(1 for it in found if it)
    print(f"{len(CASES)} interruptions: {wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
