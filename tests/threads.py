#!/usr/bin/env python3
"""Compares searches by several threads with those of one, on random programs and in all modes.

    tests/threads.py CLINGO [--ours FILE] [--random N] [--seed S] [--threads T] [--jobs N]

CLINGO solves with one thread. It can be official clingo, or build/clingo. The other is build/clingo-hasty, which
`./rattle.py build --hasty` makes. Its threads start at once and trade what they have learned after very little work, as
these programs are too small for that otherwise.
"""
import argparse
import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import compare

HERE = Path(__file__).resolve().parent.parent

KINDS = [compare.program, compare.covering, compare.costly, compare.circular, compare.weighty, compare.several,
         compare.extremes, compare.aggregates, compare.conditional]
MODES = [["0"], ["1"], ["0", "-e", "brave"], ["0", "-e", "cautious"], ["0", "--project=show"], ["0", "--opt-mode=optN"],
         ["0", "-e", "brave", "--opt-mode=optN"], ["0", "-e", "cautious", "--opt-mode=optN"], ["0", "--opt-mode=enum"]]


def run(binary, text, mode, more=()):
    """What a solver prints, or None if it takes too long."""
    try:
        return subprocess.run([binary, "-", *mode, *more], input=text, capture_output=True, text=True, timeout=8)
    except subprocess.TimeoutExpired:
        return None


def is_free(one, many):
    """Whether clingo says that nothing costs anything, and ours has seen that before the search, so it names no cost."""
    costs = re.findall(r"^Optimization: (.*)", one.stdout, re.M)
    return bool(costs) and not set(" ".join(costs).split()) - {"0"} and "Optimization" not in many.stdout and many.returncode == 30


def free(done, mode):
    """What has to be the same then."""
    answers = {" ".join(sorted(it.split())) for it in re.findall(r"^Answer: \d+.*\n(.*)", done.stdout, re.M)}
    # Otherwise clingo stops at the first answer, and ours goes on to all.
    is_all = "-e" not in mode and ("--opt-mode=optN" in mode or "--opt-mode=enum" in mode)
    return done.returncode, answers if is_all else None


def read(done, mode):
    """What has to be the same for all solvers."""
    out = done.stdout
    verdict = re.search(r"^(SATIS|UNSATIS|OPTIMUM|UNKNOWN)", out, re.M)
    verdict = verdict[1] if verdict else done.stderr[-300:]
    answers = [" ".join(sorted(it.split())) for it in re.findall(r"^Answer: \d+.*\n(.*)", out, re.M)]
    costs = re.findall(r"^Optimization: (.*)", out, re.M)
    if mode == ["1"]:
        # Which answer comes first is up to the solver, and so is what it costs.
        return verdict == "UNSATIS"
    if costs and ("-e" in mode or "--project=show" in mode) and "--opt-mode=optN" not in mode:
        # What this finds may depend on the order of the answers, as clingo warns.
        return verdict
    if "-e" in mode:
        return verdict, answers[-1:], costs[-1:]
    if "--opt-mode=optN" in mode and costs:
        return verdict, costs[-1], sorted({it for it, cost in zip(answers, costs) if cost == costs[-1]})
    if costs and "--opt-mode=enum" not in mode:
        return verdict, costs[-1]
    return verdict, sorted(answers)


def check(args, number):
    r = random.Random(args.seed * 1000003 + number)
    text = r.choice(KINDS)(r)
    text = text if isinstance(text, str) else "\n".join(text)
    shown = re.search(r"\b([a-z]\w*)\(", text)
    if "#show" not in text and shown and r.random() < 0.5:
        text += f"\n#show {shown[1]}/1.\n"
    wrong, slow = [], []
    for mode in MODES:
        one, many = run(args.clingo, text, mode), run(args.ours, text, mode, ["-t", str(args.threads)])
        if one is None or many is None:
            slow.append((mode, "one" if one is None else "", "many" if many is None else ""))
            continue
        look = free if is_free(one, many) else read
        one, many = look(one, mode), look(many, mode)
        if one != many:
            wrong.append((mode, one, many))
    return text, wrong, slow


def check_memory(binary):
    """Many short rounds of threads must not keep any memory of threads that are done."""
    text = "{a(1..11)}. :- a(1), a(2), a(3). b(X) :- a(X), not a(X+1).\n"
    child = subprocess.Popen([binary, "-", "0", "-q", "-t4"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    child.stdin.write(text)
    child.stdin.close()
    out = child.stdout.read()
    _, _, used = os.wait4(child.pid, 0)
    # The number is in bytes on a Mac, and in kilobytes elsewhere.
    peak = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    is_fine = peak < 100 and re.search(r"^Models\s*: 1792$", out, re.M) is not None
    print(f"many rounds of threads took {peak:.0f} MB" + ("" if is_fine else ", which is too much, or the answers are wrong"))
    return is_fine


def check_answers(binary):
    """Ruling out answers that were given must not take memory for each of them."""
    child = subprocess.Popen([binary, "-", "0", "-q"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    child.stdin.write("{a(1..17)}.\n")
    child.stdin.close()
    out = child.stdout.read()
    _, _, used = os.wait4(child.pid, 0)
    peak = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    is_fine = peak < 15 and re.search(r"^Models\s*: 131072$", out, re.M) is not None
    print(f"many answers took {peak:.0f} MB" + ("" if is_fine else ", which is too much, or some are missing"))
    return is_fine


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clingo")
    parser.add_argument("--ours", default=str(HERE / "build" / "clingo-hasty"))
    parser.add_argument("--random", type=int, default=100)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    wrong, slow = int(not check_memory(args.ours)) + int(not check_answers(args.ours)), []
    with ThreadPoolExecutor(args.jobs) as pool:
        for text, found, late in pool.map(lambda it: check(args, it), range(args.random)):
            wrong, slow = wrong + bool(found), slow + late
            if late:
                print("--- too slow", text, *late, sep="\n", flush=True)
            if found:
                print("---", text, *found, sep="\n", flush=True)
    print(f"{args.random} programs in {len(MODES)} modes: {wrong} wrong, {len(slow)} searches took too long")
    # On a busy machine a few may take too long, but not many.
    sys.exit(1 if wrong or 50 * len(slow) > args.random * len(MODES) else 0)


if __name__ == "__main__":
    main()
