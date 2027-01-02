#!/usr/bin/env python3
"""Has `groundcheck --ground` ground programs by itself, and official clingo find the answers of what it prints.

    grounder.py [--checker FILE] [--random N] [--seed S] [-j JOBS]

The answers and their costs have to be those of the program itself. What is printed may have no variables, and the checker
has to accept it as a ground version when it reads it again. It may refuse a few programs, which have disjunctions with
unusual conditions.
"""
import argparse, concurrent.futures as cf, random, re, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

from compare import aggregates, bare, circular, conditional, costly, covering, extremes, ground_program, has_costs, headed, official, official_costs, program, selfless, several, signed, weighty, worded
from ground import run

HERE = Path(__file__).resolve().parent
KINDS = [program, ground_program, aggregates, costly, covering, weighty, extremes, circular, several, conditional, signed, headed, worded, selfless]
# The constraint that keeps `p` and `-p` apart is the only rule with variables that is printed.
APART = re.compile(r"^:- ([a-z_]\w*)\((X\d+(?:, X\d+)*)\), -\1\(\2\)\.$", re.M)

# A program, and its ground version, or `None` if it has none that is finite.
CASES = [
    ("", ""),
    ("p(1..2). q(X) :- p(X), X > 1.", "p(1). p(2). q(2)."),
    ("p(0). p(X+1) :- p(X), X < 300.", " ".join(f"p({i})." for i in range(301))),
    ("p(0). p(X+1) :- p(X).", None),
    ("p(0). p(f(X)) :- p(X).", None),
    ("{p(1..3)} 2. a :- #count{X : p(X)} >= 2.", "{p(1;2;3)} 2. a :- #count{X : p(X), X = 1..3} >= 2."),
    ("a ; b(X) : c(X) :- d. d. {c(1..2)}.", "d. {c(1);c(2)}. a ; b(1) : c(1) ; b(2) : c(2)."),
]


def grounded(checker, text):
    with tempfile.TemporaryDirectory() as folder:
        file, result = Path(folder, "p"), Path(folder, "g")
        file.write_text(text)
        try:
            code, out, error = run([checker, "--ground", str(file)])
        except subprocess.TimeoutExpired:
            return None, "timeout"
        if code != 0:
            return None, out + error
        result.write_text(out)
        again = run([checker, str(file), str(result)])
        return (out, "") if again[0] == 0 else (None, f"read again: {again[1]}{again[2]}")


def same(first, second):
    """Whether both have the same answers and costs by official clingo, or `None` if it can't tell."""
    its = [(official_costs if has_costs(first) else official)(it) for it in (first, second)]
    if "error" in its or "many" in its:
        return None if its[0] in ("error", "many") else False
    # Clingo gives some answers of a program with disjunctions several times.
    return set(its[0]) == set(its[1])


def check(job):
    checker, kind, seed = job
    text = bare(KINDS[kind](random.Random(seed)))
    out, why = grounded(checker, text)
    if out is None:
        # Clingo may not take it either.
        return "refused" if official(text) not in ("error", "many") else "skipped", text, why
    if re.search(r"\b_*[A-Z]", re.sub(r'"(?:[^"\\\\]|\\\\.)*"', "", APART.sub("", out))):
        return "has variables", text, out
    return {True: "same", False: "DIFFERENT", None: "skipped"}[same(text, out)], text, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=HERE.parent / "lean/.lake/build/bin/groundcheck")
    ap.add_argument("--random", type=int, default=600)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-j", type=int, default=6)
    args = ap.parse_args()
    checker, wrong = str(Path(args.checker).resolve()), 0
    for text, wanted in CASES:
        out, why = grounded(checker, text)
        if (out is None) != (wanted is None) or (out is not None and not same(wanted, out)):
            wrong += 1
            print(f"--- {text}\n{out}{why}")
    print(f"{len(CASES)} cases tried")
    jobs = [(checker, i % len(KINDS), args.seed * 1_000_003 + i) for i in range(args.random)]
    totals = Counter()
    with cf.ProcessPoolExecutor(args.j) as pool:
        for result, text, out in pool.map(check, jobs, chunksize=4):
            totals[result] += 1
            if result not in ("same", "skipped"):
                wrong += result != "refused"
                if totals[result] <= 2:
                    print(f"--- {result}\n{text}\n- ground:\n{out}")
    print(", ".join(f"{n} {it}" for it, n in sorted(totals.items())))
    if totals["refused"] > 1 + args.random / 50:
        wrong += 1
        print("too many are refused")
    print(f"{wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
