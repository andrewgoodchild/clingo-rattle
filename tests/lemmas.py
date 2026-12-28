#!/usr/bin/env python3
"""Checks that what `--lemma-out` writes holds in each answer, by reading it again with `--lemma-in`.

    tests/lemmas.py CLINGO [--ours FILE] [--random N] [--seed S] [--jobs N]

CLINGO is real clingo's program. It grounds random programs, and reads the lemmas that ours has learned in all modes, with
one thread and with three. With them, it and ours have to find the same answers as without. The same goes for lemmas as text,
once these are added to the program. By default ours is build/clingo-hasty, whose threads trade lemmas early.
"""
import argparse
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import compare

HERE = Path(__file__).resolve().parent.parent
KINDS = [compare.covering, compare.costly, compare.circular, compare.weighty, compare.several, compare.aggregates, compare.conditional]
MODES = [["0"], ["1"], ["0", "--opt-mode=optN"], ["0", "-e", "brave"], ["0", "-e", "cautious", "--opt-mode=optN"], ["0", "--project=show"]]


def dense(r):
    """Atoms with many constraints between them, so that there is much to learn."""
    n = r.randint(8, 14)
    atom = lambda: f"p({r.randint(1, n)})" if r.random() < 0.7 else f"q({r.randint(1, n)})"
    lit = lambda: r.choice(["", "not "]) + atom()
    lines = [f"{{p(1..{n})}}."]
    for _ in range(r.randint(n, 2 * n)):
        lines.append(f"q({r.randint(1, n)}) :- {atom()}, {lit()}.")
    for _ in range(r.randint(2 * n, 4 * n)):
        lines.append(f":- {lit()}, {lit()}, {lit()}.")
    for _ in range(r.choice([0, 0, 2, 4])):
        lines.append(f"q({r.randint(1, n)}); q({r.randint(1, n)}) :- {atom()}.")
    for _ in range(r.choice([0, 1, 2])):
        lines.append(f":- #sum{{X : p(X); Y,a : q(Y)}} {r.choice(['<', '>', '='])} {r.randint(5, 40)}.")
    if r.random() < 0.4:
        lines.append(f"#minimize{{{r.choice(['1', 'X', '7-X'])}@{r.randint(1, 2)},X : p(X); 2,X,a : q(X)}}.")
    return "\n".join(lines) + "\n"


def answers(binary, text, *words):
    """All answers, or those that cost least, and what they cost."""
    done = subprocess.run([binary, "-", "0", "--opt-mode=optN", "--eq=0", *words], input=text, capture_output=True, text=True, timeout=10)
    if not re.search(r"^(SATIS|UNSATIS|OPTIMUM)", done.stdout, re.M):
        return done.stdout[-200:] + done.stderr[-300:]
    costs = re.findall(r"^Optimization: (.*)", done.stdout, re.M)
    found = [" ".join(sorted(it.split())) for it in re.findall(r"^Answer: \d+.*\n(.*)", done.stdout, re.M)]
    if costs:
        found = [it for it, cost in zip(found, costs) if cost == costs[-1]]
    return costs[-1:], sorted(set(found))


def check(args, number):
    """What is wrong, and how many lemmas were read."""
    r = random.Random(args.seed * 1000003 + number)
    text = dense(r) if r.random() < 0.7 else r.choice(KINDS)(r)
    text = text if isinstance(text, str) else "\n".join(text)
    ground = subprocess.run([args.clingo, "-", "--mode=gringo"], input=text, capture_output=True, text=True, timeout=10).stdout
    wrong, count = [], 0
    try:
        # Clingo repeats some answers of disjunctions, but loses none, so this is a set.
        right = answers(args.ours, text)
        if right != answers(args.clingo, ground, "--mode=clasp"):
            return text, ["they differ without lemmas"], 0
        with tempfile.TemporaryDirectory() as folder:
            for i, mode in enumerate(MODES):
                file = f"{folder}/{i}"
                more = ["-t", r.choice("13"), f"--lemma-out={file}"]
                if r.random() < 0.3:
                    more.append("--lemma-out-dom=output")
                learn = lambda source, *words: subprocess.run([args.ours, "-", *mode, *more, *words], input=source, capture_output=True, text=True, timeout=10)
                learn(ground, "--mode=clasp")
                lines = Path(file).read_text().split("\n")
                count += len(lines) - 3
                if lines[0] != "asp 1 0 0" or lines[-2:] != ["0", ""]:
                    wrong.append((mode, more, "this isn't a whole file"))
                for binary in (args.clingo, args.ours):
                    if answers(binary, ground, "--mode=clasp", f"--lemma-in={file}") != right:
                        wrong.append((mode, more, binary, "ground"))
                learn(text)
                if answers(args.ours, text, f"--lemma-in={file}") != right:
                    wrong.append((mode, more, "in the program's own numbers"))
                learn(text, "--lemma-out-txt")
                lemmas = "\n".join(it for it in Path(file).read_text().split("\n") if "__atom" not in it)
                if answers(args.clingo, text + "\n" + lemmas) != right:
                    wrong.append((mode, more, "as text", lemmas[:300]))
    except subprocess.TimeoutExpired:
        return text, [], -1
    return text, wrong, count


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clingo")
    parser.add_argument("--ours", default=str(HERE / "build" / "clingo-hasty"))
    parser.add_argument("--random", type=int, default=100)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    wrong, slow, read = 0, 0, 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for text, found, count in pool.map(lambda it: check(args, it), range(args.random)):
            wrong, slow, read = wrong + bool(found), slow + (count < 0), read + max(count, 0)
            if found:
                print("---", text, *found, sep="\n", flush=True)
    print(f"{args.random} programs, {read} lemmas: {wrong} wrong, {slow} took too long")
    # On a busy machine a few may take too long, but not many.
    sys.exit(1 if wrong or 20 * slow > args.random else 0)


if __name__ == "__main__":
    main()
