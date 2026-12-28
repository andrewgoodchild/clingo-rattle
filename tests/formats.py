#!/usr/bin/env python3
"""Compares how build/clingo and real clingo solve random problems in the formats that only `--mode=clasp` reads.

    tests/formats.py CLINGO [--ours FILE] [--random N] [--seed S] [--jobs N]

These are DIMACS, also with weights, sums or bounds, OPB, and the format of smodels. All that is printed has to be the same,
except for times and the order of the answers, and for which answers a search for the best one passes. The answers of the
first two are also worked out by trying all values. Clingo isn't always right there: it has an answer for `+4 x1 = 1 ;`.
"""
import argparse
import itertools
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent


def dimacs(r):
    n, kind = r.randint(1, 6), r.choice(["cnf", "cnf", "wcnf", "cnf+", "knf"])
    lit = lambda: r.choice([-1, 1]) * r.randint(1, n)
    hard = r.randint(10, 20)
    lines = ["c a comment"] if r.random() < 0.3 else []
    count = r.randint(0, 9)
    lines.append(f"p {kind} {n} {count}" + (f" {hard}" if kind == "wcnf" and r.random() < 0.8 else ""))
    for _ in range(count):
        if r.random() < 0.1:
            lines.append("c another")
        all = [lit() for _ in range(r.randint(1, 4))]
        text = " ".join(map(str, all))
        what = r.random()
        if kind == "wcnf":
            lines.append(f"{r.choice([hard, r.randint(1, 9)])} {text} 0")
        elif kind == "knf" and what < 0.5:
            lines.append(f"k {r.randint(0, len(all))} {text} 0")
        elif kind == "cnf+" and what < 0.4:
            lines.append(f"{text} {r.choice(['<=', '>='])} {r.randint(0, len(all))}")
        elif kind == "cnf+" and what < 0.8:
            sum = " ".join(f"{r.randint(-3, 4)}{r.choice(['*', ' '])}{it}" for it in all)
            lines.append(f"w {sum} {r.choice(['<=', '>='])} {r.randint(-3, 6)}")
        else:
            lines.append(text + " 0")
    return "\n".join(lines) + "\n"


def opb(r):
    n = r.randint(1, 6)
    term = lambda: r.choice(["", "", "~"]) + f"x{r.randint(1, n)}"
    sum = lambda: " ".join(f"{r.randint(-4, 5):+d} {term()}" for _ in range(r.randint(1, 4)))
    count = r.randint(0, 5)
    lines = [f"* #variable= {n} #constraint= {count}"]
    if r.random() < 0.6:
        lines.append(f"min: {sum()} ;")
    for _ in range(count):
        lines.append(f"{sum()} {r.choice(['>=', '>=', '='])} {r.randint(-3, 5)} ;")
    return "\n".join(lines) + "\n"


def smodels(r):
    n = r.randint(1, 6)
    atom = lambda: r.randint(1, n)

    def body():
        all = [atom() for _ in range(r.randint(0, 3))]
        return all, r.randint(0, len(all))

    lines = []
    for _ in range(r.randint(1, 8)):
        kind = r.choice([1, 1, 2, 3, 5, 8])
        all, negative = body()
        atoms = "".join(f" {it}" for it in all)
        if kind == 1:
            lines.append(f"1 {atom()} {len(all)} {negative}{atoms}")
        elif kind == 2:
            lines.append(f"2 {atom()} {len(all)} {negative} {r.randint(0, 3)}{atoms}")
        elif kind == 5:
            lines.append(f"5 {atom()} {r.randint(0, 5)} {len(all)} {negative}{atoms}" + "".join(f" {r.randint(0, 3)}" for _ in all))
        else:
            heads = r.sample(range(1, n + 1), r.randint(1, min(n, 3)))
            lines.append(f"{kind} {len(heads)} {' '.join(map(str, heads))} {len(all)} {negative}{atoms}")
    for _ in range(r.choice([0, 0, 1, 2])):
        all, negative = body()
        lines.append(f"6 0 {len(all)} {negative}" + "".join(f" {it}" for it in all) + "".join(f" {r.randint(0, 3)}" for _ in all))
    lines.append("0")
    lines += [f"{i} {chr(96 + i)}" for i in range(1, n + 1)]
    lines += ["0", "B+", *([str(atom())] if r.random() < 0.2 else []), "0", "B-", *([str(atom())] if r.random() < 0.2 else []), "0", "1"]
    return "\n".join(lines) + "\n"


def truth(text):
    """All answers of a problem with variables, and the costs of each, or None for other problems."""
    lines = [it for it in text.split("\n") if it and it[0] not in "c"]
    if text[0].isdigit():
        return None
    is_sum = text[0] == "*"
    head = lines[0].split()
    n = int(head[2])
    hard = int(head[4]) if not is_sum and len(head) > 4 else 0
    out = {}
    for values in itertools.product([False, True], repeat=n):
        holds = lambda it: values[int(it.lstrip("-~x")) - 1] != (it[0] in "-~")
        cost, is_answer = 0, True
        for line in lines[1:]:
            words = line.replace("*", " ").split()
            pairs = lambda all: sum(int(w) for w, it in zip(all[::2], all[1::2]) if holds(it))
            if is_sum:
                if words[0] == "min:":
                    cost += pairs(words[1:-1])
                    continue
                sum_, relation, bound = pairs(words[:-3]), words[-3], int(words[-2])
                is_right = sum_ >= bound if relation == ">=" else sum_ == bound
            elif words[0] == "k":
                is_right = sum(map(holds, words[2:-1])) >= int(words[1])
            elif words[-2] in ("<=", ">="):
                all = pairs(words[1:-2]) if words[0] == "w" else sum(map(holds, words[:-2]))
                is_right = all <= int(words[-1]) if words[-2] == "<=" else all >= int(words[-1])
            elif head[1] == "wcnf":
                is_right = any(map(holds, words[1:-1]))
                if not is_right and int(words[0]) != hard:
                    cost += int(words[0])
                    continue
            else:
                is_right = any(map(holds, words[:-1]))
            is_answer = is_answer and is_right
        if is_answer:
            mark = "x" if is_sum else ""
            out["v " + " ".join(("" if it else "-") + mark + str(i + 1) for i, it in enumerate(values)) + ("" if is_sum else " 0")] = cost
    return out, head[1] == "wcnf" or any(it.startswith("min:") for it in lines)


def solve(binary, text, mode):
    done = subprocess.run([binary, "--mode=clasp", "-", *mode], input=text, capture_output=True, text=True, timeout=20)
    out = re.sub(r" \(Time: .*?\)", "", done.stdout)
    # Wrapped values are one line.
    values = []
    lines, wrong = [], []
    now = ""
    for line in out.split("\n"):
        if re.match(r"(c |% )?(clingo version|CPU Time|Time )", line):
            continue
        if line.startswith("v "):
            now = (now + " " + line[2:]).strip()
            if not line.endswith(" 0") and "p cnf" in text[:300]:
                continue
            line, now = "v " + now, ""
        # Atoms may come in another order.
        lines.append(" ".join(sorted(line.split(" "))) if re.fullmatch(r"([a-f]\.? ?)+", line) else line)
    if any("Optim" in it for it in lines):
        # How many answers it takes to find the best is up to the solver.
        lines = [it for it in lines if not re.match(r"(c |% )?Models ", it)]
    optimum = [it for it in lines if re.match(r"(c )?Optimization *:|s |OPT|SAT|UNSAT", it)]
    if any(it.startswith(("o ", "Optimization")) for it in lines) and "--opt-mode=optN" not in mode:
        # The way to the best answer is up to the solver, and so is what consequences cost that aren't of optimal answers.
        return done.returncode, None if "-e" in mode else optimum[-2:]
    if "-e" in mode:
        answers = [it for it in lines if re.match(r"(c )?Consequences", it)]
        return done.returncode, answers[-1:], optimum
    if "--opt-mode=optN" in mode and optimum[:-1]:
        costs = [i for i, it in enumerate(lines) if it.startswith(("o ", "Optimization:"))]
        best = {lines[i - 1] for i in costs if lines[i] == lines[costs[-1]]}
        return done.returncode, sorted(best), optimum[-2:]
    return done.returncode, sorted(it for it in lines if not re.match(r"(c )?Answer", it))


# OPB alone only prints the last answer, so `-q0` asks for all.
MODES = [["0", "-q0"], ["0", "-q0", "-e", "cautious"], ["0", "-q0", "-e", "brave"], ["0", "-q0", "--opt-mode=optN"],
         ["0", "-q0", "--outf=1", "--opt-mode=ignore"], ["0", "-q"]]


def check(args, number):
    r = random.Random(args.seed * 1000003 + number)
    text = r.choice([dimacs, opb, smodels])(r)
    found = []
    known = truth(text)
    if known:
        answers, has_costs = known
        best = sorted(it for it in answers if answers[it] == min(answers.values()))
        for mode in (["0", "-q0", "--opt-mode=ignore"], ["0", "-q0", "--opt-mode=optN"]):
            wanted = best if has_costs and "optN" in mode[2] else sorted(answers)
            results = []
            for binary in (args.clingo, args.ours):
                it = solve(binary, text, mode)[1]
                results.append(sorted(x for x in it if x.startswith("v ")))
            if results[1] != wanted:
                return text, [("by the definition", mode, wanted, results[1])], False
            if results[0] != wanted:
                return text, [], True
        if has_costs and len(set(answers.values())) == 1:
            # Clingo may see that nothing is left to choose, and say nothing about costs.
            return text, [], False
    for mode in MODES:
        one, two = solve(args.clingo, text, mode), solve(args.ours, text, mode)
        if one != two:
            found.append((mode, one, two))
    return text, found, False


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clingo")
    parser.add_argument("--ours", default=str(HERE / "build" / "clingo"))
    parser.add_argument("--random", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    wrong = others = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for text, found, is_other in pool.map(lambda it: check(args, it), range(args.random)):
            wrong, others = wrong + bool(found), others + is_other
            if found:
                print("---", text, *found, sep="\n", flush=True)
    print(f"{args.random} problems: {wrong} differ, and clingo is wrong about {others}")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
