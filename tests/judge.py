#!/usr/bin/env python3
"""Checks build/clingo on random programs by the definition of an answer, without any other solver.

    tests/judge.py [--random N] [--seed S] [--jobs N] [--clingo CLINGO]

The programs have aggregates and conditions in loops, where even clingo isn't always right. Each has at most four atoms,
so this tries all sets: an answer satisfies the program, and no smaller set does if `not` is read in the answer. With
--clingo, it says how often that program is wrong too.
"""

import argparse
import itertools
import operator
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OURS = Path(__file__).resolve().parent.parent / "build" / "clingo"
RELATIONS = {"!=": operator.ne, "=": operator.eq, "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}
CHOICE = re.compile(r"(\d*) ?\{(.*)\} ?(\d*)$")
AGGREGATE = re.compile(r"(not not |not )?(#?\w*\+?)\{(.*)\} (\S+) (-?\d+)$")


def pick_literal(rng, atoms):
    return rng.choice(["", "", "", "not ", "not not "]) + rng.choice(atoms)


def pick_element(rng, atoms):
    kind = rng.choice(["#sum", "#sum", "#count", "#min", "#max", "#sum+", "", "condition"])
    if kind == "condition":
        condition = ", ".join(pick_literal(rng, atoms) for _ in range(rng.randint(1, 2)))
        return f"{pick_literal(rng, atoms)} : {condition}"
    members = []
    for _ in range(rng.randint(1, 3)):
        if kind == "":
            members.append(pick_literal(rng, atoms))
        else:
            condition = ", ".join(pick_literal(rng, atoms) for _ in range(rng.choice([1, 1, 1, 2])))
            members.append(f"{rng.choice([-2, -1, 1, 1, 2])},{rng.randint(0, 2)} : {condition}")
    sign = rng.choice(["", "", "", "", "not ", "not not "])
    return f"{sign}{kind}{{{'; '.join(members)}}} {rng.choice(['!=', *RELATIONS])} {rng.randint(-2, 3)}"


def pick_program(seed):
    rng = random.Random(seed)
    atoms = "abcd"[: rng.randint(2, 4)]
    lines = []
    for _ in range(rng.randint(2, 6)):
        kind = rng.choice(["atom"] * 6 + ["choice"] * 2 + ["bounds"] * 2 + ["either", "constraint", "condition", "conditions"])
        head = rng.choice(atoms)
        if kind == "choice":
            head = f"{{{head}}}"
        elif kind == "bounds":
            # What one element's condition needs may be what another one chooses.
            parts = [rng.choice(atoms) + rng.choice(["", f" : {pick_literal(rng, atoms)}"]) for _ in range(rng.randint(1, 3))]
            low, high = rng.choice([(1, ""), (2, ""), (3, ""), ("", 0), ("", 1), (1, 1), (1, 2), (2, 2), (2, 1)])
            head = f"{low} {{{'; '.join(parts)}}} {high}".strip()
        elif kind == "either":
            head = f"{head} ; {rng.choice(atoms)}"
        elif kind == "constraint":
            head = ""
        elif kind == "condition":
            head = f"{head} : {pick_literal(rng, atoms)} ; {rng.choice(atoms)}"
        elif kind == "conditions":
            first = f"{pick_literal(rng, atoms)}, {pick_literal(rng, atoms)}"
            head = f"{head} : {first} ; {rng.choice(atoms)} : {pick_literal(rng, atoms)}"
        count = rng.choice([1, 1, 2]) if kind in ("atom", "either") else rng.randint(0, 2)
        body = [pick_element(rng, atoms) if rng.random() < 0.8 else pick_literal(rng, atoms) for _ in range(count)]
        if head or body:
            lines.append(head + (" :- " + "; ".join(body) if body else "") + ".")
    return "\n".join(lines) + "\n"


def literals(text):
    return [it.strip() for it in text.split(",") if it.strip()]


def holds(literal, inside, answer):
    if literal.startswith("not not "):
        return literal[8:] in answer
    if literal.startswith("not "):
        return literal[4:] not in answer
    return literal in inside and literal in answer


def all_hold(text, inside, answer):
    return all(holds(it, inside, answer) for it in literals(text))


def total(kind, members, inside, answer):
    weights = {}
    for it in members.split("; "):
        if kind == "":
            key, condition = it, it
        else:
            key, condition = it.split(" : ")
        if all_hold(condition, inside, answer):
            weights[key] = int(key.split(",")[0]) if kind else 1
    values = list(weights.values())
    if kind in ("", "#count"):
        return len(values)
    if kind == "#sum":
        return sum(values)
    if kind == "#sum+":
        return sum(it for it in values if it > 0)
    return min(values, default=float("inf")) if kind == "#min" else max(values, default=float("-inf"))


def element_holds(text, inside, answer):
    found = AGGREGATE.match(text)
    if found:
        sign, kind, members, relation, bound = found.groups()
        here = lambda inside: RELATIONS[relation](total(kind, members, inside, answer), int(bound))
        if sign:
            return here(answer) == (sign == "not not ")
        return here(inside) and here(answer)
    if " : " in text:
        head, condition = text.split(" : ")
        here = lambda inside: not all_hold(condition, inside, answer) or holds(head, inside, answer)
        return here(inside) and here(answer)
    return all_hold(text, inside, answer)


def split_body(text):
    parts, depth = [""], 0
    for it in text:
        depth += (it == "{") - (it == "}")
        if it == ";" and depth == 0:
            parts.append("")
        else:
            parts[-1] += it
    return [it.strip() for it in parts if it.strip()]


def head_holds(text, inside, answer):
    found = CHOICE.match(text)
    if found:
        low, parts, high = found.groups()
        parts = [it.partition(" : ")[::2] for it in parts.split("; ")]
        count = len({atom for atom, condition in parts if atom in answer and all_hold(condition, answer, answer)})
        is_within = int(low or 0) <= count <= int(high or count)
        return is_within and all(atom in inside or atom not in answer or not all_hold(condition, inside, answer) for atom, condition in parts)

    def one(part):
        # As clingo reads it, a head with a condition gives the head only, and only while the condition holds.
        atom, _, condition = part.partition(" : ")
        return atom in answer and all_hold(condition, answer, answer) and (atom in inside or not all_hold(condition, inside, answer))

    return bool(text) and any(one(it) for it in text.split(" ; "))


def rule_holds(rule, inside, answer):
    head, _, body = rule[:-1].partition(":- ")
    parts = split_body(body)
    here = lambda inside: not all(element_holds(it, inside, answer) for it in parts) or head_holds(head.strip(), inside, answer)
    return here(inside) and here(answer)


def answers_of(program):
    rules = [it for it in program.split("\n") if it]
    sets = [frozenset(it) for size in range(5) for it in itertools.combinations("abcd", size)]
    fits = lambda inside, answer: all(rule_holds(it, inside, answer) for it in rules)
    return sorted(" ".join(sorted(it)) for it in sets if fits(it, it) and not any(a < it and fits(a, it) for a in sets))


def printed(clingo, program):
    done = subprocess.run([clingo, "0"], input=program, capture_output=True, text=True, timeout=30)
    if done.returncode not in (10, 20, 30):
        return done.stderr
    lines = done.stdout.split("\n")
    return sorted(" ".join(sorted(lines[i + 1].split())) for i, it in enumerate(lines) if it.startswith("Answer:"))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--random", type=int, default=400)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--clingo")
    args = parser.parse_args()

    def one(seed):
        program = pick_program(seed)
        right = answers_of(program)
        real = printed(args.clingo, program) if args.clingo else right
        return seed, program, right, printed(OURS, program), real

    wrong = real_wrong = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for seed, program, right, ours, real in pool.map(one, range(args.seed * 100000, args.seed * 100000 + args.random)):
            real_wrong += real != right
            if ours != right:
                wrong += 1
                print(f"--- program {seed}\n{program} right: {right}\n ours: {ours}")
    print(f"{args.random} programs: {wrong} wrong" + (f"; the other clingo {real_wrong} wrong" if args.clingo else ""))
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
