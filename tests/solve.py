#!/usr/bin/env python3
"""Has `groundcheck --solve` run our solver, and solvers that lie, and compares what it prints with official clingo.

    solve.py BINARY [--checker FILE] [--random N] [--seed S] [-j JOBS]

With our solver, all answers, the first two and the best ones have to be there, with the atoms that `#show` picks. The
others leave out answers, add atoms, claim more than they know, give another ground program, print nonsense or crash.
Whatever is printed as checked still has to be true by official clingo.
"""
import argparse, concurrent.futures as cf, random, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

from compare import aggregates, bare, circular, conditional, costly, covering, extremes, ground_program, has_costs, headed, is_repeated, official, official_costs, official_optima, program, selfless, several, signed, split, weighty, worded
from ground import broken, run
from proof import counting, damaged, graph, limits, relisted
from why import puzzle

HERE = Path(__file__).resolve().parent
MOST = 150  # Programs with more answers than this are skipped.
KINDS = [program, ground_program, counting, graph, aggregates, limits, costly, covering, weighty, extremes, circular, several, conditional, signed, headed, worded, selfless, puzzle, puzzle]

# A program, the options, and the last line that is wanted, or how all that is said starts.
CASES = [
    ("a.", "", "CHECKED: the program has exactly 1 answer"),
    ("{a}.", "", "CHECKED: this is an answer, and there may be others"),
    ("a.", "0", "CHECKED: the program has exactly 1 answer"),
    ("a. :- a.", "", "CHECKED: the program has no answer"),
    ("{a}. #minimize{1:a}.", "", "CHECKED: this answer is optimal, and costs nothing"),
    ("{a}. :- not a. #minimize{3@2:a}.", "0 --opt-mode=optN", "CHECKED: the program has exactly 1 optimal answer, which costs 3@2"),
    ("{a;b}. #minimize{1:a}.", "2 --opt-mode=ignore", "CHECKED: the program has these 2 answers, and there may be others and better ones"),
    # 32 bits aren't enough here, so the solver is wrong.
    ("p(2147483647+1). :- p(X), X<0.", "0", "REFUSED"),
    ("#const n=1. {p(1..n)}.", "-c n=2", "error"),
    # The solver has atoms of its own for these.
    ("w(1..2). {at(1,1..2)}. :- w(P), not at(_,P).", "0", "CHECKED: the program has exactly 1 answer"),
    ("{at(1,1..2)} 1. :- not at(_,_).", "0", "CHECKED: the program has exactly 2 answers"),
    ("w(1..2). {at(1,1..2)} 1. :- w(P), not at(_,P).", "", "CHECKED: the program has no answer"),
    ("{at(1,1)}. :~ not at(_,1). [3] :~ at(1,1). [1]", "", "CHECKED: this answer is optimal, and costs 1@0"),
    ("{at(1,1)}. {b : not at(_,1)}.", "0", "UNDECIDED: the checker can't read `not p(_)`"),
    ("{at(1,1)}. b :- not not at(_,1).", "0", "UNDECIDED: the checker can't read `not p(_)`"),
    ("{at(1,1)}. b :- not at(_,1..2).", "0", "UNDECIDED: the checker can't read `not p(_)`"),
    ("a :-", "", "error"),
]
# What is printed of the answer `a  b(1)  b(1,2)  -c  "x y"`.
SHOWS = [
    ("", {"a", "b(1)", "b(1,2)", "-c", 'd("x y")'}), ("#show.", set()), ("#show b/1.", {"b(1)"}), ("#show b/2. #show a/0.", {"a", "b(1,2)"}),
    ("#show -c/0.", {"-c"}), ("#show c/0.", set()), ("#show d/1.", {'d("x y")'}), ("% #show a/0.\n#show b/1. %* #show a/0. *%", {"b(1)"}),
    ("#show t : a.", {"a", "b(1)", "b(1,2)", "-c", 'd("x y")'}), ("#show. #show t : a.", set()),
]


def read(out):
    """The answers that are printed, what each costs if that is there, and what is said of them."""
    lines = out.strip().split("\n")
    at = [i for i, it in enumerate(lines) if it.startswith("Answer: ")]
    found = [tuple(sorted(it for it in split(lines[i + 1]) if it)) for i in at]
    return found, [priced(lines[i + 2]) for i in at if lines[i + 2].startswith("Costs: ")], lines[-1]


def priced(line):
    """The costs in a line such as `Costs: 3@2 1@0`, as `official_costs` gives them."""
    return tuple((int(it.split("@")[1]), int(it.split("@")[0])) for it in line.split(" ") if "@" in it and it.split("@")[0] != "0")


def is_true(found, costs_of, said, answers, optima, prices):
    """Whether official clingo agrees."""
    if said == "CHECKED: the program has no answer":
        return not answers and not found
    if not set(found) <= set(answers) or len(set(found)) != len(found) or not found:
        return False
    if prices is not None and costs_of != [prices[it] for it in found]:
        return False
    if "optimal" in said:
        # If no answer costs anything, then each one is optimal.
        costs, best = optima if optima else ([], answers)
        # It may also name a priority at which the costs come to 0.
        told = sorted(cost for _, cost in priced(said.split(" cost", 1)[1]))
        if told != sorted(it for it in costs if it):
            return False
        return is_repeated(best, found) if "exactly" in said else len(found) == 1 and found[0] in best
    return is_repeated(answers, found) if "exactly" in said else "there may be others" in said


def check(job):
    binary, checker, name, text, seed = job
    r = random.Random(seed)
    text = bare(text)
    optima = official_optima(text) if has_costs(text) else None
    listed = official_costs(text) if optima else None
    prices = {it[1:]: it[0] for it in listed} if isinstance(listed, list) else None
    answers = list(prices) if prices is not None else listed or official(text)
    if answers in ("error", "many") or optima in ("error", "many") or len(answers) > MOST:
        return [("program", "skipped", name, "", "")]
    found = []
    with tempfile.TemporaryDirectory() as folder:
        file, liar = Path(folder, "p"), Path(folder, "solver")

        def solve(solver, *options):
            try:
                code, out, error = run([checker, "--solve", str(solver), str(file), *options])
            except subprocess.TimeoutExpired:
                return "timeout", "", "", [], ""
            its, costs, said = read(out)
            if code == 0:
                return ("true" if said.startswith("CHECKED: ") and is_true(its, costs, said, answers, optima, prices) else "WRONG"), said, out + error, its, said
            quiet = "Answer: " not in out and "CHECKED" not in out
            return ({1: "refused", 2: "undecided"}.get(code, "crashed") if quiet else "WRONG"), said, out + error, [], said

        file.write_text(text)
        ways = [("first two", ["2", "--opt-mode=ignore"]), ("all", ["0", "--opt-mode=ignore"])]
        if optima:
            ways += [("best", []), ("all best", ["0", "--opt-mode=optN"])]
        for kind, options in ways:
            result, _, why, its, said = solve(binary, *options)
            if kind == "first two" and result == "true" and answers and len(its) != min(2, len(set(answers))):
                result = "WRONG"
            if kind in ("all", "all best") and answers and result == "true" and "exactly" not in said:
                result = "WRONG"
            found.append((kind, result, name, text, why))

        # One of the predicates that the answers have, as clingo shows it.
        atoms = sorted({it for answer in answers for it in answer})
        if atoms and not optima:
            atom = r.choice(atoms)
            its = [it for it in atoms if it.split("(")[0] == atom.split("(")[0]]
            count = {it: official(f"x({it.lstrip('-')}). #show. #show A : x(A).") for it in its[:1]}
            if all(it != "error" for it in count.values()):
                arity = 0 if "(" not in its[0] else arity_of(its[0])
                file.write_text(text + f"\n#show {its[0].split('(')[0]}/{arity}.")
                wanted = official(file.read_text())
                code, out, error = run([checker, "--solve", binary, str(file), "0"])
                shown = sorted(read(out)[0])
                found.append(("shown", "true" if code == 0 and (shown == sorted(wanted) or set(shown) == set(wanted)) else "WRONG", name, file.read_text(), out + error))
                file.write_text(text)

        for kind, options in ways:
            run([binary, *options, "-q", "--proof", f"{folder}/proof", str(file)])
            if not Path(folder, "proof").exists():
                continue
            proof, ground = Path(folder, "proof").read_text(), run([binary, "--text", str(file)])[1]
            first, rest = proof.split("\n", 1)
            lies = [(f"goal {it}\n{rest}", ground) for it in ("all", "optimum", "optima", "some") if f"goal {it}" != first]
            lies += [(damaged(r, proof), ground) for _ in range(2)] if first != "goal some" else []
            if "\nanswers 0\n" not in proof:
                lies += [(relisted(r, proof), ground) for _ in range(4)]
                lies += [(f"goal some\n{relisted(r, proof).split(chr(10), 1)[1]}", ground) for _ in range(3)]
            lies += [(proof, broken(r, ground)) for _ in range(3)]
            lies += [(proof[:r.randrange(len(proof))], ground), (proof, ground[:r.randrange(len(ground) + 1)]), ("", ""), (None, ground)]
            for other, text_of_it in lies:
                Path(folder, "ground").write_text(text_of_it)
                if other is not None:
                    Path(folder, "other").write_text(other)
                copies = f'cp "{folder}/other" "$2"' if other is not None else "true"
                liar.write_text(f'#!/bin/sh\necho "Answer: 1"\necho nonsense\necho "CHECKED: the program has no answer"\n' if r.random() < 0.02 else
                                f'#!/bin/sh\nif [ "$1" = --proof ]; then {copies}; echo "Answer: 1"; echo nonsense; exit {r.choice([0, 30, 139])}; fi\ncat "{folder}/ground"\n')
                liar.chmod(0o755)
                result, _, why, _, _ = solve(liar)
                found.append(("a solver that lies", result, name, text, f"{other}\n{text_of_it}\n{why}"))
    return found


def arity_of(atom):
    """How many arguments it has."""
    depth, commas, quoted = 0, 0, False
    for i, it in enumerate(atom):
        if it == '"' and atom[i - 1] != "\\":
            quoted = not quoted
        if not quoted:
            depth += (it == "(") - (it == ")")
            commas += it == "," and depth == 1
    return commas + 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--checker", default=HERE.parent / "lean/.lake/build/bin/groundcheck")
    ap.add_argument("--random", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-j", type=int, default=2)
    args = ap.parse_args()
    binary, checker = str(Path(args.binary).resolve()), str(Path(args.checker).resolve())
    wrong, totals = 0, Counter()
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder, "p")
        for text, options, wanted in CASES:
            file.write_text(text)
            _, out, error = run([checker, "--solve", binary, str(file), *options.split()])
            is_checked = wanted.startswith("CHECKED")
            if out.strip().split("\n")[-1] != wanted if is_checked else not (out or error).startswith(wanted) or "Answer" in out:
                wrong += 1
                print(f"--- {text} with {options}: {out}{error}")
        for show, wanted in SHOWS:
            file.write_text(f'a. b(1). b(1,2). -c. d("x y"). {show}')
            _, out, error = run([checker, "--solve", binary, str(file), "0"])
            if [set(it) for it in read(out)[0]] != [wanted]:
                wrong += 1
                print(f"--- {show}: {out}{error}")
    print(f"{len(CASES) + len(SHOWS)} cases tried")
    jobs = []
    for i in range(args.random):
        seed = args.seed * 1_000_003 + i
        jobs.append((binary, checker, f"random {i}", KINDS[i % len(KINDS)](random.Random(seed)), seed))
    with cf.ProcessPoolExecutor(args.j) as pool:
        for found in pool.map(check, jobs):
            for kind, result, name, text, why in found:
                totals[kind, result] += 1
                # A liar may be refused. Ours may not.
                if result in ("WRONG", "crashed", "timeout") or kind not in ("program", "a solver that lies") and result != "true":
                    wrong += 1
                    if wrong <= 4:
                        print(f"--- {name}, {kind}: {result}\n{text}\n- {why[:3000]}")
    for (kind, result), count in sorted(totals.items()):
        print(f"{kind}: {count} {result}")
    print(f"{sum(totals.values())} tries: {wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
