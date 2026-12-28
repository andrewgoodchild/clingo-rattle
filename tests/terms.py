"""Compares what is shown of answers with clingo, where `#show t : body.` shows terms: all answers, consequences, and
answers that count as one if they show the same. It also reads our `--text` and intermediate output back.

    tests/terms.py CLINGO OURS [--random N] [--seed N] [-j N]

Both are programs, such as clingo's own and build/clingo.
"""

import argparse
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

MODES = [["0"], ["0", "-e", "brave"], ["0", "-e", "cautious"], ["0", "--project=show"]]
# Clingo's preprocessing at times loses answers of programs with conditions, so these have none in their rules.
SHOWS = [
    "#show t(X) : p(X).", "#show t(X) : p(X), not p(X+1).", "#show u : p(1). #show u : p(2), p(3).", "#show v : not p(2).", "#show p/1.",
    "#show.", "#show q/0.", "#show w.", "#show t(X) : q, X = 1..2.", "#show s(N) : N = #count{X : p(X)}.", "#show -r/1.",
]
OTHERS = [
    "#project p/1.", "#project q.", "#project z.", "#project p(X) : p(X), X > 5.", "#external e. q :- e.", "#external e. [true] q :- e.", "#external e. [free] q :- e.", "#edge (X,X+1) : p(X). #edge (3,1) : q.",
    "#heuristic p(X). [X@2,true]", "#heuristic q : p(1). [1,false]",
]


def make(r):
    out = ["{p(1..3)}."]
    rules = ["q :- p(1), not p(2).", "q :- p(3).", ":- p(1), p(2), p(3).", "-r(X) :- p(X), q.", ":- not p(1), not p(2).", "q ; p(1) :- p(2).", ":- not 1 #count{X : p(X)} 2."]
    out += r.sample(rules, r.randint(0, 4))
    out += r.sample(SHOWS, r.randint(1, 4))
    out += r.sample(OTHERS, r.choice([0, 0, 1, 2]))
    return "\n".join(out) + "\n"


def run(binary, text, args):
    done = subprocess.run([binary, "-", *args], input=text, capture_output=True, text=True, timeout=20)
    if done.returncode not in (0, 10, 20, 30):
        raise RuntimeError(done.stderr.strip()[:300])
    return done.stdout


def answers(binary, text, args, is_projected):
    lines = run(binary, text, args + ["--outf=0", "--warn=none"]).split("\n")
    found = [" ".join(sorted(re.findall(r"\S+", lines[i + 1]))) for i, it in enumerate(lines) if it.startswith("Answer:")]
    if "-e" in args:
        # How it gets there differs, but not where it ends. With `#project`, clingo also shows atoms that its preprocessing
        # finds to be equal to a projected one.
        return [] if is_projected else found[-1:], [it for it in lines if it.startswith("Consequences :")]
    return sorted(found)


def check(job):
    clingo, ours, text = job
    out = []
    try:
        written = {"text": run(ours, text, ["--text"]), "intermediate": run(ours, text, ["--output=intermediate"])}
        for args in MODES:
            wanted = answers(clingo, text, args, "#project" in text)
            forms = {"itself": (ours, text)}
            forms.update({f"our {kind} in clingo": (clingo, it) for kind, it in written.items()})
            forms["clingo's intermediate in ours"] = (ours, run(clingo, text, ["--output=intermediate"]))
            for name, (binary, it) in forms.items():
                got = answers(binary, it, args, "#project" in text)
                if got != wanted:
                    out.append((args, name, wanted, got))
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        out.append(str(error)[:300])
    return text, out


def main():
    it = argparse.ArgumentParser()
    it.add_argument("clingo")
    it.add_argument("ours")
    it.add_argument("--random", type=int, default=100)
    it.add_argument("--seed", type=int, default=1)
    it.add_argument("-j", type=int, default=6)
    args = it.parse_args()
    r = random.Random(args.seed)
    jobs = [(args.clingo, args.ours, make(r)) for _ in range(args.random)]
    wrong = 0
    with ThreadPoolExecutor(args.j) as pool:
        for text, faults in pool.map(check, jobs):
            if faults:
                wrong += 1
                if wrong <= 5:
                    print(text, *faults[:4], sep="\n", end="\n\n")
    print(f"{len(jobs)} programs: {wrong} differ")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
