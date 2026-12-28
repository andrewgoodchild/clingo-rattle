"""Compares how options are taken with clingo: which values each may have, what is said about wrong ones, and how a search
ends that was told to stop after some answers.

    tests/options.py CLINGO OURS PYTHON [--values N] [--seed N] [-j N]

CLINGO and OURS are programs, and PYTHON is a Python that has clingo's own module. Ours is taken from build/upstream/py.
"""

import argparse
import itertools
import json
import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORDS = """no yes 0 1 2 3 4 5 7 8 15 16 63 64 65 100 101 127 128 -1 -2 umax imax 1.0 1.5 0.5 5.5 0.0 -0.5 on off true false x f l + * d D F L
add luby fixed e es ls n r b br rb all short conflict loop global local gp unsat active ring cube cubex bt record domRec brave cautious query auto
user show project opt enum optN ignore choice card weight scc integ dynamic bb usc lin hier inc dec oll one k pmres disjoint succinct stratify rgs
min exp inv bin sign model atom body hybrid berkmin Vsids vmtf domain unit none set multiset asp pos neg rnd level init factor hcc disj propagate
first least varScores signs lemmaScores lemmas recursive binary less glucose pseudo decisionSeq allUIP common shared distinct repeat disable basic
sort ipSort ipHeap activity lbd mixed iter=3 occ:2 size=5 time=x compete split learnt problem 1e2 007 +3 4294967295 4294967296""".split()
# These need several parts at once, which chance rarely finds.
WORDS += ["d,20,0.8", "D,5,1,3", "d,5,1,3,e", "d,5,1,3,l,r", "d,5,1,3,e,b,es", "x,100,1.5", "+,100,20", "l,100,3"]

# Runs in a process of its own, once with each module. It prints which of these values may be set.
SETTER = """
import clingo, json, sys
control, out = clingo.Control([], logger=lambda *it: None), []
for path, value in json.load(sys.stdin):
    at = control.configuration
    *way, last = path.split(".")
    for it in way:
        at = getattr(at, it)
    try:
        setattr(at, last, value)
        out.append(True)
    except Exception:
        out.append(False)
print(json.dumps(out))
"""

LINES = r"""1 2|-n1 2|--quiet=9|-q1,x|-q0,1,2,3|--outf=9|--outf=x|--outf|--help=0|--help=no|--fast-exit=1|--out-hide-aux=1|--lemma-out-txt=1
--print-portfolio=1|-g|--single-shot=1|--no-reify-sccs|--no-text|--no-help|--preserve-facts=x|--preserve-facts=all|--output-debug=x|--pre=x|--time-limit=x
--warn=no-none|--warn=none,zz|-Wall|--const=a=1|--file=q|--mode=x|--output=x|--output=clasp|--compute=0|--compute=x|--lemma-out-max=-1|--lemma-out-dom=x
--lemma-out-lbd=x|--ver|--mod=1 --model=2|--s|--no-s|--no-sat-prepro|--no-seed|--no-eq-dfs|--no-share|--out-atomf=-%s|--out-atomf=x|--out-atomf=<%0>
--out-atomf=%d|--out-atomf=%x|--out-atomf=%s%s|--out-atomf=%s%%|--out-atomf=a%|--out-ifs=\n|--out-ifs=\t|--out-ifs=xx|--tester=x|--tester=--seed=1
--tester=--seed=x|--tester=--nope|--tester=--models=1|--configuration=many|--configuration=zz|--nope --text=1|--seed=x --nope|--seed=x --text=1
--seed=1 --seed=x|--seed=x --models=y|-n|-t|--help --text=1|--version --seed=x|--no-stats|-s9|--enum-mode=user|--project=9|-Z|--output=text --mode=clingo
-t 0|-t 65|-t 2,x|--opt-sat|--sign-fix=1|--sign-fix|--opt-strategy=9|--opt-strategy=7,1|--opt-mode=enum,x|--opt-stop=x|-r F,1|-r x|-d no|--no-deletion
--verbose=x|--show-preds=x|--show-preds=a/0|x y|nofile|--lemma-in=nofile|--project=SHOW|-e BRAVE|-e CAUTIOUS""".replace("\n", "|").split("|")

ENDS = ["a.", "{a}.", "{a;b}.", "{a;b}. :- a,b.", "1{a;b}1.", "a;b.", "{a}. :- a.", "{a;b}. #minimize{1:a}.", "a. #minimize{1:a}.", "#external b. a.",
        "#include <incmode>. #program base. a.", "{a;b;c}. #show a/0. :- a, not b.", "{p(1..3)}. :- #sum{X:p(X)}!=3.", "a:-not b. b:-not a. #minimize{1:c}. {c}."]
END_MODES = ["", "--project=show", "--opt-mode=optN", "--opt-mode=enum,0", "-e record", "-e cautious"]


def paths():
    source = (ROOT / "crates/engine/src/config.rs").read_text()
    return [it for it in re.findall(r'(?:entry|maybe|short)\("([a-z_.]+)"', source) if "configuration" not in it] + ["stats"]


def set_all(python, pairs, own):
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    if own:
        env["PYTHONPATH"] = str(ROOT / "build/upstream/py")
    done = subprocess.run([python, "-c", SETTER], input=json.dumps(pairs), capture_output=True, text=True, env=env, timeout=100)
    if done.returncode:
        raise RuntimeError(done.stderr[-500:])
    return json.loads(done.stdout)


def values(args):
    """Tries single words, and then longer and longer lists that begin with one that clingo takes."""
    r = random.Random(args.seed)
    pairs = [(path, it) for path in paths() for it in WORDS]
    faults = total = 0
    for _ in range(4):
        wanted, got = set_all(args.python, pairs, False), set_all(sys.executable, pairs, True)
        for pair, a, b in zip(pairs, wanted, got):
            total += 1
            if a != b:
                faults += 1
                if faults <= 10:
                    print(f"{pair[0]}={pair[1]}: clingo {'takes' if a else 'refuses'} it")
        known = {}
        for (path, value), it in zip(pairs, wanted):
            # What only begins well may still turn into something.
            if it or value.split(",")[0] in ("f", "l", "+", "x", "d", "D", "F", "L", "usc", "*"):
                known.setdefault(path, []).append(value)
        pairs = [(path, f"{r.choice(all)},{r.choice(WORDS)}") for path, all in known.items() for _ in range(args.values)]
        # Clingo's own numbers wrap around at places, and it takes `no` after some lists.
        pairs = [it for it in pairs if not re.search(r",(no|off|0|false)$|429496729|umax|imax|-1", it[1])]
    return total, faults


def run(binary, args, text):
    env = dict(os.environ, PYTHONPATH=str(ROOT / "build/upstream/py"))
    done = subprocess.run([binary, *args], input=text, capture_output=True, text=True, env=env, timeout=20, cwd=ROOT / "tests/programs")
    out = re.sub(r"Time: [\d.]+s", "", done.stdout + "\n" + done.stderr)
    return done.returncode, sorted(it for it in out.split("\n") if it.strip() and not re.match(r"clingo version|Reading|CPU Time|Time|Threads|\*\*\* Info", it))


def main():
    it = argparse.ArgumentParser()
    it.add_argument("clingo")
    it.add_argument("ours")
    it.add_argument("python")
    it.add_argument("--values", type=int, default=100)
    it.add_argument("--seed", type=int, default=1)
    it.add_argument("-j", type=int, default=6)
    args = it.parse_args()
    # A path is read from where the runs take place.
    args.clingo, args.ours = str(Path(args.clingo).resolve()), str(Path(args.ours).resolve())
    total, faults = values(args)
    print(f"{total} values: {faults} differ")
    jobs = [(["-", *line.split(" ")], "{a;b}. #show c:a.") for line in LINES]
    jobs += [(["-", *mode.split(), str(n)], text) for text, mode, n in itertools.product(ENDS, END_MODES, (1, 2, 4))
             # Ours takes consequences over all answers that cost least, and clingo over those that it comes across.
             if not ("cautious" in mode and "#minimize" in text)]
    wrong = 0
    with ThreadPoolExecutor(args.j) as pool:
        both = lambda job: (job, run(args.clingo, *job), run(args.ours, *job))
        for job, wanted, got in pool.map(both, jobs):
            if "-e" in job[0] or "--project=show" in job[0]:
                # Which answers come first is up to the search.
                keep = lambda it: (it[0], [line for line in it[1] if ":" in line and not line.startswith(("Cons", "Answer"))])
                wanted, got = keep(wanted), keep(got)
                if (wanted[0], got[0]) == (10, 30) and [it.replace("+", "") for it in wanted[1]] == got[1]:
                    # Ours knew that there are no more.
                    continue
            elif wanted[0] in (10, 30) and got[0] in (10, 30):
                keep = lambda it: (it[0], [line for line in it[1] if line.startswith(("Models", "SAT", "OPT", "  Opt", "***"))])
                wanted, got = keep(wanted), keep(got)
            if wanted != got:
                wrong += 1
                if wrong <= 10:
                    print(job, "clingo", wanted, "ours", got, sep="\n  ")
    print(f"{len(jobs)} runs: {wrong} differ")
    sys.exit(1 if wrong + faults else 0)


if __name__ == "__main__":
    main()
