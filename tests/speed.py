#!/usr/bin/env python3
"""Compares the time and the memory of this solver with clingo's on a few problems.

    tests/speed.py CLINGO [OURS] [--runs 3] [--only NAME].. [-j 1]

CLINGO is clingo's own command. The table has seconds of CPU time and memory at the peak, the best of all runs. Both have
to say the same about the answers, as far as that doesn't depend on which one is found first.
"""

import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def edges(seed, nodes, count):
    r, found = random.Random(seed), set()
    while len(found) < count:
        found.add(tuple(sorted(r.sample(range(nodes), 2))))
    return " ".join(f"e({x},{y})." for x, y in sorted(found))


def cycle(nodes, more):
    """A graph with a Hamiltonian cycle, and more edges than that."""
    r = random.Random(3)
    order = list(range(nodes))
    r.shuffle(order)
    found = {(order[i - 1], order[i]) for i in range(nodes)}
    while len(found) < nodes + more:
        found.add(tuple(r.sample(range(nodes), 2)))
    return f"v(0..{nodes - 1}). " + " ".join(f"e({x},{y})." for x, y in sorted(found)) + """
1 {in(X,Y) : e(X,Y)} 1 :- v(X). 1 {in(X,Y) : e(X,Y)} 1 :- v(Y).
r(Y) :- in(0,Y). r(Y) :- r(X), in(X,Y). :- v(X), not r(X)."""


HANOI = """
#const n = 31. disk(1..5). peg(a;b;c). time(1..n).
on(D,a,0) :- disk(D).
1 {move(D,P,T) : disk(D), peg(P)} 1 :- time(T).
moved(D,T) :- move(D,_,T).
on(D,P,T) :- move(D,P,T).
on(D,P,T) :- on(D,P,T-1), time(T), not moved(D,T).
% A larger number is a smaller disk.
:- move(D,_,T), on(D,P,T-1), on(E,P,T-1), E > D.
:- move(D,P,T), on(E,P,T-1), E >= D.
:- disk(D), not on(D,c,n)."""


def knapsack(items):
    r = random.Random(9)
    lines = [f"item({i},{r.randint(20, 99)},{r.randint(20, 99)})." for i in range(items)]
    return " ".join(lines) + f"""
{{in(I) : item(I,_,_)}}. :- #sum{{W,I : in(I), item(I,W,_)}} > {items * 25}.
#maximize{{V,I : in(I), item(I,_,V)}}."""


def cover(nodes, count):
    return f"v(0..{nodes - 1}). {edges(4, nodes, count)}\n{{in(X)}} :- v(X). :- e(X,Y), not in(X), not in(Y). #minimize{{1,X : in(X)}}."


def colours(nodes, count):
    return f"v(0..{nodes - 1}). {edges(5, nodes, count)}\n1 {{c(X,1..3)}} 1 :- v(X). :- e(X,Y), c(X,C), c(Y,C)."


# A name, a program, and options.
PROBLEMS = [
    ("Hamiltonian cycle, 300 nodes and 900 edges", cycle(300, 600), []),
    ("Towers of Hanoi, 5 disks in 31 steps", HANOI, []),
    ("3 colours for 500 nodes and 1,100 edges", colours(500, 1100), []),
    ("60 queens", "n(1..60). 1 {q(X,Y) : n(Y)} 1 :- n(X). 1 {q(X,Y) : n(X)} 1 :- n(Y).\n"
     ":- 2 {q(X,Y) : n(X), n(Y), X-Y = D}, D = -59..59. :- 2 {q(X,Y) : n(X), n(Y), X+Y = D}, D = 2..120.", []),
    ("Cover of 100 nodes and 250 edges", cover(100, 250), []),
    ("Knapsack with 26 items", knapsack(26), []),
    ("9 pigeons in 8 holes", "1 {p(X,1..8)} 1 :- X = 1..9. :- p(X,H), p(Y,H), X < Y.", []),
    ("10 pigeons in 9 holes", "1 {p(X,1..9)} 1 :- X = 1..10. :- p(X,H), p(Y,H), X < Y.", []),
    ("All 14,200 ways to place 12 queens", "n(1..12). 1 {q(X,Y) : n(Y)} 1 :- n(X). 1 {q(X,Y) : n(X)} 1 :- n(Y).\n"
     ":- q(X,Y), q(A,B), X < A, |Y-B| = A-X.", ["0"]),
    ("All 262,144 ways to choose from 18 atoms", "{a(1..18)}.", ["0"]),
    ("Reachability among 400 nodes, only grounding", "v(0..399). " + edges(6, 400, 900) +
     "\nd(X,Y) :- e(X,Y). d(X,Y) :- e(Y,X). {f(X,Y)} :- d(X,Y). r(X,Y) :- f(X,Y). r(X,Z) :- r(X,Y), f(Y,Z).", ["--mode=gringo"]),
    ("400,000 pairs, only grounding", "a(1..400). {b(1..1000)}. p(X,Y) :- a(X), b(Y).", ["--mode=gringo"]),
]


def run(binary, file, options, seconds):
    """The time, the memory in MB, and what it says about the answers."""
    child = subprocess.Popen([binary, file, "-q", *options], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE if "--mode=gringo" not in options else subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, text=True)
    was_stopped = []
    timer = threading.Timer(seconds, lambda: (was_stopped.append(True), child.kill()))
    timer.start()
    out = child.stdout.read() if child.stdout else ""
    _, status, used = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    timer.cancel()
    memory = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    said = re.findall(r"^(?:SATISFIABLE|UNSATISFIABLE|OPTIMUM FOUND|Optimization .*|UNKNOWN)$", out, re.M)
    if "0" in options:
        said += re.findall(r"^Models .*$", out, re.M)
    return used.ru_utime + used.ru_stime, memory, None if was_stopped else said


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("clingo")
    ap.add_argument("ours", nargs="?", default=HERE.parent / "build/clingo")
    ap.add_argument("--runs", type=int, default=3)
    ap.add_argument("--limit", type=float, default=40, help="seconds for one run")
    ap.add_argument("--only", action="append", default=[], help="problems with this in their name")
    ap.add_argument("-j", type=int, default=1, help="how many runs at once; more than one makes the times less exact")
    args = ap.parse_args()
    chosen = [it for it in PROBLEMS if not args.only or any(name in it[0] for name in args.only)]
    wrong = 0
    print("| Problem | This | clingo |\n|---|---|---|")
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(args.j) as pool:
        jobs = []
        for i, (name, text, options) in enumerate(chosen):
            file = Path(folder, f"{i}.lp")
            file.write_text(text + "\n")
            jobs.append([[pool.submit(run, str(binary), str(file), options, args.limit) for _ in range(args.runs)] for binary in (args.ours, args.clingo)])
        for (name, _, _), both in zip(chosen, jobs):
            cells, said = [], []
            for runs in both:
                runs = [it.result() for it in runs]
                said.append(runs[0][2])
                is_late = any(it[2] is None for it in runs)
                time = f"over {args.limit:.0f} s" if is_late else f"{min(it[0] for it in runs):.2f} s"
                cells.append(f"{time}, {min(it[1] for it in runs):.0f} MB")
            is_same = None in said or said[0] == said[1]
            wrong += not is_same
            print(f"| {name} | {cells[0]} | {cells[1]} |" + ("" if is_same else f" DIFFERENT: {said}"), flush=True)
    print(f"{len(chosen)} problems: {wrong} differ")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
