#!/usr/bin/env python3
"""Breaks small programs by one token each, and compares what both solvers say about the syntax.

    tests/errors.py CLINGO [--ours build/clingo] [--random 600] [--seed 1] [-j 4] [--show 5]

It fails if one finds an error that the other doesn't, or if the place or the words differ.
"""
import argparse
import pathlib
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

import features

OURS = pathlib.Path(__file__).resolve().parent.parent / "build/clingo"
TOKENS = re.compile(r'"(?:[^"\\]|\\.)*"|#[a-z]+\+?|[_\']*[A-Za-z][\w\']*|\d+|:-|:~|<=|>=|!=|\.\.|\*\*|\s+|.', re.S)
EXTRA = """. , ; : :- ( ) { } [ ] not = == < != .. | & + - * X a 1 "s" #sum #count #show #const @ #true _ #inf #minimize :~ $
    % %* *% #theory left binary any <= ++ _a _2 0x 012 #showsig""".split() + ["\n", "\t", "#show a/1."]
# The code in a script has errors of its own, so these scripts are empty.
MORE = [
    "#theory t{x{+:1,binary,left;-:0,unary};&a/0:x,{<=,>=},x,any;&b/1:x,head}. &a{1+2,f(X):p(X);[1],{2,3}}>= -4. {b}. &b(1){}.",
    "a. % foo\n#show a/1. %* x %* y *% *% b:-a. #show -a/1.",
    "&a{x : y; : z} <= f(3). #program p(x).",
    "#theory t{ }. &sum{ x ; y } = z :- a.",
    "#script (python) #end. #const x = 3. a(x).",
]


def broken(r, programs):
    tokens = TOKENS.findall(r.choice(programs))
    at, way = r.randrange(len(tokens)), r.random()
    if way < 0.4:
        del tokens[at]
    elif way < 0.75:
        tokens.insert(at, r.choice(EXTRA) + " ")
    else:
        tokens[at] = r.choice(EXTRA)
    return "".join(tokens)


def errors(clingo, program):
    try:
        done = subprocess.run([clingo, "-", "--mode=gringo"], input=program, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return None
    return [it for it in done.stderr.split("\n") if " error: syntax error" in it or " error: lexer error" in it]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clingo")
    parser.add_argument("--ours", default=OURS)
    parser.add_argument("--random", type=int, default=600)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--show", type=int, default=5)
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    r = random.Random(args.seed)
    plain = [it for it in features.PROGRAMS if "#script" not in it]
    programs = [broken(r, MORE if i % 3 == 0 else plain) for i in range(args.random)]
    with ThreadPoolExecutor(args.jobs) as pool:
        found = list(pool.map(lambda it: (errors(args.ours, it), errors(args.clingo, it)), programs))
    wrong = [(it, *both) for it, both in zip(programs, found) if both[0] != both[1] and None not in both]
    for program, ours, real in wrong[: args.show]:
        print(f"--- {program}\n ours {ours}\n real {real}")
    slow = [it for it, both in zip(programs, found) if None in both]
    for program in slow[: args.show]:
        print(f"--- too slow\n{program}")
    print(f"{len(programs)} programs, {sum(1 for it in found if it[1])} with errors: {len(wrong)} differ, {len(slow)} took too long")
    sys.exit(1 if wrong or slow else 0)


if __name__ == "__main__":
    main()
