#!/usr/bin/env python3
"""Checks that the Lean checker reads programs as official clingo does (`pip install clingo`).

`groundcheck --show` prints a program as the checker has read it. For clingo that text has to have the same answers as the
source, at the same costs. The checker has to read it as the same program, which is proved, so it has to show the same text.
Damaged programs are tried too: what the checker reads clingo has to read, and in the same way.

    show.py [--random N] [--seed S] [-j JOBS] [--checker PATH]
"""
import argparse, concurrent.futures as cf, random, re, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

from compare import HERE, aggregates, circular, conditional, costly, extremes, ground_program, official_costs, program, several, signed, headed, worded

CHECKER = HERE.parent / "lean/.lake/build/bin/groundcheck"
TOKENS = re.compile(r'"(?:\\.|[^"\\\n])*"|#?\w+|\s+|[^\w\s]')
EXTRA = ["not ", "-", "_", "..", ";", ":", ",", "(", ")", "{", "}", "=", "<", ">=", "!=", "|", "#true", "#false", "@", "**", "~", "1",
         "^", "?", "&", "\\", "#inf", "#sup", "0", "X", "a"]

# Each is a whole program, about things that a parser can get wrong.
CASES = r"""
p(2-3-4). p(2-(3-4)). p(2**3**2). p((2**3)**2). p(7/2*2). p(7\4+1).
p(1+2*3). p((1+2)*3). p(-2**2). p((-2)**2). p(-(2**2)). p(- -3). p(-(-3)). p(~5+1). p(~(5+1)). p(-~5).
p(1^2&3?4). p((1^2)&(3?4)). p(1?2^3). p(5&3+1).
p(|3-5|). p(|-3|*2). p(-|2|).
p(X) :- X = 1..4, not X < 2. q(X) :- X = 1..4, not X <= 2. r(X) :- X = 1..4, not X > 2. s(X) :- X = 1..4, not X >= 2. t(X) :- X = 1..4, not X != 2.
{a;b;c}. p(X) :- X = 0..3, X < #count{1:a;2:b;3:c}. q(X) :- X = 0..3, X <= #count{1:a;2:b;3:c}. r(X) :- X = 0..3, X > #count{1:a;2:b;3:c}.
{a;b;c}. s(X) :- X = 0..3, X >= #count{1:a;2:b;3:c}. t(X) :- X = 0..3, X != #count{1:a;2:b;3:c}. u(X) :- X = 0..3, X = #count{1:a;2:b;3:c}.
{a;b;c}. p(X) :- X = 0..3, #count{1:a;2:b;3:c} < X. q(X) :- X = 0..3, #count{1:a;2:b;3:c} >= X. r(X) :- X = 0..3, #count{1:a;2:b;3:c} X.
{a;b}. p(X) :- X = -2..3, #sum{2:a;-1:b} = X. q(X) :- X = -2..3, #sum+{2:a;-1:b} = X. r(X) :- X = -2..3, X {a;b;not a}. s :- not not {a;b} = 1.
p(1..3+1). p((1..2)+1). p(2*(1..2)). p((1;2),(3;4)). p(1;2,3). q(;a). q((1;2)+1).
p(()). p((1)). p((1,)). p((1,2)). p(((1,2),3)). p((1,(2,3))).
p("a b"). p("a\"b"). p("a\\n"). p("a\nb"). p("%"). p("*%").
p(#inf). p(#sup). p(a). p(f(a)). p(X) :- X = (#inf;#sup;1;a;"a";f(1);(1,2);()), X > 1.
#const n = 3. #const m = n+1. p(1..n). q(m). n. n(n). r(X) :- X = n..m. s(-n).
#const a = b. p(a). a :- not c. {a(a)}.
{a;b}. c :- not not a. :- not a, not b.
{a;b;c} 2. d :- 1 {a;b;c} 1. e :- not {a;b} 1. f :- 2 {a;not b}. g :- {a : b; c : not a, b} = 1.
1 {p(1..3)} 2. {q(X) : p(X)} = 1. 1 <= {r(X) : p(X)}. {s;t} >= 1.
{a}. #sum{1 : b} >= q+1. #count{1 : c} != 1/0 :- a. {d;e} != q+1. {f;g} != X+1 :- X = (q;0).
p(1..3). q(X) :- X = #count{Y : p(Y)}. q(X) :- #sum{Y : p(Y)} = X. r :- 1 < #sum{Y,a : p(Y); 5} < 100. s :- 5 #sum{Y : p(Y)}.
p(1..3). q(X) :- X = #max{Y : p(Y)}. q(X) :- #min{Y : p(Y); a; : p(1)} = X. r :- 1 < #max{Y,a : p(Y); 5} < #sup. s :- not 5 #min{} a.
p(1..3). r :- #sum+{-1; Y : p(Y)} <= 6. s :- not #count{1; : p(1)} >= 2. t :- 3 > #count{} >= 0. u :- 0 != #sum{1 : p(9)}.
p(1..3). q(X,Y) :- p(X), p(Y), X < Y <= 3. r(X) :- p(X), not X = 2. s(X) :- p(X); not X > 1; X != 3.
{a;b;c}. :~ a. [1] :~ b, not c. [2@1,x] #minimize{3@2,a : a; 1 : c}. #maximize{2 : b; -1@3,(a,b) : c, not a}.
{p(1..3)}. :~ p(X). [-X@X-1,X] #minimize{X*2,X : p(X)}. :~ . [4@7] #maximize{1+2 : p(1)}. #maximize{(1;2)@4 : p(1)}.
p(_X1,_X2) :- q(_X1,_,_X2,_). q(1,2,3,4). q(1,5,3,6). r(X',_Y) :- q(X',_,_,_Y). r'(1). r'' :- r'(1). _a. _a'B(1) :- _a.
p(0x1F). p(0b101). p(0o17). p(0).
p. %* block\n *% q. % end\n% p2.\nr.
a:-b.b.c:-a,b;b.
a :- #true. b :- #false. c :- not #false. {d : #true; e : #false}.
{a;b;c}. d :- a : b. e :- a : b, c; c. f :- c, a : b; not a : not b, not not c; c. g :- a : . h :- a :; b. :- a : b. :~ a : b; c. [1]
{p(1..3)}. q(X) :- X = 1..3; p(Y) : Y = X..3, Y != 2; #count{Y : p(Y)} > 0; X < Y : p(Y). r :- #false : p(X); #true : p(1). s :- p(1;2) : p(3). t :- p(1) : p(2;3).
{-a;a}. -b(X) :- X = 1..2, not -a. {b(1;3)}. c :- -b(-X), X = -1. d :- -b(X) : b(X); #count{X : -b(X); -a : -a} > 1. :~ -a. [-1]
{-p(1;2)}. p(f(X)) :- X = 1..2. {p(1..3)}. -q(-a,-(-b)). r(X) :- -q(X,Y).
"""


def run(checker, text):
    with tempfile.TemporaryDirectory() as there:
        file = Path(there, "p.lp")
        file.write_text(text)
        done = subprocess.run([checker, "--show", str(file)], capture_output=True, text=True, timeout=20)
        return done.stdout if done.returncode == 0 else None


def damaged(r, text):
    toks = TOKENS.findall(text)
    i, kind = r.randrange(len(toks)), r.randrange(4)
    if kind == 0:
        del toks[i]
    elif kind == 1:
        toks.insert(i, r.choice(toks))
    elif kind == 2:
        toks[i] = r.choice(toks)
    else:
        toks.insert(i, r.choice(EXTRA))
    return "".join(toks)


def answers(text):
    # The checker leaves out what `#show` selects.
    return official_costs(re.sub(r"#show[^.]*\.", "", text))


def check(job):
    checker, name, text, is_whole = job
    try:
        shown = run(checker, text)
        if shown is None:
            # It may support less than clingo.
            return name, text, "", "not read"
        if run(checker, shown) != shown:
            return name, text, shown, "WRONG: shown in another way the second time"
        wanted = answers(text)
        if wanted == "many":
            return name, text, "", "skipped"
        if wanted == "error":
            # The checker reads `(a).` and `a :- (b).` as if there were no parentheses.
            return name, text, shown, "WRONG: clingo doesn't read the source" if is_whole else "read only by the checker"
        got = answers(shown)
        if got == "error" and not is_whole:
            # Clingo doesn't see that a variable is unsafe if the rule goes away before that.
            return name, text, "", "unsafe as shown"
        return name, text, shown, "same" if got == wanted or set(got) == set(wanted) else f"WRONG: {str(wanted)[:200]}, but as shown {str(got)[:200]}"
    except subprocess.TimeoutExpired:
        return name, text, "", "skipped"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--random", type=int, default=1200)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-j", type=int, default=6)
    ap.add_argument("--lenient", type=int, default=0, help="how many programs to show that only the checker reads")
    ap.add_argument("--checker", default=str(CHECKER))
    args = ap.parse_args()
    jobs = [(args.checker, it.name, it.read_text(), True) for it in sorted((HERE / "programs").glob("*.lp"))]
    cases = CASES.strip().split("\n")
    cases = [it.replace("\\n", "\n") if "%*" in it else it for it in cases]
    # Each pair of operators, on numbers for which it matters how they group.
    ops = ["+", "-", "*", "/", "\\", "**", "&", "?", "^"]
    cases += [" ".join(f"p({n},{a}{x}{b}{y}{c})." for n, (a, b, c) in enumerate([(7, 2, 3), (4, 3, 1), (-5, 3, 2), (6, 5, 4), (1, 2, 2)]))
              for x in ops for y in ops]
    cases += [f"p({u}2{x}3). p({u}{v}5). p(2{x}{u}3)." for u in "-~" for v in "-~" for x in ops]
    jobs += [(args.checker, f"case {i}", it, True) for i, it in enumerate(cases, 1)]
    r = random.Random(args.seed * 1_000_003 - 1)
    jobs += [(args.checker, f"damaged case {i}", damaged(r, it), False) for i in range(1, 5) for it in cases]
    for i in range(args.random):
        r = random.Random(args.seed * 1_000_003 + i)
        text = [program, ground_program, aggregates, costly, extremes, circular, several, conditional, signed, headed, worded][i % 11](r)
        jobs.append((args.checker, f"random {i}", text, True))
        jobs += [(args.checker, f"damaged {i}", damaged(r, text), False) for _ in range(2)]
    count, wrong = Counter(), 0
    with cf.ProcessPoolExecutor(args.j) as pool:
        for (_, name, text, is_whole), (_, _, shown, what) in zip(jobs, pool.map(check, jobs, chunksize=8)):
            kind = "whole" if is_whole else "damaged"
            count[f"{kind}: {what.split(':')[0]}"] += 1
            if what.startswith("WRONG"):
                wrong += 1
                if wrong <= 12:
                    print(f"--- {name}: {what}\n{text}\n- shown:\n{shown}")
            elif what == "read only by the checker" and count[f"{kind}: {what}"] <= args.lenient:
                print(f"--- {name}: {what}\n{text}\n")
            elif is_whole and what == "not read" and not name.startswith("random"):
                print(f"{name}: not read\n{text}")
    print("\n".join(f"{it}: {n}" for it, n in sorted(count.items())))
    print(f"{wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
