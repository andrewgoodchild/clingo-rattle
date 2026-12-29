#!/usr/bin/env python3
"""Compares build/clingo with real clingo on small programs, one or more for each part of the language.

    tests/features.py CLINGO [--ours CLINGO] [--messages] [--jobs N]

CLINGO is the program to compare with, version 5.8. The answers have to be the same, and so do costs and whether there is
an answer at all. --ours names another program than build/clingo, such as the one that tests/upstream.py builds, which knows
scripts too. With --messages, this lists the programs whose warnings and errors read differently too.
"""

import argparse
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

OURS = Path(__file__).resolve().parent.parent / "build" / "clingo"
VERDICTS = ("SATISFIABLE", "UNSATISFIABLE", "UNKNOWN", "OPTIMUM FOUND")

PROGRAMS = [
    "{b(1..2)}. a(_) : b(1).",
    "a(X) : b(X) :- c. b(1). {c}.",
    "a(1;2) : b ; c. {b}.",
    "a(X;X+1) : b(X) ; c. b(1..2).",
    "{a(1..3)}. b :- 1 != #count{X:a(X)}. ",
    "{a;b}. a :- 1 != #count{1:a;2:b}.",
    "a :- #sum{-1:a;1:b} >= 0. {b}.",
    "{b}. a :- #sum{-1:a;1:b} <= 0.",
    # Many totals of the first items say the same here, and few of the atoms change from one answer to the next.
    "{a(1..7)}. b(X) :- X = 9..40, #sum{Y*Y*Y,Y : a(Y)} >= X*X. :- #sum{Y*Y*Y,Y : a(Y)} > 700.",
    "{a(1..6)}. b :- #sum{-7:a(1);20:a(2);-30:not a(3);55:a(4);55,x:a(5);90:not a(6)} >= 41. :- b, a(1), a(2).",
    # What was derived in one way has to be derived in another once that is gone.
    "{a(1..6)}. b(X) :- a(X). b(X) :- b(X-1), X < 7. b(X) :- b(X+1), X > 0. c :- not b(3). b(9) :- c. b(8) :- b(9), not a(2).",
    "p :- #count{1:p} != 1.",
    "#minimize{}. a.",
    "#minimize{1,X:p(X)}. {q}.",
    "{a}. #minimize{0:a}.",
    "{a}. :~ a. [1@2]",
    "p(|1;-2|).",
    "p(1..2..3).",
    "a(|X|) :- X=-2..2.",
    "'a.",
    "a' :- b'. {b'}.",
    "_a. _a(1).",
    "__X :- a.",
    "a(X). b(X) :- c.",
    "a :- not b(X).",
    "{a(X):b(Y)}.",
    "a. b(X,Y) :- X<Y.",
    "a :- X = 1.. . b.",
    "a :- . b. c :- d d. e.",
    "a(. b.",
    "p(\"x\\y\").",
    "p(\"a\\nb\\\"c\\\\\").",
    "#show a : b. {b}.",
    "#show X : p(X). {p(1..2)}.",
    "#show. a.",
    "#show a/0. #show -b/1. a. -b(1). c.",
    "#project a/1. {a(1)}. {b}.",
    "#defined x/1. a :- x(1).",
    "a :- b : c. {b;c}.",
    "a :- b : c, d. {b;c;d}.",
    "a :- #true : c. {c}.",
    "a :- #false : c. {c}.",
    "a :- not b : c. {b;c}.",
    "a :- not not b : c. {b;c}.",
    "#true. a.",
    "#false. a.",
    ":- #true.",
    "#false :- a. {a}.",
    "not a. {a}.",
    "not not a. {a}.",
    "not a :- b. {a;b}.",
    "not a ; b. {a}.",
    "not not a | b.",
    "{not a}. {a}.",
    "1 {a : #true ; b} 1.",
    "a ; b ; not c. {c}.",
    "a : b, not c ; d. {b;c}.",
    "X = 1 :- a(X). a(1..2).",
    "1 < X < 3 :- a(X). a(2).",
    "1 < X < 3 :- a(X). {a(2..4)}.",
    "#count{X:a(X):b(X)} = 1. b(1..2).",
    "#sum{X,Y:a(X,Y):b(X),c(Y)} >= 3. b(1..2). c(1).",
    "#sum+{1:a;-1:b} = 1.",
    "#min{1:a;2:b} = 1.",
    "#max{X:a(X):b(X)} < 2. b(1..3).",
    "a :- X = #sum{1:b;2:c}, X > 1. {b;c}.",
    "a(X) :- X = #count{b;c}. {b;c}.",
    "a(X) :- X = #min{1:b;2:c}. {b;c}.",
    "a(X) :- #count{b;c} = X. {b;c}.",
    "a(X) :- #inf < X < 3, X = 1..5.",
    "a(X) :- b(X), X != (1,2). b((1,2)). b(()). b((1,)).",
    "a(1,2) . b(X) :- a(X,_).",
    "a(#inf). a(#sup). b(X) :- a(X), X > 5.",
    "a(f(1),-f(1),-1,-(-2)).",
    "-a(1). a(1).",
    "-a. {a}.",
    "a(X) :- X = 7/2. b(X) :- X = -7/2. c(X):-X=-7\\2. d(2**3**2). e(~5). f(5&3,5?2,5^1).",
    "a(1/0). b.",
    "a(x+1). b.",
    "a(X+1) :- b(X). b(1). b(x).",
    "a(X) :- b(X+1). b(3).",
    "a(X) :- b(2*X). b(3;4).",
    "a(X) :- b(X*Y), Y=2. b(4).",
    "a((1;2),(3;4)).",
    "a(1;2,3).",
    "a(1..2,1..2).",
    "a(;1).",
    "a(1;).",
    "(a;b).",
    "a :- (b;c). {b;c}.",
    "a :- b(1;2). {b(1..2)}.",
    "#const x=3. a(x).",
    "#const x=y. #const y=3. a(x).",
    "#const x=x. a.",
    "#const x=3. #const x=4. a(x).",
    "#const x=1+2. a(1..x).",
    "#external a. b :- a.",
    "#external a. [true] b :- a.",
    "#external a. [free] b :- a.",
    "#external a(X) : X=1..2. [free]",
    "#heuristic a. [1,true] {a}.",
    "#edge (1,2):a. #edge (2,1):b. {a;b}.",
    "#edge (1,2;2,1). a.",
    "a:-b. b:-a. {c}. a:-c.",
    "a;b. a:-b. b:-a.",
    "{a;b;c}. :- 2{a;b;c}.",
    "{a;b;c} = 2.",
    "{a;b;c} != 2.",
    "1{a;b;c}2 != 3.",
    "2 = {a;b;c} = 2.",
    "a. #show b.",
    "#show a(X) : b(X), not c. b(1). {c}.",
    "a :- b, c ; d. {b;c;d}.",
    "a.%* c *% b. % d",
    "%* unclosed",
    "a. #!x",
    "&t{}.",
    "#include \"nothere.lp\".",
    "#program p. a. #program base. b.",
    "#program p(x). a(x).",
    "#maximize{X@2,Y:a(X,Y)}. {a(1..2,1..2)}.",
    "#minimize{X:a(X)}. {a(1..2)}. :-not a(2). ",
    "{a}. #minimize{1:a;-1:b}. {b}.",
    "{a(1..2)}. #minimize{x:a(1)}.",
    "{a}. #minimize{1@x:a}.",
    "a(X) :- X = @f(1).",
    "a(@f).",
    "#script(lua) #end.",
    "#script(foo) #end. a.",
    "#theory t{x{+:1,binary,left};&a/0:x,any}. &a{1+2}. {b}.",
    "#theory t{x{};&a/0:x,{<=},x,head}. &a{1:b}<=3 :- b. {b}.",
    "&a{1}.",
    "{d}. a:c;b. c:-a. a:-d.",
    "{b;c}. a:c;b. c:-a.",
    "a:c;b. c:-a. c:-b.",
    "a(_);c.",
    "{not p(1..2)}. {p(1..2)}.",
    "{a;b}. c :- {not a; not not b; a} != 2.",
    "a :- #max{1:a;2:b} != 2. {b}.",
    "a :- #min{1:a;2:b} != 1. {b}.",
    "a :- 1 != #sum{1:a;-1:b} != 3. b :- a.",
    "{a;b} = (1;2).",
    "(0;1) {a;b} 1.",
    "{a(1;2)} (1;2).",
    "{a} = (1;q+1).",
    "#sum{1:a}>=q+1.",
    "#count{1:b} = 1/0 :- c. {c}.",
    "1/0 < {a} 2.",
    "#sum{1:a}!=b+1. c.",
    "{a(X):X=1..2} != X+1 :- X=(a;3).",
    "{a} != f(q+1).",
    # Costs that never apply.
    "i(0,7). {in(0)}. :~ #max{X,K : in(K), i(K,X)} = 1. [1@2]",
    "{a}. :~ #min{1:a} = 5. [1@2]",
    "{a;b}. :~ #sum{2:a;2,1:b} = 3. [1@2]",
    "{a;b}. :~ X = #sum{1,1:a;3,2:b}. [X@X]",
    # Heads with aggregates that have no guard, whose weights may not be numbers.
    "#min{:b}.",
    "#sum{:b}.",
    "#sum{x:b}.",
    "#sum{x:b;1:c;:d}.",
    "#sum+{-1:b:c;1:d:c}. {c}.",
    "#sum+{-1,X:a(X):b(X)}. b(1..2).",
    "#sum+{X:b(X)} :- a(X). a(-1). a(2). a(x).",
    "#sum{x:b;x:c} >= 0.",
    "a :- #sum{1:b;:c} > 0. {b;c}.",
    # Comments inside of others.
    "a. %* k %* l *% m *% b.",
    "a. %* k % *%\n *% b.",
    "&a{x : y; :!= z}. #theory t{x{!=:1,unary;:!=:2,unary};&a/0:x,head}. y.",
    "b((,)). c(X) :- b(X).",
    "#const x == 3. a(x).",
    "a :- b(_2). b(1).",
    ". . . . . . . . . . . . . . . . . . . . . . . . . .",
    "a. #show a : .",
    "a. #theory _{ }.",
    "a. #theory A{ }.",
    "a. #theory t{ X { - : 1, unary } }.",
    "a. #theory t{ x { - : 1, unary }; &a/0 : _, any }.",
    "a. #external b : .",
    "#theory t{ x { - : 1, unary }; &sum/0 : x, any }. &sum{ _2x }.",
    # Pools, intervals and `not` with chains of comparisons, and `_` in pools after `not`.
    "a :- 3 < (1;5) < 2.",
    "a :- 3 < (1..5) < 2.",
    "a :- not 1 < (0;2) < 3.",
    "a :- not 1 < (0..2) < 3.",
    "a :- not 1 < (2;2) < 3.",
    "a :- not 1 < 2 < (3;0).",
    "a :- not 0 < (1..3) < 5.",
    "a(X) :- X = (1;2), not 1 < (X;2) < 3.",
    "x(N) :- N = { 1 < (1;2) }.",
    "x(N) :- N = { 1 < (2;3) }.",
    "x(N) :- N = { 1 < (1..3) }.",
    "x(N) :- N = { 1 < (2;3) < 4 }.",
    "x(N) :- N = { not 1 < (2;3) < 4 }.",
    "x(N) :- N = { not 1 < (2;3) < 3 }.",
    "x(N) :- N = { not 1 < (0;5) < 3 }.",
    "x(N) :- N = { not 1 < 0 < 3 ; not 1 < 0 < 3 }.",
    "x(N) :- N = { not 1 < 0 < 3 ; not 1 < 5 < 3 }.",
    "x(N) :- N = { not 1 < 0 < 3 ; 0 >= 0 }.",
    "x(N) :- N = #count{ Y : y(Y), not 1 < Y < 4 }. y(1..5).",
    "x(N) :- N = #sum{ Y : y(Y), not 1 < Y < 4, not 0 < Y < 5 }. y(1..5).",
    "x(N) :- N = #max{ Y : y(Y), not 1 < Y < 6 }. y(1..5).",
    "x(N) :- N = #count{ Y : y(Y), not 1 < Y < (4;2) }. y(1..5).",
    "x(N) :- N = #count{ Y : y(Y), not 1 < Y < 3..4 }. y(1..5).",
    "{z(Y) : y(Y), not 1 < Y < 5}. y(1..5).",
    "1 {z(Y) : y(Y), not 1 < Y < 5} 1. y(1..5).",
    "z(Y) : y(Y), not 1 < Y < 5. y(1..5).",
    "{z(1..5)}. ok :- z(Y) : y(Y), not 1 < Y < 5. y(1..5). :- z(2..4).",
    "{z(1..3)}. ok :- not 1 < Y < 3 : z(Y).",
    "{z(1..3)}. ok :- not z(Y) : y(Y), not 1 < Y < 3. y(1..3).",
    "#minimize{ Y : z(Y), not 1 < Y < 4 }. y(1..5). {z(Y) : y(Y)}. :- { z(Y) } 3.",
    "{b}. #show q(Y) : y(Y), not 1 < Y < 4. y(1..5).",
    "2 { not 1 < 2 < 3 ; a ; b }.",
    "{ not 1 < 2 < 3 ; not 3 < 4 < 1 } 1.",
    "1 { not 1 < 2 < 0 ; not 3 < 4 < 1 } 1.",
    "{ not 1 < 2 < 0 ; not 3 < 4 < 1 } 1.",
    "2 { 1 < 2 < 3 ; a ; b } 2.",
    "2 { 1 < 2 < 3 ; 2 < 3 ; a ; b } 2.",
    "2 { not 1 < (2;0) < 3 ; a ; b } 2.",
    "not 1 < X < 3 :- y(X). y(2). {c}.",
    "1 < X < 3 :- y(X). y(2). {c}.",
    "not 1 < X < 3 :- y(X), c. y(1;5). {c}.",
    "a ; not 1 < X < 3 :- y(X). y(2;5).",
    "x(N) :- N = #count{ Y : y(Y), not not 1 < Y < 4 }. y(1..5).",
    "x(N) :- N = #sum+{ Y,1 : y(Y), not 1 < Y < 4 ; 3,2 : not 1 < 1 < 2 }. y(1..5).",
    "#external e(Y) : y(Y), not 1 < Y < 4. y(1..5). a(Y) :- e(Y).",
    "a :- not X = Y = 2, X = 1, Y = 2.",
    "a(X,Y) :- not X < Y < 3, y(X), y(Y). y(1..3).",
    "x(N) :- N = { 1 < 2 ; 1 < 2 }.",
    "x(N) :- N = { #true ; #true ; #false }.",
    "x(N) :- N = { 1 < 2 : c(X) ; 1 < X : c(X) }. c(1..4).",
    "x(N) :- N = { X < 3 : c(X) }. c(1..4).",
    "x(N) :- N = { X < Y : c(X), c(Y) ; not X < 2 < 3 : c(X) }. c(1..4).",
    "{ 1 < (1;2) ; a } = 1.",
    "{z(1..3)}. ok :- 1 < Y < 3 : z(Y).",
    "{z(1..3)}. ok :- z(3) ; not 1 < Y < 3 : z(Y), Y < 3.",
    "{z(1..3)}. ok :- not 1 < Y < 3 : z(Y), not 2 < Y < 5.",
    "a((1;2)) :- not 1 < 2 < (1;3).",
    "p(f(1;2)). a(X) :- p(X), not f(1) < X < f(3;1).",
    ":~ y(Y), not 1 < Y < 4. [Y,Y] {y(1..5)}. :- {y(Y)} 3.",
    "#theory t { u { }; &t/0 : u, any }. &t { x : not 1 < 0 < 3 ; Y : y(Y), not 1 < Y < 3 }. y(1..3).",
    "X = 1..3 < 3 :- g. {g}.",
    "a(X) :- X = 1..5 < 3.",
    "a(X,Y) :- X = 1..3 != Y, Y = 2.",
    "a(X) :- 1 <= X <= 3, X = 0..9.",
    "a(1..3,1..2). b :- not a(5,_).",
    "a(1..3,1..2). b :- not a((1;5),_).",
    "a(1..2,1..2). b(X) :- X = 1..3, not a((X;4),_).",
    "{a(1..2,1..2)}. b :- not not a((1;2),_), a(1,1).",
    "a(f(1)). b :- not a(f((1;_))).",
    "a(1,2). b :- not a((1,_;2,_)).",
    "{a(1..2)}. b :- not a(_;_).",
    # Bounds that can't be met make nothing possible. The cost would show that, with a 0.
    "{x}. 3 {a;b} 1 :- x. #minimize{1:a}.",
    "{x}. 2 {a;b;c} 1 :- x. #minimize{1:a}.",
    "{x}. {a;b} -1 :- x. #minimize{1:a}.",
    "{x}. a. {a;b} 0 :- x. #minimize{1:b}.",
    "{x}. a. {a;b} 1 :- x. #minimize{1:b}.",
    "{x}. {y}. 2 {a;a:y} :- x. #minimize{1:a}.",
    "{x}. 1 < {a;b} < 2 :- x. #minimize{1:a}.",
    "{x}. {a;b} != 5 :- x. #minimize{1:a}.",
    "{x}. {a} #inf :- x. #minimize{1:a}.",
    "{x}. {a} f :- x. #minimize{1:a}.",
    "#const k=3. {x}. k {a;b} :- x. #minimize{1:a}.",
    "p(1..2). {x}. N {q(X,N):p(X)} :- x, N=1..4. #minimize{1,N:q(1,N)}.",
    "{x}. #count{1:a;1:b} >= 2 :- x. #minimize{1:a}.",
    "{x}. #sum{2:a;3:b} = 4 :- x. #minimize{1:a}.",
    "{x}. #sum{2:a;3:b} = 6 :- x. #minimize{1:a}.",
    "{x}. #sum{-2:a;3:b} <= -3 :- x. #minimize{1:a}.",
    "{x}. a. #sum{3:a;-2:b} <= 0 :- x. #minimize{1:b}.",
    "{x}. a. #sum{3:a;-3:b} <= 0 :- x. #minimize{1:b}.",
    "{x}. #sum{2:not a;1:b} >= 4 :- x. {a}. #minimize{1:b}.",
    "{x}. #max{1:a;3:b} >= 4 :- x. #minimize{1:a}.",
    "{x}. #min{3:a;4:b} >= 6 :- x. #minimize{1:a}.",
    "{x}. a. #max{3:a;2:b} <= 2 :- x. #minimize{1:b}.",
    "p(1..3). {x}. #sum{X:q(X):p(X)} > 6 :- x. #minimize{1:q(1)}.",
    "p(1..3). {x}. #sum{X:q(X):p(X)} > 5 :- x. #minimize{1:q(1)}.",
]


def outcome(clingo, program):
    words = [clingo, "0", "--opt-mode=enum", "-Wall"]
    try:
        done = subprocess.run(words, input=program, capture_output=True, text=True, timeout=20)
    except subprocess.TimeoutExpired:
        return "timeout", "timeout", ""
    if done.returncode not in (10, 20, 30):
        return "refused", "", done.stderr.strip()
    lines = done.stdout.split("\n") + ["", ""]
    answers = []
    for i, line in enumerate(lines):
        if line.startswith("Answer:"):
            cost = lines[i + 2] if lines[i + 2].startswith("Optimization") else ""
            answers.append((" ".join(sorted(lines[i + 1].split())), cost))
    return [it for it in lines if it in VERDICTS], sorted(answers), done.stderr.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("clingo")
    parser.add_argument("--ours", default=OURS)
    parser.add_argument("--messages", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        found = list(pool.map(lambda it: (outcome(args.ours, it), outcome(args.clingo, it)), PROGRAMS))
    wrong = others = 0
    for program, (ours, real) in zip(PROGRAMS, found):
        if ours[:2] != real[:2]:
            wrong += 1
            print(f"--- {program}\n ours {ours}\n real {real}")
        elif ours[2] != real[2]:
            others += 1
            if args.messages:
                print(f"--- {program}\n ours {ours[2]}\n real {real[2]}")
    print(f"{len(PROGRAMS)} programs: {wrong} differ, {others} only in their messages")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
