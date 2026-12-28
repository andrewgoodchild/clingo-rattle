#!/usr/bin/env python3
"""Has the Lean checker compare programs with what our grounder and clingo's make of them.

    ground.py BINARY [--checker FILE] [--random N] [--seed S] [-j JOBS]

It also breaks each ground program in some way. The checker must not accept one whose answers official clingo finds to
be different from the program's.
"""
import argparse, concurrent.futures as cf, os, random, re, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

from compare import aggregates, circular, conditional, costly, extremes, ground_program, has_costs, official, official_costs, program, several, signed, headed, worded

HERE = Path(__file__).resolve().parent


# Name, whether to accept (A) or refuse (R), a program, and a ground program. `nn` is refused though it could be accepted.
CASES = r'''
circle|R|a :- b. b :- a.|a. b.
choice as fact|R|f :- not g. g :- not f.|f.
missing|R|p(1..3). q(X) :- p(X).|p(1). p(2). p(3). q(1). q(2).
overflow|R|p(2147483647+1).|p(-2147483648).
no overflow|A|p(2147483647+1).|p(2147483648).
rounding|A|p(-7/2, -7\2, 7\(-2)).|p(-3,-1,1).
cut off|A|x(X+1) :- x(X), not e(X). x(0). e(3).|x(0). e(3). x(1). x(2). x(3).
cutwrong|R|x(X+1) :- x(X), not e(X). x(0). e(3).|x(0). e(3). x(1). x(2). x(3). x(4).
cuteq|A|x(X+1) :- x(X), not e(X). x(0). e(X) :- s(X), not t(X). s(3). t(4) :- s(4).|s(3). x(0). e(3). x(1). x(2). x(3).
bound|R|1 {p(X) : d(X)} 2. d(1..3).|1 {p(1);p(2);p(3)} 3. d(1). d(2). d(3).
bound2|A|1 {p(X) : d(X)} 5. d(1..3).|1 {p(1);p(2);p(3)}. d(1). d(2). d(3).
boundneg|A|{a;b} -1 :- c. {c}.|:- c. {c}. {a} :- c. {b} :- c.
nn|R|a :- not not a.|{a}.
nn2|R|a :- not not a.|
selfsup|A|a :- a.|
constr|A|:- p(X), X>2. {p(1..3)}.|:- p(3). {p(1)}. {p(2)}. {p(3)}.
constr2|R|:- p(X), X>2. {p(1..3)}.|{p(1)}. {p(2)}. {p(3)}.
lin|A|q(X) :- p(2*X+1). {p(1..6)}.|{p(1);p(2);p(3);p(4);p(5);p(6)}. q(0) :- p(1). q(1) :- p(3). q(2) :- p(5).
unsafe|R|q(X) :- not p(X).|q(1).
inf|R|n(X+1) :- n(X). n(0).|n(0). n(1).
square|R|x(X*X) :- x(X). x(2).|x(2). x(4). x(16). x(256). x(65536). x(0).
undefined|A|p(1/0). q(a+1). r.|r.
strings|R|p("a").|p(a).
notfact|A|a. b :- not a. c :- not b.|a. c.
wfm|A|a :- not b. b :- not a, c. {d}. e :- d, a.|a. {d}. e :- d.
const|A|#const n=2. p(n). n.|p(2). n.
facthead|A|{a}. a. b :- a.|a. b.
tuple|A|p((1,2)). q(X) :- p((X,_)).|p((1,2)). q(1).
negated|A|{w(a)}. s(-B) :- w(B). t(X) :- s(-X).|{w(a)}. s(-a) :- w(a). t(a) :- s(-a).
negated2|R|{w(a)}. s(-B) :- w(B).|{w(a)}.
negated twice|A|{w(a)}. t(X) :- w(--X).|{w(a)}. t(a) :- w(a).
empty tuple|A|p(()). q :- p(X), X < a.|p(()). q.
count|A|{p(1..3)}. q :- 2 <= #count{X : p(X)}.|{p(1);p(2);p(3)}. q :- not #count{1:p(1);2:p(2);3:p(3)} <= 1.
count, wrong|R|{p(1..3)}. q :- 2 <= #count{X : p(X)}.|{p(1);p(2);p(3)}. q :- 1 <= #count{1:p(1);2:p(2);3:p(3)}.
count once|R|{p(1..2)}. q :- 2 <= #count{1 : p(X)}.|{p(1);p(2)}. q :- 2 <= #count{1:p(1);2:p(2)}.
count once2|A|{p(1..2)}. q :- 2 <= #count{1 : p(X)}.|{p(1);p(2)}.
sum|A|{p(1..3)}. q :- #sum{X : p(X)} = 3.|{p(1);p(2);p(3)}. q :- 3<=#sum{1:p(1);2:p(2);3:p(3)}, not 4<=#sum{3:p(3);2:p(2);1:p(1)}.
sum, wrong|R|{p(1..3)}. q :- #sum{X : p(X)} = 3.|{p(1);p(2);p(3)}. q :- 3<=#sum{1:p(1);2:p(2);3:p(3)}.
sum rounds up|A|{p(1..2)}. q :- 3 <= #sum{X*X+1,X : p(X)}.|{p(1);p(2)}. q :- 5 <= #sum{2,1:p(1);5,2:p(2)}.
sum rounds too far|R|{p(1..2)}. q :- 3 <= #sum{X*X+1,X : p(X)}.|{p(1);p(2)}. q :- 6 <= #sum{2,1:p(1);5,2:p(2)}.
sum negative|A|{p(-1..1)}. q :- #sum{X : p(X)} < 0.|{p(-1);p(0);p(1)}. q :- not 0<=#sum{-1:p(-1);1:p(1)}.
sum plus|A|{p(-1..1)}. q :- 1 <= #sum+{X : p(X)}.|{p(-1);p(0);p(1)}. q :- 1<=#sum+{1:p(1);-1:p(-1)}.
sum plus, wrong|R|{p(-1..1)}. q :- 1 <= #sum{X : p(X)}.|{p(-1);p(0);p(1)}. q :- 1<=#sum+{1:p(1);-1:p(-1)}.
sum of facts|A|p(1..4). t(N) :- N = #sum{X : p(X)}. u(M) :- M = #sum{N+1 : t(N)}.|p(1). p(2). p(3). p(4). t(10). u(11).
sum of facts, wrong|R|p(1..4). t(N) :- N = #sum{X : p(X)}.|p(1). p(2). p(3). p(4). t(9).
total|A|{p(1..2)}. t(N) :- N = #sum{X : p(X)}.|{p(1);p(2)}. t(0) :- 0=#sum{1:p(1);2:p(2)}. t(1) :- 1=#sum{1:p(1);2:p(2)}. t(2) :- 2=#sum{1:p(1);2:p(2)}. t(3) :- 3=#sum{1:p(1);2:p(2)}.
total, one missing|R|{p(1..2)}. t(N) :- N = #sum{X : p(X)}.|{p(1);p(2)}. t(1) :- 1=#sum{1:p(1);2:p(2)}. t(2) :- 2=#sum{1:p(1);2:p(2)}. t(3) :- 3=#sum{1:p(1);2:p(2)}.
max|A|{p(1..3)}. q :- #max{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- 2<=#max{1:p(1);2:p(2);3:p(3)}.
max as a count|A|{p(1..3)}. q :- #max{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- 1<=#count{2:p(2);3:p(3)}.
max, wrong|R|{p(1..3)}. q :- #max{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- 1<=#count{1:p(1);2:p(2);3:p(3)}.
max, wrong side|R|{p(1..3)}. q :- #max{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- 2>=#max{1:p(1);2:p(2);3:p(3)}.
max for min|R|{p(1..3)}. q :- #min{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- 2<=#max{1:p(1);2:p(2);3:p(3)}.
min|A|{p(1..3)}. q :- #min{X : p(X)} >= 2.|{p(1);p(2);p(3)}. q :- not 1<=#count{1:p(1)}.
max of nothing|A|a :- #max{X : p(X)} = #inf. b :- #min{X : p(X)} = #sup. c :- #max{X : p(X)} > #inf. {p(X)} :- q(X).|a. b.
max of nothing, wrong|R|a :- #max{X : p(X)} = #inf. c :- #max{X : p(X)} > #inf. {p(X)} :- q(X).|a. c.
max of facts|A|p(1;a;"b";f(2)). m(V) :- V = #max{X : p(X)}. n(V) :- V = #min{X : p(X)}.|p(1). p(a). p("b"). p(f(2)). m(f(2)). n(1).
max of facts, wrong|R|p(1;a;"b";f(2)). m(V) :- V = #max{X : p(X)}.|p(1). p(a). p("b"). p(f(2)). m("b").
max, one missing|R|{p(1..2)}. m(V) :- V = #max{X : p(X)}.|{p(1);p(2)}. m(1) :- 1=#max{1:p(1);2:p(2)}. m(2) :- 2=#max{1:p(1);2:p(2)}.
total by group|A|g(1..2). p(1,a). p(1,b). p(2,a). c(G,N) :- g(G), N = #count{X : p(G,X)}. m(S) :- S = #sum{N,G : c(G,N)}.|g(1). g(2). p(1,a). p(1,b). p(2,a). c(1,2). c(2,1). m(3).
guard isn't a number|A|{p}. q :- #count{1 : p} < a. r :- #count{1 : p} < #inf.|{p}. q.
not equal|A|{p(1..2)}. :- #count{X : p(X)} != 1.|{p(1);p(2)}. :- 2<=#count{1:p(1);2:p(2)}. :- not 1<=#count{1:p(1);2:p(2)}.
not between|A|{p(1..3)}. :- not 1 <= #count{X : p(X)} <= 2.|{p(1);p(2);p(3)}. :- 3<=#count{1:p(1);2:p(2);3:p(3)}. :- #count{1:p(1);2:p(2);3:p(3)} < 1.
set|A|{a;b}. q :- 1 {a; not b} 1.|{a;b}. q :- 1=#count{0,a:a;1,b:not b}.
set of constant|A|#const a = 3. {a;b}. q :- 2 {a; b}.|{a;b}. q :- 2<=#count{0,a:a;0,b:b}.
through itself|A|a :- 1 <= #count{1 : a}.|
through itself2|R|a :- 1 <= #count{1 : a}.|a.
through itself, chosen|A|{b}. a :- #count{1 : a; 2 : b} >= 1.|{b}. a :- 1<=#count{2:b;1:a}.
through itself, needed|R|{b}. a :- #count{1 : a; 2 : b} >= 1.|{b}. a :- not not 1<=#count{2:b;1:a}.
through itself, allowed|A|{b}. a :- not not #count{1 : a; 2 : b} >= 2.|{b}. a :- not not 2<=#count{2:b;1:a}.
through itself, not allowed|R|{b}. a :- not not #count{1 : a; 2 : b} >= 2.|{b}. a :- 2<=#count{2:b;1:a}.
through itself, not|A|{b}. a :- not #count{1 : a; 2 : b} >= 2.|{b}. a :- not 2<=#count{2:b;1:a}.
through another|A|{b}. a :- #count{1 : c; 2 : b} >= 1. c :- a.|{b}. a :- 1<=#count{2:b;1:c}. c :- a.
through another, needed|R|{b}. a :- #count{1 : c; 2 : b} >= 1. c :- a.|{b}. a :- not not 1<=#count{2:b;1:c}. c :- a.
through itself, one of two|R|{b}. a :- #count{1 : a; 2 : b} != 1.|{b}. a :- not 1<=#count{1:a;2:b}. a :- 2<=#count{1:a;2:b}.
through itself, negative|R|{b}. a :- #sum{-1 : a; 2 : b} >= 2.|{b}. a :- 2<=#sum{-1:a;2:b}.
controls|A|o(a,b,60). o(a,c,30). o(b,c,25). {o(c,d,51)}. c(X,Y) :- o(X,_,_), o(_,Y,_), #sum+{S : o(X,Y,S); S,Z : c(X,Z), o(Z,Y,S)} > 50.|o(a,b,60). o(a,c,30). o(b,c,25). {o(c,d,51)}. c(a,b). c(a,c). c(c,d) :- o(c,d,51), 51<=#sum+{51:o(c,d,51)}. c(a,d) :- o(c,d,51), 51<=#sum+{51,c:o(c,d,51)}.
not through itself|A|{b}. a :- 0 = #count{1 : b}. b :- c. {c}.|{b}. a :- not 1<=#count{1:b}. b :- c. {c}.
last rule left out|A|{a;b}. c :- a, not a. d :- b. :- not c, not d.|{a;b}. d :- b. :- not d.
cost|A|{p(1..3)}. :~ p(X). [X@1,x]|{p(1);p(2);p(3)}. :~p(3).[3@1,x] :~p(1).[1@1,x] :~p(2).[2@1,x]
cost, minimize|A|{p(1..2)}. #minimize{X@2,X : p(X); 1 : not p(1)}.|{p(1);p(2)}. :~p(1).[1@2,1] :~p(2).[2@2,2] :~not p(1).[1@0]
cost, maximize|A|{p(1..2)}. #maximize{X,X : p(X)}.|{p(1);p(2)}. :~p(1).[-1@0,1] :~p(2).[-2@0,2]
cost, maximize, wrong|R|{p(1..2)}. #maximize{X,X : p(X)}.|{p(1);p(2)}. :~p(1).[1@0,1] :~p(2).[2@0,2]
cost, weight|R|{a}. :~ a. [2]|{a}. :~a.[1@0]
cost, priority|R|{a}. :~ a. [2]|{a}. :~a.[2@1]
cost, tuple|R|{a;b}. :~ a. [1,x] :~ b. [1,x]|{a;b}. :~a.[1@0,x] :~b.[1@0,y]
cost once|A|{a;b}. :~ a. [1,x] :~ b. [1,x] :~ a, b. [1,y]|{a;b}. :~a.[1@0,x] :~b.[1@0,x] :~a,b.[1@0,y]
cost, missing|R|{a}. :~ a. [1]|{a}.
cost, added|R|{a}.|{a}. :~a.[1@0]
cost of 0, added|R|{a}.|{a}. :~a.[0@0]
cost isn't a number|A|{a}. #minimize{a : a; 1@b : a; 1/0 : a; (1;c) : a}.|{a}. :~a.[1@0]
cost of a fact|A|a. {b}. :~ a. [3] :~ b, not a. [4]|a. {b}. :~.[3@0]
cost of a sum|A|{p(1..2)}. :~ #sum{X : p(X)} >= 2. [5@1]|{p(1);p(2)}. :~2<=#sum{1:p(1);2:p(2)}.[5@1]
cost of a total|A|{p(1..2)}. :~ N = #sum{X : p(X)}. [N]|{p(1);p(2)}. :~1=#sum{1:p(1);2:p(2)}.[1@0] :~2=#sum{1:p(1);2:p(2)}.[2@0] :~3=#sum{1:p(1);2:p(2)}.[3@0] :~0=#sum{1:p(1);2:p(2)}.[0@0]
cost overflow|R|{a}. #minimize{2147483647+1 : a}.|{a}. :~a.[-2147483648@0]
cost in many ways|A|{a}. #minimize{(1;2)@(3..4),(x;y) : a}.|{a}. :~a.[1@3,x] :~a.[1@3,y] :~a.[1@4,x] :~a.[1@4,y] :~a.[2@3,x] :~a.[2@3,y] :~a.[2@4,x] :~a.[2@4,y]
cost of a constant|A|#const c = 2. {c}. #minimize{c@c,c : c}.|{c}. :~c.[2@2,2]
cost without end|R|:~ not a(X). [X]|:~.[1@0]
either|A|a ; b.|b;a.
either, shifted|R|a ; b.|a :- not b. b :- not a.
either, shifted in a loop|R|a ; b. a :- b. b :- a.|a :- not b. b :- not a. a :- b. b :- a.
either, chosen|R|a ; b.|{a;b}. :- not a, not b.
either, more|R|a ; b.|a;b;c.
either, less|R|a ; b ; c.|a;b.
either, body|R|a ; b :- c. {c}.|a;b. {c}.
either, one head|R|a ; b.|a.
either, twice|A|a ; a ; b.|a;b.
either, a fact|A|a ; b. a.|a.
either, for all|A|p(X) ; q(X) :- d(X). d(1..2).|d(1). d(2). q(1);p(1). p(2);q(2).
either, one missing|R|p(X) ; q(X) :- d(X). d(1..2).|d(1). d(2). q(1);p(1). {p(2);q(2)}.
either, of facts|A|p(X) : d(X). d(1..3).|d(1). d(2). d(3). p(1);p(2);p(3).
either, of none|A|p(X) : d(X), X > 5 :- c. d(1..3). {c}.|d(1). d(2). d(3). {c}. :- c.
either, of some|A|{c}. a : c; b.|{c}. b;a:c.
either, of some, wrong|R|{c}. a : c; b.|{c}. a;b.
either, of itself|R|a : b; b.|a:b;b.
either, interval|A|p(1..2) ; q.|p(1);q. p(2);q.
either, pool as or|R|p(1;2) ; q.|p(1);p(2);q.
head, more than|A|{a;b;c} > 1.|{a;b;c}. :- not 2 <= #count{0,a:a;0,b:b;0,c:c}.
head, not that many|R|{a;b;c} > 1.|1 {a;b;c}.
head, not one|A|{a;b} != 1.|{a;b}. :- 1 <= #count{0,a:a;0,b:b}, not 2 <= #count{0,a:a;0,b:b}.
head, sum|A|#sum{1:a;2:b} >= 2.|{a;b}. :- not 2 <= #sum{1:a;2:b}.
head, sum, wrong|R|#sum{1:a;2:b} >= 2.|{a;b}. :- not a.
head, not|A|{a;b}. not a :- b.|{a;b}. :- not not a, b.
head, not, wrong|R|{a;b}. not a :- b.|{a;b}. :- b, not a.
head, comparison|A|p(1..3). {q(X):p(X)}. X < 3 :- q(X).|p(1). p(2). p(3). {q(1);q(2);q(3)}. :- q(3).
not of a chain|A|p(1..3). q(X) :- p(X), not 1 < X < 3.|p(1). p(2). p(3). q(1). q(3).
not of a chain, wrong|R|p(1..3). q(X) :- p(X), not 1 < X < 3.|p(1). p(2). p(3). q(3).
set of an interval|A|{a(1..2)}. :- {a(1..2)} >= 2.|{a(1);a(2)}. :- 2 <= #count{0,a(1):a(1);0,a(2):a(2)}.
set of an interval, wrong|R|{a(1..2)}. :- {a(1..2)} >= 2.|{a(1);a(2)}. :- a(1). :- a(2).
other parts|A|a. #program other. b. #program base. c. #external d.|a. c.
other parts, wrong|R|a. #program other. b.|a. b.
opposites|A|{a;b}. q :- a, not a, b. :- 1 <= #count{1 : a, not not b, not b}.|{a;b}.
condition|A|{c;b}. a :- b : c.|{c;b}. a:-0<=#sum{-1:c;1:b}.
condition, wrong|R|{c;b}. a :- b : c.|{c;b}. a:-b.
condition the other way|R|{c;b}. a :- b : c.|{c;b}. a:-c:b.
condition of facts|A|{p(1..3)}. d(1..2). a :- p(X) : d(X).|d(1). d(2). {p(1);p(2);p(3)}. a:-p(1),p(2).
condition of facts, one missing|R|{p(1..3)}. d(1..2). a :- p(X) : d(X).|d(1). d(2). {p(1);p(2);p(3)}. a:-p(1).
condition on nothing|A|a :- b : c.|a.
condition on nothing, wrong|R|{c}. a :- b : c.|{c}. a.
condition, no head left|A|{c}. a :- b : c.|{c}. a:-#false:c.
condition and pool|A|{c(1..2);b}. a :- b : c(1;2).|{c(1);c(2);b}. a:-b:c(2);b:c(1).
literal and pool|A|{c;b(1..2)}. a :- b(1;2) : c.|{c;b(1);b(2)}. a:-b(1..2):c.
literal and pool, wrong|R|{c;b(1..2)}. a :- b(1;2) : c.|{c;b(1);b(2)}. a:-b(1):c;b(2):c.
condition by value|A|n(1..2). {b(1..2);c(1..2)}. a :- b(X) : c(X).|n(1). n(2). {b(1);b(2);c(1);c(2)}. a:-b(1):c(1);b(2):c(2).
condition by value, wrong|R|n(1..2). {b(1..2);c(1..2)}. a :- b(X) : c(X).|n(1). n(2). {b(1);b(2);c(1);c(2)}. a:-b(1..2):c(1);b(1..2):c(2).
condition isn't not|R|{b}. c :- a. b :- a. a :- b : c.|{b}. c :- a. b :- a. a :- b. a :- not c.
condition is a circle|R|a :- b : c. b :- a. c.|a. b. c.
condition is a circle2|A|a :- b : c. b :- a. c.|c.
condition with a comma|R|{b;c;d}. a :- b : c, d.|{b;c;d}. a:-b:c;d.
sign|A|{a;-a}. b :- not -a.|{a;-a}. b :- not -a. :- a, -a.
sign, constraint left out|A|{a;-a}.|{-a;a}.
sign, taken for no sign|R|{-a}.|{a}.
sign, taken for not|R|{a}. b :- -a.|{a}. b :- not a.
sign, both facts|A|a. -a.|a. -a. :- .
sign, by arity|R|-p(1). p(1,2).|-p(1). p(1,2). :- p(1,2).
signs of terms|A|p(-a;-(-a);-f(1)).|p(a). p(-a). p(-f(1)).
signs come last|A|n(a;b;-a). m(X) :- X = #max{Y : n(Y)}.|n(a). n(b). n(-a). m(-a).
sign and constant|A|#const c = 3. -c. p(-c).|-c. p(-3).
sign and pool|A|{-p(1;2)}. q :- -p(1..2).|{-p(1);-p(2)}. q :- -p(1). q :- -p(2).
'''


def run(words, text=None):
    done = subprocess.run(words, input=text, capture_output=True, text=True, timeout=20,
                          **({} if text is not None else {"stdin": subprocess.DEVNULL}))
    return done.returncode, done.stdout, done.stderr


def broken(r, text):
    """The ground program with one change, which may or may not matter."""
    lines = text.strip().split("\n")
    i = r.randrange(len(lines))
    line = lines[i]
    kind = r.randrange(6)
    if line.startswith(":~") and kind in (1, 2, 5) and r.random() < 0.7:
        body, cost = re.split(r"\.\s*\[", line, maxsplit=1)
        parts = re.findall(r"(?:[^,({]|\{[^{}]*\}|\([^()]*(?:\([^()]*\)[^()]*)*\))+", body[2:])
        if parts:
            parts.pop(r.randrange(len(parts)))
        lines[i] = ":~" + ",".join(parts) + ".[" + cost
    elif kind == 0:
        del lines[i]
    elif kind == 1 and ":-" in line:
        head, body = line[:-1].split(":-", 1)
        parts = re.findall(r"(?:[^,({]|\{[^{}]*\}|\([^()]*(?:\([^()]*\)[^()]*)*\))+", body)
        if parts:
            parts.pop(r.randrange(len(parts)))
        lines[i] = (head + ":-" + ",".join(parts) if parts else head or ":-") + "."
    elif kind == 2:
        lines[i] = line.replace("not ", "", 1)
    elif kind == 3:
        other = r.choice(lines)
        lines[i] = other.split(":-")[0].rstrip(".") + (":-" + line.split(":-")[1] if ":-" in line else ".")
    elif kind == 4:
        numbers = list(re.finditer(r"\d+", line))
        if numbers:
            it = r.choice(numbers)
            lines[i] = line[:it.start()] + str(int(it.group()) + r.choice([1, 2])) + line[it.end():]
    else:
        lines[i] = line.split(":-")[0].rstrip(".") + "." if not line.startswith(":-") else line
    return "\n".join(lines) + "\n"


def undelayed(text):
    """Clingo's ground program with each aggregate where it is used, and not as `#delayed(N)`. Of heads, it does so with
    disjunctions."""
    means = dict(re.findall(r"^(#delayed\(\d+\)) <=> (.*)$", text, re.M))
    text = re.sub(r"^#delayed\(\d+\) <=> .*\n?", "", text, flags=re.M)
    # Clingo writes `:-a` for `: -a`, and only the first `:-` that isn't between braces is something else.
    means = {name: it.replace(":-", ": -") for name, it in means.items()}
    text = re.sub(r"\{[^{}]*\}", lambda it: it[0].replace(":-", ": -"), text)
    text = re.sub(r"^(.*?:[-~])(.*)$", lambda it: it[1] + it[2].replace(":-", ": -"), text, flags=re.M)
    text = re.sub(r"^#delayed\(\d+\)", lambda it: it[0] if set("#&{") & set(means[it[0]]) else means[it[0]], text, flags=re.M)
    # After a condition there has to be `;`.
    has_condition = lambda it: ":" in it and "{" not in it
    text = re.sub(r"(?<!^)(#delayed\(\d+\))(,?)", lambda it: means[it[1]] + (";" if it[2] and has_condition(means[it[1]]) else it[2]), text, flags=re.M)
    # `a(1)|a(2):c` isn't input, but `a(1;2):c` is. A condition has such alternatives, too.
    literal = r"(?:not )*(?:(?<!:)-)?[a-z_]\w*\([^()|]*\)"
    def pooled(it):
        parts, before = it["all"].split("|"), it.string[:it.start()].rstrip(" ")[-1]
        text = parts[0].split("(")[0] + "(" + ";".join(part.split("(", 1)[1][:-1] for part in parts) + ")"
        # In a condition, these are conditions of their own. Without a condition, they need one to stay together.
        if before == ":" or it["after"] == ":":
            return text + it["after"]
        return text + ":#true" + (";" if it["after"] == "," else it["after"])

    return re.sub(rf"(?<=[-,;: ])(?P<all>{literal}(?:\|{literal})+)(?P<after>[:,;.])", pooled, text)


def check(job):
    binary, checker, name, text, seed = job
    found = []
    r = random.Random(seed)
    with tempfile.TemporaryDirectory() as folder:
        source, target = f"{folder}/program.lp", f"{folder}/ground.lp"

        def accepts(first, second):
            Path(source).write_text(first)
            Path(target).write_text(second)
            try:
                code, out, error = run([checker, source, target])
            except subprocess.TimeoutExpired:
                return "timeout", ""
            return {0: "accepted", 1: "refused"}.get(code, "failed"), out + error

        code, ours, _ = run([binary, "--text"], text)
        if code != 0:
            return [("ours", "not grounded", name, text, "", "")]
        result, why = accepts(text, ours)
        found.append(("ours", result, name, text, ours, why))

        # Clingo adds atoms of its own for `_`, so this names those variables.
        count = iter(range(10**6))
        named = re.sub(r"(?<![A-Za-z0-9_'])_(?![A-Za-z0-9_'])", lambda _: f"Unnamed{next(count)}", text)
        code, theirs, _ = run([sys.executable, "-m", "clingo", "--text"], named)
        result, why = accepts(named, undelayed(theirs))
        if result == "failed" and re.search("^#delayed", theirs, re.M):
            result = "skipped, as `#delayed` is a head"
        found.append(("clingo", result, name, named, theirs, why))

        if not name.startswith("random") or not ours.strip():
            return found
        # The answers with their costs have to be the same.
        both = official_costs if has_costs(text) else official
        wanted = both(re.sub(r"#show[^.]*\.", "", text))
        # Neither what is shown nor its form is of interest here.
        ours = re.sub(r"^#show.*\n", "", ours, flags=re.M)
        if not ours.strip():
            return found
        for _ in range(2):
            changed = broken(r, ours)
            got = both(changed)
            if "error" in (wanted, got) or "many" in (wanted, got):
                continue
            result, why = accepts(text, changed)
            # Clingo gives some answers of a program with disjunctions several times.
            kind = "broken, same answers" if wanted == got or set(wanted) == set(got) else "broken, other answers"
            found.append((kind, result, name, text, changed, why))
    return found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--checker", default=HERE.parent / "lean/.lake/build/bin/groundcheck")
    ap.add_argument("--random", type=int, default=600)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--show", type=int, default=2, help="how many of each kind of problem to print")
    ap.add_argument("-j", type=int, default=6)
    args = ap.parse_args()
    binary, checker = str(Path(args.binary).resolve()), str(Path(args.checker).resolve())
    jobs = [(binary, checker, it.name, it.read_text(), 0) for it in sorted((HERE / "programs").glob("*.lp"))]
    for i in range(args.random):
        seed = args.seed * 1_000_003 + i
        jobs.append((binary, checker, f"random {i}", [program, ground_program, aggregates, costly, extremes, circular, several, conditional, signed, headed, worded][i % 11](random.Random(seed)), seed))
    totals, unsound = Counter(), 0
    for case in CASES.strip().split("\n"):
        name, wanted, first, second = case.split("|")
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "a").write_text(first)
            Path(folder, "b").write_text(second)
            code, out, error = run([checker, f"{folder}/a", f"{folder}/b"])
        if code != {"A": 0, "R": 1}[wanted]:
            unsound += 1
            print(f"--- case {name}: exit {code}: {out}{error}")
    print(f"{len(CASES.strip().splitlines())} cases tried")
    with cf.ProcessPoolExecutor(args.j) as pool:
        for found in pool.map(check, jobs, chunksize=4):
            for kind, result, name, text, ground, why in found:
                totals[kind, result] += 1
                # These programs are small, so a check that takes 20 seconds is a fault, too.
                wrong = (kind, result) in {("broken, other answers", "accepted"), ("ours", "timeout"), ("ours", "refused"), ("ours", "failed"), ("ours", "not grounded")}
                unsound += wrong
                surprising = kind in ("ours", "clingo") and result not in ("accepted", "not grounded")
                if wrong or result in ("failed", "timeout") or surprising:
                    if totals[kind, result] <= args.show or not name.startswith("random"):
                        print(f"--- {name}, {kind}: {result}\n{text}\n- ground:\n{ground}- {why}")
    for (kind, result), count in sorted(totals.items()):
        print(f"{kind}: {count} {result}")
    print(f"{unsound} wrong")
    sys.exit(unsound > 0)


if __name__ == "__main__":
    main()
