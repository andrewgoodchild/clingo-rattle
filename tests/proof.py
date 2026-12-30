#!/usr/bin/env python3
"""Has the Lean checker read our proofs that programs have just the answers that we find.

    proof.py BINARY [--checker FILE] [--random N] [--seed S] [-j JOBS]

It tries some cases first. For a random program, the checker has to accept our proof and to print the answers that
official clingo finds. It must refuse the proof with another list of answers. Then the program gets constraints until
clingo finds no answer, and the checker has to accept our proof of that. It must not accept the proof for a changed
program that clingo finds an answer of, not even if the proof gives other reasons, nor crash on a damaged proof.

If answers have costs, then the proofs are that one answer is optimal, or that some are all of the optimal ones. Whatever
else the checker accepts after a change has to be true by official clingo.
"""
import argparse, concurrent.futures as cf, itertools, random, subprocess, sys, tempfile, time
from collections import Counter
from pathlib import Path

from compare import EXACT, aggregates, circular, conditional, costly, covering, extremes, ground_program, has_costs, headed, is_repeated, limited, official, official_optima, program, selfless, several, signed, split, weighty, worded, written_out
from ground import broken, run

HERE = Path(__file__).resolve().parent

MOST = 150  # The full lists of programs with more answers than this are skipped.

# Whether to accept (A) our proof or refuse (R) it, or whether our program has to refuse it (E), and a program.
CASES = r'''
A|:-.
A|
A|a.
A|{a;b;c}. #show b/0.
A|1 {a;b} 1. {c} :- a. d :- not c. e.
A|a :- not not a. b :- c. c :- b.
R|{p(2147483647+1)}. q :- p(X), X<0.
A|a. :- a.
A|:- not a.
A|a :- not a.
A|a :- b. b :- a. :- not a.
A|1 {a;b} 0.
A|3 {a;b}.
A|{a}. :- a. :- not a. #show b/0.
A|p("x y. % \"q\" \n z"). {q(X)} :- p(X). :- q(X). :- not q(X), p(X).
A|p((1,-2),f(#sup,(3,))). {q(X)} :- p(_,X). :- not q(X), p(_,X). :- q(X).
A|a :- not not b, c. b :- not not a. {c}. :- not b. :- not c. :- b, c.
R|p(2147483647+1). :- p(X), X<0.
A|{p(1..4)}. :- #sum{X : p(X)} != 5.
A|{p(1..4)}. :- #count{X : p(X)} < 3. :- #sum{X : p(X)} > 5.
A|{p(1..3)}. {r}. q :- 3 <= #sum{X : p(X); 2 : p(2), not r}. :- not q. :- p(3).
A|{p(-3..3)}. :- not -2 <= #sum{X : p(X)} <= -2. :- #sum+{X : p(X)} < 5.
A|{p(1..3)}. t(N) :- N = #sum{X,Y : p(X), p(Y)}. :- t(N), N != 6.
A|{p(1..3)}. t(N) :- N = #count{X : p(X)}. u(M) :- M = #sum{N+1 : t(N)}. :- u(M), M < 3.
A|{a;b;c}. :- 2 {a; not b; not not c}.
A|{w(a;-a)}. s(-X) :- w(X). :- #count{X : s(X), w(X)} = 1.
A|{p(1..4)}. {q}. :- not #sum{X : p(X); -2 : not not q; -3,1 : not q} <= 0. :- #sum{X : p(X)} < 2.
A|{p(1..3)}. :- #sum{1,X : p(X)} >= 1. :- #count{X : p(X)} = 0.
A|{a;b}. #minimize{1:a;1:b}. :- not a, not b.
A|{a;b;c}. :~ a. [3@2] :~ not a. [1@1] :~ b. [-2@1,x] :~ c, not b. [-2@1,x]
A|{p(1..5)}. #maximize{X,X : p(X)}. :- #sum{X : p(X)} > 7. #minimize{1@-1,X : p(X)}.
A|{p(1..5)}. :~ N = #sum{X : p(X)}. [N@2] :- #count{X : p(X)} < 2.
A|{a}. :- a. :- not a. #minimize{1 : a}.
A|{a}. #minimize{0 : a}.
A|a. #minimize{3 : a; 2@1 : not a}.
A|1 {c(X,1..3)} 1 :- n(X). n(1..4). e(1,2;2,3;3,4;4,1;1,3). #minimize{C@2,C : c(_,C); 1@1,X,Y : e(X,Y), c(X,C), c(Y,C)}.
R|{a}. #minimize{2147483647+1 : a}.
A|{p(1..4)}. :- #max{X : p(X)} != 3. :- #min{X : p(X)} != 2. :- p(2), p(3).
A|{p(1..3)}. :- #max{X : p(X)} > 0. :- #min{X : p(X)} = #sup.
A|{p(1..4)}. {q(a)}. t(N) :- N = #max{X : p(X); X : q(X)}. :- t(N), N < a. :- not #min{X : p(X); X : q(X)} < a. :- #min{X : p(X)} <= 4.
A|{p(1..5)}. :- #count{X : p(X)} < 2. m(N) :- N = #max{X : p(X)}. #minimize{N@2 : m(N)}. :~ N = #min{X : p(X)}. [-N]
A|{a}. b :- a. a :- b, 1 <= #count{1 : c}. {c}. :- not c.
A|a :- 1 <= #count{1 : a}. :- not a.
A|a :- not not 1 <= #count{1 : a}.
A|{b}. a :- #count{1 : a; 2 : b} >= 1. :- a, not b.
A|{b;c}. a(1) :- #sum+{2 : b; 1,Y : a(Y)} >= 3. a(2) :- #sum+{2 : b; 1,Y : a(Y); 1 : c} >= 2. a(3) :- a(1), a(2).
A|{x}. p :- #sum{3 : q, x; 2 : r} >= 3. q :- p. r :- q. :- not p, not x.
A|{s(1..3)}. e(1,2;2,3;3,1;2,1). p(X) :- s(X). p(Y) :- e(_,Y), #count{X : p(X), e(X,Y)} >= 1. :- not p(1), s(2). #minimize{1,X : s(X)}. :- not p(3).
A|o(a,b,60;a,c,30;c,d,51). {o(b,c,20;b,c,25;d,a,51)}. c(X,Y) :- o(X,_,_), o(_,Y,_), #sum+{S : o(X,Y,S); S,Z : c(X,Z), o(Z,Y,S)} > 50. :- c(X,X).
A|{b}. a :- #max{1 : a; 2 : b} >= 1. c :- #min{1 : c; 2 : b} <= 1. :- c.
A|a :- not 1 <= #count{1 : a}.
A|{b}. a :- not not #sum{-1 : a; 2 : b} >= 1.
A|d :- #sum{2 : not e; -1 : not d} >= 2.
E|{b}. a :- #count{1 : a; 2 : b} != 1.
A|a ; b.
A|a ; b. a :- b. b :- a.
A|a ; b. a :- b. b :- a. :- a.
A|a ; b. :- not a. :- not b.
A|b;c. {c}:-not a. b;d:-not d. a:-d. c;d:-b. {d}:-not not b,a.
A|a ; b ; c. :- not a. a :- b. b :- a, not c.
A|{c}. a ; b :- c. d ; e :- a. a :- d. a :- e. d :- a, b. :- a, not d, not e.
A|x(1..3). t(X) ; f(X) :- x(X). w :- t(1), f(2). w :- f(1), t(3). w :- t(2), f(3). w :- t(1), t(2), t(3). w :- f(1), f(2), f(3). t(X) :- w, x(X). f(X) :- w, x(X). :- not w.
A|x(1..3). t(X) ; f(X) :- x(X). w :- t(1), f(2). w :- f(1), t(3). w :- t(2), f(3). t(X) :- w, x(X). f(X) :- w, x(X). :- not w.
A|{s(1..2)}. a ; b :- #count{X : s(X)} >= 1. a :- b, s(1). b :- a, s(2).
A|a ; b. c :- #count{1 : a; 2 : b} >= 2. a :- c. b :- c. a :- b. b :- a. :- not c.
A|a ; b. :~ a. [2] :~ b. [1]
A|a ; b. b ; c. a ; c. :~ a. [1,a] :~ b. [1,b] :~ c. [1,c]
A|a ; a ; b. b ; b.
A|a : c ; b. c. d : not c.
A|{c}. a : c ; b.
A|{c}. a : c. :- not c.
A|{c}. a : c ; b : not c. :- not a, c.
A|{c;d}. a : c, not d ; b : not not d ; e. e :- a. a :- e, c. :- b, not a, not e. :- e.
A|{c;d}. a : c ; a : d ; b. b :- a, c. :- not b.
E|{c}. c :- a. a : c ; b.
A|{a; b : a} = 1. :- a.
A|{c}. 1 {a : c; a : not c; b} 1. :- b. :- a, c.
A|{c}. {a : c; b; d : not a} 1. x :- a, b. x :- b, d. x :- a, d. :- not x.
A|{p(0)}. 1 {p(X+1) : p(X), X < 3; q(X) : p(X)} 2. :- not p(0). :- p(1).
A|2 {a; b : a}. :- not b.
A|p(1..2) ; q.
A|p(1;2) ; r(1..2). :- p(1), not r(1).
E|s(1..2). p(X..X+1) : s(X) ; q.
A|{a;b;c} > 1. :- a.
A|1 < {a;b;c} != 3.
A|{a(1..3)} = 2. :- {a(1..2)} > 1.
A|{c;a}. {b : a} > 1 :- c. :- not c, not a.
A|{c;a;d}. 2 {a : d; b} 0 :- c. :- a, d.
A|{d;c;a}. 2 {b : a} 0 :- c. b :- d. :- not c, not b.
A|{a;b;c}. u :- not not b. 2 {v : not not x; x; x : c, not v} 0 :- u. {x; x : a; v : not not b, not c} 1 :- b.
A|{a} :- not a. {d} :- not d. d :- g. d :- a. g :- e. g :- d. a :- a, g. e ; j ; f.
A|{s}. 3 {a;b;c} < 3 :- s.
A|{s}. 3 {a;b;c} < 2 :- s.
A|{s}. 2 < {a;b;c} 2 :- s.
A|{s}. 2 < {a;b;c} <= 1 :- s.
A|{s}. 3 {a;b;c} != 3 :- s.
A|{s}. 1 = {a;b;c} = 2 :- s.
A|{s}. 2 = {a;b;c} != 2 :- s.
A|{s}. 3 #sum{1 : a; 2 : b} 2 :- s.
A|{s}. 2 #max{1 : a; 2 : b} < 2 :- s.
A|{s}. 3 #max{1 : a; 2 : b; 3 : c} < 2 :- s.
A|{s}. x < #min{X : a(X) : X = 1..2; x : b} = x :- s.
A|{s;a;d}. b :- d. 3 {a;b;c : d} < 3 :- s. :- not a, not b.
A|3 {a;b;c} < 3.
A|{s}. 2 {a;b;c} != 2 :- s. :- not s.
A|2 #sum{X : a(X) : X = 1..3; 2 : b} 4.
A|#max{X : a(X) : X = 1..3} = 2.
A|{a;b}. not a ; b. not not a :- b.
A|d(1..3). {p(X) : d(X)}. 1 < X < 3 :- p(X).
A|p(1..3). {q(X)} :- p(X), not 1 < X < 3.
A|#external a. b :- not a. #program other. a. #program base. {c}.
E|q ; X != 3.
E|{b}. a :- #sum{-1 : a; 2 : b} >= 1.
A|{b;c;d}. a :- b : c; d. :- a. :- not a, not c. :- b.
A|a :- a : c. {c}. :- not a, not c. :- a, c.
A|{c}. a :- b : c. b :- a. :- c, a. :- not c, b, not a.
A|n(1..3). e(1,2;2,3;3,1). {s(1..3)}. p(X) :- n(X); p(Y) : e(X,Y), s(Y). :- p(1), s(1), s(2), s(3).
A|v; w :- c. a :- w : v; c. {c}. u :- a : w; v.
A|#const n = 3. act(a;b;c). after(b,a;c,b). {do(A,T) : act(A)} 1 :- T = 1..n. done(A,T) :- act(A), T = 1..n, do(A,T); done(B,T-1) : after(A,B). done(A,T) :- done(A,T-1), T = 1..n. :- done(A,n) : act(A). #minimize{1,A,T : do(A,T)}. :- not done(c,n).
A|{p(1..3)}. :~ p(X) : X = 1..3. [2] :~ not p(X) : X = 1..3. [1]
E|a :- b : c. c :- a. {b}.
E|a :- b(X) : not c(X). c(1).
A|{a;-a}. :- not a, not -a.
A|a. -a.
A|n(1..3). -p(X) :- n(X), not p(X). {p(X) : n(X)} 2. :~ -p(X). [X] :~ p(X). [2,X]
A|-a ; a. -b(X) ; b(X) :- X = 1..2, a. c :- -b(X) : X = 1..2.
'''


def answer(text):
    """An answer by official clingo, `None` if there is none, or "error", also if it takes too long."""
    found = an_answer(text, random.randrange(1 << 30))
    return "error" if found == "many" else found


@limited
def an_answer(text, seed):
    import clingo
    control = clingo.Control(["1", EXACT, f"--seed={seed}", "--rand-freq=0.5"], logger=lambda *_: None)
    try:
        control.add("base", [], written_out(text))
        control.ground([("base", [])])
    except RuntimeError:
        return "error"
    possible = {str(it.symbol) for it in control.symbolic_atoms}
    with control.solve(yield_=True) as handle:
        for model in handle:
            true = {str(it) for it in model.symbols(atoms=True)}
            return true, possible - true
    return None


def counting(r):
    """Choices with bounds over more atoms, and rules that make them depend on each other."""
    atoms = [f"a({i})" for i in range(r.randint(5, 12))]
    out = []
    for _ in range(r.randint(2, 4)):
        some = r.sample(atoms, r.randint(3, len(atoms)))
        low = r.randint(0, len(some) - 1)
        high = r.randint(low, len(some))
        body = " :- " + ", ".join(r.choice(["", "not "]) + it for it in r.sample(atoms, r.randint(1, 2))) if r.random() < 0.4 else ""
        out.append(f"{r.choice([str(low), ''])} {{{'; '.join(some)}}} {r.choice([str(high), ''])}{body}.")
    for _ in range(r.randint(0, 6)):
        body = [r.choice(["", "", "not ", "not not "]) + it for it in r.sample(atoms, r.randint(1, 3))]
        out.append(f"{r.choice(atoms)} :- {', '.join(body)}.")
    return "\n".join(out)


def limits(r):
    """Limits on sums and counts of the same atoms."""
    n = r.randint(4, 7)
    out = [f"{{p(1..{n})}}.", "{q(1..2)}."]
    for i in range(r.randint(2, 4)):
        items = "; ".join(r.choice([
            f"{r.choice(['X', '-X', 'X-3', 'X/2', 'X*X', '1,X', '2,X', '3-2*X,X'])} : p(X){r.choice(['', '', f', X != {r.randint(1, n)}', ', not q(1)', ', q(X)'])}",
            f"{r.randint(-4, 5)},q,Y : {r.choice(['', 'not ', 'not not '])}q(Y), Y = 1..2"]) for _ in range(r.randint(1, 2)))
        body = r.choice(["", "", "not ", "not not "]) + \
            f"#{r.choice(['sum', 'sum', 'sum+', 'count'])}{{{items}}} {r.choice(['<', '<=', '>', '>=', '=', '!='])} {r.randint(-3, 8)}"
        out.append(f"{r.choice([':-', ':-', f'a({i}) :-', f'{{a({i})}} :-', f'b({r.randint(1, 2)}) :-'])} {body}.")
    if r.random() < 0.5:
        out.append(f":- a({r.randint(0, 2)}), {r.choice(['', 'not '])}a({r.randint(0, 2)}).")
    return "\n".join(out)


def graph(r):
    """A round trip through a random graph, which needs loops to be ruled out. Each rule has its own line, for `broken`."""
    n = r.randint(4, 7)
    edges = {(i, j) for i in range(n) for j in range(n) if i != j and r.random() < 0.45}
    return "\n".join([f"n(0..{n - 1})."] + [f"e({i},{j})." for i, j in sorted(edges)] + [
        "1 {in(X,Y) : e(X,Y)} 1 :- n(X).", "1 {in(X,Y) : e(X,Y)} 1 :- n(Y).",
        "r(Y) :- in(0,Y).", "r(Y) :- r(X), in(X,Y).", ":- n(X), not r(X)."])


def hard(r):
    """A program that takes many conflicts, after which the solver forgets and shortens clauses. Small ones don't get there."""
    kind = r.randrange(4)
    if kind == 0:
        n = r.randint(5, 7)
        return f"1 {{in(P,1..{n})}} 1 :- P = 1..{n + 1}.\n:- in(P,H), in(Q,H), P < Q."
    if kind == 1:
        n = r.randint(25, 45)
        some = lambda: ", ".join(r.choice(["", "not "]) + f"x({i})" for i in r.sample(range(1, n + 1), 3))
        return "\n".join([f"{{x(1..{n})}}."] + [f":- {some()}." for _ in range(int(n * r.uniform(4.6, 5.2)))])
    if kind == 2:
        return graph(r) + "\n:- in(X,Y), X+1 < Y."
    weights = [r.randint(3, 30) for _ in range(r.randint(8, 12))]
    return "\n".join([f"{{t(1..{len(weights)})}}."] + [f"w({i},{it})." for i, it in enumerate(weights, 1)] + [
        f":- #sum{{W,I : t(I), w(I,W)}} < {sum(weights) // 2}.", "#minimize{W+I@1,I : t(I), w(I,W)}."])


def check_hard(job):
    """Whether the checker accepts our proof."""
    binary, checker, name, text, _ = job
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "p").write_text(text)
        try:
            code, out, error = run([binary, "0", "-q", "--proof", f"{folder}/c", f"{folder}/p"])
            if not Path(folder, "c").exists():
                return [("ours, hard", f"exit {code}", name, text, "", out + error)]
            Path(folder, "g").write_text(run([binary, "--text", f"{folder}/p"])[1])
            code, out, error = run([checker, f"{folder}/p", f"{folder}/g", f"{folder}/c"])
        except subprocess.TimeoutExpired:
            return [("ours, hard", "timeout", name, text, "", "")]
        return [("ours, hard", "accepted" if code == 0 else "refused", name, text, "", out + error)]


def emptied(r, text):
    """The program with constraints that leave no answer, and one that lacks the last of them."""
    before = text
    for _ in range(200):
        found = answer(text)
        if found == "error":
            return None, None
        if found is None:
            return text, before
        true, false = found
        lits = [it for it in sorted(true)] + [f"not {it}" for it in sorted(false)]
        if not lits:
            return None, None
        before = text
        text += "\n:- " + ", ".join(r.sample(lits, min(len(lits), r.randint(1, 3)))) + "."
    return None, None


def damaged(r, proof):
    """The proof with one change in what it says of sums, or after its atoms. As a rule, it is still readable."""
    lines = proof.split("\n")
    start = next(i for i, it in enumerate(lines) if it.startswith("groups ")) + 1
    hidden = [i for i, it in enumerate(lines) if it.startswith(("#item ", "#sum "))]
    after = [i for i in range(start, len(lines) - 1) if " " in lines[i] and not lines[i].startswith(("variables", "costs", "clauses"))]
    i = r.choice(hidden if hidden and r.random() < 0.2 else after)
    words = lines[i].split(" ")
    j = r.randrange(1, len(words))
    kind = r.randrange(4)
    if kind == 0 and words[j] != "0":
        words[j] = words[j][1:] if words[j].startswith("-") else "-" + words[j]
    elif kind == 1 and words[j] != "0":
        del words[j]
    elif kind == 2:
        words[0] = r.choice("mrfbclidou") if words[0].isalpha() and words[0] != "a" else words[0]
    else:
        words[j] = r.choice(lines[r.randrange(start, len(lines) - 1)].split(" ")[1:] or ["1"])
    lines[i] = " ".join(words)
    return "\n".join(lines)


def section(proof, title):
    """How many lines this part of the proof has."""
    return next(int(it.split(" ")[1]) for it in proof.split("\n") if it.startswith(f"{title} "))


def forged(r, proof):
    """The proof with other reasons for what it calls constraints."""
    head, rest = proof.split("\nclauses ")
    clauses, tail = rest.split("\nproof\n")
    lines = clauses.split("\n")
    count, sums = section(proof, "atoms"), section(proof, "sums")
    for i in range(1, len(lines)):
        if lines[i].startswith("f"):
            lines[i] = r.choice("mrbclo" + "iidd" * (sums > 0)) + lines[i][1:]
            if lines[i][0] in "id":
                lines[i] += f" 0 {r.randint(1, sums)} {r.randint(0, 4)}"
            if lines[i][0] == "l":
                lines[i] += " 0" + "".join(f" {it}" for it in range(1, count + 1) if r.random() < 0.5)
    return head + "\nclauses " + "\n".join(lines) + "\nproof\n" + tail


def relisted(r, proof):
    """The proof with another list of answers."""
    head, rest = proof.split("\nanswers ", 1)
    count, rest = rest.split("\n", 1)
    lines = rest.split("\n")
    answers, rest = lines[:int(count)], lines[int(count):]
    atoms = section(proof, "atoms")
    i, kind = r.randrange(len(answers)), r.randrange(5)
    if kind == 0:
        # Without the last answer, each clause that denies one has to name another, or give another reason.
        answers.pop()
        for j, line in enumerate(rest):
            if line.startswith("x ") and line.endswith(f" 0 {len(answers) + 1}"):
                plain = line.rsplit(" 0 ", 1)[0]
                rest[j] = r.choice([f"{plain} 0 {r.randint(0, len(answers))}", r.choice("mrfbco") + plain[1:],
                                    "l" + plain[1:] + " 0" + "".join(f" {it}" for it in range(1, atoms + 1) if r.random() < 0.5)])
    elif kind == 1:
        answers.append(answers[i] if r.random() < 0.5 else " ".join(["t"] + r.sample(answers[i].split(" ")[1:], len(answers[i].split(" ")) - 1)))
    elif kind == 2:
        answers.append(" ".join(["t"] + [str(it) for it in range(1, atoms + 1) if r.random() < 0.5]))
    else:
        had = answers[i].split(" ")[1:]
        flipped = str(r.randint(1, max(atoms, 1)))
        answers[i] = " ".join(["t"] + ([it for it in had if it != flipped] if flipped in had else had + [flipped]))
    return f"{head}\nanswers {len(answers)}\n" + "\n".join(answers + rest)


def check_list(binary, checker, name, text, r):
    text = "\n".join(it for it in text.split("\n") if not it.startswith("#show"))
    wanted = official(text)
    if wanted in ("error", "many") or not 0 < len(wanted) <= MOST:
        return []
    wanted = sorted(set(wanted))
    found = []
    with tempfile.TemporaryDirectory() as folder:
        def accepts(program, ground, proof, wanted):
            for file, content in (("p", program), ("g", ground), ("c", proof)):
                Path(folder, file).write_text(content)
            try:
                code, out, error = run([checker, "--answers", f"{folder}/p", f"{folder}/g", f"{folder}/c"])
            except subprocess.TimeoutExpired:
                return "timeout", ""
            if code == 0:
                lines = out.split("\n")
                got = sorted(tuple(sorted(split(lines[i + 1]))) for i, it in enumerate(lines) if it.startswith("Answer: "))
                return ("accepted" if got == wanted else "accepted with other answers"), out
            return {1: "refused", 2: "unreadable"}.get(code, "failed"), out + error

        Path(folder, "p").write_text(text)
        code, out, error = run([binary, "0", "-q", "--proof", f"{folder}/proof", f"{folder}/p"])
        if code != 30 or not Path(folder, "proof").exists():
            return [("list", f"exit {code}", name, text, "", out + error)]
        proof = Path(folder, "proof").read_text()
        ground = run([binary, "--text", f"{folder}/p"])[1]
        found.append(("list", *(lambda it: (it[0], name, text, proof, it[1]))(accepts(text, ground, proof, wanted))))
        for _ in range(5):
            changed = relisted(r, proof)
            result, why = accepts(text, ground, changed, wanted)
            found.append(("another list", result, name, text, changed, why))
        for _ in range(3):
            changed = damaged(r, proof)
            result, why = accepts(text, ground, changed, wanted)
            found.append(("list, damaged proof", result, name, text, changed, why))
        for _ in range(2):
            other = broken(r, text)
            its = official(other)
            its = its if its in ("error", "many") else sorted(set(its))
            if its in ("error", "many", wanted):
                continue
            result, why = accepts(other, run([binary, "--text"], other)[1], proof, its)
            found.append(("list, another program", result, name, other, proof, why))
    return found


def claims(out, text, truth):
    """Whether what the checker accepted is true of a program with costs, by official clingo."""
    lines = out.split("\n")
    got = sorted(tuple(sorted(split(lines[i + 1]))) for i, it in enumerate(lines) if it.startswith("Answer: "))
    first = lines[0]
    if "optimal" not in first:
        its = official("\n".join(it for it in text.split("\n") if not any(mark in it for mark in ("#minimi", "#maximi", ":~"))))
        return its != "error" and (got == its or is_repeated(its, got))
    costs, optima = truth
    said = [int(it.split("@")[0]) for it in first.split(" cost", 1)[1].split(" ") if "@" in it]
    same = [it for it in said if it] == [it for it in costs or [] if it]
    return same and (got == optima or is_repeated(optima, got) if "exactly" in first else len(got) == 1 and got[0] in optima)


def check_costs(binary, checker, name, text, r):
    text = "\n".join(it for it in text.split("\n") if not it.startswith("#show"))
    truth = official_optima(text)
    # If nothing in the ground program costs anything, then it has no optimum, but only answers.
    if truth in ("error", "many") or not truth[0] or len(truth[1]) > MOST:
        return []
    found = []
    with tempfile.TemporaryDirectory() as folder:
        def accepts(program, ground, proof, truth):
            for file, content in (("p", program), ("g", ground), ("c", proof)):
                Path(folder, file).write_text(content)
            try:
                code, out, error = run([checker, "--answers", f"{folder}/p", f"{folder}/g", f"{folder}/c"])
            except subprocess.TimeoutExpired:
                return "timeout", ""
            if code == 0:
                return ("accepted" if claims(out, program, truth) else "accepted, and it is wrong"), out
            return {1: "refused", 2: "unreadable"}.get(code, "failed"), out + error

        ground = run([binary, "--text"], text)[1]
        if ":~" not in ground:
            # Ours may see that a cost can't be paid where clingo gives 0 for it.
            return []
        for kind, words in (("optimum", []), ("optima", ["0", "--opt-mode=optN"])):
            Path(folder, "p").write_text(text)
            code, out, error = run([binary, *words, "-q", "--proof", f"{folder}/proof", f"{folder}/p"])
            if code != 30 or not Path(folder, "proof").exists():
                return found + [(kind, f"exit {code}", name, text, "", out + error)]
            proof = Path(folder, "proof").read_text()
            result, why = accepts(text, ground, proof, truth)
            found.append((kind, result, name, text, proof, why))
            for reason in "ouw":
                if f"\n{reason} " in proof:
                    found.append((f"proofs with reason {reason}", "seen", name, "", "", ""))
            if any(int(it.split(" ")[2]) > 2 for it in proof.split("\n") if it.startswith("u ")):
                found.append(("proofs that count above 2", "seen", name, "", "", ""))
            for _ in range(4):
                changed = relisted(r, proof)
                result, why = accepts(text, ground, changed, truth)
                found.append((f"{kind}, another list", result, name, text, changed, why))
            for changed in [re_goal(r, proof), damaged(r, proof), damaged(r, proof), forged(r, proof), forged(r, relisted(r, proof))]:
                result, why = accepts(text, ground, changed, truth)
                found.append((f"{kind}, changed proof", result, name, text, changed, why))
            for _ in range(5):
                other = broken(r, ground)
                its = official_optima(other) if has_costs(other) else "error"
                if its in ("error", "many", truth) or not its[1]:
                    continue
                result, why = accepts(other, run([binary, "--text"], other)[1], proof, its)
                found.append((f"{kind}, another program", result, name, other, proof, why))
    return found


def re_goal(r, proof):
    first, rest = proof.split("\n", 1)
    return f"goal {r.choice([it for it in ('all', 'optimum', 'optima') if it not in first.split(' ')])}\n{rest}"


def check(job):
    binary, checker, name, text, seed = job
    r = random.Random(seed)
    random.seed(seed)
    found = (check_costs if has_costs(text) else check_list)(binary, checker, name, text, r)
    text, before = emptied(r, text)
    if text is None:
        return found + [("program", "skipped", name, "", "", "")]
    with tempfile.TemporaryDirectory() as folder:
        def accepts(program, ground, proof):
            for file, content in (("p", program), ("g", ground), ("c", proof)):
                Path(folder, file).write_text(content)
            try:
                code, out, error = run([checker, f"{folder}/p", f"{folder}/g", f"{folder}/c"])
            except subprocess.TimeoutExpired:
                return "timeout", ""
            return {0: "accepted", 1: "refused", 2: "unreadable"}.get(code, "failed"), out + error

        Path(folder, "p").write_text(text)
        code, out, error = run([binary, "--proof", f"{folder}/proof", f"{folder}/p"])
        if code != 20 or not Path(folder, "proof").exists():
            return found + [("ours", f"exit {code}", name, text, "", out + error)]
        proof = Path(folder, "proof").read_text()
        ground = run([binary, "--text", f"{folder}/p"])[1]
        result, why = accepts(text, ground, proof)
        found.append(("ours", result, name, text, proof, why))
        for reason in {it[0] for it in proof.split("\nclauses ")[1].split("proof\n")[0].split("\n")[1:-1]}:
            found.append((f"proofs with reason {reason}", "seen", name, "", "", ""))

        # A program with an answer, and this proof.
        others = [before] + [broken(r, text) for _ in range(2)] + [broken(r, ground) for _ in range(3)]
        for other in others:
            if other == text or answer(other) in (None, "error"):
                continue
            code, its, _ = run([binary, "--text"], other)
            if code == 0:
                result, why = accepts(other, its, proof)
                found.append(("another program", result, name, other, proof, why))
        its = run([binary, "--text"], before)[1]
        if answer(before) not in (None, "error"):
            for _ in range(5):
                result, why = accepts(before, its, forged(r, proof))
                found.append(("forged proof", result, name, before, proof, why))
        for _ in range(6):
            result, why = accepts(text, ground, damaged(r, proof))
            found.append(("damaged proof", result, name, text, proof, why))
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
    kinds = [program, ground_program, counting, graph, aggregates, limits, costly, covering, weighty, extremes, circular, several, conditional, signed, headed, worded, selfless]
    jobs = []
    for i in range(args.random):
        seed = args.seed * 1_000_003 + i
        jobs.append((binary, checker, f"random {i}", kinds[i % len(kinds)](random.Random(seed)), seed))
    harder = [(binary, checker, f"hard {i}", hard(random.Random(args.seed * 1_000_003 + i)), 0) for i in range(args.random)]
    totals, wrong = Counter(), 0
    cases = CASES.strip().split("\n")
    for case in cases:
        wanted, text = case.split("|", 1)
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "p").write_text(text)
            code, _, error = run([binary, "0", "--proof", f"{folder}/c", f"{folder}/p"])
            Path(folder, "g").write_text(run([binary, "--text", f"{folder}/p"])[1])
            if code in (20, 30):
                code, out, error = run([checker, f"{folder}/p", f"{folder}/g", f"{folder}/c"])
                error += out
        if code != {"A": 0, "R": 1, "E": 65}[wanted]:
            wrong += 1
            print(f"--- case {text}: exit {code}: {error}")
    print(f"{len(cases)} cases tried")
    with cf.ProcessPoolExecutor(args.j) as pool:
        for found in itertools.chain(pool.map(check, jobs, chunksize=4), pool.map(check_hard, harder)):
            for kind, result, name, text, proof, why in found:
                totals[kind, result] += 1
                is_wrong = (kind in ("ours", "ours, hard", "list", "optimum", "optima") and result != "accepted" or kind in ("another program", "forged proof", "another list", "list, another program") and result == "accepted"
                            or result in ("failed", "timeout", "accepted with other answers", "accepted, and it is wrong"))
                wrong += is_wrong
                if is_wrong and totals[kind, result] <= args.show:
                    print(f"--- {name}, {kind}: {result}\n{text}\n- proof:\n{proof[:3000]}- {why}")
    for (kind, result), count in sorted(totals.items()):
        print(f"{kind}: {count} {result}")
    print(f"{wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
