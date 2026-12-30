#!/usr/bin/env python3
"""Compares clingo-rattle with official clingo (`pip install clingo`): every program has to get the same set of answers.
If answers have costs, these are the cheapest ones, and the least cost has to be the same too.

    compare.py BINARY [--random N] [--seed S] [-j JOBS]
"""
import argparse, concurrent.futures as cf, functools, os, pickle, random, re, signal, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


MOST = 1000  # A program with more answers than this is skipped, since a few choices can give millions.


# Without this, clingo 5.8.3 loses answers of some programs with disjunctions, such as `b;c. {c}:-not a. b;d:-not d.
# a:-d. c;d:-b. {d}:-not not b,a.` It still gives them if a constraint asks for them.
EXACT = "--eq=0"


def written_out(text):
    """The program with each choice that has bounds and conditions as a choice without bounds and constraints about how many
    of its atoms there are. Clingo 5.8.3 looks at the bounds before all that may follow from the choice's own atoms is
    there. So it finds no answer to `2 {a; b : a}.`, but it finds `a b` if this is written as `{a; b : a}. :- not a. :- not b.`
    """
    out = []
    # A rule may go on in the next line.
    whole = text if "%" in text else re.sub(r"(?<![.\]\n])\n(?=.)", " ", text)
    for line in whole.split("\n"):
        # (Lean writes `1 <= {..} <= 2`.)
        found = re.fullmatch(r"(?:(\d+) (?:<= )?)?\{([^{}]*:[^{}]*)\}(?: (= |<= |)(\w+))?( :- .*)?\.", line)
        if not found or ".." in found[2] or re.search(r"\([^)]*;", found[2]) or found[1] is None and found[4] is None:
            out.append(line)
            continue
        low, all, sign, high, body = found.groups()
        exact = sign == "= "
        count = "#count{" + "; ".join(
            f"{atom.strip()} : {atom.strip()}{',' if cond else ''}{cond}" for atom, _, cond in (it.partition(":") for it in all.split(";"))) + "}"
        # With only one element, clingo may take its variables for local ones of the body.
        out.append(f"{{{all}; written_out : #false}}{body or ''}.")
        bounds = [f"{high if exact else low} <= {count}"] * bool(exact or low) + [f"{count} <= {high}"] * bool(high)
        out.extend(f":- not {it}{', ' + body[4:] if body else ''}." for it in bounds)
    return "\n".join(out)


def limited(solve):
    """Runs this in a process of its own. If it takes too long, then it gives `many`. A program may have no end."""
    @functools.wraps(solve)
    def run(*args):
        out, into = os.pipe()
        child = os.fork()
        if child == 0:
            try:
                signal.signal(signal.SIGALRM, signal.SIG_DFL)
                signal.alarm(8)
                with os.fdopen(into, "wb") as file:
                    file.write(pickle.dumps(solve(*args)))
            finally:
                os._exit(0)
        os.close(into)
        with os.fdopen(out, "rb") as file:
            found = file.read()
        os.waitpid(child, 0)
        return pickle.loads(found) if found else "many"
    return run


@limited
def official(text, is_written_out=True):
    import clingo
    control = clingo.Control(["0", EXACT], logger=lambda *_: None)
    try:
        control.add("base", [], written_out(text) if is_written_out else text)
        control.ground([("base", [])])
    except RuntimeError as error:
        return "error"
    found = []
    with control.solve(yield_=True) as handle:
        for model in handle:
            found.append(tuple(sorted(str(it) for it in model.symbols(shown=True))))
            if len(found) > MOST:
                return "many"
    return sorted(found)


def has_costs(text):
    return any(it in text for it in ("#minimi", "#maximi", ":~"))


@limited
def official_optima(text, is_written_out=True):
    """The least cost, and all answers that have it."""
    import clingo
    control = clingo.Control(["0", EXACT, "--opt-mode=optN"], logger=lambda *_: None)
    try:
        control.add("base", [], written_out(text) if is_written_out else text)
        control.ground([("base", [])])
    except RuntimeError:
        return "error"
    found, costs = [], None
    with control.solve(yield_=True) as handle:
        for model in handle:
            # No answer has a cost if the ground program has none.
            if model.optimality_proven or not model.cost:
                costs = list(model.cost)
                found.append(tuple(sorted(str(it) for it in model.symbols(shown=True))))
                if len(found) > MOST:
                    return "many"
    return costs, sorted(found)


@limited
def official_costs(text, is_written_out=True):
    """All answers, each with what it costs at each priority where that isn't 0."""
    import clingo
    control = clingo.Control(["0", EXACT, "--opt-mode=enum"], logger=lambda *_: None)
    try:
        control.add("base", [], written_out(text) if is_written_out else text)
        control.ground([("base", [])])
    except RuntimeError:
        return "error"
    found = []
    with control.solve(yield_=True) as handle:
        for model in handle:
            costs = tuple((p, cost) for p, cost in zip(model.priority, model.cost) if cost)
            found.append((costs, *sorted(str(it) for it in model.symbols(shown=True))))
            if len(found) > MOST:
                return "many"
    return sorted(found)


def split(line):
    """Atoms are apart by spaces, which strings may have too."""
    out, now, quoted, escaped = [], "", False, False
    for c in line:
        if c == " " and not quoted:
            out.append(now)
            now = ""
            continue
        now += c
        if escaped:
            escaped = False
        elif c == "\\":
            escaped = True
        elif c == '"':
            quoted = not quoted
    return out + [now] if now else out


def ours(binary, text):
    run = subprocess.run([binary, "0"], input=text, capture_output=True, text=True, timeout=10)
    if run.returncode == 65:
        return "error"
    if run.returncode not in (20, 30):
        raise RuntimeError(f"exit {run.returncode}: {run.stderr}")
    lines, found = run.stdout.split("\n"), []
    for i, line in enumerate(lines):
        if line.startswith("Answer: "):
            found.append(tuple(sorted(split(lines[i + 1]))))
    return sorted(found)


def our_optima(binary, text):
    """What `--opt-mode=optN` finds, if finding only one gives the same cost."""
    results = []
    for words in (["0", "--opt-mode=optN"], []):
        run = subprocess.run([binary, *words], input=text, capture_output=True, text=True, timeout=10)
        if run.returncode == 65:
            return "error"
        if run.returncode not in (10, 20, 30):
            raise RuntimeError(f"exit {run.returncode}: {run.stderr}")
        lines, found = run.stdout.split("\n"), []
        for i, line in enumerate(lines):
            if line.startswith("Answer: "):
                costs = [int(it) for it in lines[i + 2].split(" ")[1:]] if lines[i + 2].startswith("Optimization: ") else []
                found.append((costs, tuple(sorted(split(lines[i + 1])))))
        results.append((run.returncode, lines, found))
    (_, lines, all), (code, _, one) = results
    count = [int(it.split(":")[1]) for it in lines if it.startswith("  Optimal    :")]
    if not count and all and all[-1][0]:
        # A single one isn't counted.
        count = [1]
    if count:
        # The answers before these are those of the search for the least cost.
        all = all[len(all) - count[0]:]
        if code != 30 or one[-1] not in all:
            raise RuntimeError(f"another optimum: {one[-1]}")
    costs = {tuple(it[0]) for it in all}
    if len(costs) > 1:
        raise RuntimeError(f"optimal answers of different costs: {costs}")
    return list(costs.pop()) if costs else None, sorted(it[1] for it in all)


def ground_program(r):
    """Rules with no variables, which make many loops."""
    atoms = [f"a{i}" for i in range(r.randint(2, 7))]
    def body(k):
        return [r.choice(["", "", "", "not ", "not ", "not not "]) + r.choice(atoms) for _ in range(r.randint(0, k))]
    out = []
    for _ in range(r.randint(2, 14)):
        kind, rest = r.random(), body(3)
        if kind < 0.62:
            head = r.choice(atoms)
        elif kind < 0.72:
            head, rest = "", rest or [r.choice(atoms)]
        elif kind < 0.86:
            head = "{" + ";".join(r.sample(atoms, r.randint(1, 2))) + "}"
        else:
            some = r.sample(atoms, r.randint(1, len(atoms)))
            low, high = r.randint(0, 3), r.randint(0, 4)
            head = r.choice([f"{low} {{{';'.join(some)}}} {high}", f"{{{';'.join(some)}}} {high}", f"{{{';'.join(some)}}} = {low}", f"{low} {{{';'.join(some)}}}"])
        out.append(head + (" :- " + ", ".join(rest) if rest else "") + ".")
    return "\n".join(out)


def program(r):
    """Rules with variables over a small domain."""
    out = [f"d(1..{r.randint(2, 3)})."]
    preds = ["p", "q", "r", "s"]
    for _ in range(r.randint(1, 3)):
        out.append(f"{r.choice(['e', 'e', 'p'])}({r.randint(0, 3)},{r.choice(['1..2', '(1;3)', str(r.randint(0, 3)), 'a'])}).")
    out.append("e(1,2).")
    def term():
        return r.choice(["X", "Y", "X", "Y", "X+1", "Y-1", "2*X", "X-Y", "1", "2", "|X-2|", "X/2", "Y\\2", "3-X", "(X,Y)", "f(Y)", "_", "-X", "-f(X)", "-a"])
    def atom(simple):
        a = [r.choice(["X", "Y", "1"]) if simple else term() for _ in range(2)]
        return f"{r.choice(preds)}({a[0]},{a[1]})"
    for _ in range(r.randint(2, 6)):
        body = [r.choice(["d(X), d(Y)", "e(X,Y)", "d(X), Y = X+1", "d(X), Y = 1..X", "e(X,Z), e(Z,Y)", "d(X), X = Y", "d(Y), Y-1 = X"])]
        for _ in range(r.randint(0, 2)):
            body.append(r.choice([atom(True), atom(False), "not " + atom(True), "not not " + atom(True).replace("_", "1"),
                                  f"X {r.choice(['<', '<=', '!=', '=', '>', '>='])} {r.choice(['Y', '2', 'Y+1', 'a', '1..2'])}", "1 <= X < Y"]))
        head = atom(True) if r.random() < 0.6 else atom(False).replace("_", "1")
        kind = r.random()
        if kind < 0.15:
            head = f"{{{head}}}"
        elif kind < 0.25:
            head = f"{r.choice(['', '1 '])}{{{head}; {atom(True)} : d(X), X > 1; {r.choice(preds)}(X,Z) : d(Z), not e(Z,2)}} {r.choice(['1', '2', 'X', ''])}"
        elif kind < 0.33:
            head = ""
        out.append(f"{head} :- {', '.join(body)}.")
    return "\n".join(out)


def aggregates(r):
    """Rules with aggregates, each about predicates from the rules before it."""
    n = r.randint(2, 3)
    out = [f"d(1..{n}).", f"w(1,{r.randint(-3, 5)}).", f"w({r.randint(1, 3)},{r.choice(['3', '-2', '0', 'a', '(4;5)'])})."]
    out.append(r.choice(["{p(X) : d(X)}.", "{p(1..3)}.", "p(1). {p(2)}.", "1 {p(X) : d(X)} 2.", "p(X) :- d(X)."]))
    out.append(r.choice(["{q(X,Y) : d(X), d(Y), X < Y}.", "{q(1,2)}. q(2,X) :- p(X).", "{q(X,X+1) : p(X)}."]))
    ones, twos = ["d", "p", "p"], ["w", "q", "q"]

    def lit(names):
        name = r.choice(ones + twos)
        some = r.sample(names, 2) if name in twos else [r.choice(names)]
        return f"{name}({','.join(some)})"

    def member(shared):
        own = ["A", "B"]
        conds = [lit(own + shared)]
        if r.random() < 0.6:
            conds.append(lit(own + shared))
        known = [it for it in own + shared if any(it in c for c in conds)] or ["1"]
        if r.random() < 0.3:
            conds.append(r.choice(["not ", "not not "]) + lit(known + ["1"]))
        if r.random() < 0.2:
            conds.append(f"{r.choice(known)} {r.choice(['<', '!=', '>='])} {r.choice(known + ['2'])}")
        r.shuffle(conds)
        terms = [r.choice(known + ["1", "2", "-1", known[0] + "+1", "-" + known[-1], "a"]) for _ in range(r.choice([1, 1, 2, 2, 3, 0]))]
        return f"{','.join(terms)} : {', '.join(conds)}"

    def total(shared):
        if r.random() < 0.12:
            return "{" + "; ".join(r.choice(["", "", "not "]) + it for it in
                                  [f"p({r.choice(shared + ['1', '2'])})", "q(1,2)", "p(A) : d(A)"][:r.randint(1, 3)]) + "}"
        return f"#{r.choice(['count', 'sum', 'sum', 'sum+', 'min', 'max'])}{{{'; '.join(member(shared) for _ in range(r.choice([1, 1, 2, 3])))}}}"

    rel = lambda: r.choice(["<", "<=", ">", ">=", "=", "!=", "<=", ">="])
    bound = lambda shared: r.choice([str(r.randint(-2, 5)), str(r.randint(0, 3)), str(r.randint(1, 2)), *shared, *shared, "(1;3)", "1..2", "a", "#inf"][:r.choice([3, 3, 9])])
    for i in range(r.randint(1, 4)):
        body, shared, values = [], [], []
        if r.random() < 0.5:
            body.append(r.choice(["d(X)", "p(X)", "q(X,Y), d(Y)", "w(X,Y)"]))
            shared = [it for it in "XY" if it in body[0]]
        for k in range(r.choice([1, 1, 1, 2])):
            kind = r.random()
            if kind < 0.4:
                value = "MN"[k]
                body.append(r.choice([f"{value} = {total(shared)}", f"{total(shared)} = {value}", f"{value}+1 = {total(shared)}",
                                      f"{value} = {total(shared)} {rel()} {bound(shared)}"]))
                values.append(value)
                if r.random() < 0.3:
                    shared = shared + [value]
            else:
                sign = r.choice(["", "", "", "not ", "not not "])
                body.append(sign + r.choice([f"{total(shared)} {rel()} {bound(shared)}", f"{bound(shared)} {rel()} {total(shared)}",
                                             f"{bound(shared)} {rel()} {total(shared)} {rel()} {bound(shared)}", f"{r.randint(0, 2)} {total(shared)}"]))
        if r.random() < 0.3:
            body.append(r.choice(["not ", ""]) + r.choice(["p(1)", "q(1,2)", "p(2)"]))
        r.shuffle(body)
        known, name = sorted(set(shared + values)) or ["1"], f"s{i}"
        kind = r.random()
        if kind < 0.2:
            out.append(f":- {', '.join(body)}.")
            continue
        some = r.choice(known)
        head = f"{name}({some})"
        if kind < 0.3:
            head = f"{{{head}}}"
        elif kind < 0.4:
            head = f"{r.choice(['1', '0', some])} {{{name}(A) : d(A)}} {r.choice(['1', '2', some, ''])}"
        out.append(f"{head} :- {', '.join(body)}.")
        ones.append(name)
    return "\n".join(out)


def costly(r):
    """Another program with costs."""
    make = r.choice([program, ground_program, aggregates])
    text = make(r)
    if make is ground_program:
        atoms = sorted({it for it in text.replace(".", " ").replace(",", " ").replace(";", " ").replace("{", " ").replace("}", " ").split() if it[0] == "a"})
        lit = lambda: r.choice(["", "", "not ", "not not "]) + r.choice(atoms)
        bodies = [lambda: (", ".join(lit() for _ in range(r.randint(0, 2))), ["1", "2"])]
    else:
        two = "q" if make is aggregates else r.choice("pqrs")
        one = "p" if make is aggregates else "d"
        bodies = [lambda: (f"{two}(X,Y)", ["X", "Y", "X-Y", "X*Y"]), lambda: (f"{one}(X), not {two}(X,X+1)", ["X", "2-X"]),
                  lambda: (f"{two}(X,Y), not not {two}(Y,X)", ["Y", "X"]), lambda: (f"{one}(X), {two}(X,_)", ["X"]),
                  lambda: ("d(X), e(X,Y)" if make is program else "w(X,Y)", ["Y", "Y", "X"])]
    out = [text]
    for _ in range(r.randint(1, 3)):
        def cost():
            body, terms = r.choice(bodies)()
            weight = r.choice(terms + ["1", "2", "3", "-1", "-2", "0", "7", "1000"] + ["a", "(1;2)", "1..2", "1/0"] * (r.random() < 0.2))
            level = r.choice(["", "", "@1", "@2", "@-1", f"@{terms[0]}", "@(1;2)", "@a"][:r.choice([3, 5, 8])])
            rest = "".join(f",{r.choice(terms + ['a', 'f(1)', '(1,2)'])}" for _ in range(r.choice([0, 0, 1, 1, 2])))
            return body, f"{weight}{level}{rest}"
        if r.random() < 0.4:
            body, tuple = cost()
            if r.random() < 0.3:
                body = ", ".join(it for it in [body, f"{r.choice(['', 'not '])}{r.randint(0, 2)} #count{{A,B : {'d(A), d(B), ' + two + '(A,B)' if make is not ground_program else atoms[0] + ', A = 1..2, B = A'}}}"] if it)
            out.append(f":~ {body}. [{tuple}]")
        else:
            parts = [cost() for _ in range(r.randint(1, 3))]
            out.append(f"#{r.choice(['minimize', 'minimize', 'maximize'])}{{{'; '.join(it[1] + (' : ' + it[0] if it[0] else '') for it in parts)}}}.")
    return "\n".join(out)


def extremes(r):
    """`#min` and `#max` of all kinds of terms."""
    terms = ["-3", "0", "1", "2", "7", "a", "b", "-a", '"a"', '"B"', "f(1)", "f(a)", "g(0)", "-f(1)", "f(1,2)", "(1,2)", "(2,)", "()", "#inf", "#sup"]
    if r.random() < 0.5:
        terms = terms[:5]
    some = r.sample(terms, r.randint(2, 5))
    out = [f"i({k},{it})." for k, it in enumerate(some)]
    out.append(r.choice(["{in(K) : i(K,_)}.", "{in(K) : i(K,_)}.", "1 {in(K) : i(K,_)} 2.", "in(0). {in(K) : i(K,_)}."]))
    out.append("{on}.")
    members = ["X : in(K), i(K,X)", "X : in(K), i(K,X)", "X,K : in(K), i(K,X)", "X : not in(K), i(K,X)", "X : i(K,X), in(K), on", "K : in(K)",
               "X : i(K,X), in(K), not on", f"{r.choice(terms)} : on", r.choice(terms), ": on", "X+1 : i(K,X), in(K)", "X : i(_,X)", "-K,X : in(K), i(K,X)"]
    total = lambda: f"#{r.choice(['min', 'max'])}{{{'; '.join(r.sample(members, r.choice([1, 1, 2])))}}}"
    rel = lambda: r.choice(["<", "<=", ">", ">=", "=", "!="])
    bound = lambda: r.choice(some + some + terms)
    for i in range(r.randint(1, 4)):
        kind, sign = r.random(), r.choice(["", "", "", "not ", "not not "])
        if kind < 0.35:
            out.append(f"m({i},V) :- V = {total()}.")
            if r.random() < 0.4:
                out.append(f":- m({i},V), V {rel()} {bound()}.")
        elif kind < 0.45:
            out.append(f"m({i},K,V) :- i(K,_), V = #{r.choice(['min', 'max'])}{{X : in(L), i(L,X), L {r.choice(['!=', '<', '>='])} K}}.")
        elif kind < 0.6:
            out.append(f"h({i}) :- {sign}{bound()} {rel()} {total()} {rel()} {bound()}.")
        elif kind < 0.8:
            out.append(f"h({i}) :- {sign}{total()} {rel()} {bound()}.")
        elif kind < 0.9:
            out.append(f":- {sign}{total()} {rel()} {bound()}.")
        else:
            out.append(f":- i(K,X), not in(K), {sign}{total()} {rel()} X.")
    if r.random() < 0.3:
        out.append(r.choice([":~ V = #max{X : in(K), i(K,X)}. [V]", "#minimize{1,K : in(K)}.", ":~ V = #min{K : in(K)}. [-V,V]", f":~ {total()} {rel()} {bound()}. [1@2]"]))
    return "\n".join(out)


def circular(r):
    """Aggregates that depend on the heads of their own rules."""
    signs, rels = ["", "", "", "", "not ", "not not "], ["<", "<=", ">", ">=", "="]
    if r.random() < 0.5:
        atoms = "abcdef"[:r.randint(2, 6)]
        lit = lambda: r.choice(["", "", "", "", "not ", "not not "]) + r.choice(atoms)
        out = []
        for _ in range(r.randint(2, 6)):
            body = [lit() for _ in range(r.choice([0, 0, 1]))]
            if r.random() < 0.8:
                fold, sign = r.choice(["count", "count", "sum", "sum+", "min", "max"]), r.choice(signs)
                low = -2 if fold != "sum" or sign else 0
                members = [f"{r.randint(low, 3)}{r.choice(['', ',0', f',{i}', f',{i}'])} : {', '.join(lit() for _ in range(r.choice([1, 1, 1, 2])))}" for i in range(r.randint(1, 4))]
                rel = r.choice(rels + ["!="] if sign else rels)
                guard = f" {rel} {r.randint(-1, 4)}" if r.random() < 0.8 else f" {r.choice(['<', '<='])} {r.randint(1, 4)}"
                left = f"{r.randint(-1, 2)} {r.choice(['<', '<='])} " if guard[1] == "<" and r.random() < 0.4 else ""
                body.append(f"{sign}{left}#{fold}{{{'; '.join(members)}}}{guard}")
            head = r.choice(atoms)
            out.append((r.choice([head] * 4 + [f"{{{head}}}"]) if r.random() < 0.95 else "") + (f" :- {', '.join(body)}" if body else "") + ".")
        return "\n".join(it for it in out if it != ".")
    n = r.randint(2, 4)
    out = [f"n(1..{n})."]
    out += [f"e({a},{b},{r.randint(1, 4)})." for a in range(1, n + 1) for b in range(1, n + 1) if r.random() < 0.5]
    out.append(r.choice(["{s(X) : n(X)}.", "{s(X) : n(X)} 1.", "s(1).", "s(1). {s(X) : n(X)} 2."]))
    k = r.randint(1, 5)
    out.append(r.choice([
        f"p(X) :- s(X).\np(Y) :- n(Y), #sum+{{W,X : p(X), e(X,Y,W)}} >= {k}.",
        f"p(X) :- s(X).\np(Y) :- n(Y), #sum{{W,X : p(X), e(X,Y,W)}} > {k}.",
        f"p(X) :- s(X).\np(Y) :- n(Y), {r.choice(signs)}#count{{X : p(X), e(X,Y,_)}} {r.choice(rels)} {k % 3}.",
        f"p(X) :- s(X).\n{{p(Y)}} :- n(Y), #count{{X : p(X), X != Y}} {r.choice(rels)} {k % 3}.",
        f"c(X,Z) :- n(X), n(Z), #sum{{W,Y : c(X,Y), e(Y,Z,W); W,X : e(X,Z,W), s(X)}} > {k}.",
        f"p(X) :- s(X).\np(N+1) :- N = #count{{X : p(X)}}, N < {n}.",
        f"p(X) :- s(X).\np(N) :- N = #{r.choice(['sum+', 'sum', 'max', 'min', 'count'])}{{X : p(X)}}, n(N).",
        f"d(X,0) :- s(X).\nd(Y,D) :- n(Y), D = #min{{C+1 : d(X,C), e(X,Y,_)}}, D < {n}.",
        f"d(X,1) :- s(X).\nq(Y) :- n(Y), #max{{D,X : d(X,D), e(X,Y,_)}} >= 1.\nd(X,2) :- q(X).",
        f"in(X) :- n(X), {r.choice(signs)}#count{{Y : out(Y), e(X,Y,_)}} {r.choice(rels)} {k % 3}.\nout(X) :- n(X), not in(X).",
        f"p(X) :- s(X).\np(X) :- q(X), 1 <= #count{{Y : p(Y), Y < X; 0 : s(Y)}} {r.choice(['', '<= 2'])}.\nq(X) :- n(X), #count{{Y : q(Y); Y : p(Y)}} >= {k % 3}.",
    ]))
    if r.random() < 0.3:
        out.append(r.choice([":- not p(1).", ":- p(2).", "{p(2)}.", f":- #count{{X : p(X)}} < {k % 3}.", ":~ p(X). [X,X]", "#maximize{1,X : p(X)}."]))
    return "\n".join(out)


def selfless(r):
    """Atoms that may be chosen only if they are false, in loops with each other and with disjunctions. The clause for such a
    loop has the same literal as its first and as a support, which once lost answers. The rules are changed ones of a program
    that did."""
    rules = ["{a} :- not a.", "{d} :- not d.", "d :- g.", "d :- a.", "g :- e.", "g :- d.", "a :- a, g.", "e ; j ; f."]
    atoms = "abdefgj"
    lit = lambda: r.choice(["", "", "", "not ", "not not "]) + r.choice(atoms)
    for _ in range(r.randint(0, 5)):
        kind, it = r.random(), r.choice(atoms)
        if kind < 0.25:
            rules.pop(r.randrange(len(rules)))
        elif kind < 0.5:
            rules.append(f"{{{it}}} :- not {it}{r.choice(['', '', ', ' + lit()])}.")
        elif kind < 0.75:
            rules.append(f"{it} :- {r.choice(atoms)}{r.choice(['', ', ' + lit()])}.")
        elif kind < 0.9:
            rules.append(f"{it} ; {r.choice(atoms)}{r.choice(['', ' :- ' + lit()])}.")
        else:
            rules.append(f":- {lit()}, {lit()}.")
    if r.random() < 0.3:
        rules += [f":~ {it}. [{r.randint(1, 3)},{it}]" for it in r.sample(atoms, 3)]
    r.shuffle(rules)
    return " ".join(rules)


def several(r):
    """Rules with several heads. Many of them are in loops with each other, so that `not` can't take the place of `;`."""
    signs = ["", "", "", "", "not ", "not not "]
    if r.random() < 0.7:
        atoms = "abcdefg"[:r.randint(2, 7)]
        most = r.choice([1, 2, 3])
        lit = lambda: r.choice(signs) + r.choice(atoms)
        out = []
        for _ in range(r.randint(2, 9)):
            body = [lit() for _ in range(r.randint(0, most))]
            kind = r.random()
            if kind < 0.45:
                head = r.choice([";", ";", " | ", ", "]).join(r.sample(atoms, r.randint(2, min(4, len(atoms)))))
            elif kind < 0.85:
                head = r.choice(atoms)
            elif kind < 0.93:
                head = f"{{{r.choice(atoms)}}}"
            else:
                head, body = "", body or [lit()]
            if r.random() < 0.12:
                members = [f"{r.randint(1, 3)}{r.choice(['', f',{i}'])} : {lit()}" for i in range(r.randint(1, 3))]
                body.append(f"{r.choice(signs)}#{r.choice(['count', 'sum+', 'max'])}{{{'; '.join(members)}}} {r.choice(['>=', '<', '='])} {r.randint(0, 4)}")
            out.append(head + (f" :- {', '.join(body)}" if body else "") + ".")
        if r.random() < 0.15:
            out.append(f":~ {lit()}. [{r.randint(1, 3)}@{r.randint(0, 1)}]")
        return "\n".join(out)
    n = r.randint(2, 3)
    edges = [f"e({a},{b})." for a in range(1, n + 1) for b in range(1, n + 1) if r.random() < 0.5]
    out = [f"n(1..{n}).", *edges, r.choice(["{s(X) : n(X)}.", "s(1).", "s(X); t(X) :- n(X), X > 1."])]
    out += r.sample([
        "r(X) ; g(X) :- n(X).", "r(X) ; g(X) ; b(X) :- n(X).", "c(X,1) | c(X,2) :- n(X), not s(X).", "c(X,C) : n(C) :- s(X).", "c(X,C) : n(C), C != X; w :- n(X).",
        ":- e(X,Y), r(X), r(Y).", "w :- e(X,Y), r(X), r(Y), X != Y.", "r(X) :- w, n(X).\ng(X) :- w, n(X).", "r(Y) ; g(X) :- e(X,Y), r(X).", "g(X) :- r(X), s(X).",
        "r(X) :- g(X), e(X,X).", "w ; r(X) : e(X,_) :- g(1).", ":- not w.", "w :- c(X,X).", "c(X,X) :- w, n(X).", "r(X) ; w :- #count{Y : g(Y)} > 1, n(X).",
        "g(Y) ; s(Y) :- n(Y), #count{X : r(X), e(X,Y)} >= 1.", ":~ r(X). [X]", "r(X) : n(X), e(X,X)."], r.randint(2, 6))
    return "\n".join(out)


def conditional(r, is_wild=False):
    """Conditional literals in bodies. A positive atom in a condition is of a lower layer than the rule's head, unless this
    is wild, since ours refuses conditions that depend on it."""
    signs = ["", "", "", "", "", "not ", "not not "]
    low, high = "abc"[:r.randint(1, 3)], "uvwxy"[:r.randint(1, 5)]
    if r.random() < 0.6:
        out = []
        for _ in range(r.randint(2, 8)):
            is_low = r.random() < 0.3
            under = "" if is_low else low
            own = low if is_low else high
            every = low if is_low else low + high
            lit = lambda: r.choice(signs) + r.choice(every)
            asked = lambda: r.choice(every if is_wild else under) if (under or is_wild) and r.random() < 0.7 else r.choice(["not ", "not not "]) + r.choice(every)
            body, wishes = [lit() for _ in range(r.choice([0, 0, 1, 1, 2]))], []
            for _ in range(r.choice([0, 1, 1, 2])):
                first = lit() if r.random() < 0.9 else r.choice(["#false", "#true", "1 < 2"])
                wishes.append(f"{first} : {', '.join(asked() for _ in range(r.choice([0, 1, 1, 1, 2, 3])))}")
            if r.random() < 0.08:
                body.append(f"{r.choice(['', 'not '])}#count{{1 : {lit()}; 2 : {lit()}}} {r.choice(['>=', '<'])} {r.randint(1, 2)}")
            kind = r.random()
            if kind < 0.6:
                head = r.choice(own)
            elif kind < 0.8:
                head = f"{{{r.choice(own)}}}"
            elif kind < 0.92 and len(own) > 1:
                head = "; ".join(r.sample(own, 2))
            elif kind < 0.96 and (body or wishes):
                head = ""
            else:
                head = r.choice(own)
            # After a condition, only `;` ends it.
            parts = body + wishes
            r.shuffle(parts)
            text = "".join(it + ("" if i + 1 == len(parts) else "; " if ":" in it and "#count" not in it else r.choice([", ", "; "])) for i, it in enumerate(parts))
            out.append(head + (f" :- {text}" if text else "") + ".")
        if r.random() < 0.1:
            out.append(f":~ {r.choice(high)} : {r.choice(low)}. [{r.randint(1, 3)}@{r.randint(0, 1)}]")
        return "\n".join(out)
    n = r.randint(2, 3)
    edges = [f"e({a},{b})." for a in range(1, n + 1) for b in range(1, n + 1) if r.random() < 0.5]
    out = [f"n(1..{n}).", *edges, r.choice(["{s(X) : n(X)}.", "s(1). {s(2)}.", "s(X); t(X) :- n(X), X > 1."])]
    return "\n".join(out + r.sample([
        "p(X) :- n(X); p(Y) : e(X,Y).", "p(X) :- n(X); p(Y) : e(X,Y); s(X).", "p(X) :- n(X); not p(Y) : e(X,Y), s(Y).", "{p(X)} :- n(X); s(Y) : e(Y,X).",
        "p(X) :- n(X), p(Y) : e(X,Y), s(Y).", "all :- s(X) : n(X).", "all :- s(X) : n(X), not t(X).", "g(X) :- n(X); s(Y;Y+1) : e(X,Y).", "g(X) :- n(X); s(1..Y) : e(X,Y), Y > 1.",
        "g(X) :- n(X); s(Y) : e(X,Y), n(X;Y).", "g(X) :- n(X); X < Y : s(Y).", "g(X) :- n(X); #false : s(Y), Y > X.", ":- s(X) : n(X); not all.", "q(X) ; g(X) :- n(X); s(Y) : e(X,Y).",
        ":~ s(X) : n(X), X > 1. [2]", ":~ n(X); s(Y) : e(X,Y). [1,X]", "d(X,0) :- s(X).\nd(X,T) :- n(X), n(T); d(Y,T-1) : e(X,Y).", "d(X,1) :- s(X).\nd(X,T+1) :- n(X), T=1..2; d(Y,T) : e(Y,X); not s(Y) : d(Y,T).",
        "g(X) :- n(X), #count{Y : s(Y)} > 1; s(Y) : e(X,Y).", "all :- not not s(X) : t(X); s(1).", "p(X) :- g(X).", "g(X) :- q(X), p(X).", "all :- p(X) : s(X), e(X,_).", "s(X) :- n(X), not n(X) : n(X)."],
        r.randint(2, 5)))


def weighty(r):
    """Sums of numbers that differ so much that the search works them out itself, without rules for them."""
    is_large = r.random() < 0.6
    n = r.randint(11, 13) if is_large else r.randint(7, 9)
    low = r.choice([1, 1, -90])
    weights = [r.randint(low, 900) for _ in range(n)]
    out = [*(f"i({k + 1},{it})." for k, it in enumerate(weights)), "{in(X) : i(X,_)}."]
    if r.random() < 0.4:
        out.append(r.choice(["{on(X) : i(X,_)} 2.", "on(X) :- in(X), not in(X+1).", "on(X) :- in(X+1).\non(X) :- in(X+2)."]))
    else:
        out.append(f"on({r.randint(1, n)}).")
    members = ["W,X : in(X), i(X,W)", "W,X : in(X), i(X,W)", "W,X : not in(X), i(X,W)", "W : in(X), i(X,W)", "-W,X : on(X), i(X,W)",
               "W,X : in(X), not on(X), i(X,W)", "W,X : in(X), i(X,W); W,X : on(X), i(X,W)", "W,X : in(X), i(X,W); 77,a : on(1)",
               "2*W,X : in(X), i(X,W), X > 2", "W*Y,X : in(X), on(Y), i(X,W), Y < 3"]
    total = lambda: f"#{r.choice(['sum', 'sum', 'sum', 'sum+'])}{{{r.choice(members)}}}"
    rel = lambda: r.choice(["<", "<=", ">", ">=", "=", "!="])
    bound = lambda: r.randint(-60 if low < 0 else 100, 400 * n)
    for i in range(r.randint(1, 3)):
        kind = r.random()
        if kind < 0.5:
            out.append(f":- {r.choice(['', 'not '])}{total()} {rel()} {bound()}.")
        elif kind < 0.8:
            out.append(f"h({i}) :- {r.choice(['', 'not '])}{total()} {rel()} {bound()}.\n:- {r.choice(['', 'not '])}h({i}), in({r.randint(1, n)}).")
        else:
            out.append(f":- {bound()} {r.choice(['<', '<='])} {total()} {r.choice(['<', '<='])} {bound()}.")
    if is_large and r.random() < 0.5:
        # Few of the thousands of sets come to the same.
        some = sum(r.sample(weights, n // 2)) + r.choice([0, 0, 1])
        out.append(f":- #sum{{W,X : in(X), i(X,W)}} != {some}.")
    elif is_large or r.random() < 0.5:
        out.append(r.choice(["#maximize{W,X : in(X), i(X,W)}.", "#minimize{1,X : in(X)}.", "#maximize{X,X : in(X); 3,a : on(2)}."]))
    return "\n".join(out)


def covering(r):
    """A program whose costs can't all be avoided: many small sets of atoms each need one or more, or can't have all."""
    n = r.randint(4, 9)
    atoms = [f"a({i})" for i in range(1, n + 1)]
    out = [f"{{a(1..{n})}}."]
    for _ in range(r.randint(n // 2, 2 * n)):
        some = r.sample(atoms, r.randint(2, min(5, n)))
        kind = r.random()
        if kind < 0.6:
            out.append(":- " + ", ".join(f"not {it}" for it in some) + ".")
        elif kind < 0.75:
            out.append(":- " + ", ".join(r.choice(["", "not "]) + it for it in some) + ".")
        elif kind < 0.9:
            out.append(f":- {{{'; '.join(some)}}} {r.randint(0, len(some) - 1)}.")
        else:
            out.append(f"{some[0]} :- {', '.join(some[1:])}.")
    levels = r.choice([[0], [0], [1, 2]])
    weights = r.choice([[1], [1], [1, 2, 3], [1, 5, 7, 30], [1, 2, -1, -3]])
    for level in levels:
        paid = [f"{r.choice(weights)}@{level},{i} : {r.choice(['', '', '', 'not '])}{it}" for i, it in enumerate(atoms) if r.random() < 0.9]
        if paid:
            out.append(f"#{r.choice(['minimize', 'minimize', 'minimize', 'maximize'])}{{{'; '.join(paid)}}}.")
    return "\n".join(out)


def signed(r):
    """A program of another kind with `-` before some of its names."""
    text = r.choice([program, ground_program, aggregates, costly, extremes, circular, several, conditional])(r)
    share = r.choice([0.1, 0.3, 0.5])

    def sign(it):
        if it[2] == "not" or r.random() > share:
            return it[0]
        # `:-` is something else than `: -`.
        return it[1] + (" -" if it[1] == ":" else "-") + it[2]

    # Not in what a directive names, nor after another `-`.
    lines = re.split(r"(#(?:show|const)[^.]*\.)", text)
    for i in range(0, len(lines), 2):
        lines[i] = re.sub(r"(^|[^\w#'\"/-])([a-z]\w*)(?![\w'\"])", sign, lines[i], flags=re.M)
    return "".join(lines)


def headed(r, is_wild=False):
    """Heads with conditions that aren't settled by facts. In a disjunction, a positive atom in a condition is of a lower
    layer than the heads, unless this is wild, since ours refuses conditions that depend on them."""
    low, high = "abc"[:r.randint(1, 3)], "uvwxy"[:r.randint(1, 5)]
    if r.random() < 0.65:
        out = ["{" + "; ".join(low) + "}."] if r.random() < 0.6 else []
        for _ in range(r.randint(2, 7)):
            is_low, kind = r.random() < 0.25, r.random()
            own = low if is_low else high
            every = low if is_low else low + high
            lit = lambda: r.choice(["", "", "", "not ", "not not "]) + r.choice(every)
            under = every if is_wild and kind < 0.35 else "" if is_low else low
            lower = lambda: r.choice(under) if under and r.random() < 0.7 else r.choice(["not ", "not not "]) + r.choice(every)
            conds = lambda one: "" if r.random() < 0.35 else " : " + ", ".join(one() for _ in range(r.choice([1, 1, 1, 2])))
            body = [lit() for _ in range(r.choice([0, 0, 1, 1, 2]))]
            if r.random() < 0.08:
                body.append(f"{r.choice(['', 'not '])}#count{{1 : {lit()}; 2 : {lit()}}} {r.choice(['>=', '<'])} {r.randint(1, 2)}")
            if r.random() < 0.05:
                body.append(f"{lit()} : {lower()}")
            if kind < 0.35:
                head = "; ".join(r.choice(own) + conds(lower) for _ in range(r.choice([1, 2, 2, 3])))
                # Without a condition, `a.` and `a :- b.` are what other generators have.
            elif kind < 0.7:
                least = r.choice(["", "1 ", "1 ", "2 "])
                all = "; ".join(r.choice(own) + conds(lit) for _ in range(r.choice([1, 2, 2, 3, 4])))
                head = least + "{" + all + "}" + r.choice(["", " 1", " 1", " 2", " = 1", " 0"])
                if head[0] != "{" and " = " in head:
                    head = head[2:]
            elif kind < 0.95 or not body:
                head = r.choice(own)
            else:
                head = ""
            out.append(head + (f" :- {', '.join(body)}" if body else "") + ".")
        if r.random() < 0.1:
            out.append(f":~ {r.choice(high)}. [{r.randint(1, 3)}@{r.randint(0, 1)}]")
        return "\n".join(out)
    n = r.randint(2, 3)
    edges = [f"e({a},{b})." for a in range(1, n + 1) for b in range(1, n + 1) if r.random() < 0.5]
    out = [f"n(1..{n}).", *edges, r.choice(["{s(X) : n(X)}.", "s(1). {s(2)}.", "s(X); t(X) :- n(X), X > 1."])]
    return "\n".join(out + r.sample([
        "p(Y) : s(Y).", "p(X); q(X) : s(X) :- n(X).", "p(Y) : e(X,Y), s(Y) :- s(X).", "p(X) : s(X); q(Y) : not s(Y), n(Y) :- n(X).", "q(Y) : n(Y), not p(Y) :- s(_).",
        "1 {p(Y) : e(X,Y), s(Y)} 1 :- n(X).", "{p(Y) : s(Y); q(Y) : t(Y)} = 1.", "{p(Y) : s(Y)} X :- n(X), X < 2.", "1 {q(X) : p(X); q(X+1) : s(X)} 2.", "{p(X) : not s(X), n(X); g : s(_)} 1.",
        "1 {r(X); r(Y) : r(X), e(X,Y)} 2 :- s(X).", "1 {r(X+1) : r(X), X < 3; r(1)} 2.", "{r(X+1) : r(X), X < 3; r(1)} = 2.", "g; q(X) : s(X), not not p(X) :- not all.", "all; g : s(X), t(X).", "r(X); all : s(Y), Y > X :- n(X).",
        "1 {r(X) : n(X), not r(X-1)} 1.", "p(X) :- q(X).", "q(X) :- r(X), s(X).", "all :- p(X) : s(X).", ":- 2 <= #count{X : p(X); X : q(X)}.", ":~ p(X). [1,X]", "p(X+1) : s(X) :- g.", "{q(Y) : n(Y)} :- #count{Y : s(Y)} = 1.", "{q(Y) : n(Y); g} :- p(Y) : s(Y).",
        "q(Y) : n(Y) :- 1 <= #count{Y : s(Y), p(Y)}."],
        r.randint(2, 5)))


def worded(r, is_wild=False):
    """What the parsers write in other words: heads with `not`, comparisons, any bounds, sums, intervals or pools."""
    rel = lambda: r.choice(["<", ">", "!=", "<=", ">=", "=", ""])
    n = r.randint(2, 3)
    out = [f"n(1..{n}).", r.choice(["{s(X) : n(X)}.", "{s(1..2)}.", "{s(1;3)}.", "{s(2)}. s(1)."]), r.choice(["{g}.", "{g}. {h}.", "g.", "{h}. g ; not h."])]

    def bounded(inside, most):
        kind, k = r.random(), lambda: r.choice([*range(most + 1), *range(most + 1), "x", "#inf", "#sup", "0+1"])
        left, right = f"{k()} {rel()} " if kind < 0.6 else "", f" {rel()} {k()}" if kind > 0.35 else ""
        return left + inside + right

    def head():
        kind = r.random()
        if kind < 0.3:
            own = r.choice(["p(1..3)", "p(1;2)", "p(1;2); g : h", "p(1;3); q(2..3)", "p(X) : s(X)", "p(1;2) : s(1); q(1) : not s(1)", "p(X+1) : n(X)", "q(X) : n(X); q(1..2)"])
            return bounded("{" + own + "}", 3)
        if kind < 0.5:
            own = r.choice(["X : p(X) : n(X)", "X : p(X) : s(X); 2,a : g", "X-2 : p(X) : n(X)", "1 : p(1..2); 2 : q(1) : g, not h", ": p(1)", "X,Y : p(X) : n(X), n(Y), X <= Y", "1 : g; 1 : w; 3 : q(3)", "g : g; 2 : w", "X : p(X) : X = (1;a;2)"])
            # In a head, clingo takes `#sum+` for `#sum`.
            fold = r.choice(["count", "sum", "min", "max"] + ["sum+"] * ("-" not in own))
            return bounded(f"#{fold}{{{own}}}", 4)
        parts = ["p(1..2)", "p(1;2)", "q(1)", "q(X) : n(X)", "p(1..2) : h", "p(1;3) : not h", "p((1;2)+1)", "q(2..1)", "not g", "not not h", "not s(1)", "not s(1..2)", "not not s(1;2)", "1 < 2", "2 < 1", "not 1 < 2 < 3", "#false", "#true", "t"]
        return r.choice(["; ", "; ", " | "]).join(r.choice(parts) for _ in range(r.choice([1, 2, 2, 3])))

    def body():
        lits = ["g", "h", "not g", "not not h", "s(1)", "not s(2)", "not 1 < 2 < 3", "not 1 < 1 != 2", "not not 1 <= 2 <= 3", "p(1)", "not p(2)", "1 <= {p(1..2); g}", "{q(1;2) : s(1); not p(1..2)} != 2", "not {not not s(1;2)} = 1"]
        return ", ".join(r.sample(lits, r.choice([0, 1, 1, 2])))

    for _ in range(r.randint(1, 3)):
        it = body()
        if "p(" in it or "q(" in it:
            out.append(f"{r.choice(['t', 'u'])} :- {it}.")
        else:
            out.append(re.sub(r"\bt\b", "t", head()) + (f" :- {it}" if it else "") + ".")
    more = [
        "p(X) : h ; u :- s(X), not 1 < X < 3.", "X < 3 :- p(X).", "1 < X < 3 :- p(X), g.", "not p(X) :- s(X), h.", "not not p(X) ; X != 1 :- s(X).", "p(1..X) ; q(X) :- s(X).", "p(X;X+1) ; u :- s(X), X != 2.",
        "p(X;Y) : h ; q(X;Y) :- s(X), n(Y), X < Y.", "X { r(X,Y) : n(Y) } < 3 :- s(X).", "{r(X,1..2)} != 1 :- s(X).", "X < #sum{Y : r(X,Y) : n(Y)} < 4 :- s(X).", "#max{Y : r(X,Y) : n(Y); 0 : g} = X :- s(X).",
        ":- not {p(1..2)} >= 1, g.", ":- {not p(1;2) : g; h} > 1.", ":- 1 #sum{X : p(X); 1 : g} 1, not 1 < 2 < 1.",
        "#external p(X) : n(X).", "#external w : g. [false]", "#program base.", "#program more. q(1..3). {w}. #program base.", "#program base. u :- w. #program x(a,b). u.", "#defined w/0.", "#defined -w/2.",
        "#project p/1.", "#project g : h, s(X).", "#heuristic g : h. [1,true]", "#heuristic s(X) : n(X). [X@2,sign]",
        "#show p/1.", "#show X : p(X).", "#show f(X,Y) : p(X), not q(Y), n(Y).", "#show.", "#show t : g.", "#show s(S) : S = #sum{X : p(X)}.", "#show -X : s(X), 1 < {p(1;2)}.", "#show (g,1) : g; not h : s(X).", "#show s(X+1) : s(X).",
        "p(X) ; not q(X) :- n(X).", ":~ p(X), not 1 < X < 3. [X]", ":~ {p(1..3)} = 2. [1@2]"]
    out += r.sample(more, r.randint(0, 3))
    if r.random() < 0.15:
        out.insert(0, "#const x = 2.")
    return "\n".join(out)


def is_repeated(wanted, got):
    """Whether these are the same answers, except that clingo gives some of a program with disjunctions several times."""
    return "error" not in (wanted, got) and len(set(got)) == len(got) and set(wanted) == set(got)


def bare(text):
    """The program without `#show`, which may make answers look the same."""
    return re.sub(r"#show[^.]*\.", "", text)


def check(job):
    binary, name, text = job
    if has_costs(text):
        return check_optima(job)
    try:
        wanted = official(text)
        if wanted == "many":
            return name, text, "skipped", 0
        got = ours(binary, text)
    except Exception as error:
        return name, text, f"{type(error).__name__}: {error}", 0
    if wanted == got or is_repeated(wanted, got):
        if written_out(text) != text:
            direct = official(text, False)
            if direct != wanted and not is_repeated(direct, wanted):
                return name, text, "clingo", len(got)
        return name, text, None, -1 if wanted == "error" else len(got)
    if got == "error" and wanted != "error":
        return name, text, "refused", 0
    if "error" not in (wanted, got) and set(wanted) == set(got) and bare(text) != text:
        return check((binary, name, bare(text)))
    only = (len(set(wanted) - set(got)), len(set(got) - set(wanted))) if "error" not in (wanted, got) else ""
    return name, text, f"official {wanted if wanted == 'error' else len(wanted)}, ours {got if got == 'error' else len(got)}, only in each {only}", 0


def check_optima(job):
    binary, name, text = job
    try:
        wanted = official_optima(text)
        if wanted == "many":
            return name, text, "skipped", 0
        got = our_optima(binary, text)
    except Exception as error:
        return name, text, f"{type(error).__name__}: {error}", 0
    # Clingo leaves out some priorities at which nothing can cost anything.
    paid = lambda it: it if it == "error" else (it[0] and [cost for cost in it[0] if cost], it[1])
    if paid(wanted) == paid(got) or "error" not in (wanted, got) and paid(wanted)[0] == paid(got)[0] and is_repeated(wanted[1], got[1]):
        return name, text, None, -1 if wanted == "error" else len(wanted[1])
    if got == "error":
        return name, text, "refused", 0
    return name, text, f"official {str(wanted)[:300]}, ours {str(got)[:300]}", 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--random", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-j", type=int, default=6)
    args = ap.parse_args()
    binary = str(Path(args.binary).resolve())
    jobs = [(binary, it.name, it.read_text()) for it in sorted((HERE / "programs").glob("*.lp"))]
    for i in range(args.random):
        r = random.Random(args.seed * 1_000_003 + i)
        jobs.append((binary, f"random {i}", [program, ground_program, aggregates, costly, covering, weighty, extremes, circular, several, conditional, signed, headed, worded, selfless][i % 14](r)))
    bad = refused = errors = answers = skipped = alone = 0
    with cf.ProcessPoolExecutor(args.j) as pool:
        for name, text, problem, count in pool.map(check, jobs, chunksize=8):
            answers += max(count, 0)
            errors += count == -1
            if not name.startswith("random") and problem is None:
                print(f"{name}: {count} answers, equal")
            if problem == "skipped":
                skipped += 1
            elif problem == "clingo":
                alone += 1
            elif problem == "refused":
                refused += 1
                if refused <= 2 or not name.startswith("random"):
                    print(f"--- {name}: refused by ours\n{text}")
            elif problem:
                bad += 1
                if bad <= 4:
                    print(f"--- {name}: {problem}\n{text}\n")
    print(f"{len(jobs)} programs, {answers} answers: {bad} differ, {refused} refused only by ours, {errors} refused by both, {skipped} skipped, "
          f"{alone} where clingo differs from itself once bounds are written out as constraints")
    sys.exit(bad + refused > 0)


if __name__ == "__main__":
    main()
