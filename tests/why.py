#!/usr/bin/env python3
"""Has `groundcheck --why` explain why programs have no answer, and checks what it says with official clingo.

    why.py BINARY [--checker FILE] [--random N] [--seed S] [-j JOBS]

Random programs get constraints until no answer is left. From what is printed, this builds the program with only the parts
that are said to clash, by itself, and official clingo has to find no answer. Without any one of the parts, it has to find
the answer that is printed. It also runs solvers that lie, and then nothing untrue may be printed as checked.
"""
import argparse, concurrent.futures as cf, random, re, subprocess, sys, tempfile
from collections import Counter
from pathlib import Path

from compare import aggregates, bare, conditional, covering, extremes, ground_program, has_costs, headed, official, official_costs, program, selfless, several, signed, split, weighty
from ground import run
from proof import counting, graph, limits

HERE = Path(__file__).resolve().parent
NO_PARTS = "CHECKED: the program has no answer, even without its constraints and the bounds of its choices"
SMALLEST = re.compile(r"CHECKED: the program has no answer, since (this can't hold|these (\d+) clash), and none can be left out")
BOUNDS = re.compile(r"(?:(?P<lower>.*?) <= )?(?P<set>\{.*\})(?: <= (?P<upper>.*?))?")

# A program, and the lines that say what clashes, or the last line.
CASES = [
    ("a.", "CHECKED: this is an answer, so nothing clashes"),
    ("a :- not a. {b}. :- b.", NO_PARTS),
    ("{a;b;c}. :- a. :- b. :- not a, not b. :- c.", [":- a.", "the whole rule", ":- b.", "the whole rule", ":- not a, not b.", "the whole rule"]),
    ("p(1..3). q(1..2). 1 {at(P,H) : q(H)} 1 :- p(P). :- at(1,1). :- at(P,2), P<3.",
     ["1 <= {at(P, H) : q(H)} <= 1 :- p(P).", "P = 1", ":- at(1, 1).", "the whole rule", ":- at(P, 2), P < 3.", "P = 1"]),
    # An element may stand for several atoms.
    ("d(1..3). 2 {a(D,(1;3)); b(D,1..2)} 3 :- d(D). :- a(2,_). :- b(D,1), d(D).",
     ["2 <= {a(D, (1; 3)); b(D, 1..2)} <= 3 :- d(D).", "D = 2", ":- a(2, _X1).", "the whole rule", ":- b(D, 1), d(D).", "D = 2"]),
    ("n(1..3). s(X,f(X,-x)) :- n(X). {t(X)} :- n(X). :- s(X,Y), t(X). :- n(X), #count{Y : t(Y), Y>=X} < 1, X=2.", None),
    ("{broken(1..2)}. :- broken(X). :- not broken(1).", [":- broken(X).", "X = 1", ":- not broken(1).", "the whole rule"]),
    ("a. -a.", NO_PARTS),
    ("who(1..2). {at(T,P) : who(P)} 1 :- T=1. :- who(P), not at(_,P).",
     ["{at(T, P) : who(P)} <= 1 :- T = 1.", "the whole rule", ":- who(P), not at(_, P).", "P = 1", "P = 2"]),
]


def puzzle(r):
    """Tasks with slots, where constraints with variables leave few answers or none."""
    tasks, slots, people = r.randint(2, 5), r.randint(1, 3), r.randint(1, 3)
    low = r.randint(0, 2)
    text = [f"task(1..{tasks}). slot(1..{slots}). who(1..{people})."]
    text += [f"before({r.randint(1, tasks)},{r.randint(1, tasks)})." for _ in range(r.randint(0, 3))]
    text += [f"busy({r.randint(1, people)},{r.randint(1, slots)})." for _ in range(r.randint(0, 3))]
    text.append(r.choice([
        f"{low} {{at(T,S,P) : slot(S), who(P)}} {max(low, r.randint(1, 2))} :- task(T).", "{at(T,S,P) : slot(S), who(P)} = 1 :- task(T).",
        "{at(T,S,P)} :- task(T), slot(S), who(P). :- task(T), not at(T,_,_).", f"at(T,S,P) : who(P), S=1..{slots} :- task(T)."]))
    text += r.sample([
        ":- at(T,S,P), at(U,S,P), T<U.", ":- at(T,S,_), at(U,S,_), T<U.", ":- before(T,U), at(T,S,_), at(U,R,_), S>=R.", ":- at(_,S,P), busy(P,S).",
        ":- who(P), #count{T,S : at(T,S,P)} > 1.", ":- who(P), not at(_,_,P).", ":- slot(S), #sum{P,T : at(T,S,P)} > 3.",
        "load(P,N) :- who(P), N = #count{T,S : at(T,S,P)}. :- load(P,N), N > 2.", ":- task(T), at(T,S,P) : slot(S), who(P).",
        "used(S) :- at(_,S,_). :- slot(S), not used(S).", "{used(S)} :- slot(S). :- at(_,S,_), not used(S). :- {used(S)} > 1."], r.randint(2, 5))
    return "\n".join(text)


KINDS = [program, ground_program, counting, graph, aggregates, limits, covering, extremes, several, conditional, signed, headed, selfless, weighty] + [puzzle] * 12


def every(text):
    """All answers, also those that aren't optimal."""
    if not has_costs(text):
        return official(text)
    found = official_costs(text)
    return [it[1:] for it in found] if isinstance(found, list) else found


def told(out):
    """The rules that are printed, each with the values of its parts, and the answers without each part."""
    parts, answers, rule, lines = [], [], None, out.rstrip("\n").split("\n")
    at = next((i for i, it in enumerate(lines) if it.startswith("Without one of these")), len(lines) - 1)
    for line in lines[:at]:
        if found := re.match(r"  \d+\. (.*)$", line):
            parts.append((rule, None if found[1] == "the whole rule" else found[1]))
        else:
            rule = line
    for line in lines[at + 1:-1]:
        text = re.match(r"  \d+\. (.*)$", line)[1]
        answers.append(() if text == "(nothing to show)" else tuple(sorted(split(text))))
    return parts, answers, lines[-1]


def narrowed(rule, values):
    """The rule for these values of its variables."""
    if values is None:
        return rule
    return f"{rule[:-1]}{'; ' if ':- ' in rule else ' :- '}{values}."


def is_choice(rule):
    return rule.startswith("{") or " <= {" in rule.split(" :- ")[0]


def without_parts(shown):
    """The program, as `--show` prints it, without constraints and bounds."""
    out = []
    for rule in shown.strip().split("\n"):
        if rule.startswith(":-"):
            # Clingo adds these itself.
            if re.fullmatch(r":- (\w+)(\(.*\))?, -\1(\(.*\))?\.", rule):
                out.append(rule)
        elif is_choice(rule):
            head, implied, body = rule[:-1].partition(" :- ")
            out.append(f"{BOUNDS.fullmatch(head)['set']}{implied}{body}.")
        else:
            out.append(rule)
    return "\n".join(out)


def verdict(checker, folder, text, out):
    """Whether official clingo agrees with what is printed."""
    parts, answers, said = told(out)
    if said == "CHECKED: this is an answer, so nothing clashes":
        return "has an answer" if tuple(sorted(it for it in split(out.split("\n")[1]) if it)) in every(text) else "WRONG"
    file = Path(folder, "plain")
    file.write_text(text)
    base = without_parts(re.sub(r"(?m)^:~.*\n?", "", run([checker, "--show", str(file)])[1]))
    if said == NO_PARTS:
        return "no parts" if every(base) == [] and every(text) == [] else "WRONG"
    rules = [narrowed(*it) for it in parts]
    if every(text) != [] or official("\n".join([base, *rules])) != []:
        return "WRONG"
    if not (found := SMALLEST.fullmatch(said)):
        return "perhaps fewer" if re.fullmatch(r"CHECKED: the program has no answer, since these \d+ clash, and perhaps fewer do", said) else "WRONG"
    if len(parts) != int(found[2] or 1) or len(answers) != len(parts):
        return "WRONG"
    for i, answer in enumerate(answers):
        # There may be too many answers to list, so this one is given as constraints.
        others = "\n".join([base, *rules[:i], *rules[i + 1:]])
        fixed = "".join(f"\n:- not {it}." for it in answer)
        its = official(others + fixed)
        if its == "error" or its != "many" and answer not in its:
            return "WRONG"
    return "smallest" if any(values for _, values in parts) else "smallest, whole rules"


def check(job):
    binary, checker, name, text, seed = job
    r = random.Random(seed)
    text = bare(text)
    answers = every(text)
    if answers in ("error", "many"):
        return [("skipped", name, text, "")]
    # Each of these rules out an answer, until there is none.
    atoms = sorted({it for answer in answers for it in answer})
    for _ in range(40):
        if not answers:
            break
        answer = r.choice(answers)
        true = r.sample(sorted(answer), min(len(answer), r.randint(0, 2)))
        false = [it for it in r.sample(atoms, min(len(atoms), 2)) if it not in answer]
        if body := true + [f"not {it}" for it in false]:
            text += f"\n:- {', '.join(body)}."
            answers = [it for it in answers if not (set(true) <= set(it) and not set(false) & set(it))]
    found = []
    with tempfile.TemporaryDirectory() as folder:
        file, liar = Path(folder, "p"), Path(folder, "solver")
        file.write_text(text)

        def ask(solver):
            try:
                code, out, error = run([checker, "--why", str(solver), str(file), "10"])
            except subprocess.TimeoutExpired:
                return "timeout", ""
            if code == 0:
                return verdict(checker, folder, text, out), out + error
            return ({1: "refused", 2: "undecided"}.get(code, "crashed") if "CHECKED" not in out else "WRONG"), out + error

        found.append((*ask(binary), name, text))
        # Each of these changes some of what the solver writes, or what it ends with.
        for _ in range(3):
            lie = r.choice([
                'sed -i.old "$((RANDOM % 9 + 1))d" "$2"', 'sed -i.old "s/^goal .*/goal all/" "$2"', 'rm -f "$2"',
                'sed -i.old "s/^answers .*/answers 0/" "$2"', 'sed -i.old "/^broken/d" "$2"', "code=$((RANDOM % 3 * 10 + 10))", "code=20", "code=10"])
            liar.write_text(f'''#!/bin/bash
RANDOM=$(($$ + {r.randrange(1000)}))
if [ "$1" != --proof ]; then
  if [ $((RANDOM % 6)) = 0 ]; then "{binary}" "$@" | sed "$((RANDOM % 9 + 1))d"; else exec "{binary}" "$@"; fi
  exit
fi
"{binary}" "$@" > /dev/null; code=$?
if [ $((RANDOM % 3)) = 0 ]; then {lie}; fi
exit $code
''')
            liar.chmod(0o755)
            result, why = ask(liar)
            found.append((f"a solver that lies: {result}", why, name, text))
    return [(result, name, text, why) for result, why, name, text in found]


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
        for text, wanted in CASES:
            file.write_text(text)
            _, out, error = run([checker, "--why", binary, str(file)])
            lines = out.rstrip("\n").split("\n")
            if isinstance(wanted, list):
                at = next((i for i, it in enumerate(lines) if it.startswith("Without")), 0)
                got = [re.sub(r"^  \d+\. ", "", it) for it in lines[:at]]
                fine = len(got) == len(wanted) and all(w is None or g == w for g, w in zip(got, wanted))
            else:
                fine = wanted is None or lines[-1] == wanted
            if not fine or verdict(checker, folder, text, out) in ("WRONG", "perhaps fewer"):
                wrong += 1
                print(f"--- {text}\n{out}{error}")
    print(f"{len(CASES)} cases tried")
    jobs = []
    for i in range(args.random):
        seed = args.seed * 1_000_003 + i
        jobs.append((binary, checker, f"random {i}", KINDS[i % len(KINDS)](random.Random(seed)), seed))
    with cf.ProcessPoolExecutor(args.j) as pool:
        for found in pool.map(check, jobs):
            for result, name, text, why in found:
                totals[result] += 1
                # A liar may be refused. Ours may not.
                if any(it in result for it in ("WRONG", "crashed", "timeout")) or result in ("refused", "undecided", "perhaps fewer"):
                    wrong += 1
                    if wrong <= 4:
                        print(f"--- {name}: {result}\n{text}\n- {why[:3000]}")
    for result, count in sorted(totals.items()):
        print(f"{result}: {count}")
    print(f"{sum(totals.values())} tries: {wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
