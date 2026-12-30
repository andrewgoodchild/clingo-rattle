# clingo-rattle

An answer set solver in the style of [clingo](https://potassco.org/clingo/), written in [Rattle](https://github.com/anthropics/rattle). It parses a logic program, grounds it, and searches for its stable models. Before it prints a model, a small checker has to accept it, and that checker is proved correct.

```
$ ./rattle.py build
$ echo '1 { p(1..3) } 1. :- p(2).' | build/clingo 0
```

Two more checkers, written and proved in Lean 4, can confirm that the grounding is right, that no answer is missing, and that an answer is optimal.

It also builds `libclingo.dylib`, a library with clingo's C interface. Clingo's own program, its Python module and its Lua scripts run on that unchanged, and all of [clingo's own tests](#testing) pass.

It is an experiment: it only runs on Apple silicon Macs, it is [slower than clingo on some kinds of hard problems](#speed-and-memory-next-to-clingo), such as schedules, and [a few things are missing](#what-clingo-has-and-this-doesnt). It isn't affiliated with Potassco, who make clingo, or with Anthropic, who make Rattle.

- [What is proved](#what-is-proved), and [what isn't](#what-isnt-proved)
- [Checking the grounding](#checking-the-grounding), [that no answer is missing](#checking-that-no-answer-is-missing) and [that an answer is optimal](#checking-that-an-answer-is-optimal)
- [What it supports](#what-it-supports), [the library](#the-library), and [what clingo has and this doesn't](#what-clingo-has-and-this-doesnt)
- [Speed and earlier work](#speed-and-earlier-work), and [speed and memory next to clingo](#speed-and-memory-next-to-clingo)
- [What we learned about Rattle](#what-we-learned-about-rattle)
- [Building](#building) and [testing](#testing)

## What is proved

`stable::check(rules, model, order)` in [`crates/stable`](crates/stable/src/lib.rt) promises that if it returns `true`, then `model` is a stable model of the ground program `rules`. [`specs/Lib.antt`](crates/stable/specs/Lib.antt) defines that:

- The model satisfies each rule.
- Every set that is closed under the rules, with `not` read in the model, has all of the model's atoms. So no atoms are there only because they support each other.

The proof is in `crates/stable/proofs`. It also shows that the checker always ends.

`./rattle.py library` proves the parts of Rattle's library below it, and `./rattle.py verdict` links those theorems with the checker's for [a small program that calls it](tests/verified/src/main.rt). So the proof rests on no contract that is only assumed, nor on the modules that the library lists as unproved.

The search passes the checker a list of rules that derive the model's atoms in order. If a bug in the search gives a wrong model or list, the program stops with an error, and prints nothing wrong.

With many answers, going through all rules for each takes too long. So after the first eight, `stable::Follow` is told only what has changed since the last answer: which atoms, and for each new one, a rule that derives it and a rank. It looks again at the rules that mention these atoms. If its `settle` returns `true`, then its model is stable in the same sense as above, whatever it was told, and that is proved too. The program prints that model.

A program with disjunctions such as `a ; b :- c.` goes to `minimal::check(rules, eithers, model, steps)` in [`crates/minimal`](crates/minimal/src/lib.rt) instead, which is proved too. If it returns `true`, then `model` satisfies each rule, and no proper subset of it is closed under the rules, with `not` read in the model. A list of derivations can't show that, since `a ; b.`, `a :- b.` and `b :- a.` have the answer `{a, b}` though neither atom can be derived first. So the search looks for a smaller set, and if there is none, it passes on the clauses that show it. Each follows from the rules and from earlier clauses, and the last one is empty.

## What isn't proved

- **That no answer is missing, or better.** `UNSATISFIABLE`, that there are no more models, and `OPTIMUM FOUND` rest on the search alone, unless you have `groundcheck` read the proof that `--proof` writes, as below.
- **The parser and the grounder.** The proof is about the ground program that they give. `groundcheck`, below, can check the grounder's work on one program at a time.
- **What `#show` prints.** Only which atoms are true is checked, and not which of them, or which terms, are shown.
- **How aggregates become rules.** The checkers in `stable` and `minimal` know no aggregates. The grounder turns each into ordinary rules over hidden atoms, which `--text` doesn't show. That `#max` is at least 3 says that some element counts whose first term is at least 3, so `#min` and `#max` become a `#count` of such elements that has to be at least 1. `--text` prints them that way, where clingo prints `3<=#max{..}`. `groundcheck` reads both, and `aggWays_spec` in [`Aggregate.lean`](lean/Grounding/Aggregate.lean) proves that they say the same, from the proof in [`Order.lean`](lean/Grounding/Order.lean) that any two terms are in order. For `N = #max{..}` each possible value has such a list, so many values make for a long text: 11 MB for 1,000 of them, whose proof takes 17 seconds to check. Only `groundcheck` with a proof from `--proof` covers this step, since it checks the answers themselves.
- **What scripts and propagators do.** Atoms of a theory, clauses that a propagator adds and externals that a program sets are taken as they are given. The rules around them are checked as always.
- **The program around the checker.** `rattle.py build` compiles all of the source without its proofs. The checker in it has the source that is proved, but no theorem covers the executable.
- **The ARM64 machine code.** It comes from one of the two compilers in our fork of [`xymoxy/rattle`](https://github.com/xymoxy/rattle), as [Building](#building) says. What both write is tested and not proved.

`tests/compare.py` covers these by comparison with official clingo.

## Checking the grounding

[`lean/`](lean) has a second checker, in Lean 4 with no libraries. It reads a program and its ground version, and accepts only if both have the same answers:

```
$ build/clingo --text program.lp > ground.lp
$ lean/.lake/build/bin/groundcheck program.lp ground.lp
ACCEPTED: both programs have the same answers
```

The theorem is `checkTask_sound` in [`Cost.lean`](lean/Grounding/Cost.lean): if `checkTask P Q` succeeds, then both programs have the same answers, each of these costs the same in both, and the same ones are optimal. It uses only Lean's standard axioms. A program there means all instances of its rules, with any ground term for each variable and with integers of any size, as [`Semantics.lean`](lean/Grounding/Semantics.lean) defines. An answer is a set that is closed under the rules while no smaller one is, and a smaller set is tried with its own totals in the aggregates, as clingo does. [`Textbook.lean`](lean/Grounding/Textbook.lean) proves that it is enough to read them in the answer if no aggregate depends on its own rule's head. [`Reading.lean`](lean/Grounding/Reading.lean) and [`Lower.lean`](lean/Grounding/Lower.lean) prove the same for one aggregate at a time, so the checker looks at smaller sets only for those that do.

- **What to trust:** Lean and its compiler, `Semantics.lean`, and that the checker reads your program as you mean it. You can look at that, as the next section says.
- **Overflow is refused.** Clingo and this solver wrap at 32 bits, so `p(2147483647+1).` gives `p(-2147483648)`. That isn't what the program says, and the checker refuses it.
- **Disjunction** `a ; b :- c.` stands for a rule for each head, which gives it if the others are absent. `Semantics.lean` defines that. The absence is read in the smaller set as well as in the answer, which is what sets it apart from `a :- c, not b.` In a head such as `a : c ; b`, the checker takes a condition `c` that is still open, if no head's predicate can lead to that of `c`.
- **A condition in a body** `a :- b(X) : c(X).` is, in `Semantics.lean`, an aggregate over the instances of `c`. [`Conditional.lean`](lean/Grounding/Conditional.lean) proves that this means what it should: for each `X`, if `c(X)` holds, then `b(X)` does.
- **It may refuse a correct grounding**, if it was simplified in a way that the checker doesn't know. In random tests this happens with about 1 in 30 of clingo's.
- **It takes clingo's output too**, from `clingo --text`, for the same language. A program with `_` can fail, since clingo may add atoms of its own for it; name the variable instead. Where a condition starts with `-a`, clingo writes `:-a`, which neither clingo nor the checker reads as a condition; a space after the `:` helps. For a choice whose lower bound is above its upper one, clingo 5.8.3 prints no bounds, and the checker refuses that.
- **Two programs are compared, not a program and a run.** The solver doesn't call the checker, and `not not a` is written back from the hidden atom that the solver uses for it.

A transitive closure with 80,600 ground rules takes about 10 seconds to check, and 24 queens with 15,300 takes 0.3.

## Checking that no answer is missing

`--proof` writes why there are no more answers than those found, and `groundcheck` takes that proof as a third file:

```
$ build/clingo 0 --proof program.proof program.lp
$ build/clingo --text program.lp > ground.lp
$ lean/.lake/build/bin/groundcheck program.lp ground.lp program.proof
ACCEPTED: the program has exactly 92 answers
```

It says `the program has no answer` if there is none. With `--answers` first, it also prints the answers that it has checked, with all of their atoms, whatever `#show` says.

This is about the program with its variables, and not only about its ground version. The theorem is `checkAnswers_sound` in [`Certificate.lean`](lean/Grounding/Certificate.lean): if `checkAnswers P Q proof` succeeds, and the proof is about all answers, then the answers of `P` are exactly those that the proof lists, and no two of those are equal. What to trust is the same as above, and neither the solver nor the proof is part of it.

A proof has the answers, and two more parts. The first says what each variable of the search means, and gives clauses that hold in every other answer, each with its reason: a rule, a constraint, a choice's bounds, how to count, what a sum or a part of it comes to, a group of atoms and sums that only support each other, or that it denies one of the answers. The second derives a contradiction from these clauses in the LRAT format, for which Lean's own library has a verified checker. A proof has only the clauses that it needs.

With disjunctions, whether a listed set is an answer is a search as well. The checker tries atoms both ways until the rules settle the rest, and proves that this is enough (`isLeast_sound`). In the worst case the time for this doubles with each atom.

- **Overflow is refused here too.** `p(2147483647+1). :- p(X), X<0.` has an answer, but clingo and this solver wrap the number and find none.
- **The search has to finish.** Unless there is no answer, that takes the option `0`, which asks for all of them.
- **The proof has to come from this solver.** Clingo doesn't write one.

## Seeing what the checker has read

If the checker misread a program, its proof would be about another one. `--show` prints the program that it has read:

```
$ lean/.lake/build/bin/groundcheck --show program.lp
```

Constants are filled in, `{a; b} 1` becomes `{a; b} <= 1`, each `_` gets a name, and there are parentheses wherever the order of operators matters. This text says all about what was read: `shown_of_read` in [`RoundTrip.lean`](lean/Grounding/RoundTrip.lean) proves that it is read as the very same program, and `shown_injective` that no two programs that the parser can give have the same text. So you don't have to trust the parser, `Parse.lean`, but only `Show.lean`, which is shorter and just writes.

No proof says that the text means the same to clingo as the source does, since nobody has a formal definition of clingo's own parser. `tests/show.py` tests that. The checker also reads a little that clingo doesn't, such as `(a).` for `a.`, and variables that clingo calls unsafe. Such tests did find one misreading that the solver and the checker shared, of `{a(1..2)} >= 2` in a body, which is fixed.

## Checking that an answer is optimal

With `#minimize`, `#maximize` or weak constraints, the solver looks for an answer that costs the least, and `--opt-mode=optN` for all of these. The proof then says that:

```
$ build/clingo --proof tour.proof tour.lp
$ build/clingo --text tour.lp > ground.lp
$ lean/.lake/build/bin/groundcheck tour.lp ground.lp tour.proof
ACCEPTED: the proof's answer is optimal, and costs 51@0
```

`51@0` is a cost of 51 at the priority 0. After `--opt-mode=optN`, it says how many optimal answers there are, and the proof is that these are all.

The theorems are `checkAnswers_optimum` and `checkAnswers_optima` in [`Certificate.lean`](lean/Grounding/Certificate.lean), and `checkAnswers_shown` has all that is shown. `Semantics.lean` defines what an answer costs, and when one is optimal: it is an answer, and no other one costs less at some priority and the same at each higher one. The checker works out the costs from the program, and doesn't rely on those that the solver prints.

Inside the solver and the checker, `:~ body. [W@P,T]` is a rule for a hidden atom `#cost(W,P,T)`. So the checker in `stable` covers which costs an answer pays, with no change to it or to its proof. `Cost.lean` proves that these atoms change nothing else.

There are two searches for the best answer, which take turns and share the best one so far. One looks for ever cheaper answers. The other assumes that nothing that costs more is true, and finds small groups of literals of which at least one has to be, as clingo does with `--opt-strategy=usc`. Each group raises what an answer costs at least. It begins with the literals that cost the most, and adds cheaper ones once there is an answer without these. New variables count how many of a group are true, so that no cost is lost. The proof says what these variables count, and which costs they stand for. The checker works out what that adds up to, and `costOk_sound` proves that this is never more than an answer costs.

## Speed and earlier work

For 10 pigeons in 9 holes, the search with proof takes about 1.8 seconds, the proof is 20 MB, and checking it takes 0.5. A list of 8,192 answers takes 0.1.

For problems with costs, these are seconds of CPU time. Clingo has two strategies, `bb` and `usc`, and `bb` is its default:

| Problem | Search with proof | Checking it | clingo `bb` | clingo `usc` |
|---|---|---|---|---|
| Smallest cover of a graph with 60 nodes | 0.01 | 0.01 | 0.4 | 0.01 |
| Largest independent set, 200 nodes | 0.01 | 0.01 | over 20 | 0.01 |
| Tour of 12 cities | 0.05 | 0.04 | 0.05 | 0.05 |
| Tour of 16 cities | 0.5 | 0.3 | 3.4 | 0.12 |
| Clauses of which as few as possible are broken | 0.4 | 0.5 | 0.2 | 0.4 |
| Schedule with two priorities | 2.0 | 3.0 | 0.2 | over 20 |
| Knapsack with 30 items | 0.4 | 1.7 | 0.3 | over 20 |

The grounder turns each sum in a body into rules about what its first items come to. If that takes more than ten atoms for each item, then the search does without these rules. `crates/search/src/sums.rs` works out the least and the most that the sum can still come to, and the proof gives clauses about the whole sum, which `totalOk_sound` covers. Once there is an answer, the search fills in the atoms that it left out, so the checker in `stable` still sees all the rules. This made the knapsack about 7 times faster without a proof (16.3 to 2.2 seconds). With few atoms the rules are better: 13 pigeons in 4 holes that hold 3 each take 0.3 seconds with them, and over 15 without. The limit of ten comes from a few problems, so others may do better with another one.

Without a proof, and with the [second compiler](#building), a knapsack with 36 items, made as in `tests/speed.py`, takes 3.3 seconds, and 23 with clingo's default. The rules are still written, so grounding a sum of many large numbers takes about as long as before. Unless `--proof` is given, numbers with no possible total between them share an atom.

With disjunctions, each candidate also needs a proof that no smaller set will do. The first two problems here are random ones of the kind "is there an x for which something holds for every y":

| Problem | Search with proof | Checking it | clingo `bb` | clingo `usc` |
|---|---|---|---|---|
| 12 x, 25 y, 110 terms, no answer | 0.02 | 0.02 | 0.03 | 0.03 |
| 12 x, 25 y, 170 terms, cheapest x | 0.01 | 0.09 | 0.03 | 0.04 |
| Fewest of 150 companies that make 300 goods | 8.4 | 0.7 | over 55 | 0.2 |

No larger ones were tried.

Proofs that there is no answer, for ground programs, aren't new. [ASP-DRUPE](https://arxiv.org/abs/1907.10389) introduced them, and [Philipp](https://arxiv.org/abs/2611.28704) has verified checkers for clingo's own search, which cover more of the language, and optimization. They leave the grounding to trust. [CertiFOX](https://arxiv.org/abs/2607.21199) has a grounder that writes proofs, for classical logic.

## What it supports

Facts, rules, constraints, `not` and `not not`, choices with bounds, comparisons and chains of them, arithmetic, intervals, pools, function terms, strings, tuples, `#const` and `#show`.

A choice can have any bounds, as in `1 < {a; b; c} != 3.`, and a head can also be `#count`, `#sum`, `#sum+`, `#min` or `#max` over atoms that may be chosen, as in `#sum{C,X : take(X) : cost(X,C)} <= 9.` In a head, `not a`, `#true`, `#false` and comparisons work as well. The parsers write all of these in other words, such as a free choice and a constraint, which `groundcheck --show` prints. [`exams.lp`](tests/programs/exams.lp) is an example.

`#show t : body.` shows the term `t` where the body holds. No proof covers that: the grounder works it out from the atoms of an answer that was checked.

`#program`, `#include` with `<incmode>` too, `#external` with its three values, `#defined`, `#project`, `#heuristic`, `#edge` and `#theory` work as in clingo. `#script` and `@f(..)` need [the library](#the-library), since `build/clingo` by itself has no Python or Lua.

Clingo's options are there as well: brave and cautious consequences, projection, all modes for costs, `--stats`, JSON and the other formats for answers, time limits, and the output as text, `aspif`, reified facts or `smodels`. `build/clingo --help` lists them. Options about how clingo searches, such as `--configuration`, are accepted and change nothing, but a value that clingo refuses is refused here too.

`-t 4` searches with four threads, which trade short clauses that they have learned whenever one restarts. If answers have costs, one thread in four raises the least cost that is still possible, and the others look for better answers. `--print-portfolio` shows how each one searches. With `--proof`, one thread does all the work.

`--lemma-out` writes what a search has learned, and `--lemma-in` reads it again.

`--mode=clasp` reads `aspif`, `smodels`, DIMACS (also with weights) and OPB.

The Lean checker doesn't cover all of that. It refuses programs with `#include`, `#theory`, `#edge` and externals that aren't false. It could also refuse a right grounding that was simplified in a way it doesn't follow, though the tests know of no such case. `--proof` writes nothing for consequences and projected answers.

`-p(X)` is an atom of its own, which says that `p(X)` is false. No answer has both. As in clingo, that takes a constraint `:- p(X), -p(X).` for each such predicate. The solver and the checker each add their own, `--text` and `groundcheck --show` print it, and `not_both_of_read` in [`RoundTrip.lean`](lean/Grounding/RoundTrip.lean) proves that it is enough. [`birds.lp`](tests/programs/birds.lp) is an example.

In bodies also `#count`, `#sum`, `#sum+`, `#min` and `#max`, with guards on both sides, `not` before them, and `N = #sum{..}` to get the total. `#min` and `#max` compare any terms, in clingo's order, and give `#sup` and `#inf` if there is nothing to compare. An aggregate with too many different totals gives an error.

An aggregate can depend on the head of its own rule, as in this program, where one company controls another if it owns more than half of it, together with the companies that it controls:

```
controls(X,Y) :- company(X), company(Y), X != Y, #sum+{S : owns(X,Y,S); S,Z : controls(X,Z), owns(Z,Y,S)} > 50.
```

Such an aggregate can't hold only because of the head that it gives, so `a :- #count{1 : a} > 0.` doesn't make `a` true. With `not not` before it, it can, as in clingo. For `!=`, and for a `#sum` with negative numbers, the grounder writes other rules, which [Alviano, Faber and Gebser](https://arxiv.org/abs/1507.03923) found. `--proof` refuses these. `groundcheck` also refuses some that the solver takes. One is a distance such as `d(Y,D) :- node(Y), D = #min{C+1 : d(X,C), edge(X,Y)}.` on a graph with a cycle, unless the rule has a limit such as `D < 10`.

Conditions in bodies, which say "all of these". This rule says that a thing can be out once all that stood on it is:

```
out(X,T) :- take(X,T); out(Y,T-1) : on(Y,X).
```

A condition ends at `;` or `.`, and a comma continues it. What is before the `:` can depend on the head of its own rule, as `out` does here. What is after it can too, but then `--proof` gives an error. [`plan.lp`](tests/programs/plan.lp) is an example.

`#minimize`, `#maximize` and weak constraints, with priorities. As in clingo, a weight or a priority that isn't a number costs nothing. [How fast this is](#speed-and-earlier-work) depends on the problem.

Disjunctions in heads, `a ; b`, `a | b` or `a , b`, also with conditions, as in `color(X,C) : c(C) :- node(X).` Facts don't have to settle a condition, there or in a choice with bounds. An interval or a pool means "and", as in clingo, so `p(1..2) ; q.` has the answers `{p(1), p(2)}` and `{q}`. `--proof` refuses a condition that depends on the disjunction's own heads, and an interval or a pool with a variable that only the condition has.

Clingo 5.8.3 itself loses answers of some of these programs, unless it is run with `--eq=0`. One is `b ; c. {c} :- not a. b ; d :- not d. a :- d. c ; d :- b. {d} :- not not b, a.` It has the answers `{b, c}` and `{a, b, d}`, by the definition and by `--eq=0`, and clingo gives only the first. So the tests use that option.

Clingo also loses answers of some programs whose conditions or aggregates depend on their own heads. `tests/judge.py` compares both solvers with the definition on small random programs of that kind. This solver was right on all of the last 8,000, and clingo was wrong on about 1 in 300.

In two more cases, clingo 5.8.3 contradicts itself with every option that we tried, and this solver doesn't follow it:

- **Bounds of a choice whose conditions depend on its own atoms.** Clingo finds no answer to `2 {a; b : a}.`, but it finds `a b` if the bound is written as constraints: `{a; b : a}. :- not a. :- not b.` The tests compare with the second form.
- **`#sum+` in a head** counts negative numbers there as `#sum` does. `#sum+{X : a(X) : X = -1..2} > 2.` has the answer `{a(-1), a(1), a(2)}` here, and in clingo only if the head is written as a choice and a constraint.

```
build/clingo [NUMBER] [-q] [--text] [--proof FILE] [--opt-mode=optN] [-c NAME=TERM].. [FILE]..
```

`--text` prints the ground program instead of answers. `--proof` writes a proof to the file that there are no more answers, or that none is better.

`NUMBER` is how many models to print, 1 by default, and 0 for all. If models have costs, each one printed is better than the last, and the default is 0. The exit status is 10 if there is a model, 20 if there is none, 30 if there are some and all or the best were found, and 65 after an error. After Ctrl-C, SIGTERM or the end of `--time-limit`, it ends its output as usual, and 1 is added to the status. A second signal ends it at once.

## The library

`./rattle.py capi` builds `build/lib/libclingo.dylib`, with all functions of clingo's `clingo.h`: solving in steps, assumptions, changing externals, propagators, theories, observers, the backend, syntax trees, statistics, and applications with their own options. Programs that use `clingo.h` or `clingo.hh` link with it as with clingo's own. It needs the other two libraries in that folder beside it.

`tests/upstream.py` shows how clingo's Python module and its command with Python and Lua are built on it. After it has run, `build/upstream/clingo` runs scripts:

```
PYTHONPATH=build/upstream/py build/upstream/clingo program.lp
```

As with the command, every answer that the library gives has passed the proved checker.

## What clingo has and this doesn't

- **Choices about the search.** Configurations, optimization strategies and clingo's other options of that kind have no effect.
- **Preprocessing** such as clingo's `--eq` and `--sat-prepro`.
- **Some wording.** Syntax errors are told as clingo tells them, but for an unsafe variable, clingo prints the rule in its internal form, and this as it was written. A few notes are missing, such as `tuple ignored` for a `#sum` in a head.
- **Negative weights in a head's `#sum+`.** Clingo says that it ignores such a tuple, and then counts it. Here its atom can't be chosen if there is a guard.
- **Consequences of programs with costs.** With `-e brave` or `-e cautious`, these are about all cheapest answers here. In clingo they depend on the order in which it finds answers, and it warns about that.
- **Changing a control from inside.** A `@` function, an observer, a logger or a propagator's `init` can't ground, solve or use the backend of its own control: that gives an error, where clingo crashes or never ends for much of it. All else that they change waits until the grounding is done. If `init` changes external atoms, costs or the projection, then the search that is about to start is set up anew, so `init` is called twice.
- **Costs that can't occur.** If nothing at a priority can cost anything, this may still print a 0 for it, where clingo leaves the priority out.
- **The form of `--text`.** Choices are printed one atom at a time, and aggregates where they are used, not as `#delayed`.
- **Clingo's C++ classes** behind the C interface, such as `libgringo` and `libclasp`. Programs that link with these directly need the original.
- **Platforms** other than macOS on Apple silicon.

### Speed and memory next to clingo

Seconds of CPU time and memory at the peak, the best of seven runs on a busy computer, with one thread and without `--proof`. The runs of the three took turns. `./rattle.py build` uses the [second compiler](#building) if it is there:

| Problem | This, usual compiler | This, second compiler | clingo 5.8 |
|---|---|---|---|
| Hamiltonian cycle, 300 nodes and 900 edges | 0.01 s, 9 MB | 0.01 s, 8 MB | 0.01 s, 12 MB |
| Towers of Hanoi, 5 disks in 31 steps | 0.05 s, 9 MB | 0.04 s, 8 MB | 0.04 s, 11 MB |
| 3 colours for 500 nodes and 1,100 edges | 0.03 s, 10 MB | 0.03 s, 9 MB | 0.02 s, 12 MB |
| 60 queens | 0.02 s, 24 MB | 0.01 s, 23 MB | 0.04 s, 15 MB |
| Cover of 100 nodes and 250 edges | 0.00 s, 7 MB | 0.00 s, 7 MB | over 40 s, 31 MB |
| Knapsack with 26 items | 0.11 s, 15 MB | 0.09 s, 14 MB | 0.14 s, 11 MB |
| 9 pigeons in 8 holes | 0.12 s, 8 MB | 0.11 s, 8 MB | 0.13 s, 10 MB |
| 10 pigeons in 9 holes | 0.48 s, 9 MB | 0.47 s, 9 MB | 0.67 s, 12 MB |
| All 14,200 ways to place 12 queens | 0.97 s, 10 MB | 0.94 s, 11 MB | 1.56 s, 17 MB |
| All 262,144 ways to choose from 18 atoms | 0.12 s, 6 MB | 0.06 s, 5 MB | 0.04 s, 8 MB |
| Reachability among 400 nodes, only grounding | 0.34 s, 44 MB | 0.17 s, 58 MB | 0.50 s, 28 MB |
| 400,000 pairs, only grounding | 0.29 s, 49 MB | 0.14 s, 59 MB | 0.39 s, 63 MB |

With the second compiler, grounding and listing many small answers take about half of the time. The searches here that take 0.03 seconds or more take 2 to 21% less. Finding all 355,270 answers of 19 atoms with three `#sum`s takes 1.7 seconds instead of 2.6. Grounding takes 21 to 33% more memory. All other times in this README are with the usual compiler, unless they say otherwise.

This solver uses two ways to the least cost, in turns. That is why the cover is so much faster here, but on a knapsack one of the ways is of no use. While a way is still far from the best answer, it gets less and less of the time. The compiler matters too: with `rustc`, the same source takes 19% less time than with the usual compiler on 16 hard problems together. The second compiler typically saves 6% on such problems, and 20% on those with costs.

Clingo's default isn't its best for each problem. On 16 random problems with three literals in each constraint, most of which have no answer, clingo's default takes 2.6 times as long as this solver, and clingo with `--configuration=frumpy` 10% less than this solver. Like that one, this solver restarts ever later if answers have no costs, and keeps the clauses that are often of use. A knapsack with 30 items takes 0.45 seconds, 1.09 with clingo's default, and 0.20 with `frumpy`. Of 25 problems with costs, three are covers that clingo doesn't finish in ten seconds with either setting, and this solver does in 0.1. On the other 22, clingo's default typically takes 84% of this solver's time, and `frumpy` 64%. These are geometric means, and which solver is faster depends on the kind. On 48 more random problems of 12 kinds, with the second compiler here, this solver takes a seventh of the time of clingo's default for assignments, a sixth for tours, and far less for covers. For schedules, colourings and penalties at two priorities it takes 1.2 to 1.6 times as long.

With `-t 4`, four of these random problems take 0.13 to 1.8 seconds by the clock instead of 0.22 to 3.2, which is 1.7 to 2.5 times faster, and 10 pigeons in 9 holes take 0.35 instead of 0.46. Clingo gains more, since it starts from more: 0.10 to 1.8 seconds instead of 0.8 to 41, and 0.29 instead of 0.62 for the pigeons. On 13 problems with costs, most of which take less than half a second, four threads are 2.2 times faster than one here, and clingo's four take a bit more than half of that time.

Listing a great many answers takes slightly less time than in clingo: 3.9 seconds instead of 5.0 for 426,880 answers of about 110 atoms, and 0.7 instead of 1.4 if they are only counted, with `-q`. Clingo is faster for small answers, as in the table. Each answer goes through the proved checker, so it is worst with large sums: 380,663 answers of a program with three `#sum`s take 1.2 seconds instead of 0.14. The memory hardly grows with their number, unless `--proof` is given.

Nothing larger, such as the problems of the ASP competitions, was tried.

## What we learned about Rattle

**What it is.** [Rattle](https://github.com/anthropics/rattle) is a language by Anthropic that looks and works much like Rust, with ownership, borrowing and traits. A function can also have a contract, which says what it needs and what it promises, and a proof that it keeps to it. Contracts and proofs are written in AnTT, a proof assistant that comes with it. The contract of our checker is one line:

```
pub fn check(rules: &[Rule], model: &[bool], order: &[usize]) -> bool
    ensures { result ≡ true → specs.Stable rules.now model.now }
```

Proofs are optional for each crate, so one program can have proved and ordinary parts. Rattle is a research preview that Anthropic doesn't maintain, and it isn't meant for production.

**Why a solver like clingo is a good project for it.**

- **Answers are hard to find and easy to check.** The search is thousands of lines of heuristics that change all the time. Checking an answer takes a few hundred that hardly change. So a small proof covers every answer, whatever the search does.
- **The claim is short and exact.** "Stable model" has a mathematical definition, which takes about 80 lines here. Most programs have nothing like that to prove.
- **It needs speed.** A solver spends its time in tight loops over large arrays, which shows quickly how good a compiler is.
- **There is something to compare with.** Clingo gives the right answer for almost any program we can make up, and has its own tests. That finds mistakes in everything that isn't proved.

**What worked well.**

- **Proving only the checkers.** The two proved crates have about 800 lines of code and 1,600 of definitions and proofs. The other 31,000 or so lines have no proofs, and can change without touching these. As a test, we put five mistakes into the first checker, and the proof failed for each.
- **A faster checker with the same promise.** `stable::Follow`, which looks only at what has changed since the last answer, needed new proofs, but `Stable` stayed as it was. All that a reader has to look at besides is one more contract.
- **It is close to Rust.** The grounder, the search and the engine have no `unsafe` code at all. `rustc` compiles nearly all of the source as it is, so we could use Rust's sanitizers, and compare the two compilers' programs.
- **Checking is quick.** The proofs of the two crates take seconds. Those of Rattle's library take a few minutes, once.
- **We could change the compiler.** It is written in Rattle and builds itself again in minutes. Better use of registers alone made the solver about 30% faster.

**What didn't.**

- **The proof stops early on a Mac.** Anthropic's compiler is proved down to the bytes for x86-64 Linux only. We use a community port to ARM64, whose machine code is tested and not proved. One of our own changes to it made wrong code, which only tests showed. [`tests/codegen.py`](tests/codegen.py) now looks for such mistakes.
- **Many bugs were outside of what is proved.** We had wrong groundings, a lost answer with threads, crashes, and unsafe calls through the C interface. The proved checker can't see any of these: it starts from the ground program, and says nothing about answers that are missing. That is what the Lean checkers are for. We didn't try to do their work in AnTT, so we can't say how well that would go.
- **A contract can promise too little.** Ours says that `true` means stable. A checker that always returns `false` would keep to it, too. So the proved code needs tests as well.
- **C is awkward.** Contracts of C functions are assumed and not proved. Our library needs 380 lines of C, for threads among other things, and it can't use Rattle's allocator, which relies on thread locals. Its crate has nearly all of our `unsafe` code.
- **The code is slower than Rust's.** With `rustc`, the same source takes 19% less time than with the usual compiler. The [second compiler](#building) makes up for some of that.
- **It is much to set up.** Building the compiler for the first time takes hours, and the checked proofs take gigabytes. There is no package manager, and nobody maintains the original, so we had to add what was missing in a fork.
- **Checking costs time.** Each answer goes through the checker, which shows if there are hundreds of thousands of them and the program has [large sums](#speed-and-memory-next-to-clingo).

So our advice is to look for a small checker, prove that, and test the rest hard. That gave us a strong promise about each answer for about 1,600 lines of definitions and proofs. It isn't a proved solver, and [what isn't proved](#what-isnt-proved) says where the promise ends.

## Building

This needs an Apple silicon Mac with Rust, Python 3 and Xcode's command line tools.

```
toolchain/bootstrap.sh       # clones our fork of Rattle to ../rattle and builds its compiler, which takes hours
../rattle/rattle/bootstrap/macos/optimizing/build.py   # optional: builds a second compiler, for a faster build/clingo
./rattle.py build            # compiles build/clingo
./rattle.py capi             # compiles build/lib/libclingo.dylib
./rattle.py setup            # checks the logic and the library's contracts, once per compiler
./rattle.py prove            # proves crates/stable and crates/minimal
./rattle.py library          # proves Rattle's library, in a few minutes and about 7 GB of disk
./rattle.py verdict          # links these proofs for tests/verified, and runs it
```

The fork is [`andrewgoodchild/rattle`](https://github.com/andrewgoodchild/rattle), which starts from [`xymoxy/rattle`](https://github.com/xymoxy/rattle). [`base.sh`](toolchain/base.sh) has the commit that this project is tested with. After a change there, `python3 -B rattle/bootstrap/macos/rebuild_local.py` builds the compiler three times in about seven minutes, each time with the one before, and accepts it only if the last two are the same.

The fork has two compilers. The usual one builds `libclingo` and checks the proofs. The second is [roscopeco's](https://github.com/roscopeco/rattle), whose programs are often faster, but C can't call them. If it is there, `./rattle.py build` uses it for `build/clingo` and `build/clingo-hasty`, and if not, the usual one. `./rattle.py build --quick` always uses the usual one, without `-O3`, and `RATTLE=../rattle/build/rattle ./rattle.py build` uses it with `-O3`.

What the fork adds to the usual one:

- It optimizes libraries, which Rattle doesn't yet.
- It makes better code for Apple silicon: variables stay in registers where Rattle keeps them in memory, also in functions with large frames and for pairs of small numbers. What was loaded or tested before isn't loaded or tested again, a division by a power of two is a shift, and what a failed check needs is out of the way. The last passes over the code run on several cores, with the same result, so compiling `build/clingo` takes about 13 seconds.
- It writes the names of functions into programs and libraries, so that profilers and crash reports can show them. The second compiler doesn't, so use the usual one to profile `build/clingo`.
- Rattle code can call C's function pointers, and pass on pointers to C's own functions. Nothing here uses that yet.
- On a Mac, programs free the stack of each thread that has ended. Without that, a search with `-t 4` that has many short rounds once grew to 1.9 GB, and takes 7 MB now.

No proof depends on any of this.

The Lean checker needs [elan](https://github.com/leanprover/elan), which fetches the right version of Lean: `cd lean && lake build`.

`./rattle.py trial` lists the open goals while you edit.

## Testing

```
python3 -m venv venv && venv/bin/pip install clingo
./rattle.py build && ./rattle.py build --hasty && ./rattle.py capi
tests/all.py --seed 1 --clingo CLINGO --python venv/bin/python --source CLINGO_SOURCE --lua LUA_SOURCE
```

This runs all of the suites below at once, in less than a minute, and says which failed. It leaves out those that lack something. `--scale 5` gives them five times as many random programs, and `./rattle.py test` looks for the rest in `build/reference`. Each can also be run by itself:

`venv/bin/python tests/compare.py build/clingo --random 1500 --seed 1 -j 6` gives random programs, and those in `tests/programs`, to both solvers, and compares all of their models, or the optimal ones if they have costs. It skips a program with over 1000, or on which clingo takes over 8 seconds.

`venv/bin/python tests/ground.py build/clingo` has the Lean checker compare programs with our grounding and clingo's. It also breaks the groundings, and fails if one with different answers is accepted.

`venv/bin/python tests/show.py` has official clingo solve programs as they are and as `groundcheck --show` prints them, and fails if any answer or cost differs. It tries each pair of operators, and damaged programs.

`venv/bin/python tests/proof.py build/clingo` has the Lean checker read our proofs for random programs, and compares the answers that it confirms with official clingo's. It also adds constraints until no answer is left. Some programs are hard enough that the solver forgets and shortens clauses. It tries damaged and forged proofs too, and fails if one is accepted with other answers than clingo's.

`tests/upstream.py CLINGO_SOURCE --lua LUA_SOURCE` builds clingo's own program, Python module and C++ tests on our library, and runs clingo's own tests: 114 programs for the command, the 10 modules of Python tests, and the C++ tests of the library. All pass. The slowest, `lua/conformant3`, takes about 25 seconds. Clingo's examples were compared by hand, and give the same results, except that one was too slow for both after four minutes. Those that need a window or a network weren't tried.

`tests/features.py CLINGO` compares both on a list of small programs, one or more for each part of the language, and `--messages` shows where only the wording of a message differs.

`tests/errors.py CLINGO` breaks small programs by one token each, and compares what both say about the syntax.

`tests/judge.py` needs no other solver. It works out the answers of small random programs by the definition, for aggregates and conditions in loops.

These also compare with clingo's command, on random input:

- `tests/threads.py`: several threads with one. It needs `./rattle.py build --hasty`, which makes `build/clingo-hasty`, whose threads start at once. That makes some searches for many answers very slow, which it counts and says. It also checks that threads leave no memory behind.
- `tests/lemmas.py`: that lemmas hold, with clingo reading them too.
- `tests/formats.py`: DIMACS, OPB and `smodels`.
- `tests/terms.py`: what `#show` shows, in answers, consequences and projection. It reads `--text` and `aspif` back, with both solvers.
- `tests/signals.py`: that Ctrl-C, SIGTERM and `--time-limit` end each phase of a run as they should. It needs no clingo.
- `tests/options.py`: which values each option takes, what is said about wrong ones, and how a search ends.

`tests/trees.py venv/bin/python` compares the syntax trees that clingo's Python module and ours give for the same programs, whole and broken, with all places, comments and messages.

`tests/callbacks.py` calls the library from inside its own callbacks, and checks what each call may do there.

`tests/sanitize.py` isn't part of `tests/all.py`. It compiles the same source with `rustc` and its address sanitizer, and runs programs, clingo's Python tests and `callbacks.py` with that. `tests/sanitize.py thread` does the same with the thread sanitizer and searches by several threads, which start at once and have short rounds there.

`tests/codegen.py` checks our fork's usual compiler, and the second one if it is built, by comparing what random programs print with the same programs from `rustc`. A mistake there could make any program wrong, and no proof covers it.

`tests/speed.py CLINGO` measures the problems of [the table above](#speed-and-memory-next-to-clingo) with one build and clingo.

## Crates

| Crate | What it does |
|---|---|
| `text` | Parses programs into trees, from which it makes rules, and `capi` clingo's syntax trees |
| `grounder` | Replaces variables by values |
| `search` | Finds models by conflict-driven clause learning, with loop checks and two ways to the least cost, and writes proofs that it missed none |
| `stable` | Checks a model, and has the proof |
| `minimal` | Checks a model of a program with disjunctions, and has the proof |
| `tables` | Compact tables and lists that others use |
| `engine` | Puts these together: files, options, solving in steps, and all formats |
| `cli` | The command |
| `capi` | The library with clingo's C interface. A small part is in C, from when Rattle couldn't call C's function pointers |

## License

[Apache 2.0](LICENSE), as Rattle has. The compiler, the library and clingo aren't part of this repository, and have their own licenses. One file has tables from clingo's parser, for the text of syntax errors: [`states.rs`](crates/text/src/states.rs), which `toolchain/states.py` writes. It is under clingo's MIT license, which it has at the top.
