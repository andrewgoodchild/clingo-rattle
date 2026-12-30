# The language, the command and the library

What this solver takes from clingo, and where the two differ. [Potassco's guide](https://github.com/potassco/guide) explains the language itself.

## The command

```
build/clingo [NUMBER] [-q] [--text] [--proof FILE] [--opt-mode=optN] [-c NAME=TERM].. [FILE]..
```

`--text` prints the ground program instead of answers. `--proof` writes a proof to the file that there are no more answers, or that none is better.

`NUMBER` is how many models to print, 1 by default, and 0 for all. If models have costs, each one printed is better than the last, and the default is 0. The exit status is 10 if there is a model, 20 if there is none, 30 if there are some and all or the best were found, and 65 after an error. After Ctrl-C, SIGTERM or the end of `--time-limit`, it ends its output as usual, and 1 is added to the status. A second signal ends it at once.

Clingo's options are there as well: brave and cautious consequences, projection, all modes for costs, `--stats`, JSON and the other formats for answers, time limits, and the output as text, `aspif`, reified facts or `smodels`. `build/clingo --help` lists them. Options about how clingo searches, such as `--configuration`, are accepted and change nothing, but a value that clingo refuses is refused here too.

`-t 4` searches with four threads, which trade short clauses that they have learned whenever one restarts. If answers have costs, one thread in four raises the least cost that is still possible, and the others look for better answers. `--print-portfolio` shows how each one searches. With `--proof`, one thread does all the work.

`--lemma-out` writes what a search has learned, and `--lemma-in` reads it again.

`--mode=clasp` reads `aspif`, `smodels`, DIMACS (also with weights) and OPB.

## The language

Facts, rules, constraints, `not` and `not not`, choices with bounds, comparisons and chains of them, arithmetic, intervals, pools, function terms, strings, tuples, `#const` and `#show`.

### Heads

A choice can have any bounds, as in `1 < {a; b; c} != 3.`, and a head can also be `#count`, `#sum`, `#sum+`, `#min` or `#max` over atoms that may be chosen, as in `#sum{C,X : take(X) : cost(X,C)} <= 9.` In a head, `not a`, `#true`, `#false` and comparisons work as well. The parsers write all of these in other words, such as a free choice and a constraint, which `groundcheck --show` prints. [`exams.lp`](../tests/programs/exams.lp) is an example.

Disjunctions in heads, `a ; b`, `a | b` or `a , b`, also with conditions, as in `color(X,C) : c(C) :- node(X).` Facts don't have to settle a condition, there or in a choice with bounds. An interval or a pool means "and", as in clingo, so `p(1..2) ; q.` has the answers `{p(1), p(2)}` and `{q}`. `--proof` refuses a condition that depends on the disjunction's own heads, and an interval or a pool with a variable that only the condition has.

### Aggregates in bodies

A body can have `#count`, `#sum`, `#sum+`, `#min` and `#max`, with guards on both sides, `not` before them, and `N = #sum{..}` to get the total. `#min` and `#max` compare any terms, in clingo's order, and give `#sup` and `#inf` if there is nothing to compare. An aggregate with too many different totals gives an error.

An aggregate can depend on the head of its own rule, as in this program, where one company controls another if it owns more than half of it, together with the companies that it controls:

```
controls(X,Y) :- company(X), company(Y), X != Y, #sum+{S : owns(X,Y,S); S,Z : controls(X,Z), owns(Z,Y,S)} > 50.
```

Such an aggregate can't hold only because of the head that it gives, so `a :- #count{1 : a} > 0.` doesn't make `a` true. With `not not` before it, it can, as in clingo. For `!=`, and for a `#sum` with negative numbers, the grounder writes other rules, which [Alviano, Faber and Gebser](https://arxiv.org/abs/1507.03923) found. `--proof` refuses these. `groundcheck` also refuses some that the solver takes. One is a distance such as `d(Y,D) :- node(Y), D = #min{C+1 : d(X,C), edge(X,Y)}.` on a graph with a cycle, unless the rule has a limit such as `D < 10`.

### Conditions in bodies

A condition in a body says "all of these". This rule says that a thing can be out once all that stood on it is:

```
out(X,T) :- take(X,T); out(Y,T-1) : on(Y,X).
```

A condition ends at `;` or `.`, and a comma continues it. What is before the `:` can depend on the head of its own rule, as `out` does here. What is after it can too, but then `--proof` gives an error. [`plan.lp`](../tests/programs/plan.lp) is an example.

### Costs

`#minimize`, `#maximize` and weak constraints, with priorities. As in clingo, a weight or a priority that isn't a number costs nothing. [How fast this is](speed.md#with-proofs-and-with-costs) depends on the problem.

### Classical negation

`-p(X)` is an atom of its own, which says that `p(X)` is false. No answer has both. As in clingo, that takes a constraint `:- p(X), -p(X).` for each such predicate. The solver and the checker each add their own, `--text` and `groundcheck --show` print it, and `not_both_of_read` in [`RoundTrip.lean`](../lean/Grounding/RoundTrip.lean) proves that it is enough. [`birds.lp`](../tests/programs/birds.lp) is an example.

### Statements

`#show t : body.` shows the term `t` where the body holds. No proof covers that: the grounder works it out from the atoms of an answer that was checked.

`#program`, `#include` with `<incmode>` too, `#external` with its three values, `#defined`, `#project`, `#heuristic`, `#edge` and `#theory` work as in clingo. `#script` and `@f(..)` need [the library](#the-library), since `build/clingo` by itself has no Python or Lua.

### What the Lean checker takes

The Lean checker doesn't cover all of that. It refuses programs with `#include`, `#theory`, `#edge` and externals that aren't false. It could also refuse a right grounding that was simplified in a way it doesn't follow, though the tests know of no such case. `--proof` writes nothing for consequences and projected answers.

## Where clingo loses answers

Clingo 5.8.3 itself loses answers of some of these programs, unless it is run with `--eq=0`. One is `b ; c. {c} :- not a. b ; d :- not d. a :- d. c ; d :- b. {d} :- not not b, a.` It has the answers `{b, c}` and `{a, b, d}`, by the definition and by `--eq=0`, and clingo gives only the first. So the tests use that option.

Clingo also loses answers of some programs whose conditions or aggregates depend on their own heads. `tests/judge.py` compares both solvers with the definition on small random programs of that kind. This solver was right on all of the last 8,000, and clingo was wrong on about 1 in 300.

In two more cases, clingo 5.8.3 contradicts itself with every option that we tried, and this solver doesn't follow it:

- **Bounds of a choice whose conditions depend on its own atoms.** Clingo finds no answer to `2 {a; b : a}.`, but it finds `a b` if the bound is written as constraints: `{a; b : a}. :- not a. :- not b.` The tests compare with the second form.
- **`#sum+` in a head** counts negative numbers there as `#sum` does. `#sum+{X : a(X) : X = -1..2} > 2.` has the answer `{a(-1), a(1), a(2)}` here, and in clingo only if the head is written as a choice and a constraint.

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
- **Platforms** other than macOS on Apple silicon, for the library. The command also runs on Linux if [ordinary Rust](building.md#building) builds it.
