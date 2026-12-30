# What is proved, and how to check it

The [README](../README.md) has the short version. This is the full one: what each checker promises, where that ends, and how to use the checkers in Lean.

Some words that it uses:

- A **ground program** has no variables. The *grounder* makes one from a program by replacing each variable by the values that it can have.
- An **atom** is a statement that can be true or false, such as `colour(france,2)`. A **model** is the set of those that are true.
- A **stable model**, or **answer**, satisfies all rules, and each of its atoms has a reason that doesn't rest on itself.
- An **aggregate** is a condition on many atoms at once, such as `#count{X : p(X)} >= 2` or `#sum`.

## What is proved

`stable::check(rules, model, order)` in [`crates/stable`](../crates/stable/src/lib.rt) promises that if it returns `true`, then `model` is a stable model of the ground program `rules`. [`specs/Lib.antt`](../crates/stable/specs/Lib.antt) defines that:

- The model satisfies each rule.
- Every set that is closed under the rules, with `not` read in the model, has all of the model's atoms. So no atoms are there only because they support each other.

The proof is in `crates/stable/proofs`. It also shows that the checker always ends.

`./rattle.py library` proves the parts of Rattle's library below it, and `./rattle.py verdict` links those theorems with the checker's for [a small program that calls it](../tests/verified/src/main.rt). So the proof rests on no contract that is only assumed, nor on the modules that the library lists as unproved.

The search passes the checker a list of rules that derive the model's atoms in order. If a bug in the search gives a wrong model or list, the program stops with an error, and prints nothing wrong.

With many answers, going through all rules for each takes too long. So after the first eight, `stable::Follow` is told only what has changed since the last answer: which atoms, and for each new one, a rule that derives it and a rank. It looks again at the rules that mention these atoms. If its `settle` returns `true`, then its model is stable in the same sense as above, whatever it was told, and that is proved too. The program prints that model.

A program with disjunctions such as `a ; b :- c.` goes to `minimal::check(rules, eithers, model, steps)` in [`crates/minimal`](../crates/minimal/src/lib.rt) instead, which is proved too. If it returns `true`, then `model` satisfies each rule, and no proper subset of it is closed under the rules, with `not` read in the model. A list of derivations can't show that, since `a ; b.`, `a :- b.` and `b :- a.` have the answer `{a, b}` though neither atom can be derived first. So the search looks for a smaller set, and if there is none, it passes on the clauses that show it. Each follows from the rules and from earlier clauses, and the last one is empty.

## What isn't proved

- **That no answer is missing, or better.** `UNSATISFIABLE`, that there are no more models, and `OPTIMUM FOUND` rest on the search alone, unless you have `groundcheck` read the proof that `--proof` writes, as below.
- **The parser and the grounder.** The proof is about the ground program that they give. `groundcheck`, below, can check the grounder's work on one program at a time.
- **What `#show` prints.** Only which atoms are true is checked, and not which of them, or which terms, are shown.
- **How aggregates become rules.** The checkers in `stable` and `minimal` know no aggregates. The grounder turns each into ordinary rules over hidden atoms, which `--text` doesn't show. That `#max` is at least 3 says that some element counts whose first term is at least 3, so `#min` and `#max` become a `#count` of such elements that has to be at least 1. `--text` prints them that way, where clingo prints `3<=#max{..}`. `groundcheck` reads both, and `aggWays_spec` in [`Aggregate.lean`](../lean/Grounding/Aggregate.lean) proves that they say the same, from the proof in [`Order.lean`](../lean/Grounding/Order.lean) that any two terms are in order. For `N = #max{..}` each possible value has such a list, so many values make for a long text: 11 MB for 1,000 of them, whose proof takes 17 seconds to check. Only `groundcheck` with a proof from `--proof` covers this step, since it checks the answers themselves.
- **What scripts and propagators do.** Atoms of a theory, clauses that a propagator adds and externals that a program sets are taken as they are given. The rules around them are checked as always.
- **The program around the checker.** `rattle.py build` compiles all of the source without its proofs. The checker in it has the source that is proved, but no theorem covers the executable.
- **The ARM64 machine code.** It comes from one of the two compilers in our fork of [`xymoxy/rattle`](https://github.com/xymoxy/rattle), as [Building](building.md#building) says. What both write is tested and not proved.

`tests/compare.py` covers these by comparison with official clingo.

## Checking the grounding

[`lean/`](../lean) has a second checker, in Lean 4 with no libraries. It reads a program and its ground version, and accepts only if both have the same answers:

```
$ build/clingo --text program.lp > ground.lp
$ lean/.lake/build/bin/groundcheck program.lp ground.lp
ACCEPTED: both programs have the same answers
```

The theorem is `checkTask_sound` in [`Cost.lean`](../lean/Grounding/Cost.lean): if `checkTask P Q` succeeds, then both programs have the same answers, each of these costs the same in both, and the same ones are optimal. It uses only Lean's standard axioms. A program there means all instances of its rules, with any ground term for each variable and with integers of any size, as [`Semantics.lean`](../lean/Grounding/Semantics.lean) defines. An answer is a set that is closed under the rules while no smaller one is, and a smaller set is tried with its own totals in the aggregates, as clingo does. [`Textbook.lean`](../lean/Grounding/Textbook.lean) proves that it is enough to read them in the answer if no aggregate depends on its own rule's head. [`Reading.lean`](../lean/Grounding/Reading.lean) and [`Lower.lean`](../lean/Grounding/Lower.lean) prove the same for one aggregate at a time, so the checker looks at smaller sets only for those that do.

- **What to trust:** Lean and its compiler, `Semantics.lean`, and that the checker reads your program as you mean it. You can look at that, as the next section says.
- **Overflow is refused.** Clingo and this solver wrap at 32 bits, so `p(2147483647+1).` gives `p(-2147483648)`. That isn't what the program says, and the checker refuses it.
- **Disjunction** `a ; b :- c.` stands for a rule for each head, which gives it if the others are absent. `Semantics.lean` defines that. The absence is read in the smaller set as well as in the answer, which is what sets it apart from `a :- c, not b.` In a head such as `a : c ; b`, the checker takes a condition `c` that is still open, if no head's predicate can lead to that of `c`.
- **A condition in a body** `a :- b(X) : c(X).` is, in `Semantics.lean`, an aggregate over the instances of `c`. [`Conditional.lean`](../lean/Grounding/Conditional.lean) proves that this means what it should: for each `X`, if `c(X)` holds, then `b(X)` does.
- **It may refuse a correct grounding**, if it was simplified in a way that the checker doesn't know. In random tests this happens with about 1 in 30 of clingo's.
- **It takes clingo's output too**, from `clingo --text`, for the same language. A program with `_` can fail, since clingo may add atoms of its own for it; name the variable instead. Where a condition starts with `-a`, clingo writes `:-a`, which neither clingo nor the checker reads as a condition; a space after the `:` helps. For a choice whose lower bound is above its upper one, clingo 5.8.3 prints no bounds, and the checker refuses that. It also can't read what clingo writes as `#delayed` for an aggregate such as `#count` or `#sum` in a head, or for a condition in a body that depends on its rule's own head. Of the programs in [`tests/programs`](../tests/programs), it refuses clingo's text for `blocks.lp`, because of a `_`, and for `exams.lp` and `plan.lp`, because of these two. It takes our own text for all three.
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

This is about the program with its variables, and not only about its ground version. The theorem is `checkAnswers_sound` in [`Certificate.lean`](../lean/Grounding/Certificate.lean): if `checkAnswers P Q proof` succeeds, and the proof is about all answers, then the answers of `P` are exactly those that the proof lists, and no two of those are equal. What to trust is the same as above, and neither the solver nor the proof is part of it.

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

Constants are filled in, `{a; b} 1` becomes `{a; b} <= 1`, each `_` gets a name, and there are parentheses wherever the order of operators matters. This text says all about what was read: `shown_of_read` in [`RoundTrip.lean`](../lean/Grounding/RoundTrip.lean) proves that it is read as the very same program, and `shown_injective` that no two programs that the parser can give have the same text. So you don't have to trust the parser, `Parse.lean`, but only `Show.lean`, which is shorter and just writes.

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

The theorems are `checkAnswers_optimum` and `checkAnswers_optima` in [`Certificate.lean`](../lean/Grounding/Certificate.lean), and `checkAnswers_shown` has all that is shown. `Semantics.lean` defines what an answer costs, and when one is optimal: it is an answer, and no other one costs less at some priority and the same at each higher one. The checker works out the costs from the program, and doesn't rely on those that the solver prints.

Inside the solver and the checker, `:~ body. [W@P,T]` is a rule for a hidden atom `#cost(W,P,T)`. So the checker in `stable` covers which costs an answer pays, with no change to it or to its proof. `Cost.lean` proves that these atoms change nothing else.

There are two searches for the best answer, which take turns and share the best one so far. One looks for ever cheaper answers. The other assumes that nothing that costs more is true, and finds small groups of literals of which at least one has to be, as clingo does with `--opt-strategy=usc`. Each group raises what an answer costs at least. It begins with the literals that cost the most, and adds cheaper ones once there is an answer without these. New variables count how many of a group are true, so that no cost is lost. The proof says what these variables count, and which costs they stand for. The checker works out what that adds up to, and `costOk_sound` proves that this is never more than an answer costs.

## Earlier work

Proofs that there is no answer, for ground programs, aren't new. [ASP-DRUPE](https://arxiv.org/abs/1907.10389) introduced them, and [Philipp](https://arxiv.org/abs/2611.28704) has verified checkers for clingo's own search, which cover more of the language, and optimization. They leave the grounding to trust. [CertiFOX](https://arxiv.org/abs/2607.21199) has a grounder that writes proofs, for classical logic.

[LeanASP](https://arxiv.org/abs/2612.15324) is the closest to our checker in Lean. It defines stable models in Lean 4, with disjunctions, choices, aggregates and a grounder, and proves that the best-known ways to define them agree, which we don't. Its definitions can be run and find answers themselves, for small programs. Ours are there to check what a solver has found, with proofs that none is missing or better.

[Anthem](https://arxiv.org/abs/2507.11704) answers another question: whether a program does what a specification says, or the same as another program, for all inputs. It translates a part of clingo's language to first-order logic, and has a theorem prover look for the proof. `groundcheck` is about one program with its input.
