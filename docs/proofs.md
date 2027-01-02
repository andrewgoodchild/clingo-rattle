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

- **That no answer is missing, or better.** `UNSATISFIABLE`, that there are no more models, and `OPTIMUM FOUND` rest on the search alone, unless you use `groundcheck`, as below.
- **The parser and the grounder.** The proof is about the ground program that they give. `groundcheck`, below, can check the grounder's work on one program at a time.
- **What `#show` prints.** Only which atoms are true is checked, and not which of them, or which terms, are shown.
- **How aggregates become rules.** The checkers in `stable` and `minimal` know no aggregates. The grounder turns each into ordinary rules over hidden atoms, which `--text` doesn't show. That `#max` is at least 3 says that some element counts whose first term is at least 3, so `#min` and `#max` become a `#count` of such elements that has to be at least 1. `--text` prints them that way, where clingo prints `3<=#max{..}`. `groundcheck` reads both, and `aggWays_spec` in [`Aggregate.lean`](../lean/Grounding/Aggregate.lean) proves that they say the same, from the proof in [`Order.lean`](../lean/Grounding/Order.lean) that any two terms are in order. For `N = #max{..}` each possible value has such a list, so many values make for a long text: 11 MB for 1,000 of them, whose proof takes 17 seconds to check. Only `groundcheck` with a proof from `--proof` covers this step, since it checks the answers themselves.
- **What scripts and propagators do.** Atoms of a theory, clauses that a propagator adds and externals that a program sets are taken as they are given. The rules around them are checked as always.
- **The program around the checker.** `rattle.py build` compiles all of the source without its proofs. The checker in it has the source that is proved, but no theorem covers the executable.
- **The ARM64 machine code.** It comes from one of the two compilers in our fork of [`xymoxy/rattle`](https://github.com/xymoxy/rattle), as [Building](building.md#building) says. What both write is tested and not proved.

`tests/compare.py` covers these by comparison with official clingo.

## Printing only what is checked

`groundcheck --solve SOLVER PROGRAM [OPTION ..]` does all that the next sections explain in one step:

```
$ lean/.lake/build/bin/groundcheck --solve build/clingo cases/roster.lp
Answer: 1
works(ana,1,day) works(ana,2,night) ..
Costs: 9@0
CHECKED: this answer is optimal, and costs 9@0
```

It reads the program itself, has the solver write a proof and a ground program, and throws away all else that the solver prints, except for messages on stderr. The answers that it prints come from the proof, after they were checked. So the solver isn't trusted at all, nor is the compiler that built it. If something in it is wrong, then this says `REFUSED` or `UNDECIDED`, and shows no answer. `tests/solve.py` tries that with solvers that lie.

- **The options** are the solver's own, such as `0` for all answers or `--opt-mode=optN`. None of them can make the result wrong, since it is always about the program in the file. `-c` would change that program, so it is an error.
- **A search that stops early** has a proof as well, which only says that these are answers. `checkAnswers_some` in [`Certificate.lean`](../lean/Grounding/Certificate.lean) is the theorem. The result then says that there may be others, and better ones if they have costs.
- **`#show p/n.`** picks the atoms that are printed. [`Select.lean`](../lean/Grounding/Select.lean) reads these statements, and can only leave out atoms. No theorem says that it reads them as clingo does. Terms from `#show t : body.` are left out, with a note.
- **It takes longer,** as the solver runs twice, and checking can take as long as the search. It refuses the parts of the language that `groundcheck` doesn't know.
- **If a body has `not p(_)`,** then the solver gets the program as the checker has read it, without `#show` or `#heuristic`. In a condition or with an interval, `not p(_)` can't be checked, nor can `not not p(_)`, and it says so.

## Why there is no answer

`groundcheck --why SOLVER PROGRAM [SECONDS]` says what in a program without answers can't hold together. Here is the map of five countries with three colours:

```
$ lean/.lake/build/bin/groundcheck --why build/clingo tests/programs/map.lp
1 <= {colour(C, 1..3)} <= 1 :- country(C).
  1. C = belgium
  2. C = france
  3. C = germany
  4. C = luxembourg
:- border(A, B), colour(A, X), colour(B, X).
  5. A = belgium, B = france
  ..
  10. A = germany, B = luxembourg
Without one of these, the others allow an answer, with all other constraints and bounds left out:
  1. colour(france,3) colour(germany,2) colour(luxembourg,1)
  ..
CHECKED: the program has no answer, since these 10 clash, and none can be left out
```

So these four all border each other, and the Netherlands don't matter. With `wait = 12` in [`trains.lp`](../cases/trains.lp), it names four of the six trains, all on the same section.

A *part* is a constraint, or the bounds of a choice, for some values of its variables. These can only rule answers out, so a program has an answer if one is left with more parts. The theorem is `checkConflict_sound` in [`Conflict.lean`](../lean/Grounding/Conflict.lean):

- The program has no answer, and neither has the one with only these parts and all rules that aren't parts.
- Without any one of them it has the answer that is printed, and so each selection that lacks one has an answer.

What to read for this, besides the next section's list, is `only` in that file, which says what is left of a program with only some of its parts. How the parts are found isn't trusted: [`Suspects.lean`](../lean/Grounding/Suspects.lean) has the solver name what its answers break, adds that until there is no answer, and then leaves out what it can.

- **It is one conflict, and not always the smallest.** None of its parts can go, but another conflict may have fewer. After you mend this one, there may be others.
- **An answer that is printed isn't one of your program.** It shows that a part is needed, and ignores all constraints that aren't in the list.
- **The values are those of variables that the program's data gives,** such as the countries above and not the colours. If there are more than 100 parts, or the time is up, it names whole rules instead.
- **If it has no parts,** then other rules leave no answer, such as `a :- not a.`, and it only says so.
- **It can take long,** since it solves many variants of the program. It looks for 60 seconds unless you say otherwise, and takes the time to check what it found on top of that. If the solver can't tell that there is no answer, then nor can this. That some part can't be left out may stay open, and then it says that perhaps fewer clash.

`tests/why.py` has official clingo confirm each of these claims for random programs, also with solvers that lie.

## What is left to trust

With `--solve` and `--why`, these are left:

- **What a program means,** in [`Semantics.lean`](../lean/Grounding/Semantics.lean) and [`Syntax.lean`](../lean/Grounding/Syntax.lean). It gives the same answers as the two best-known definitions, [as the next section says](#is-our-definition-the-usual-one), and the tests compare with official clingo. Neither proves that clingo does the same with every rule.
- **That your program was read as you mean it.** [`--show`](#seeing-what-the-checker-has-read) prints what was read. Whether the rules describe your problem is something that only you can tell.
- **That the theorems say what this page says.** [`statements.txt`](../tests/statements.txt) has them, with each definition that they use, as Lean prints them. `tests/kernel.py` fails if one of these changes, also if only a definition does. So a theorem can't be weakened without showing up in that file. That it was right to begin with is for people to read.
- **Lean's logic.** The theorems use only its three standard axioms. `tests/kernel.py` has [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel in Rust, check them and all that they use from Lean's library, so a mistake in Lean's own kernel would have to be in both.
- **Lean's compiler,** which made the program `groundcheck` from the functions that the theorems are about, and its runtime and the computer below it. No second kernel helps with that.
- **About 40 lines in [`Main.lean`](../lean/Main.lean)** that read the files, call the checker and print what it accepted, and as many for `--why`.

## Is our definition the usual one?

If [`Semantics.lean`](../lean/Grounding/Semantics.lean) said something else than people mean by an answer, every theorem here would be about the wrong thing. So two files compare it with definitions by others:

- **For every program,** [`Formulas.lean`](../lean/Grounding/Formulas.lean) turns each instance of a rule into a logical formula, as papers about clingo do, and proves that our answers are the *equilibrium models* of these formulas (Pearce), and also their stable models by the *reduct* of Ferraris. There are no conditions: it covers infinitely many instances, disjunctions, choices, and aggregates that depend on their own rule's head. The theorems are `Program.stable_iff_equilibrium` and `Program.stable_iff_ferraris`.
- **Against code by others,** [`LeanASP.lean`](../lean/Grounding/LeanASP.lean) has the definitions of [LeanASP](https://github.com/pudumagico/LeanASP), copied word for word. `stable_iff` and `stableD_iff` prove that its normal and disjunctive programs have the same answers by our definition. Those have no variables, choices or aggregates. `equilibrium_iff` proves that its equilibrium models are those of `Formulas.lean`, for any finite list of formulas.

What is left to read is how a rule becomes a formula: `FormulaOf`, and the few definitions before it. That is where a mistake about clingo's language could still be, such as in what a condition in a head means.

## Grounding with a proof

`groundcheck --ground PROGRAM` is a grounder of its own, and needs no solver:

```
$ lean/.lake/build/bin/groundcheck --ground program.lp > ground.lp
$ clingo ground.lp 0
```

The theorem is `ground_sound` in [`Ground.lean`](../lean/Grounding/Ground.lean): whatever it prints has the same answers as your program, at the same costs, and reads as just the program that the theorem is about. So with this, a mistake in clingo's grounder, or in ours, can't matter. How it finds the instances isn't proved. It looks at its own result with the checker of the next section, and prints nothing if that refuses.

- **It may fail,** and says so. No theorem promises a result for every program that has a finite ground version. In random tests, it refuses fewer than 1 in 100, which have disjunctions with unusual conditions. It stops at 1,000,000 atoms or 10,000 rounds, where a program may have no finite ground version.
- **It is slow,** since it looks at all instances again in each round. `cases/trains.lp`, with 37,800 ground rules, takes about 4 seconds.
- **It leaves out `#show`,** so the solver shows every atom. If a program has both `p(..)` and `-p(..)`, the rule that keeps them apart is printed with its variables.

**The solver's own grounder isn't proved,** and doesn't have to be: `--solve` checks what it gave for your program. A proof of its 5,700 or so lines in Rattle would say no more about the results than that.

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
- **Two programs are compared, not a program and a run,** unless you use `--solve`. Also, `not not a` is written back from the hidden atom that the solver uses for it.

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
- **The search has to finish.** Unless there is no answer, that takes the option `0`, which asks for all of them. If it stops earlier, then the proof only says that what it lists are answers.
- **The proof has to come from this solver.** Clingo doesn't write one.

## Seeing what the checker has read

If the checker misread a program, its proof would be about another one. `--show` prints the program that it has read:

```
$ lean/.lake/build/bin/groundcheck --show program.lp
```

Constants are filled in, `{a; b} 1` becomes `{a; b} <= 1`, each `_` gets a name, `not p(_)` becomes `0 != 0 : p(_X1)`, which says that there is no such atom, and there are parentheses wherever the order of operators matters. This text says all about what was read: `shown_of_read` in [`RoundTrip.lean`](../lean/Grounding/RoundTrip.lean) proves that it is read as the very same program, and `shown_injective` that no two programs that the parser can give have the same text. So you don't have to trust the parser, `Parse.lean`, but only `Show.lean`, which is shorter and just writes.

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

[LeanASP](https://arxiv.org/abs/2612.15324) is the closest to our checker in Lean. It defines stable models in Lean 4, with disjunctions, choices, aggregates and a grounder, and proves that the best-known ways to define them agree. We [prove that ours agrees with its definitions](#is-our-definition-the-usual-one), which we copied for that. They can be run and find answers themselves, for small programs. Ours are there to check what a solver has found, with proofs that none is missing or better.

[Anthem](https://arxiv.org/abs/2507.11704) answers another question: whether a program does what a specification says, or the same as another program, for all inputs. It translates a part of clingo's language to first-order logic, and has a theorem prover look for the proof. `groundcheck` is about one program with its input.
