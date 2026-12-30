# clingo-rattle

You describe a puzzle or a planning problem as a set of rules, and this program finds the solutions. What sets it apart is that you don't have to trust the search: before a solution is printed, a small checker has to accept it, and there is a mathematical proof that this checker never accepts a wrong one. [Why believe it?](#why-believe-it) says exactly what that covers.

It is a new implementation of [clingo](https://potassco.org/clingo/), a widely used solver of this kind, in [Rattle](https://github.com/anthropics/rattle), a language like Rust in which code can be proved correct.

It is an experiment. It only runs on Macs with Apple silicon, and building it for the first time takes hours. It isn't affiliated with Potassco, who make clingo, or with Anthropic, who made Rattle.

## An example

Can this map be coloured with three colours, so that neighbours always differ? [`map.lp`](tests/programs/map.lp) asks that in clingo's language, which is called *answer set programming*:

```prolog
#const n = 3.

country(belgium; france; germany; luxembourg; netherlands).
border(belgium, (france; germany; luxembourg; netherlands)).
border(france, (germany; luxembourg)).
border(germany, (luxembourg; netherlands)).

% Each country gets exactly one colour.
1 { colour(C, 1..n) } 1 :- country(C).

% No two neighbours have the same one.
:- border(A, B), colour(A, X), colour(B, X).

#show colour/2.
```

Read `:-` as "if". A rule with nothing before it says what must not happen. The last line picks what to print. Nothing here says *how* to find a colouring. That is the solver's job:

```
$ build/clingo tests/programs/map.lp
UNSATISFIABLE

$ build/clingo -c n=4 tests/programs/map.lp
Answer: 1
colour(belgium,4) colour(france,3) colour(germany,2) colour(luxembourg,1) colour(netherlands,1)
SATISFIABLE
```

(Some lines are left out.) So three colours aren't enough, but four are. The same language is used for timetables, plans and configurations, where there are far too many combinations to try them all.

## Why believe it?

The two results above need different evidence.

**"Here is a colouring"** is easy to check, however hard it was to find. The solver works in three steps:

1. **Grounding** replaces variables such as `C` by each value they can have. The result is a *ground program*.
2. **The search** looks for an answer, with much clever and changing code that nobody has proved.
3. **The checker** goes through the ground program and confirms the answer. This is the part that is proved, in Rattle. If the search makes a mistake here, the program stops with an error and doesn't print the answer.

An answer is a *stable model*: a set of facts that satisfies every rule, and in which each fact has a reason that doesn't go round in circles. That definition is [written out formally](crates/stable/specs/Lib.antt), and the proof is about exactly that.

**"There is no colouring"** is harder, since there is nothing to look at. It could be true, or the search could have missed one. For that the solver can write down its reasons, and `groundcheck`, a separate checker written and proved in [Lean](https://lean-lang.org), goes through them:

```
$ build/clingo --proof map.proof tests/programs/map.lp
$ build/clingo --text tests/programs/map.lp > map.ground
$ lean/.lake/build/bin/groundcheck tests/programs/map.lp map.ground map.proof
ACCEPTED: the program has no answer
```

It starts from the program as you wrote it, so it covers the grounding too. Here is who checks what:

| Claim | Checked by | When |
|---|---|---|
| This is an answer of the ground program | The proved checkers in Rattle | Always, before it is printed |
| The ground program means the same as yours | `groundcheck` | If you run it |
| There is no answer, or no other one | `groundcheck`, with `--proof` | If you run it |
| This answer is the best one, if answers have costs | `groundcheck`, with `--proof` | If you run it |

**What you still have to trust.** The proof in Rattle is about the checker's source code. No theorem covers the finished program: the compiler for Macs is tested, not proved. With `groundcheck`, you trust Lean and our definition of what a program means, but neither the solver nor its reasons. It doesn't cover the whole language, and refuses what it doesn't know. [What is proved](docs/proofs.md) has the theorems, their limits and earlier work by others.

## Next to clingo

It takes nearly all of clingo's language and options, and also builds `libclingo.dylib`, a library that clingo's own command, Python module and Lua scripts run on unchanged. All of clingo's own tests that we ran on it pass.

**What is missing** is mostly control over the search: options such as `--configuration` are accepted but do nothing. [The language guide](docs/language.md) has the full list of what works and what differs.

**Speed** depends on the problem. These are seconds of processor time and memory at the peak, with the [optional second compiler](docs/building.md#building) for this solver and default settings for clingo:

| Problem | This | clingo 5.8 |
|---|---|---|
| Smallest cover of a graph with 100 nodes | 0.00 s, 7 MB | over 40 s, 31 MB |
| All 14,200 ways to place 12 queens | 0.94 s, 11 MB | 1.56 s, 17 MB |
| Proving that 10 pigeons don't fit in 9 holes | 0.47 s, 9 MB | 0.67 s, 12 MB |
| 3 colours for a graph with 500 nodes | 0.03 s, 9 MB | 0.02 s, 12 MB |
| All 262,144 ways to choose from 18 things | 0.06 s, 5 MB | 0.04 s, 8 MB |
| Reachability among 400 nodes, only grounding | 0.17 s, 58 MB | 0.50 s, 28 MB |

Clingo is faster at some hard problems, such as schedules, and gains more from several threads. It also has other settings, which can be faster than its defaults. Nothing as large as the problems in solver competitions was tried. [Speed and memory](docs/speed.md) has all measurements.

## What we learned about Rattle

**What it is.** Rattle looks and works much like Rust, but a function can also have a *contract* that says what it promises, with a proof that it keeps to it. This is the contract of our checker:

```
pub fn check(rules: &[Rule], model: &[bool], order: &[usize]) -> bool
    ensures { result ≡ true → specs.Stable rules.now model.now }
```

In words: if the result is `true`, then the model is stable. Proofs are optional for each part of a program. Rattle is a research preview that Anthropic doesn't maintain, and it isn't meant for production.

**Why a solver is a good project for it.** Answers are hard to find and easy to check, so a small proof covers every answer, whatever the search does. What there is to prove has a short, exact definition. Solvers need speed, which tests the compiler. And clingo is there to compare with, which finds mistakes in all that isn't proved.

**What worked well**

- **Proving only the checkers.** They have about 800 lines of code, with 1,600 of definitions and proofs. The other 31,000 or so lines can change without touching these.
- **It is close to Rust.** Rust's own compiler takes nearly all of the source as it is, so we could use its tools to look for mistakes. The grounder and the search have no `unsafe` code.
- **Checking is quick.** The proofs of our checkers take seconds, and those of Rattle's library a few minutes, once.

**What didn't**

- **The proof stops early on a Mac.** In Anthropic's compiler, the part that generates machine code is proved, but only for Linux on x86-64. We use a community version for Macs, and one of our own changes to it produced wrong code, which only tests showed.
- **Many bugs were outside of what is proved,** such as wrong groundings and a lost answer. A proof says nothing about what its contract leaves out: a checker that always says `false` would keep to ours, too.
- **It is slower than Rust, and much to set up.** Rust's compiler makes the same source run in 19% less time than Rattle's usual one. There is no package manager, and we needed [our own fork](https://github.com/andrewgoodchild/rattle) of the compiler.

Our advice is to look for a small checker, prove that, and test the rest hard. [The longer version](docs/rattle.md) has more on each point.

## Try it

You need a Mac with Apple silicon, Rust, Python 3, Xcode's command line tools and, for `groundcheck`, [elan](https://github.com/leanprover/elan).

```
toolchain/bootstrap.sh       # fetches and builds the Rattle compiler in ../rattle, which takes hours
./rattle.py build            # builds the solver, build/clingo
(cd lean && lake build)      # builds groundcheck
build/clingo -c n=4 tests/programs/map.lp
```

[Building and testing](docs/building.md) explains how to check the proofs yourself, build the library, and run the 20 test suites, most of which compare with official clingo. It also has a map of the source code. More example programs are in [`tests/programs`](tests/programs).

## More to read

- [What is proved, and how to check it](docs/proofs.md)
- [The language, the command and the library](docs/language.md)
- [Speed and memory](docs/speed.md)
- [What we learned about Rattle](docs/rattle.md)
- [Building and testing](docs/building.md)

## License

[Apache 2.0](LICENSE), as Rattle has. The compiler, the library and clingo aren't part of this repository, and have their own licenses. One file has tables from clingo's parser, for the text of syntax errors: [`states.rs`](crates/text/src/states.rs), which `toolchain/states.py` writes. It is under clingo's MIT license, which it has at the top.
