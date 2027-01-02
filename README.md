# clingo-rattle

You describe a puzzle or a planning problem as a set of rules, and this program finds the solutions. What sets it apart is that you don't have to trust the search: before a solution is printed, a small checker has to accept it, and there is a mathematical proof that this checker never accepts a wrong one. [Why believe it?](#why-believe-it) says exactly what that covers.

It is a new implementation of [clingo](https://potassco.org/clingo/), a widely used solver of this kind, in [Rattle](https://github.com/anthropics/rattle), a language like Rust in which code can be proved correct.

It is an experiment. Built with Rattle, it only runs on Macs with Apple silicon, and the first build takes hours. Ordinary Rust builds the same source [in seconds, on Linux too](#try-it). It isn't affiliated with Potassco, who make clingo, or with Anthropic, who made Rattle.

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
$ lean/.lake/build/bin/groundcheck --solve build/clingo tests/programs/map.lp
CHECKED: the program has no answer
```

This runs the solver, throws away what it prints, and prints only what the checker has confirmed itself. It starts from the program as you wrote it, so a mistake in the parser, the grounder, the search or the compiler that built the solver can make it refuse, but not print a wrong result.

It can also say why there is none:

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
CHECKED: the program has no answer, since these 10 clash, and none can be left out
```

(Some lines are left out.) These four countries all border each other, so they need four colours. The Netherlands aren't part of the problem.

Here is who checks what:

| Claim | Checked by | When |
|---|---|---|
| This is an answer of the ground program | The proved checkers in Rattle | Always, before it is printed |
| The ground program means the same as yours | `groundcheck`, which can also [make one itself](docs/proofs.md#grounding-with-a-proof) | If you run it |
| There is no answer, or no other one | `groundcheck --solve` | If you run it |
| This answer is the best one, if answers have costs | `groundcheck --solve` | If you run it |
| These constraints are why there is no answer | `groundcheck --why`, which [finds a conflict](docs/proofs.md#why-there-is-no-answer) that can't be made smaller | If you run it |

**What you still have to trust.** The proof in Rattle is about the checker's source code. No theorem covers the finished program: the compiler for Macs is tested, not proved. With `groundcheck`, none of that matters, and you trust Lean and our definition of what a program means, but neither the solver nor its reasons. That definition is [proved to agree](docs/proofs.md#is-our-definition-the-usual-one) with the two best-known ones. [A second kernel](docs/proofs.md#what-is-left-to-trust), which shares no code with Lean's, accepts the same theorems. `groundcheck` doesn't cover the whole language, and refuses what it doesn't know. [What is proved](docs/proofs.md) has the theorems, their limits and earlier work by others.

**When the search was wrong.** This has happened. For a few days in December 2026, the solver silently lost answers of some programs, such as this one:

```prolog
{a} :- not a.   {d} :- not d.   d :- a.   d :- g.
g :- d.   g :- e.   a :- a, g.   e ; j ; f.
```

It printed two answers, and there are three. All of our tests passed, and the checker in the solver couldn't notice, since each printed answer was right. But `groundcheck` refuses the proof that there are no others. That is why it exists. A review found the mistake, which is fixed: a clause in the search had the same literal twice. Now our tests try many programs of this kind.

## Case studies

Six small problems, each with a proof that `groundcheck` accepts:

| Problem | Result |
|---|---|
| [Trains on a single track](docs/cases.md#trains-on-a-single-track) | The best timetable for six trains has 44 minutes of waiting |
| [A roster for nurses](docs/cases.md#a-roster-for-nurses) | No roster for these two weeks refuses fewer wishes, by their weight |
| [A job shop](docs/cases.md#a-job-shop), a test problem from 1963 | Six jobs on six machines can't be done before time 55 |
| [Friends and strangers](docs/cases.md#friends-and-strangers) | Among any nine people, three all know each other or four are all strangers: R(3,4) ≤ 9 |
| [The shortest ruler](docs/cases.md#the-shortest-ruler) | No Golomb ruler with six marks is shorter than 17 |
| [Numbers and their sums](docs/cases.md#numbers-and-their-sums) | The numbers 1 to 45 can't be put into four groups so that none has two numbers and their sum |

This is the timetable. The track between two stations has room for one train, so trains can only pass each other at stations:

```
Station     1      2      3      4      5
a  →        0      7     14     22     28
b  →       10     22     30     38     44
c  →       27     35     46     54
x  ←       26     19     14      6      0
y  ←       42     35     30     22     12
z  ←       58     51     46     38
```

The largest proof, the one about sums, has 548 MB and is checked in 15 seconds. The theorems were known before, but here you don't have to take anybody's word for them.

Solvers of this kind also do such work at full size. One has planned [real train timetables](https://arxiv.org/abs/2003.08598) for a part of Switzerland, in a study with the Swiss railways. Another makes [rosters for nurses](https://arxiv.org/abs/2506.13600), on trial in six wards of a Japanese hospital, and a third [sorts 400 calls a second](https://arxiv.org/abs/1704.02375) for Telecom Italia. The first two are built on clingo. None of them uses this solver.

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
- **Many bugs were outside of what is proved,** such as wrong groundings and [lost answers](#why-believe-it). A proof says nothing about what its contract leaves out: a checker that always says `false` would keep to ours, too.
- **It is slower than Rust, and much to set up.** Rust's compiler makes the same source run in 19% less time than Rattle's usual one. There is no package manager, and we needed [our own fork](https://github.com/andrewgoodchild/rattle) of the compiler.

Our advice is to look for a small checker, prove that, and test the rest hard. [The longer version](docs/rattle.md) has more on each point.

## Try it

**The quick way**, on Linux or a Mac, needs [Rust](https://rustup.rs), Python 3 and, for `groundcheck`, [elan](https://github.com/leanprover/elan):

```
./rattle.py rust                                # builds the solver, build/rust/clingo, in seconds
(cd lean && lake build)                         # builds groundcheck, in a few minutes
build/rust/clingo -c n=4 tests/programs/map.lp
```

This doesn't use Rattle. The checkers in the solver have the source that is proved, and look at each answer as always, but Rust's compiler knows nothing of the proofs. `groundcheck` is the same either way.

**With Rattle**, you need a Mac with Apple silicon and Xcode's command line tools as well:

```
toolchain/bootstrap.sh       # fetches and builds the Rattle compiler in ../rattle, which takes hours
./rattle.py build            # builds the solver, build/clingo
```

[Building and testing](docs/building.md) explains how to check the proofs yourself, build the library, and run the 25 test suites, most of which compare with official clingo. It also has a map of the source code. More example programs are in [`tests/programs`](tests/programs).

## More to read

- [What is proved, and how to check it](docs/proofs.md)
- [Case studies](docs/cases.md)
- [The language, the command and the library](docs/language.md)
- [Speed and memory](docs/speed.md)
- [What we learned about Rattle](docs/rattle.md)
- [Building and testing](docs/building.md)

## License

[Apache 2.0](LICENSE), as Rattle has. The compiler, the library and clingo aren't part of this repository, and have their own licenses. One file has tables from clingo's parser, for the text of syntax errors: [`states.rs`](crates/text/src/states.rs), which `toolchain/states.py` writes. It is under clingo's MIT license, which it has at the top. Another, [`LeanASP.lean`](lean/Grounding/LeanASP.lean), has definitions from [LeanASP](https://github.com/pudumagico/LeanASP), which is under Apache 2.0 too.
