# Building and testing

## Building

`./rattle.py rust` builds `build/rust/clingo` with ordinary Rust, on Linux or a Mac, and needs only Rust and Python 3. It is the same source without its contracts, so no proof is checked, and there is no `libclingo`. It was tested on macOS and on Linux, both on ARM64.

All else needs an Apple silicon Mac with Rust, Python 3 and Xcode's command line tools.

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

The fork is [`andrewgoodchild/rattle`](https://github.com/andrewgoodchild/rattle), which starts from [`xymoxy/rattle`](https://github.com/xymoxy/rattle). [`base.sh`](../toolchain/base.sh) has the commit that this project is tested with. After a change there, `python3 -B rattle/bootstrap/macos/rebuild_local.py` builds the compiler three times in about seven minutes, each time with the one before, and accepts it only if the last two are the same.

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

`venv/bin/python tests/solve.py build/clingo` runs `groundcheck --solve` with our solver, and compares the answers, costs and shown atoms with official clingo's. Then it puts solvers in its place that leave out or invent answers, claim too much, change the ground program or crash, and fails if anything untrue is printed as checked.

`venv/bin/python tests/why.py build/clingo` has `groundcheck --why` explain random programs without answers, and official clingo confirm that the parts clash and that each is needed. It also does this with solvers that lie.

`venv/bin/python tests/grounder.py` has `groundcheck --ground` ground random programs of every kind, and official clingo find the answers of the result. It fails if an answer or a cost differs, or if more than about 1 in 50 programs are refused.

`tests/kernel.py` has a second kernel, nanoda, check the theorems of `groundcheck`, and Lean's own go through all modules again. It also makes sure that nanoda refuses a wrong proof and an extra axiom. And it compares what the theorems say, with each definition that this rests on, with [`statements.txt`](../tests/statements.txt), so that none can be weakened by mistake. After a change that is meant, `tests/kernel.py --update` writes that file again, and `git diff` shows what is different. It needs only Lean.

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

`tests/cases.py` solves the [case studies](cases.md) and has the Lean checker confirm the results. `--long` adds the largest one.

`tests/speed.py CLINGO` measures the problems of [this table](speed.md#next-to-clingo) with one build and clingo.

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
