# What we learned about Rattle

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

- **The proof stops early on a Mac.** In Anthropic's compiler, the way from its intermediate code down to the bytes is proved, but for x86-64 Linux only. Its front end, which reads the source, is trusted. We use a community port to ARM64, whose machine code is tested and not proved. One of our own changes to it made wrong code, which only tests showed. [`tests/codegen.py`](../tests/codegen.py) now looks for such mistakes.
- **Many bugs were outside of what is proved.** We had wrong groundings, a lost answer with threads, crashes, and unsafe calls through the C interface. The proved checker can't see any of these: it starts from the ground program, and says nothing about answers that are missing. That is what the Lean checkers are for. We didn't try to do their work in AnTT, so we can't say how well that would go.
- **A contract can promise too little.** Ours says that `true` means stable. A checker that always returns `false` would keep to it, too. So the proved code needs tests as well.
- **C is awkward.** Contracts of C functions are assumed and not proved. Our library needs 380 lines of C, for threads among other things, and it can't use Rattle's allocator, which relies on thread locals. Its crate has nearly all of our `unsafe` code.
- **The code is slower than Rust's.** With `rustc`, the same source takes 19% less time than with the usual compiler. The [second compiler](building.md#building) makes up for some of that.
- **It is much to set up.** Building the compiler for the first time takes hours, and the checked proofs take gigabytes. There is no package manager, and nobody maintains the original, so we had to add what was missing in a fork.
- **Checking costs time.** Each answer goes through the checker, which shows if there are hundreds of thousands of them and the program has [large sums](speed.md#next-to-clingo).

So our advice is to look for a small checker, prove that, and test the rest hard. That gave us a strong promise about each answer for about 1,600 lines of definitions and proofs. It isn't a proved solver, and [what isn't proved](proofs.md#what-isnt-proved) says where the promise ends.
