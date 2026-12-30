# Speed and memory

## Next to clingo

Seconds of CPU time and memory at the peak, the best of seven runs on a busy computer, with one thread and without `--proof`. The runs of the three took turns. `./rattle.py build` uses the [second compiler](building.md#building) if it is there:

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

With the second compiler, grounding and listing many small answers take about half of the time. The searches here that take 0.03 seconds or more take 2 to 21% less. Finding all 355,270 answers of 19 atoms with three `#sum`s takes 1.7 seconds instead of 2.6. Grounding takes 21 to 33% more memory. All other times in these documents are with the usual compiler, unless they say otherwise.

This solver uses two ways to the least cost, in turns. That is why the cover is so much faster here, but on a knapsack one of the ways is of no use. While a way is still far from the best answer, it gets less and less of the time. The compiler matters too: with `rustc`, the same source takes 19% less time than with the usual compiler on 16 hard problems together. The second compiler typically saves 6% on such problems, and 20% on those with costs.

Clingo's default isn't its best for each problem. On 16 random problems with three literals in each constraint, most of which have no answer, clingo's default takes 2.6 times as long as this solver, and clingo with `--configuration=frumpy` 10% less than this solver. Like that one, this solver restarts ever later if answers have no costs, and keeps the clauses that are often of use. A knapsack with 30 items takes 0.45 seconds, 1.09 with clingo's default, and 0.20 with `frumpy`. Of 25 problems with costs, three are covers that clingo doesn't finish in ten seconds with either setting, and this solver does in 0.1. On the other 22, clingo's default typically takes 84% of this solver's time, and `frumpy` 64%. These are geometric means, and which solver is faster depends on the kind. On 48 more random problems of 12 kinds, with the second compiler here, this solver takes a seventh of the time of clingo's default for assignments, a sixth for tours, and far less for covers. For schedules, colourings and penalties at two priorities it takes 1.2 to 1.6 times as long.

With `-t 4`, four of these random problems take 0.13 to 1.8 seconds by the clock instead of 0.22 to 3.2, which is 1.7 to 2.5 times faster, and 10 pigeons in 9 holes take 0.35 instead of 0.46. Clingo gains more, since it starts from more: 0.10 to 1.8 seconds instead of 0.8 to 41, and 0.29 instead of 0.62 for the pigeons. On 13 problems with costs, most of which take less than half a second, four threads are 2.2 times faster than one here, and clingo's four take a bit more than half of that time.

Listing a great many answers takes slightly less time than in clingo: 3.9 seconds instead of 5.0 for 426,880 answers of about 110 atoms, and 0.7 instead of 1.4 if they are only counted, with `-q`. Clingo is faster for small answers, as in the table. Each answer goes through the proved checker, so it is worst with large sums: 380,663 answers of a program with three `#sum`s take 1.2 seconds instead of 0.14. The memory hardly grows with their number, unless `--proof` is given.

Nothing larger, such as the problems of the ASP competitions, was tried.

## With proofs, and with costs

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

The grounder turns each sum in a body into rules about what its first items come to. If that takes more than ten atoms for each item, then the search does without these rules. `crates/search/src/sums.rs` works out the least and the most that the sum can still come to, and the proof gives clauses about the whole sum, which [`totalOk_sound`](../lean/Grounding/Certificate.lean) covers. Once there is an answer, the search fills in the atoms that it left out, so the checker in `stable` still sees all the rules. This made the knapsack about 7 times faster without a proof (16.3 to 2.2 seconds). With few atoms the rules are better: 13 pigeons in 4 holes that hold 3 each take 0.3 seconds with them, and over 15 without. The limit of ten comes from a few problems, so others may do better with another one.

Without a proof, and with the [second compiler](building.md#building), a knapsack with 36 items, made as in `tests/speed.py`, takes 3.3 seconds, and 23 with clingo's default. The rules are still written, so grounding a sum of many large numbers takes about as long as before. Unless `--proof` is given, numbers with no possible total between them share an atom.

With disjunctions, each candidate also needs a proof that no smaller set will do. The first two problems here are random ones of the kind "is there an x for which something holds for every y":

| Problem | Search with proof | Checking it | clingo `bb` | clingo `usc` |
|---|---|---|---|---|
| 12 x, 25 y, 110 terms, no answer | 0.02 | 0.02 | 0.03 | 0.03 |
| 12 x, 25 y, 170 terms, cheapest x | 0.01 | 0.09 | 0.03 | 0.04 |
| Fewest of 150 companies that make 300 goods | 8.4 | 0.7 | over 55 | 0.2 |

No larger ones were tried.
