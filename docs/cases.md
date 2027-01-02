# Case studies

Six small programs, each with an answer that you can have checked. Three are schedules and three are theorems. After them comes [where such solvers are at work](#in-real-use).

Each program is in [`cases`](../cases). This solves one of them and has the result confirmed:

```
$ build/clingo --proof trains.proof cases/trains.lp
$ build/clingo --text cases/trains.lp > trains.ground
$ lean/.lake/build/bin/groundcheck cases/trains.lp trains.ground trains.proof
ACCEPTED: the proof's answer is optimal, and costs 44@0
```

`groundcheck --solve build/clingo cases/trains.lp` does all of that at once, and prints the timetable too.

`python3 tests/cases.py` does that for all but the largest, and `--long` for that one, too.

| Case | Result | Finding it | Proof | Checking it |
|---|---|---|---|---|
| [Trains](#trains-on-a-single-track) | The best timetable has 44 minutes of waiting | 3.7 s | 43 MB | 4.7 s |
| [Nurses](#a-roster-for-nurses) | The best roster refuses wishes worth 9 points | under 0.1 s | under 0.1 MB | under 0.1 s |
| [Job shop](#a-job-shop) | The last job can't end before time 55 | under 0.1 s | 0.8 MB | 1 s |
| [Ramsey](#friends-and-strangers) | R(3,4) ≤ 9 | under 0.1 s | 0.9 MB | under 0.1 s |
| [Golomb](#the-shortest-ruler) | The shortest ruler with six marks has length 17 | under 0.1 s | under 0.1 MB | under 0.1 s |
| [Schur](#numbers-and-their-sums) | 1 to 45 can't be put into four sum-free groups | 19 s | 548 MB | 15 s |

These are seconds of processor time from single runs on a busy computer. The theorems and the job shop were known before, and the other two schedules are made up. What a proof says is about the program, so it is worth reading that: if it describes the wrong problem, then the proof is about the wrong problem.

## Trains on a single track

[`trains.lp`](../cases/trains.lp) has six trains and five stations in a row. The track between two stations has room for one train, so trains can only pass each other at stations, and some have to wait. Which ones, so that there is the least waiting in all?

```
Station     1      2      3      4      5
a  →        0      7     14     22     28
b  →       10     22     30     38     44
c  →       27     35     46     54
x  ←       26     19     14      6      0
y  ←       42     35     30     22     12
z  ←       58     51     46     38
```

These are the minutes at which each train leaves a station, or gets to its last one. At 14, trains `a` and `x` meet at station 3. `y` was ready to leave station 4 at 18, but waits there until 22, when `a` arrives.

This rule keeps two trains out of the same section:

```prolog
:- leave(Z, A, T), stop(Z, A, _, M, S), leave(Y, B, U), stop(Y, B, _, _, S), Z != Y, T <= U, U < T+M.
```

The program only tries times at which no train is over 44 minutes late. That loses nothing, since the best timetable has 44 in all.

## A roster for nurses

[`roster.lp`](../cases/roster.lp) plans two weeks for seven nurses, with two on the day shift, one in the evening and one at night. Everybody works eight days, at most five in a row and at most three at night, and has no early start after a late shift. The nurses have wishes for days off that can't all be granted. This is a best roster, with `D`, `E` and `N` for the shifts:

```
ana    E N . . . . . N N . D D D D
ben    . . D E N . . . . D D D D D
chloe  . E E . E . . . D D N N N .
dev    N . . . D N N . E E E E . .
emi    . . . D D E E E . N . . E E
finn   D D D D . D D D D . . . . .
gita   D D N N . D D D . . . . . N
```

The proof says that no other roster refuses less, so nobody has to wonder if a better one was missed.

## A job shop

[`jobshop.lp`](../cases/jobshop.lp) is a well-known test problem from 1963, by Fisher and Thompson. Six jobs visit six machines, each in its own order, and each machine does one task at a time. All can be done by time 55, and not sooner.

## Friends and strangers

Among any nine people there are three who all know each other, or four of whom no two do. Mathematicians write that as R(3,4) ≤ 9. [`ramsey.lp`](../cases/ramsey.lp) asks for nine people for whom it fails:

```prolog
person(1..9).
{ know(X, Y) } :- person(X), person(Y), X < Y.

:- know(X, Y), know(Y, Z), know(X, Z).
:- person(W), person(X), person(Y), person(Z), W < X, X < Y, Y < Z,
   not know(W, X), not know(W, Y), not know(W, Z), not know(X, Y), not know(X, Z), not know(Y, Z).
```

`ACCEPTED: the program has no answer` is then the theorem. There are 2<sup>36</sup> ways for nine people to know each other, about 69 billion.

## The shortest ruler

On a Golomb ruler, no two pairs of marks are the same distance apart. [`golomb.lp`](../cases/golomb.lp) finds the shortest one with six marks, such as 0, 1, 4, 10, 12 and 17, and the proof says that none is shorter. The program only tries lengths up to 20, which is enough, since there is one of 17.

## Numbers and their sums

Put the numbers from 1 on into four groups, so that no group has two numbers and also their sum. Taking the same number twice counts too, so 1 and 2 can't be together. That works up to 44, and no further. [`schur.lp`](../cases/schur.lp) asks for 45, and has no answer:

```prolog
1 { in(X, 1..4) } 1 :- X = 1..45.
:- in(X, G), in(Y, G), X <= Y, in(X+Y, G).
```

This is the only large one here: its proof has 548 MB, and checking it takes 3.8 GB of memory. With `-c n=44`, the solver finds the groups.

## In real use

These aren't ours, and none of them uses this solver. They show what answer set programming is used for.

- **Trains.** With staff of the Swiss railways, SBB, the makers of clingo wrote [a planner for train timetables](https://arxiv.org/abs/2003.08598), with an extension of clingo for times. It was tried on 25 problems made from real ones by experts of SBB, with up to 467 train lines on about 200 km of track between Zürich, Chur and Luzern, and solved each within minutes. The largest have six hours of traffic. The paper doesn't say that it is in daily use.
- **Nurses.** The hospital of the University of Yamanashi in Japan has [a system that makes rosters with clingo](https://arxiv.org/abs/2506.13600), which head nurses use in a browser. According to the paper it was on trial in six of the 19 wards. Its rules are much like the ones above, with many more kinds of shifts and wishes.
- **Calls.** Telecom Italia sorts callers with a system that is built on DLV, another solver of this kind. [A report on a talk about it](https://arxiv.org/abs/1704.02375) says that it is in production, and handles 400 calls a second.
