//! Works out what sums come to.
//!
//! An atom may say that a sum comes to at least some number. What is known of the sum's items gives the least and the
//! most that it can still come to. That settles such atoms, and they settle items that would make too much of a
//! difference.

use crate::fast::{put, read};
use crate::proof::{Hidden, Kinds};
use crate::solver::{Lit, NONE, Solver, Value, negate};

#[derive(Clone)]
struct Sum {
    /// Literals with what each adds if it is true, which is above 0. The greatest comes first.
    items: Vec<(Lit, i64)>,
    /// What it comes to if none of these literals is true.
    base: i64,
    /// The least that it can come to, and the most.
    low: i64,
    high: i64,
    /// Numbers with the atoms that say that it comes to at least that, the least number first.
    tops: Vec<(i64, usize)>,
}

#[derive(Clone)]
struct User {
    sum: usize,
    amount: i64,
    /// Whether the literal adds to the least that the sum can come to, or takes from the most.
    is_more: bool,
}

/// What a sum could still come to when a literal was set because of it, and how long the trail was that this came from.
#[derive(Clone, Copy)]
pub struct Then {
    low: i64,
    high: i64,
    length: usize,
}

#[derive(Clone)]
pub struct Sums {
    sums: Vec<Sum>,
    /// What each literal changes once it is true.
    users: Vec<Vec<User>>,
    /// The sum that an atom is about, or `NONE`.
    owners: Vec<usize>,
    /// The literals that were taken into account, with their places in the trail.
    counted: Vec<(usize, Lit)>,
    seen: usize,
    changed: Vec<usize>,
    is_changed: Vec<bool>,
    /// For each variable that a sum has set.
    then: Vec<Then>,
}

impl Sums {
    /// `weights` has each sum's items: a weight, an atom, and whether that has to be true for the item to count.
    /// `natives` says which sums this is to work out.
    pub fn new(weights: &[Vec<(i64, usize, bool)>], hidden: &Kinds, natives: &[bool]) -> Sums {
        let mut sums = Vec::new();
        for all in weights.iter() {
            let mut low = 0;
            let mut items: Vec<(Lit, i64)> = Vec::new();
            for (weight, atom, is_true) in all.iter() {
                if *weight == 0 {
                    continue;
                }
                // What a negative number takes away is there without the item.
                low += (*weight).min(0);
                items.push((if *is_true == (*weight > 0) { 2 * *atom } else { 2 * *atom + 1 }, weight.abs()));
            }
            items.sort();
            let mut merged: Vec<(Lit, i64)> = Vec::new();
            for (lit, amount) in items {
                match merged.last_mut() {
                    Some(it) if it.0 == lit => it.1 += amount,
                    _ => merged.push((lit, amount)),
                }
            }
            merged.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
            let high = low + merged.iter().map(|it| it.1).sum::<i64>();
            sums.push(Sum { items: merged, base: low, low, high, tops: Vec::new() });
        }
        // Without such sums, these are empty.
        let mut owners = Vec::new();
        for (atom, it) in hidden.iter() {
            if let Hidden::Sum(sum, count, least) = it {
                if natives[sum] && count == weights[sum].len() {
                    owners.resize(hidden.len(), NONE);
                    owners[atom] = sum;
                    sums[sum].tops.push((least, atom));
                }
            }
        }
        let mut users: Vec<Vec<User>> = Vec::new();
        users.resize_with(2 * owners.len(), Vec::new);
        let mut changed = Vec::new();
        for (sum, it) in sums.iter_mut().enumerate() {
            it.tops.sort();
            if it.tops.is_empty() {
                continue;
            }
            for (lit, amount) in it.items.iter() {
                users[*lit].push(User { sum, amount: *amount, is_more: true });
                users[negate(*lit)].push(User { sum, amount: *amount, is_more: false });
            }
            changed.push(sum);
        }
        let mut is_changed = vec![false; sums.len()];
        for sum in changed.iter() {
            is_changed[*sum] = true;
        }
        let then = vec![Then { low: 0, high: 0, length: 0 }; owners.len()];
        Sums { sums, users, owners, counted: Vec::new(), seen: 0, changed, is_changed, then }
    }

    /// Pairs of atoms about the same sum, of which the first can't be true without the second.
    pub fn pairs(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for sum in self.sums.iter() {
            for i in 1..sum.tops.len() {
                out.push((sum.tops[i].1, sum.tops[i - 1].1));
            }
        }
        out
    }

    /// The trail was as short as this.
    pub fn went_back(&mut self, length: usize) {
        self.seen = self.seen.min(length);
        while let Some((place, lit)) = self.counted.last().copied() {
            if place < length {
                return;
            }
            for it in self.users[lit].iter() {
                let sum = &mut self.sums[it.sum];
                if it.is_more {
                    sum.low -= it.amount;
                } else {
                    sum.high += it.amount;
                }
            }
            self.counted.pop();
        }
    }

    /// Sets what follows from the sums, or gives a clause that is false.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<usize> {
        loop {
            while self.seen < solver.trail.len() {
                let lit = solver.trail[self.seen];
                self.seen += 1;
                if lit >= self.users.len() {
                    continue;
                }
                if !self.users[lit].is_empty() {
                    self.counted.push((self.seen - 1, lit));
                }
                for it in self.users[lit].iter() {
                    let sum = &mut self.sums[it.sum];
                    if it.is_more {
                        sum.low += it.amount;
                    } else {
                        sum.high -= it.amount;
                    }
                    if !self.is_changed[it.sum] {
                        self.is_changed[it.sum] = true;
                        self.changed.push(it.sum);
                    }
                }
                let owner = self.owners[lit / 2];
                if owner != NONE && !self.is_changed[owner] {
                    self.is_changed[owner] = true;
                    self.changed.push(owner);
                }
            }
            let sum = *self.changed.last()?;
            let mut then = std::mem::take(&mut self.then);
            let found = self.check(sum, solver, &mut then);
            self.then = then;
            if let Some(it) = found {
                // It stays in the list, since it wasn't looked at to the end.
                return Some(it);
            }
            self.changed.pop();
            self.is_changed[sum] = false;
        }
    }

    fn check(&self, which: usize, solver: &mut Solver, notes: &mut [Then]) -> Option<usize> {
        let sum = &self.sums[which];
        let now = Then { low: sum.low, high: sum.high, length: self.seen };
        let mut set = |lit: Lit, solver: &mut Solver| {
            put(notes, lit / 2, now);
            solver.set_for_sum(lit, which, self, now);
        };
        solver.work += sum.tops.len() + 1;
        // The greatest number that it has to come to, and the least that it mustn't.
        let (mut floor, mut limit) = (None, None);
        for (least, atom) in sum.tops.iter() {
            let lit = if sum.low >= *least {
                2 * *atom
            } else if sum.high < *least {
                2 * *atom + 1
            } else {
                match solver.value(2 * *atom) {
                    Value::True => floor = Some(*least),
                    Value::False if limit.is_none() => limit = Some(*least),
                    _ => {}
                }
                continue;
            };
            match solver.value(lit) {
                Value::True => {}
                Value::Open => set(lit, solver),
                Value::False => {
                    let mut clause = Vec::new();
                    self.explain(which, lit, solver, now, &mut clause);
                    return Some(solver.store_sum(&clause));
                }
            }
        }
        if let Some(floor) = floor {
            for (lit, amount) in sum.items.iter() {
                solver.work += 1;
                if sum.high - amount >= floor {
                    break;
                }
                if solver.value(*lit) == Value::Open {
                    set(*lit, solver);
                }
            }
        }
        if let Some(limit) = limit {
            for (lit, amount) in sum.items.iter() {
                solver.work += 1;
                if sum.low + amount < limit {
                    break;
                }
                if solver.value(*lit) == Value::Open {
                    set(negate(*lit), solver);
                }
            }
        }
        None
    }

    /// What the sum came to when it set this variable.
    pub fn then(&self, var: usize) -> Then {
        read(&self.then, var)
    }

    /// Why this literal was set when the sum came to that: a clause in which only this one isn't false. It goes to the end of
    /// `clause`.
    pub fn explain(&self, which: usize, lit: Lit, solver: &Solver, then: Then, clause: &mut Vec<Lit>) {
        let sum = &self.sums[which];
        let Then { low, high, length } = then;
        let is_known = |it: Lit| solver.value(it) == Value::True && solver.place(it) < length;
        clause.push(lit);
        if self.owners[lit / 2] == which {
            let number = sum.tops.iter().find(|it| it.1 == lit / 2).map_or(0, |it| it.0);
            if lit % 2 == 0 {
                self.blame(sum, true, low - number, &is_known, clause);
            } else {
                self.blame(sum, false, number - 1 - high, &is_known, clause);
            }
            return;
        }
        let amount = |is_more: bool| self.users[lit].iter().find(|it| it.sum == which && it.is_more == is_more).map(|it| it.amount);
        // Without the literal it would come to too little,
        let floor = sum.tops.iter().rev().find(|it| is_known(2 * it.1));
        if let (Some(amount), Some((number, atom))) = (amount(true), floor) {
            if high - amount < *number {
                clause.push(2 * *atom + 1);
                self.blame(sum, false, *number - 1 - (high - amount), &is_known, clause);
                return;
            }
        }
        // or to too much.
        let limit = sum.tops.iter().find(|it| is_known(2 * it.1 + 1));
        if let (Some(amount), Some((number, atom))) = (amount(false), limit) {
            clause.push(2 * *atom);
            self.blame(sum, true, low + amount - *number, &is_known, clause);
        }
    }

    /// Denies what is known of the items that adds to the sum, or that takes from it. It leaves out some if they come to
    /// no more than `spare`.
    fn blame<F: Fn(Lit) -> bool>(&self, sum: &Sum, is_more: bool, mut spare: i64, is_known: &F, clause: &mut Vec<Lit>) {
        for (lit, amount) in sum.items.iter().rev() {
            let lit = if is_more { *lit } else { negate(*lit) };
            if !is_known(lit) {
                continue;
            }
            if *amount <= spare {
                spare -= *amount;
            } else {
                clause.push(negate(lit));
            }
        }
    }
}
