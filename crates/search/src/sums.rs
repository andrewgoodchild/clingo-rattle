//! Works out what sums come to.
//!
//! An atom may say that a sum comes to at least some number. What is known of the sum's items gives the least and the
//! most that it can still come to. That settles such atoms, and they settle items that would make too much of a
//! difference.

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
        Sums { sums, users, owners, counted: Vec::new(), seen: 0, changed, is_changed }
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
            if let Some(it) = self.check(sum, solver) {
                // It stays in the list, since it wasn't looked at to the end.
                return Some(it);
            }
            self.changed.pop();
            self.is_changed[sum] = false;
        }
    }

    fn check(&self, which: usize, solver: &mut Solver) -> Option<usize> {
        let sum = &self.sums[which];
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
                Value::Open => solver.set_for_sum(lit, which, self),
                Value::False => {
                    let clause = self.explain(which, lit, solver, self.seen);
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
                    solver.set_for_sum(*lit, which, self);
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
                    solver.set_for_sum(negate(*lit), which, self);
                }
            }
        }
        None
    }

    /// Why this literal was set, once the trail was as long as this: a clause in which only this one isn't false.
    pub fn explain(&self, which: usize, lit: Lit, solver: &Solver, length: usize) -> Vec<Lit> {
        let sum = &self.sums[which];
        let is_known = |it: Lit| solver.value(it) == Value::True && solver.place(it) < length;
        // What it came to at least and at most then.
        let (mut low, mut high) = (sum.base, sum.base);
        for (it, amount) in sum.items.iter() {
            let value = solver.value(*it);
            if value == Value::Open || solver.place(*it) >= length {
                high += *amount;
            } else if value == Value::True {
                low += *amount;
                high += *amount;
            }
        }
        let mut clause = Vec::with_capacity(sum.items.len() + 2);
        clause.push(lit);
        if lit / 2 < self.owners.len() && self.owners[lit / 2] == which {
            let number = sum.tops.iter().find(|it| it.1 == lit / 2).map_or(0, |it| it.0);
            if lit % 2 == 0 {
                self.blame(sum, true, low - number, &is_known, &mut clause);
            } else {
                self.blame(sum, false, number - 1 - high, &is_known, &mut clause);
            }
            return clause;
        }
        let amount = |it: Lit| sum.items.iter().find(|item| item.0 == it).map(|item| item.1);
        // Without the literal it would come to too little,
        let floor = sum.tops.iter().rev().find(|it| is_known(2 * it.1));
        if let (Some(amount), Some((number, atom))) = (amount(lit), floor) {
            if high - amount < *number {
                clause.push(2 * *atom + 1);
                self.blame(sum, false, *number - 1 - (high - amount), &is_known, &mut clause);
                return clause;
            }
        }
        // or to too much.
        let limit = sum.tops.iter().find(|it| is_known(2 * it.1 + 1));
        if let (Some(amount), Some((number, atom))) = (amount(negate(lit)), limit) {
            clause.push(2 * *atom);
            self.blame(sum, true, low + amount - *number, &is_known, &mut clause);
        }
        clause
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
