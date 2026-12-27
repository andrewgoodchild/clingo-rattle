//! The numbers that propagators see for the search's literals. They have to stay the same over all solve calls, for atoms and
//! for literals that propagators have added before a search, while each search has variables of its own. As in clasp, the
//! literal 1 is always true.

use crate::glue::*;
use search::{Linear, Lit};
use std::collections::HashSet;

const NONE: usize = usize::MAX;

/// A weight constraint that a propagator has added for good.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Weights {
    pub lit: i32,
    pub items: Vec<(i32, i64)>,
    pub bound: i64,
    pub is_left: bool,
    pub is_right: bool,
}

/// A variable of a search is, in this order, an atom, the one that is always true, one that a propagator has added in an
/// earlier call, or one that this search has added.
#[derive(Default)]
pub struct Numbers {
    /// For each atom its number.
    atoms: Vec<u32>,
    /// For each variable that propagators have added for good its number.
    added: Vec<u32>,
    /// Numbers of variables that are gone.
    free: Vec<u32>,
    /// The last number that was given.
    last: u32,
    /// For each variable of this search its number.
    of_var: Vec<u32>,
    /// For each number, its variable in this search, or `NONE`. The first one is for 0.
    var_of: Vec<usize>,
    /// How many atoms this search has.
    count: usize,
    clauses: Vec<Vec<i32>>,
    weights: Vec<Weights>,
    seen: HashSet<Vec<i32>>,
    seen_weights: HashSet<Weights>,
}

impl Numbers {
    /// A search starts with this many atoms.
    pub fn start(&mut self, count: usize) {
        if self.last == 0 {
            self.last = 1;
        }
        let mut is_kept = vec![false; self.last as usize + 1];
        self.added.iter().for_each(|it| is_kept[*it as usize] = true);
        for it in self.of_var.iter().skip(self.count + 1) {
            if !is_kept[*it as usize] {
                self.free.push(*it);
            }
        }
        while self.atoms.len() < count {
            self.last += 1;
            self.atoms.push(self.last);
        }
        self.count = count;
        self.of_var = self.atoms[..count].to_vec();
        self.of_var.push(1);
        self.of_var.extend_from_slice(&self.added);
        self.var_of = vec![NONE; self.last as usize + 1];
        for (var, it) in self.of_var.iter().enumerate() {
            self.var_of[*it as usize] = var;
        }
    }

    /// How many variables there are that propagators have added for good.
    pub fn extra(&self) -> usize {
        self.added.len()
    }

    pub fn atoms(&self) -> usize {
        self.count
    }

    /// Gives a number to each variable that has none yet, of so many.
    pub fn grow(&mut self, vars: usize) {
        while self.of_var.len() < vars {
            let it = match self.free.pop() {
                Some(it) => it,
                None => {
                    self.last += 1;
                    self.var_of.push(NONE);
                    self.last
                }
            };
            self.var_of[it as usize] = self.of_var.len();
            self.of_var.push(it);
        }
    }

    /// Later searches have this variable too.
    pub fn keep(&mut self, var: usize) {
        self.added.push(self.of_var[var]);
    }

    pub fn outer(&self, lit: Lit) -> i32 {
        let out = self.of_var.get(lit / 2).copied().unwrap_or(0) as i32;
        if lit % 2 == 0 { out } else { -out }
    }

    pub fn inner(&self, lit: i32) -> Done<Lit> {
        match self.var_of.get(lit.unsigned_abs() as usize) {
            Some(it) if *it != NONE => Ok(2 * *it + (lit < 0) as usize),
            _ => wrong("invalid literal"),
        }
    }

    /// Whether later searches have this literal too.
    fn lasts(&self, lit: i32) -> bool {
        self.inner(lit).is_ok_and(|it| it / 2 <= self.count || self.added.contains(&lit.unsigned_abs()))
    }

    /// Adds a clause for later calls.
    pub fn add_clause(&mut self, lits: &[i32]) {
        let mut all = lits.to_vec();
        all.sort();
        all.dedup();
        if all.iter().all(|it| self.lasts(*it)) && self.seen.insert(all.clone()) {
            self.clauses.push(all);
        }
    }

    pub fn add_weights(&mut self, it: Weights) {
        let is_lasting = self.lasts(it.lit) && it.items.iter().all(|it| self.lasts(it.0));
        if is_lasting && self.seen_weights.insert(it.clone()) {
            self.weights.push(it);
        }
    }

    pub fn clauses(&self) -> Vec<Vec<Lit>> {
        self.clauses.iter().filter_map(|it| it.iter().map(|it| self.inner(*it).ok()).collect()).collect()
    }

    pub fn weights(&self) -> Vec<Linear> {
        let of = |it: &Weights| {
            let items: Option<Vec<(Lit, i64)>> = it.items.iter().map(|it| Some((self.inner(it.0).ok()?, it.1))).collect();
            Some(Linear::new(self.inner(it.lit).ok()?, &items?, it.bound, it.is_left, it.is_right))
        };
        self.weights.iter().filter_map(of).collect()
    }
}
