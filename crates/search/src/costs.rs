//! Looks only for answers that cost less than the best so far, or no more than a given cost.
//!
//! A priority's cost is a sum of weights. What is known to be paid gives the least that each can still come to. Once
//! that is too much, a clause says which literals are to blame.
//!
//! If at least one of some literals has to be true, then `split` counts what the cheapest of them costs at once, and takes
//! as much from each. What more than one of them would cost is up to new literals, which say how many are true.

use crate::proof::Split;
use crate::solver::{Lit, NONE, Solver, Value, negate};

#[derive(Clone)]
struct Item {
    level: usize,
    /// How much more it costs if the literal is true, which is above 0.
    amount: i64,
}

#[derive(Clone)]
pub struct Costs {
    /// The highest priority comes first.
    pub priorities: Vec<i64>,
    /// Variables with their weights and priorities.
    weights: Vec<(usize, i64, i64)>,
    /// By literal. For a negative weight, it is the atom's negation that costs more.
    items: Vec<Option<Item>>,
    /// For each priority its literals, those that cost the most first.
    order: Vec<Vec<Lit>>,
    /// What each priority comes to at least, whatever is true.
    base: Vec<i64>,
    /// The least that each priority can come to.
    low: Vec<i64>,
    /// Literals that `low` counts, with their places in the trail.
    counted: Vec<(usize, Lit)>,
    seen: usize,
    bound: Option<Vec<i64>>,
    /// Whether the bound itself is too much.
    is_strict: bool,
    /// Whether the bound is new.
    is_changed: bool,
    /// Each group that was split.
    pub splits: Vec<Split>,
    first: Vec<i64>,
    /// A literal that says that each group has a true literal, or `NONE`. It is true, and `base` relies on it.
    pub given: Lit,
}

impl Costs {
    /// `weights` has the variables that cost something, each with its weight and its priority.
    pub fn new(weights: Vec<(usize, i64, i64)>) -> Costs {
        let mut priorities: Vec<i64> = weights.iter().map(|it| it.2).collect();
        priorities.sort_by(|a, b| b.cmp(a));
        priorities.dedup();
        let mut out = Costs {
            order: vec![Vec::new(); priorities.len()],
            base: vec![0; priorities.len()],
            low: Vec::new(),
            priorities,
            weights: Vec::new(),
            items: Vec::new(),
            counted: Vec::new(),
            seen: 0,
            bound: None,
            is_strict: true,
            is_changed: true,
            splits: Vec::new(),
            first: Vec::new(),
            given: NONE,
        };
        let mut combined: std::collections::BTreeMap<(usize, i64), i64> = std::collections::BTreeMap::new();
        for &(atom, weight, priority) in weights.iter().filter(|it| it.1 != 0) {
            *combined.entry((atom, priority)).or_insert(0) += weight;
        }
        let weights: Vec<(usize, i64, i64)> = combined
            .into_iter()
            .filter(|(_, w)| *w != 0)
            .map(|((atom, priority), weight)| (atom, weight, priority))
            .collect();
        out.items.resize_with(2 * weights.iter().map(|it| it.0 + 1).max().unwrap_or(0), || None);
        for &(atom, weight, priority) in weights.iter() {
            let level = out.level(priority);
            let lit = if weight > 0 { 2 * atom } else { 2 * atom + 1 };
            out.base[level] += weight.min(0);
            out.items[lit] = Some(Item { level, amount: weight.abs() });
            out.order[level].push(lit);
        }
        for level in 0..out.order.len() {
            out.sort(level);
        }
        out.weights = weights;
        out.low = out.base.clone();
        out.first = out.base.clone();
        out
    }

    /// What was known to be the least cost after each split.
    pub fn lowers(&self) -> Vec<Vec<i64>> {
        let mut now = self.first.clone();
        let mut out = Vec::new();
        for it in self.splits.iter() {
            now[it.level] += it.weight;
            out.push(now.clone());
        }
        out
    }

    /// What each priority comes to at least, as far as that is known.
    pub fn least(&self) -> &[i64] {
        &self.base
    }

    /// By how much the last group raised that.
    pub fn last_step(&self) -> Option<i64> {
        self.splits.last().map(|it| it.weight)
    }

    fn level(&self, priority: i64) -> usize {
        self.priorities.iter().position(|it| *it == priority).unwrap_or(0)
    }

    fn sort(&mut self, level: usize) {
        let mut lits = std::mem::take(&mut self.order[level]);
        lits.retain(|it| self.amount(*it) > 0);
        lits.sort_by(|a, b| self.amount(*b).cmp(&self.amount(*a)).then(a.cmp(b)));
        self.order[level] = lits;
    }

    /// How much more it costs if this literal is true.
    pub fn amount(&self, lit: Lit) -> i64 {
        match self.items.get(lit) {
            Some(Some(it)) => it.amount,
            _ => 0,
        }
    }

    pub fn has_bound(&self) -> bool {
        self.bound.is_some()
    }

    /// The first priority that may still get cheaper than the bound, once what follows from that is known.
    pub fn open_level(&self) -> Option<usize> {
        match &self.bound {
            Some(bound) => (0..bound.len()).find(|it| self.low[*it] < bound[*it]),
            None => Some(0),
        }
    }

    /// The literals that cost something at this level, those that cost the most first.
    pub fn at(&self, level: usize) -> &[Lit] {
        &self.order[level]
    }

    /// At least one of these has to be true, as the first output says. The second says that two are. They are of the same
    /// level. Only level 0 may be open, here and in `grow`.
    pub fn split(&mut self, lits: &[Lit], group: usize, outputs: Vec<usize>) {
        let level = self.items[lits[0]].as_ref().map_or(0, |it| it.level);
        let weight = lits.iter().map(|it| self.amount(*it)).min().unwrap_or(0);
        for lit in lits.iter() {
            if let Some(it) = &mut self.items[*lit] {
                it.amount -= weight;
            }
            if self.amount(*lit) == 0 {
                self.items[*lit] = None;
            }
        }
        self.base[level] += weight;
        let second = outputs[1];
        self.splits.push(Split { group, level, weight, outputs });
        self.add(2 * second, level, weight);
    }

    /// Adds an output to this group.
    pub fn grow(&mut self, group: usize, output: usize) {
        let (level, weight) = (self.splits[group].level, self.splits[group].weight);
        self.splits[group].outputs.push(output);
        self.add(2 * output, level, weight);
    }

    fn add(&mut self, lit: Lit, level: usize, amount: i64) {
        while self.items.len() <= lit {
            self.items.push(None);
        }
        self.items[lit] = Some(Item { level, amount });
        self.order[level].push(lit);
        self.sort(level);
        self.low = self.base.clone();
        self.counted.clear();
        self.seen = 0;
        self.is_changed = true;
    }

    /// The literals that save costs.
    pub fn cheap(&self) -> Vec<Lit> {
        self.order.iter().flatten().map(|it| negate(*it)).collect()
    }

    pub fn limit(&mut self, bound: &[i64], is_strict: bool) {
        self.bound = Some(bound.to_vec());
        self.is_strict = is_strict;
        self.is_changed = true;
    }

    /// Whether an answer costs too much.
    pub fn is_too_much(&self, costs: &[i64]) -> bool {
        match &self.bound {
            Some(bound) => self.excess(costs, bound).is_some(),
            None => false,
        }
    }

    /// What an answer costs, by priority.
    pub fn of(&self, model: &dyn Fn(usize) -> bool) -> Vec<i64> {
        let mut out = vec![0; self.priorities.len()];
        for (atom, weight, priority) in self.weights.iter() {
            if model(*atom) {
                out[self.level(*priority)] += *weight;
            }
        }
        out
    }

    /// The trail was as short as this.
    pub fn went_back(&mut self, length: usize) {
        self.seen = self.seen.min(length);
        while let Some((place, lit)) = self.counted.last() {
            if *place < length {
                return;
            }
            if let Some(it) = &self.items[*lit] {
                self.low[it.level] -= it.amount;
            }
            self.counted.pop();
        }
    }

    /// The first priority that settles that these costs are too much, or their number if they equal a strict bound.
    fn excess(&self, low: &[i64], bound: &[i64]) -> Option<usize> {
        for i in 0..low.len() {
            if low[i] != bound[i] {
                return if low[i] > bound[i] { Some(i) } else { None };
            }
        }
        if self.is_strict { Some(low.len()) } else { None }
    }

    /// Sets each literal that would cost too much otherwise. If it costs too much already, this gives a clause that is
    /// false, and that holds in every answer that is cheap enough.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<Vec<Lit>> {
        let bound = self.bound.as_ref()?;
        if self.given != NONE && solver.value(self.given) != Value::True {
            // The bound only counts once this is assumed again, and then for all that it tells.
            self.is_changed = true;
            return None;
        }
        let mut is_new = self.is_changed;
        while self.seen < solver.trail.len() {
            let lit = solver.trail[self.seen];
            if lit < self.items.len() {
                if let Some(it) = &self.items[lit] {
                    self.low[it.level] += it.amount;
                    self.counted.push((self.seen, lit));
                    is_new = true;
                }
            }
            self.seen += 1;
        }
        if !is_new {
            return None;
        }
        self.is_changed = false;
        if let Some(at) = self.excess(&self.low, bound) {
            // What was counted just now has yet to be looked at, if any of it stays.
            self.is_changed = true;
            let mut clause = Vec::new();
            self.blame(&self.low, at, NONE, solver.trail.len(), &mut clause);
            return Some(clause);
        }
        for level in 0..self.low.len() {
            // From this amount on it is too much.
            let mut spare = bound[level] - self.low[level];
            if !self.is_tight_below(level, bound) {
                spare += 1;
            }
            for &lit in self.order[level].iter() {
                if self.amount(lit) < spare {
                    break;
                }
                if solver.value(lit) == Value::Open {
                    solver.set_for_costs(negate(lit), self);
                }
            }
            if self.low[level] < bound[level] {
                break;
            }
        }
        None
    }

    /// Whether it is too much already if this level comes to the bound, given what is paid at those below.
    fn is_tight_below(&self, level: usize, bound: &[i64]) -> bool {
        for i in level + 1..bound.len() {
            if self.low[i] != bound[i] {
                return self.low[i] > bound[i];
            }
        }
        self.is_strict
    }

    /// How much there is to look at for `explain`.
    pub fn size(&self) -> usize {
        self.counted.len()
    }

    /// Why this literal was set, once the trail was as long as this: a clause in which only this one isn't false. It goes to
    /// the end of `clause`.
    pub fn explain(&self, lit: Lit, length: usize, clause: &mut Vec<Lit>) {
        let mut low = self.base.clone();
        for (place, it) in self.counted.iter() {
            if *place >= length {
                break;
            }
            if let Some(item) = &self.items[*it] {
                low[item.level] += item.amount;
            }
        }
        if let Some(item) = &self.items[negate(lit)] {
            low[item.level] += item.amount;
        }
        let at = match &self.bound {
            Some(bound) => self.excess(&low, bound).unwrap_or(low.len()),
            None => low.len(),
        };
        self.blame(&low, at, lit, length, clause);
    }

    /// Denies enough of the literals that were counted while the trail was no longer than this. `more` comes first unless
    /// it is `NONE`.
    fn blame(&self, low: &[i64], at: usize, more: Lit, length: usize, clause: &mut Vec<Lit>) {
        if more != NONE {
            clause.push(more);
        }
        if self.given != NONE {
            clause.push(negate(self.given));
        }
        let mut spare = match &self.bound {
            Some(bound) if at < low.len() => low[at] - bound[at] - 1,
            _ => 0,
        };
        for (place, lit) in self.counted.iter().rev() {
            if *place >= length {
                continue;
            }
            if let Some(it) = &self.items[*lit] {
                if it.level > at {
                    continue;
                }
                if it.level == at && it.amount <= spare {
                    spare -= it.amount;
                    continue;
                }
                clause.push(negate(*lit));
            }
        }
    }
}
