//! Counts how many literals of a group are true.
//!
//! The groups come from `Search::relax`: at least one literal of each has to be true, and each costs something. A group's
//! first output is true if at least one is, its second if at least two are, and so on.

use crate::solver::{Lit, NONE, Solver, Value, negate};

#[derive(Clone)]
struct Group {
    inputs: Vec<Lit>,
    /// Variables. The first says that at least one input is true.
    outputs: Vec<usize>,
    /// The inputs that are known to be true, in the order of the trail.
    trues: Vec<Lit>,
    /// The most that were true at once so far.
    most: usize,
}

#[derive(Clone)]
pub struct Tallies {
    groups: Vec<Group>,
    /// The groups that each literal is in.
    users: Vec<Vec<usize>>,
    /// The group that a variable is an output of, or `NONE`, and how many outputs come before it.
    owners: Vec<(usize, usize)>,
    /// The groups that were counted, with places in the trail.
    counted: Vec<(usize, usize)>,
    seen: usize,
    /// Groups with new outputs.
    fresh: Vec<usize>,
}

impl Tallies {
    pub fn new() -> Tallies {
        Tallies {
            groups: Vec::new(),
            users: Vec::new(),
            owners: Vec::new(),
            counted: Vec::new(),
            seen: 0,
            fresh: Vec::new(),
        }
    }

    /// Only level 0 may be open, here and in `add_output`.
    pub fn add(&mut self, inputs: &[Lit]) {
        let group = self.groups.len();
        for &lit in inputs.iter() {
            while self.users.len() <= lit {
                self.users.push(Vec::new());
            }
            self.users[lit].push(group);
        }
        self.groups.push(Group {
            inputs: inputs.to_vec(),
            outputs: Vec::new(),
            trues: Vec::new(),
            most: 0,
        });
        // What is true by now has to be counted for this group too.
        self.went_back(0);
    }

    pub fn add_output(&mut self, group: usize, var: usize) {
        while self.owners.len() <= var {
            self.owners.push((NONE, 0));
        }
        self.owners[var] = (group, self.groups[group].outputs.len());
        self.groups[group].outputs.push(var);
        self.fresh.push(group);
    }

    /// The groups that need another output: more of their inputs were true, or their last output is one of these literals
    /// or is true.
    pub fn short(&self, lits: &[Lit], solver: &Solver) -> Vec<usize> {
        let mut out = Vec::new();
        for (i, it) in self.groups.iter().enumerate() {
            let last = 2 * it.outputs[it.outputs.len() - 1];
            let is_short = it.most > it.outputs.len() || solver.value(last) == Value::True || lits.contains(&last);
            if is_short && it.outputs.len() < it.inputs.len() {
                out.push(i);
            }
        }
        out
    }

    /// The trail was as short as this.
    pub fn went_back(&mut self, length: usize) {
        self.seen = self.seen.min(length);
        while let Some((place, group)) = self.counted.last().copied() {
            if place < length {
                return;
            }
            self.groups[group].trues.pop();
            self.counted.pop();
        }
    }

    /// Sets what follows from the counts, or gives a clause that is false.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<usize> {
        if self.groups.is_empty() {
            return None;
        }
        // These come while only level 0 is open, so what is true by then stays so.
        while let Some(group) = self.fresh.pop() {
            for reached in 1..=self.groups[group].trues.len() {
                if let Some(it) = self.reach(group, reached, solver) {
                    return Some(it);
                }
            }
            self.close(group, solver);
        }
        while self.seen < solver.trail.len() {
            let lit = solver.trail[self.seen];
            self.seen += 1;
            if lit < self.users.len() {
                for i in 0..self.users[lit].len() {
                    let group = self.users[lit][i];
                    let it = &mut self.groups[group];
                    it.trues.push(lit);
                    it.most = it.most.max(it.trues.len());
                    self.counted.push((self.seen - 1, group));
                }
                for i in 0..self.users[lit].len() {
                    let group = self.users[lit][i];
                    if let Some(it) = self.reach(group, self.groups[group].trues.len(), solver) {
                        return Some(it);
                    }
                    self.close(group, solver);
                }
            }
            if lit % 2 == 1 && lit / 2 < self.owners.len() {
                let (group, before) = self.owners[lit / 2];
                if group != NONE && self.groups[group].trues.len() == before {
                    self.close(group, solver);
                }
            }
        }
        None
    }

    /// So many inputs are true, so the output that says so is.
    fn reach(&self, group: usize, count: usize, solver: &mut Solver) -> Option<usize> {
        let lit = 2 * *self.groups[group].outputs.get(count.wrapping_sub(1))?;
        match solver.value(lit) {
            Value::True => None,
            Value::Open => {
                solver.set_for_tally(lit, group, self);
                None
            }
            Value::False => {
                let clause = self.explain(group, lit, solver, usize::MAX);
                Some(solver.store_tally(&clause))
            }
        }
    }

    /// If no more inputs may be true, then the others are false.
    fn close(&self, group: usize, solver: &mut Solver) {
        let it = &self.groups[group];
        match it.outputs.get(it.trues.len()) {
            Some(var) if solver.value(2 * *var) == Value::False => {}
            _ => return,
        }
        solver.work += it.inputs.len();
        for &lit in it.inputs.iter() {
            if solver.value(lit) == Value::Open {
                solver.set_for_tally(negate(lit), group, self);
            }
        }
    }

    /// How much there is to look at for `explain`.
    pub fn size(&self, group: usize) -> usize {
        self.groups[group].outputs.len()
    }

    /// Why this literal was set, once the trail was as long as this: a clause in which only this one isn't false.
    pub fn explain(&self, group: usize, lit: Lit, solver: &Solver, length: usize) -> Vec<Lit> {
        let it = &self.groups[group];
        let is_known = |it: Lit, value: Value| solver.value(it) == value && solver.place(it) < length;
        let mut clause = vec![lit];
        let own = self.owners.get(lit / 2).copied().unwrap_or((NONE, 0));
        let left = if own.0 == group && lit % 2 == 0 {
            own.1 + 1
        } else {
            // The first output that is false says how many may be true.
            let first = it.outputs.iter().position(|var| is_known(2 * *var, Value::False)).unwrap_or(0);
            clause.push(2 * it.outputs[first]);
            first
        };
        // Those that were true first came before this. While all are counted anew, some may be missing from the list.
        let is_listed = left == 0 || it.trues.get(left - 1).is_some_and(|it| is_known(*it, Value::True));
        if is_listed {
            clause.extend(it.trues[..left].iter().map(|it| negate(*it)));
        } else {
            clause.extend(it.inputs.iter().filter(|it| is_known(**it, Value::True)).take(left).map(|it| negate(*it)));
        }
        clause
    }
}
