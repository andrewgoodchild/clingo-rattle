//! Counts how many literals of a group are true.
//!
//! The groups come from `Search::relax`: at least one literal of each has to be true, and each costs something. A group's
//! first output is true if at least one is, its second if at least two are, and so on.

use crate::solver::{Lit, NONE, Solver, Value, negate};

struct Group {
    inputs: Vec<Lit>,
    /// Variables. The first says that at least one input is true.
    outputs: Vec<usize>,
    /// How many inputs are known to be true.
    count: usize,
    /// The most that were true at once so far.
    most: usize,
}

pub struct Tallies {
    groups: Vec<Group>,
    /// The groups that each literal is in.
    users: Vec<Vec<usize>>,
    /// The group that a variable is an output of, or `NONE`.
    owners: Vec<usize>,
    /// The groups that were counted, with places in the trail.
    counted: Vec<(usize, usize)>,
    seen: usize,
    /// Groups to look at.
    changed: Vec<usize>,
}

impl Tallies {
    pub fn new() -> Tallies {
        Tallies {
            groups: Vec::new(),
            users: Vec::new(),
            owners: Vec::new(),
            counted: Vec::new(),
            seen: 0,
            changed: Vec::new(),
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
            count: 0,
            most: 0,
        });
        // What is true by now has to be counted for this group too.
        self.went_back(0);
    }

    pub fn add_output(&mut self, group: usize, var: usize) {
        while self.owners.len() <= var {
            self.owners.push(NONE);
        }
        self.owners[var] = group;
        self.groups[group].outputs.push(var);
        self.changed.push(group);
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
            self.groups[group].count -= 1;
            self.counted.pop();
        }
    }

    /// Sets what follows from the counts, or gives a clause that is false.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<usize> {
        if self.groups.is_empty() {
            return None;
        }
        loop {
            while let Some(group) = self.changed.last().copied() {
                if let Some(it) = self.check(group, solver) {
                    // It stays in the list, since it wasn't looked at to the end.
                    return Some(it);
                }
                self.changed.pop();
            }
            if self.seen >= solver.trail.len() {
                return None;
            }
            let lit = solver.trail[self.seen];
            if lit < self.users.len() {
                for &group in self.users[lit].iter() {
                    let it = &mut self.groups[group];
                    it.count += 1;
                    it.most = it.most.max(it.count);
                    self.counted.push((self.seen, group));
                    self.changed.push(group);
                }
            }
            if lit % 2 == 1 && lit / 2 < self.owners.len() && self.owners[lit / 2] != NONE {
                self.changed.push(self.owners[lit / 2]);
            }
            self.seen += 1;
        }
    }

    fn check(&self, group: usize, solver: &mut Solver) -> Option<usize> {
        let it = &self.groups[group];
        solver.work += it.inputs.len();
        for i in 0..it.count.min(it.outputs.len()) {
            let lit = 2 * it.outputs[i];
            if solver.value(lit) == Value::True {
                continue;
            }
            let mut clause = vec![lit];
            self.blame(it, i + 1, solver, &mut clause);
            let clause = solver.store_tally(&clause);
            if solver.value(lit) == Value::False {
                return Some(clause);
            }
            solver.set(lit, clause);
        }
        if it.count < it.outputs.len() && solver.value(2 * it.outputs[it.count]) == Value::False {
            let mut others = vec![2 * it.outputs[it.count]];
            self.blame(it, it.count, solver, &mut others);
            for &lit in it.inputs.iter() {
                if solver.value(lit) == Value::Open {
                    let mut clause = vec![negate(lit)];
                    clause.extend_from_slice(&others);
                    let clause = solver.store_tally(&clause);
                    solver.set(negate(lit), clause);
                }
            }
        }
        None
    }

    /// Denies as many of the inputs that were counted.
    fn blame(&self, group: &Group, mut count: usize, solver: &Solver, clause: &mut Vec<Lit>) {
        for &lit in group.inputs.iter() {
            if count == 0 {
                return;
            }
            if solver.value(lit) == Value::True && solver.place(lit) < self.seen {
                clause.push(negate(lit));
                count -= 1;
            }
        }
    }
}
