//! The way that raises the least cost: it assumes that nothing costs more, and each contradiction shows what has to.

use crate::proof::{Meaning, Why};
use crate::solver::{Lit, NONE, Value, negate};
use super::Way;

/// How much work it may take to make a core smaller: this many hundredths of what it took to find the core, and a little more.
const SHRINKING: usize = 50;
const LEAST_SHRINKING: usize = 20_000;

/// If this is the most that a literal costs, then those that cost at least a quarter of it are assumed.
fn floor_of(amount: i64) -> i64 {
    (amount - 1) / 4 + 1
}

impl<'a> Way<'a> {
    /// Assumes one more literal. If one is false, then this learns why. It gives `false` if all are true.
    pub(crate) fn assume(&mut self) -> bool {
        if self.solver.is_at_root() {
            if self.grow(&[]) {
                return true;
            }
            let level = match self.counters.costs.open_level() {
                Some(it) => it,
                None => {
                    self.is_rising = false;
                    return false;
                }
            };
            let costs = &self.counters.costs;
            let open: Vec<Lit> = costs.at(level).iter().copied().filter(|it| self.solver.value(*it) == Value::Open).collect();
            let most = open.first().map_or(1, |it| costs.amount(*it));
            let floor = match self.floor {
                Some((of, floor)) if of == level && floor <= most => floor,
                _ => floor_of(most),
            };
            self.floor = Some((level, floor));
            self.assumed = open.iter().filter(|it| costs.amount(**it) >= floor).map(|it| negate(*it)).collect();
            self.checked = 0;
        }
        while self.checked < self.assumed.len() {
            let lit = self.assumed[self.checked];
            self.solver.work += 1;
            match self.solver.value(lit) {
                Value::True => self.checked += 1,
                Value::Open => {
                    self.solver.assume(lit);
                    return true;
                }
                Value::False => {
                    let (clause, id) = self.solver.core(lit, &self.counters);
                    let (clause, id) = self.shrink(lit, clause, id);
                    self.cored = self.solver.work;
                    self.solver.undo(0);
                    if !self.solver.is_closed && (clause.len() == 1 || clause.iter().all(|it| self.solver.value(*it) == Value::Open)) {
                        self.relax(clause, id);
                    }
                    return true;
                }
            }
        }
        false
    }

    /// Assumes cheaper literals too from now on. Only level 0 may be open. It tells whether there are any.
    pub(crate) fn lower_floor(&mut self) -> bool {
        let Some((level, floor)) = self.floor else { return false };
        let costs = &self.counters.costs;
        let next = costs.at(level).iter().find(|it| self.solver.value(**it) == Value::Open && costs.amount(**it) < floor);
        match next {
            Some(it) => {
                self.floor = Some((level, floor_of(costs.amount(*it))));
                true
            }
            None => false,
        }
    }

    /// Leaves out literals that a clause can do without, as far as that is quick to see. `last` is the assumption that was
    /// found false.
    fn shrink(&mut self, last: Lit, mut clause: Vec<Lit>, mut id: usize) -> (Vec<Lit>, usize) {
        // These contradict each other only with the last one, so they are needed.
        let mut needed = vec![last];
        let end = self.solver.work + (self.solver.work - self.cored) * SHRINKING / 100 + LEAST_SHRINKING;
        loop {
            let mut order = needed.clone();
            order.extend(self.assumed.iter().filter(|it| clause.contains(&negate(**it)) && !needed.contains(it)));
            if order.len() == needed.len() {
                return (clause, id);
            }
            let found = match self.contradiction(&order, end) {
                Some(it) => it,
                None => return (clause, id),
            };
            (clause, id) = self.solver.core(found, &self.counters);
            if needed.contains(&found) {
                return (clause, id);
            }
            needed.push(found);
        }
    }

    /// Assumes these in turn, and gives the first that is false then. It gives up once this much work is done.
    fn contradiction(&mut self, lits: &[Lit], end: usize) -> Option<Lit> {
        self.solver.undo(0);
        self.checked = 0;
        loop {
            if let Some(conflict) = self.settle() {
                self.resolve(conflict);
                continue;
            }
            if self.solver.is_closed || self.solver.work > end {
                return None;
            }
            while self.checked < lits.len() && self.solver.value(lits[self.checked]) == Value::True {
                self.checked += 1;
                self.solver.work += 1;
            }
            let next = *lits.get(self.checked)?;
            if self.solver.value(next) == Value::False {
                return Some(next);
            }
            self.solver.assume(next);
        }
    }

    /// Its number in the log, if there is one.
    fn name_group(&mut self, lits: &[Lit]) -> usize {
        match &mut self.solver.log {
            Some(log) => {
                log.groups.push(lits.to_vec());
                log.groups.len() - 1
            }
            None => NONE,
        }
    }

    pub(crate) fn add_output(&mut self, group: usize, named: usize, least: usize) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(Meaning::Tally(named, least));
        }
        // Decisions about how many are true help a lot. While all of the best answers are listed, there are none: an output may
        // be true with fewer, if it costs nothing any more, and then the same answer would come twice.
        let var = if self.goal.is_optimum() { self.solver.add_var() } else { self.solver.add_fixed() };
        self.counters.tallies.add_output(group, var);
        var
    }

    /// One of these literals has to be true, and each costs something, so this raises what an answer costs at least.
    fn relax(&mut self, mut clause: Vec<Lit>, id: usize) {
        if clause.len() == 1 {
            // (if it is an output, then `grow` sees that it is true)
            self.solver.learn(&mut clause, id);
            return;
        }
        self.solver.add_kept(&clause, id);
        self.grow(&clause);
        let group = self.counters.costs.splits.len();
        self.counters.tallies.add(&clause);
        let named = self.name_group(&clause);
        let one = self.add_output(group, named, 1);
        let two = self.add_output(group, named, 2);
        let mut from: Vec<usize> = clause.iter().map(|it| self.solver.note(&[2 * one, negate(*it)], Why::Tally)).collect();
        from.push(id);
        let id = self.solver.note(&[2 * one], Why::Follows(from));
        self.solver.set_unit(2 * one, id);
        self.counters.costs.split(&clause, named, vec![one, two]);

        // All that is counted in advance needs just one literal as its reason.
        let ones: Vec<Lit> = self.counters.costs.splits.iter().map(|it| 2 * it.outputs[0]).collect();
        let named = self.name_group(&ones);
        if self.solver.log.is_some() {
            self.meanings.push(Meaning::Tally(named, ones.len()));
        }
        let all = self.solver.add_fixed();
        let mut whole = vec![2 * all];
        whole.extend(ones.iter().map(|it| negate(*it)));
        let whole = self.solver.note(&whole, Why::Tally);
        let mut id = NONE;
        if let Some(log) = &mut self.solver.log {
            let mut from: Vec<usize> = ones.iter().map(|it| log.units[*it / 2]).collect();
            from.push(whole);
            id = log.push(&[2 * all], Why::Follows(from));
        }
        self.solver.set_unit(2 * all, id);
        self.counters.costs.given = 2 * all;
        self.name_version();
    }

    /// Tells the log how costs are counted from now on.
    fn name_version(&mut self) {
        if let Some(log) = &mut self.solver.log {
            log.versions.push(self.counters.costs.splits.clone());
            self.solver.version = log.versions.len() - 1;
        }
    }

    /// Adds outputs to groups that need more, if one of these literals will cost less. Only level 0 may be open. It tells
    /// whether there were any.
    pub(crate) fn grow(&mut self, lits: &[Lit]) -> bool {
        let groups = self.counters.tallies.short(lits, &self.solver);
        for &group in groups.iter() {
            let step = &self.counters.costs.splits[group];
            let (named, least) = (step.group, step.outputs.len() + 1);
            let output = self.add_output(group, named, least);
            self.counters.costs.grow(group, output);
        }
        if !groups.is_empty() {
            self.name_version();
        }
        !groups.is_empty()
    }
}
