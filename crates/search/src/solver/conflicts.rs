//! What a conflict says: the clause that follows from it, and why, for the proof.

use crate::Counters;
use crate::fast::{next, put, read, set_small, small};
use crate::proof::Why;
use super::{
    CARDS, COSTS, FALSE, HEAD, Lit, NONE, NO_ID, PASSING, PASSING_TALLY, SHARED_RANK, SHARED_SIZE, SUMS, Solver, TALLIES, TRUE, Value, negate,
};

impl Solver {
    /// The clause that a variable was set for, or `NONE`.
    pub(super) fn reason(&mut self, var: usize, counters: &Counters) -> usize {
        let reason = read(&self.reason, var);
        if reason >= CARDS && reason != NONE {
            let lit = if read(&self.values, 2 * var) == TRUE { 2 * var } else { 2 * var + 1 };
            let mut lits = std::mem::take(&mut self.why);
            lits.clear();
            let clause = if reason == COSTS {
                self.work += counters.costs.size();
                counters.costs.explain(lit, small(&self.place, var), &mut lits);
                self.store_passing(&lits)
            } else if reason >= SUMS {
                counters.sums.explain(reason - SUMS, lit, self, counters.sums.then(var), &mut lits);
                self.store_sum(&lits)
            } else if reason >= TALLIES {
                self.work += counters.tallies.size(reason - TALLIES);
                let lits = counters.tallies.explain(reason - TALLIES, lit, self, small(&self.place, var));
                self.store_tally(&lits)
            } else {
                let lits = counters.cards.explain(reason - CARDS, lit, self, small(&self.place, var));
                self.store_passing(&lits)
            };
            self.why = lits;
            self.reason[var] = clause;
        }
        read(&self.reason, var)
    }

    /// Its place in the log. Only those that are passing have none yet.
    pub(super) fn id(&mut self, clause: usize) -> usize {
        if self.clauses[clause + 2] == NO_ID {
            let lits = self.lits(clause);
            let why = match self.clauses[clause + 1] {
                PASSING => Why::Cost(self.version),
                PASSING_TALLY => Why::Tally,
                _ => Why::Total,
            };
            self.clauses[clause + 2] = self.note(&lits, why) as u32;
        }
        self.clauses[clause + 2] as usize
    }

    pub fn note(&mut self, lits: &[Lit], why: Why) -> usize {
        match &mut self.log {
            Some(log) => log.push(lits, why),
            None => NONE,
        }
    }

    /// Notes that a clause follows from these, once literals are left out that are false for good.
    pub(super) fn note_from(&mut self, lits: &[Lit], clauses: &[usize]) -> usize {
        if self.log.is_none() {
            return NONE;
        }
        let ids: Vec<usize> = clauses.iter().map(|it| self.id(*it)).collect();
        let log = match &mut self.log {
            Some(it) => it,
            None => return NONE,
        };
        let mut from: Vec<usize> = Vec::new();
        for &clause in clauses.iter() {
            for k in 0..self.clauses[clause] as usize {
                let lit = self.clauses[clause + HEAD + k] as usize;
                if small(&self.level, lit / 2) == 0 && self.values[lit] == FALSE {
                    from.push(log.units[lit / 2]);
                }
            }
        }
        from.sort();
        from.dedup();
        from.extend(ids);
        log.push(lits, Why::Follows(from))
    }

    /// Notes that what was decided leads to this answer, so that `clause`, which denies that, holds in all others. The
    /// answer is given by the literals that are false in it, one for each atom.
    pub(crate) fn note_answer(&mut self, answer: &[Lit], which: usize, clause: &[Lit], counters: &Counters) -> usize {
        if self.log.is_none() {
            return NONE;
        }
        let whole = self.note(answer, Why::Answer(which));
        for lit in answer.iter() {
            self.seen[*lit / 2] = true;
        }
        let mut from = vec![whole];
        self.trace(&mut from, counters);
        self.note(clause, Why::Follows(from))
    }

    /// Goes back from the marked variables to what was decided, which it gives. `from` gets the reasons, and is put in
    /// the order that a proof needs.
    fn trace(&mut self, from: &mut Vec<usize>, counters: &Counters) -> Vec<Lit> {
        let mut decided = Vec::new();
        for at in (0..self.trail.len()).rev() {
            let lit = self.trail[at];
            let var = lit / 2;
            if !self.seen[var] {
                continue;
            }
            self.seen[var] = false;
            if small(&self.level, var) == 0 {
                if let Some(log) = &self.log {
                    from.push(log.units[var]);
                }
                continue;
            }
            let reason = self.reason(var, counters);
            if reason == NONE {
                decided.push(lit);
                continue;
            }
            if self.log.is_some() {
                from.push(self.id(reason));
            }
            for k in 0..self.size(reason) {
                let other = self.lit(reason, k) / 2;
                if other != var {
                    self.seen[other] = true;
                }
            }
        }
        from.reverse();
        decided
    }

    /// Which of the literals that were decided can't all hold, since this one is false: a clause that denies them, and
    /// that this one holds as well, and its place in the log.
    pub(crate) fn core(&mut self, lit: Lit, counters: &Counters) -> (Vec<Lit>, usize) {
        self.seen[lit / 2] = true;
        let mut from = Vec::new();
        let decided = self.trace(&mut from, counters);
        let mut clause = vec![negate(lit)];
        clause.extend(decided.iter().map(|it| negate(*it)));
        let id = self.note(&clause, Why::Follows(from));
        (clause, id)
    }

    /// Whether the other literals of a learned clause imply this one. `used` gets the variables whose reasons that takes, and
    /// they count as seen. If it fails, those that it found by then stay in both, since a later literal may rest on them. `known` gets all that it marks. Nothing at a level that the clause doesn't have,
    /// which are those with this stamp, can follow from it.
    fn is_implied(&mut self, lit: Lit, stamp: usize, used: &mut Vec<usize>, known: &mut Vec<usize>, counters: &Counters) -> bool {
        // Variables with their reasons, and how much of those was looked at.
        let mut path = std::mem::take(&mut self.path);
        path.clear();
        path.push((lit / 2, self.reason(lit / 2, counters), 0));
        while let Some((var, reason, k)) = path.pop() {
            let size = self.size(reason);
            let found = self.next_open(reason, k, size, var);
            if found == size {
                used.push(var);
                if !read(&self.seen, var) {
                    put(&mut self.seen, var, true);
                    known.push(var);
                }
                continue;
            }
            path.push((var, reason, next(found)));
            let other = self.lit(reason, found) / 2;
            if read(&self.is_needed, other) || read(&self.reason, other) == NONE || small(&self.stamps, small(&self.level, other)) != stamp {
                break;
            }
            path.push((other, self.reason(other, counters), 0));
        }
        self.work += 1;
        for (var, _, _) in path.iter() {
            if !read(&self.is_needed, *var) {
                put(&mut self.is_needed, *var, true);
                known.push(*var);
            }
        }
        let is_implied = path.is_empty();
        self.path = path;
        is_implied
    }

    /// The place of the first literal from `k` on that isn't of this variable, isn't seen, and isn't false for good.
    fn next_open(&self, clause: usize, mut k: usize, size: usize, var: usize) -> usize {
        while k < size {
            let other = self.lit(clause, k) / 2;
            if other != var && !read(&self.seen, other) && small(&self.level, other) != 0 {
                break;
            }
            k = next(k);
        }
        k
    }

    /// Learns from a clause that is false, goes back, and sets what follows.
    pub(crate) fn resolve(&mut self, conflict: usize, counters: &Counters) {
        self.conflicts += 1;
        // A clause of a loop may be false at an earlier level than this one.
        let top = (0..self.size(conflict)).map(|k| small(&self.level, self.lit(conflict, k) / 2)).max().unwrap_or(0);
        if top == 0 {
            self.note_from(&[], &[conflict]);
            self.is_closed = true;
            return;
        }
        self.undo(top);

        let mut learned = std::mem::take(&mut self.found);
        learned.clear();
        learned.push(0);
        let mut marked = std::mem::take(&mut self.marked);
        // The variables whose reasons this uses, which only a proof needs.
        let mut used = std::mem::take(&mut self.used);
        used.clear();
        let (mut open, mut at, mut clause) = (0, self.trail.len(), conflict);
        loop {
            self.rerank(clause);
            let size = self.size(clause);
            self.work += size;
            for lit in self.clauses[clause + HEAD..clause + HEAD + size].iter() {
                let lit = *lit as usize;
                let var = lit / 2;
                // (a true literal here is the one that this clause implied)
                if read(&self.values, lit) == TRUE || read(&self.seen, var) || small(&self.level, var) == 0 {
                    continue;
                }
                put(&mut self.seen, var, true);
                marked.push(var);
                self.heap.bump(var);
                if small(&self.level, var) == top {
                    open += 1;
                } else {
                    learned.push(lit);
                }
            }
            loop {
                at -= 1;
                if read(&self.seen, read(&self.trail, at) / 2) {
                    break;
                }
            }
            let lit = read(&self.trail, at);
            open -= 1;
            if open == 0 {
                learned[0] = negate(lit);
                break;
            }
            clause = self.reason(lit / 2, counters);
            used.push(lit / 2);
        }

        let stamp = self.next_stamp();
        for lit in learned.iter() {
            set_small(&mut self.stamps, small(&self.level, *lit / 2), stamp);
        }
        let mut count = 1;
        for k in 1..learned.len() {
            let lit = read(&learned, k);
            if read(&self.reason, lit / 2) == NONE || !self.is_implied(lit, stamp, &mut used, &mut marked, counters) {
                put(&mut learned, count, lit);
                count += 1;
            }
        }
        learned.truncate(count);
        for var in marked.iter() {
            put(&mut self.seen, *var, false);
            put(&mut self.is_needed, *var, false);
        }
        marked.clear();
        self.marked = marked;
        self.heap.decay();
        let mut id = NONE;
        if self.log.is_some() {
            used.sort_by(|a, b| small(&self.place, *a).cmp(&small(&self.place, *b)));
            used.dedup();
            let mut from: Vec<usize> = used.iter().map(|it| read(&self.reason, *it)).collect();
            from.push(conflict);
            id = self.note_from(&learned, &from);
        }
        self.used = used;
        self.rank = 1;
        self.learn(&mut learned, id);
        self.found = learned;
    }

    /// The clause that `resolve` has just learned, and how many levels it depended on.
    pub fn learned(&self) -> (&[Lit], usize) {
        (&self.found, self.rank)
    }

    /// Adds a clause of which only the first literal may be true, once it has gone back far enough.
    /// Gives its place, or `NONE` if it has just that literal.
    pub fn learn(&mut self, lits: &mut [Lit], id: usize) -> usize {
        if lits.len() == 1 {
            self.undo(0);
            match self.value(lits[0]) {
                Value::Open => self.set_unit(lits[0], id),
                Value::False => {
                    if let Some(log) = &mut self.log {
                        let from = vec![log.units[lits[0] / 2], id];
                        log.push(&[], Why::Follows(from));
                    }
                    self.is_closed = true;
                }
                Value::True => {}
            }
            return NONE;
        }
        let mut last = 1;
        for k in 2..lits.len() {
            if small(&self.level, lits[k] / 2) > small(&self.level, lits[last] / 2) {
                last = k;
            }
        }
        lits.swap(1, last);
        self.undo(small(&self.level, lits[1] / 2));
        let (first, rank) = (lits[0], self.spread(lits));
        self.rank = rank as usize;
        if self.is_sharing && rank <= SHARED_RANK && lits.len() <= SHARED_SIZE {
            self.outbox.push(lits.to_vec());
        }
        let clause = self.attach(lits, rank, id);
        self.set(first, clause);
        clause
    }

    /// Adds a clause that holds for a reason of its own. Its literals are false but for the first, which is open or
    /// false. Gives the clause if it is false. A literal may be given twice: `{a} :- not a.` supports `a` only if `a` is
    /// false, so the clause for a loop with `a` has that as its first literal and again as a support.
    pub fn learn_here(&mut self, mut lits: Vec<Lit>, why: Why) -> Option<usize> {
        if let Some(&first) = lits.first() {
            // Watching the same literal twice would miss what the others say.
            let mut rest = lits.split_off(1);
            rest.sort();
            rest.dedup();
            lits.extend(rest.into_iter().filter(|it| *it != first));
        }
        let id = self.note(&lits, why);
        if lits.is_empty() {
            // The last part of a proof can't be empty.
            self.note(&[], Why::Follows(vec![id]));
            self.is_closed = true;
            return None;
        }
        if lits.len() == 1 {
            self.learn(&mut lits, id);
            return None;
        }
        // Watch those that were set last, so that going back opens them first.
        let is_false = self.values[lits[0]] == FALSE;
        for k in (if is_false { 0 } else { 1 })..2 {
            for i in k + 1..lits.len() {
                if small(&self.level, lits[i] / 2) > small(&self.level, lits[k] / 2) {
                    lits.swap(i, k);
                }
            }
        }
        let (first, rank) = (lits[0], self.spread(&lits));
        let clause = self.attach(&lits, rank, id);
        if is_false {
            return Some(clause);
        }
        let second_level = small(&self.level, lits[1] / 2);
        if second_level < self.depth() {
            self.implied.push((second_level, first, clause));
        }
        self.set(first, clause);
        None
    }
}
