//! How clauses are kept, traded with other threads, and forgotten.

use crate::fast::{put, read, set_small, small};
use crate::proof::Why;
use super::{
    CARDS, FALSE, FOREIGN, FOREIGN_BUDGET, HEAD, KEPT, Lit, MOST_RANK, MOST_USES, NONE, NO_ID, OPEN, PASSING, PASSING_SUM, PASSING_TALLY, RANK_BITS,
    Solver, TRUE, Value, Watch, negate,
};

impl Solver {
    /// Adds a clause while any level is open. It gives the clause if all its literals are false.
    pub fn add_anywhere(&mut self, lits: &[Lit], is_kept: bool) -> Option<usize> {
        self.add_ranked(lits, if is_kept { Some(KEPT) } else { None })
    }

    /// The same with this rank, or else with the number of levels that it spans.
    fn add_ranked(&mut self, lits: &[Lit], rank: Option<u32>) -> Option<usize> {
        if self.is_closed {
            return None;
        }
        let mut all: Vec<Lit> = Vec::new();
        for &lit in lits.iter() {
            let is_settled = self.values[lit] != OPEN && small(&self.level, lit / 2) == 0;
            if is_settled && self.values[lit] == TRUE || all.contains(&negate(lit)) {
                return None;
            }
            if !is_settled && !all.contains(&lit) {
                all.push(lit);
            }
        }
        if all.is_empty() {
            self.is_closed = true;
            return None;
        }
        // Those that are open or true come first, then those that were set last.
        let order = |it: &Lit| if self.values[*it] == FALSE { small(&self.level, *it / 2) } else { NONE };
        all.sort_by(|a, b| order(b).cmp(&order(a)));
        let first = all[0];
        if all.len() == 1 {
            if self.is_at_root() {
                self.set_unit(first, NONE);
                return None;
            }
            self.wasted += HEAD + 1;
            let clause = self.store(&all, PASSING, NONE);
            self.implied.push((0, first, clause));
            if self.values[first] == OPEN {
                self.set(first, clause);
            }
            return if self.values[first] == FALSE { Some(clause) } else { None };
        }
        let rank = match rank {
            Some(it) => it,
            None => self.spread(&all),
        };
        let clause = self.attach(&all, rank, NONE);
        if self.values[all[1]] != FALSE {
            return None;
        }
        let level = small(&self.level, all[1] / 2);
        match self.value(first) {
            Value::False => {
                self.implied.push((level, first, clause));
                self.is_due = true;
                return Some(clause);
            }
            Value::Open => {
                if level < self.depth() {
                    self.implied.push((level, first, clause));
                }
                self.set(first, clause);
            }
            Value::True => {
                if small(&self.level, first / 2) > level {
                    self.implied.push((level, first, clause));
                }
            }
        }
        None
    }

    /// Adds a clause while any level is open. If it is false, then the next propagation finds that.
    pub fn add_later(&mut self, lits: &[Lit]) {
        if self.add_anywhere(lits, true).is_some() {
            self.is_due = true;
        }
    }

    /// Looks at this clause again with the next propagation, since it may be false. Only level 0 may be open.
    pub fn remind(&mut self, clause: usize) {
        let size = self.size(clause);
        if size == 0 {
            return;
        }
        let first = self.lit(clause, 0);
        if self.value(first) != Value::True
            && (1..size).all(|k| self.value(self.lit(clause, k)) == Value::False)
        {
            self.implied.push((0, first, clause));
            self.is_due = true;
        }
    }

    /// Adds a clause that another solver has learned from the same problem, while any level is open. It gives the clause if it
    /// is false.
    pub fn take_in(&mut self, lits: &[Lit]) -> Option<usize> {
        if self.is_closed || lits.iter().any(|it| self.is_settled(*it)) {
            return None;
        }
        let mut left: Vec<Lit> = lits.iter().copied().filter(|it| !self.is_settled(negate(*it))).collect();
        if left.len() < 2 {
            // It holds for good, which is worth to begin anew.
            self.undo(0);
            match left.first() {
                Some(it) if self.values[*it] == OPEN => self.set_unit(*it, NONE),
                Some(it) if self.values[*it] == TRUE => {}
                _ => self.is_closed = true,
            }
            return None;
        }
        if self.foreign_taken >= FOREIGN_BUDGET {
            return None;
        }
        left.sort_unstable();
        let mut h: u64 = 0x51_7C_C1_B7;
        for &lit in left.iter() {
            h = (h.rotate_left(23) ^ lit as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        if !self.foreign_seen.insert(h) {
            return None;
        }
        self.foreign_taken += 1;
        self.add_ranked(&left, Some(FOREIGN))
    }

    /// The short clauses that it has learned since the last call and that are only about the first variables, with all that
    /// holds for good.
    pub fn give_out(&mut self, vars: usize) -> Vec<Vec<Lit>> {
        let root = if self.starts.is_empty() { self.trail.len() } else { self.starts[0] };
        let mut out: Vec<Vec<Lit>> = self.trail[self.given.min(root)..root].iter().filter(|it| **it < 2 * vars).map(|it| vec![*it]).collect();
        self.given = root;
        out.extend(std::mem::take(&mut self.outbox).into_iter().filter(|all| all.iter().all(|it| *it < 2 * vars)));
        out
    }

    /// Starts to note what `give_out` gives.
    pub fn share(&mut self) {
        self.is_sharing = true;
        self.given = self.trail.len();
        self.outbox.clear();
        self.foreign_seen.clear();
        self.foreign_taken = 0;
    }

    /// Stops collecting learned clauses for peers and frees buffered clauses.
    pub fn stop_sharing(&mut self) {
        self.is_sharing = false;
        self.outbox.clear();
        self.foreign_seen.clear();
        self.foreign_taken = 0;
    }

    pub fn place(&self, lit: Lit) -> usize {
        small(&self.place, lit / 2)
    }

    pub(super) fn size(&self, clause: usize) -> usize {
        read(&self.clauses, clause) as usize
    }

    pub(super) fn lit(&self, clause: usize, k: usize) -> Lit {
        read(&self.clauses, clause + HEAD + k) as usize
    }

    pub(super) fn lits(&self, clause: usize) -> Vec<Lit> {
        (0..self.size(clause)).map(|k| self.lit(clause, k)).collect()
    }

    pub(super) fn store(&mut self, lits: &[Lit], rank: u32, id: usize) -> usize {
        let clause = self.clauses.len();
        self.clauses.push(lits.len() as u32);
        self.clauses.push(rank);
        self.clauses.push(match id {
            _ if self.log.is_none() => HEAD as u32 + 2,
            NONE => NO_ID,
            _ => id as u32,
        });
        self.clauses.extend(lits.iter().map(|it| *it as u32));
        clause
    }

    /// A clause that is of use only until its literals open again.
    pub fn store_passing(&mut self, lits: &[Lit]) -> usize {
        self.wasted += lits.len() + HEAD;
        self.store(lits, PASSING, NONE)
    }

    /// The same for a clause that says how a group's count and an output go together.
    pub fn store_tally(&mut self, lits: &[Lit]) -> usize {
        self.wasted += lits.len() + HEAD;
        self.store(lits, PASSING_TALLY, NONE)
    }

    /// The same for a clause that follows from what a sum comes to.
    pub fn store_sum(&mut self, lits: &[Lit]) -> usize {
        self.wasted += lits.len() + HEAD;
        self.store(lits, PASSING_SUM, NONE)
    }

    /// Adds a clause that is never forgotten. Only level 0 may be open, and none of its literals is set.
    pub fn add_kept(&mut self, lits: &[Lit], id: usize) {
        self.attach(lits, KEPT, id);
    }

    /// Adds a clause of the problem. Only level 0 may be open.
    pub fn add(&mut self, lits: &[Lit], why: Why) {
        if self.is_closed {
            return;
        }
        let mut kept: Vec<Lit> = Vec::new();
        for &lit in lits.iter() {
            if self.values[lit] == TRUE || kept.contains(&negate(lit)) {
                return;
            }
            if self.values[lit] == OPEN && !kept.contains(&lit) {
                kept.push(lit);
            }
        }
        let mut id = self.note(lits, why);
        if kept.len() < lits.len() {
            if let Some(log) = &mut self.log {
                let gone = lits.iter().filter(|it| self.values[**it] == FALSE);
                let mut from: Vec<usize> = gone.map(|it| log.units[*it / 2]).collect();
                from.push(id);
                id = log.push(&kept, Why::Follows(from));
            }
        }
        if kept.is_empty() {
            self.is_closed = true;
        } else if kept.len() == 1 {
            self.set_unit(kept[0], id);
        } else {
            self.attach(&kept, KEPT, id);
        }
    }

    /// The literals have to differ. With the same one watched twice, answers could be lost, so that ends the program.
    pub(super) fn attach(&mut self, lits: &[Lit], rank: u32, id: usize) -> usize {
        assert!(lits[0] != lits[1], "a clause has a literal twice");
        let clause = self.store(lits, rank.min(MOST_RANK), id);
        self.watch(clause);
        clause
    }

    pub(super) fn watch(&mut self, clause: usize) {
        let (a, b) = (read(&self.clauses, clause + HEAD), read(&self.clauses, clause + HEAD + 1));
        let it = 2 * clause as u32 + (read(&self.clauses, clause) == 2) as u32;
        self.watches[a as usize].push(Watch { clause: it, other: b });
        self.watches[b as usize].push(Watch { clause: it, other: a });
    }

    /// How many levels these literals span. All levels of assumptions count as one.
    pub(super) fn spread(&mut self, lits: &[Lit]) -> u32 {
        let stamp = self.next_stamp();
        let mut out = 0;
        for lit in lits.iter() {
            let level = small(&self.level, *lit / 2).max(self.assumed);
            if small(&self.stamps, level) != stamp {
                set_small(&mut self.stamps, level, stamp);
                out += 1;
            }
        }
        out.max(1)
    }

    /// Ranks a clause anew that was of use, if it is one that may be forgotten, and counts that.
    pub(super) fn rerank(&mut self, clause: usize) {
        let both = read(&self.clauses, clause + 1);
        let (rank, uses) = (both & MOST_RANK, both >> RANK_BITS);
        if rank > 2 && both < PASSING_SUM {
            if self.goes_by_use {
                put(&mut self.clauses, clause + 1, rank | (uses + 1).min(MOST_USES) << RANK_BITS);
                return;
            }
            let stamp = self.next_stamp();
            let (mut now, assumed) = (0, self.assumed);
            for lit in self.clauses[clause + HEAD..clause + HEAD + self.size(clause)].iter() {
                let level = small(&self.level, *lit as usize / 2).max(assumed);
                if small(&self.stamps, level) != stamp {
                    set_small(&mut self.stamps, level, stamp);
                    now += 1;
                }
            }
            put(&mut self.clauses, clause + 1, rank.min(now).max(1) | (uses + 1).min(MOST_USES) << RANK_BITS);
        }
    }

    /// Whether it is time to forget something.
    pub fn is_full(&self) -> bool {
        self.conflicts >= self.until
    }

    /// Forgets half of what was learned, every so many conflicts, or drops what is of no more use if that is much. It may do
    /// so at any level once all is propagated. Clauses that something was set for stay, so the search goes on where it is.
    pub fn forget(&mut self) {
        if self.is_due {
            // If one is false, then the next propagation finds that too.
            self.set_implied();
            if self.is_due {
                return;
            }
        }
        let is_full = self.is_full();
        if !is_full && self.wasted < 1_000_000 + self.clauses.len() / 2 {
            return;
        }
        // What is set for good needs no reason.
        let root = if self.starts.is_empty() { self.trail.len() } else { self.starts[0] };
        for lit in self.trail[..root].iter() {
            self.reason[*lit / 2] = NONE;
        }
        // The clauses that others hold by their places, in order: the reasons of variables, and after these what `implied` has.
        let vars = self.level.len();
        let mut held: Vec<(usize, usize)> = self.trail[root..].iter().map(|it| (self.reason[*it / 2], *it / 2)).filter(|it| it.0 < CARDS).collect();
        held.extend(self.implied.iter().enumerate().map(|(i, it)| (it.2, vars + i)));
        held.sort_unstable();

        let mut found: Vec<((u32, u32), usize)> = Vec::new();
        let (mut at, mut near) = (0, 0);
        while at < self.clauses.len() {
            while near < held.len() && held[near].0 < at {
                near += 1;
            }
            let is_held = near < held.len() && held[near].0 == at;
            let both = self.clauses[at + 1];
            let (rank, uses) = (both & MOST_RANK, both >> RANK_BITS);
            if is_full && rank > 2 && both < PASSING_SUM {
                if !is_held {
                    found.push(((if self.goes_by_use { uses } else { 0 }, MOST_RANK - rank), at));
                }
                self.clauses[at + 1] = rank | (uses / 2) << RANK_BITS;
            }
            at += HEAD + self.size(at);
        }
        // Those of little use or the widest go first, and the oldest among them.
        found.sort();
        for (_, clause) in found[..found.len() / 2].iter() {
            self.clauses[clause + 1] = PASSING;
        }
        if is_full {
            // What goes by use finds the good ones among fewer.
            self.gap += if self.goes_by_use { 30 } else { 50 };
            self.times += 1;
            if self.times == self.cycle {
                self.gap = self.first_gap;
                self.times = 0;
                self.cycle += self.cycle / 2;
            }
            self.until = self.conflicts + self.gap;
        }

        for it in self.watches.iter_mut() {
            it.clear();
        }
        self.moves += 1;
        // Compact clauses in place to keep arena capacity and avoid repeated large allocations.
        self.wasted = 0;
        self.foreign_taken = 0;
        if self.foreign_seen.len() > 4 * FOREIGN_BUDGET {
            self.foreign_seen.clear();
        }
        let total = self.clauses.len();
        let (mut read_at, mut write_at) = (0, 0);
        near = 0;
        while read_at < total {
            let len = HEAD + self.clauses[read_at] as usize;
            let end = read_at + len;
            let is_passing = self.clauses[read_at + 1] >= PASSING_SUM;
            let is_held = near < held.len() && held[near].0 == read_at;
            // Clauses that hold for good are of no use.
            if is_held || !is_passing && !self.clauses[read_at + HEAD..end].iter().any(|it| self.is_settled(*it as usize)) {
                if write_at != read_at {
                    self.clauses.copy_within(read_at..end, write_at);
                }
                while near < held.len() && held[near].0 == read_at {
                    let holder = held[near].1;
                    if holder < vars {
                        self.reason[holder] = write_at;
                    } else {
                        self.implied[holder - vars].2 = write_at;
                    }
                    near += 1;
                }
                if is_passing {
                    self.wasted += len;
                } else {
                    self.watch(write_at);
                }
                write_at += len;
            }
            read_at = end;
        }
        self.clauses.truncate(write_at);
    }

    /// Whether this literal is true for good.
    fn is_settled(&self, lit: Lit) -> bool {
        self.values[lit] == TRUE && small(&self.level, lit / 2) == 0
    }

    /// All its clauses, and what holds without them.
    pub fn all(&self) -> Vec<Vec<Lit>> {
        let mut out: Vec<Vec<Lit>> = self.trail.iter().map(|it| vec![*it]).collect();
        let mut at = 0;
        while at < self.clauses.len() {
            if self.clauses[at + 1] < PASSING_SUM {
                out.push(self.lits(at));
            }
            at += HEAD + self.size(at);
        }
        if self.is_closed {
            out.push(Vec::new());
        }
        out
    }

    /// Forgets a clause that others cover. Nothing may be set because of it. It should be one of the last, since it is
    /// looked for from the end.
    pub fn drop(&mut self, clause: usize) {
        for k in 0..2 {
            let watches = &mut self.watches[self.clauses[clause + HEAD + k] as usize];
            if let Some(at) = watches.iter().rposition(|it| (it.clause >> 1) as usize == clause) {
                watches.remove(at);
            }
        }
        let size = HEAD + self.size(clause);
        if clause + size == self.clauses.len() {
            self.clauses.truncate(clause);
        } else {
            self.clauses[clause + 1] = PASSING;
            self.wasted += size;
        }
    }

    /// Never forgets this clause, for example since no answer may come twice.
    pub fn keep(&mut self, clause: usize) {
        self.clauses[clause + 1] = KEPT;
    }
}
