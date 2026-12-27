//! Conflict-driven clause learning, with two watched literals for each clause.
//!
//! All clauses are in one list of numbers. Each has its length, its rank and its place in the log, and then its literals.

use crate::costs::Costs;
use crate::fast::{next, of, put, read};
use crate::heap::Heap;
use crate::proof::{Log, Why};
use crate::sums::Sums;

/// Twice a variable, plus one if it is negated.
pub type Lit = usize;

pub const NONE: usize = usize::MAX;

/// The reason of a literal that `Costs` can explain, if anyone asks.
const COSTS: usize = usize::MAX - 1;
/// From here on up to `COSTS`, a sum's number is added, and `Sums` can explain it.
const SUMS: usize = 1 << 62;

/// How many numbers come before a clause's literals.
const HEAD: usize = 3;
const NO_ID: u32 = u32::MAX;
/// The rank of a clause that is never forgotten. For others it is how many levels it spans, at least 1.
const KEPT: u32 = 0;
/// The ranks of clauses that are only reasons, and that aren't watched. The first is of `Costs`, the others
/// of `Tallies` and `Sums`.
const PASSING: u32 = u32::MAX;
const PASSING_TALLY: u32 = u32::MAX - 1;
const PASSING_SUM: u32 = u32::MAX - 2;

pub fn negate(lit: Lit) -> Lit {
    lit ^ 1
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Value {
    True,
    False,
    Open,
}

const OPEN: u8 = 0;
const TRUE: u8 = 1;
const FALSE: u8 = 2;

#[derive(Clone, Copy)]
struct Watch {
    /// Where the clause is, twice, and plus one if it has just two literals.
    clause: u32,
    /// Another of its literals. If that is true, the clause needn't be read.
    other: u32,
}

// These two are functions of their own since the compiler keeps the variables of small ones in registers.

/// How many of the first clauses hold because of the literal that is noted with them.
#[inline(never)]
fn settled(watches: &[Watch], values: &[u8]) -> usize {
    let mut i = 0;
    while let Some(it) = watches.get(i) {
        match values.get(it.other as usize) {
            Some(&TRUE) => i = next(i),
            _ => break,
        }
    }
    i
}

/// The place of the first literal after the second that isn't false, or the end.
#[inline(never)]
fn unfalse(lits: &[u32], values: &[u8]) -> usize {
    let mut k = 2;
    while let Some(it) = lits.get(k) {
        match values.get(*it as usize) {
            Some(&FALSE) => k = next(k),
            _ => break,
        }
    }
    k
}

pub struct Solver {
    clauses: Vec<u32>,
    /// How many numbers in `clauses` are of no more use.
    wasted: usize,
    /// For each literal, the clauses to look at when it becomes false.
    watches: Vec<Vec<Watch>>,
    /// For each literal, `TRUE`, `FALSE` or `OPEN`.
    values: Vec<u8>,
    level: Vec<usize>,
    reason: Vec<usize>,
    phase: Vec<bool>,
    seen: Vec<bool>,
    /// While a clause is made shorter, the variables that can't be left out.
    is_needed: Vec<bool>,
    pub trail: Vec<Lit>,
    /// Where each variable is in the trail.
    place: Vec<usize>,
    /// Where each level starts in the trail.
    starts: Vec<usize>,
    next: usize,
    /// The shortest that the trail has been since `take_cut`.
    cut: usize,
    heap: Heap,
    /// The variables that are never decided, since others fix them.
    is_fixed: Vec<bool>,
    learned: usize,
    /// How many conflicts there are before it forgets again, and how many come between.
    until: usize,
    gap: usize,
    /// How much it has done so far: the clauses that it looked at while propagating.
    pub work: usize,
    /// The clauses contradict each other.
    pub is_closed: bool,
    /// Why each clause holds, if a proof is wanted.
    pub log: Option<Log>,
    /// How the log describes costs now.
    pub version: usize,
    /// How many of the levels are assumptions.
    assumed: usize,
    /// For each level, when `spread` last saw it.
    stamps: Vec<usize>,
    stamp: usize,
    /// Literals that follow from a clause at an earlier level than the one where they were set: that level, the literal and
    /// the clause.
    implied: Vec<(usize, Lit, usize)>,
    /// Some of these may have to be set again.
    is_due: bool,
    pub conflicts: usize,
    pub choices: usize,
}

impl Solver {
    pub fn new() -> Solver {
        Solver {
            clauses: Vec::new(),
            wasted: 0,
            watches: Vec::new(),
            values: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            phase: Vec::new(),
            seen: Vec::new(),
            is_needed: Vec::new(),
            trail: Vec::new(),
            place: Vec::new(),
            starts: Vec::new(),
            next: 0,
            cut: 0,
            heap: Heap::new(),
            is_fixed: Vec::new(),
            learned: 0,
            until: 2000,
            gap: 2000,
            work: 0,
            is_closed: false,
            log: None,
            version: 0,
            assumed: 0,
            stamps: vec![0],
            stamp: 0,
            implied: Vec::new(),
            is_due: false,
            conflicts: 0,
            choices: 0,
        }
    }

    /// Makes room for this many variables.
    pub fn reserve(&mut self, count: usize) {
        self.watches.reserve(2 * count);
        self.values.reserve(2 * count);
        self.level.reserve(count);
        self.reason.reserve(count);
        self.place.reserve(count);
        self.trail.reserve(count);
        self.heap.reserve(count);
    }

    pub fn add_var(&mut self) -> usize {
        let var = self.level.len();
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.values.push(OPEN);
        self.values.push(OPEN);
        self.level.push(0);
        self.reason.push(NONE);
        self.phase.push(false);
        self.seen.push(false);
        self.is_needed.push(false);
        self.place.push(0);
        if let Some(log) = &mut self.log {
            log.units.push(NONE);
        }
        self.heap.add();
        self.is_fixed.push(false);
        self.stamps.push(0);
        var
    }

    /// A variable that is never decided. It may stay open in an answer.
    pub fn add_fixed(&mut self) -> usize {
        let var = self.add_var();
        self.fix(var);
        var
    }

    /// Never decides this variable.
    pub fn fix(&mut self, var: usize) {
        self.is_fixed[var] = true;
    }

    /// Tries this literal first, once its variable has to be decided.
    pub fn prefer(&mut self, lit: Lit) {
        self.phase[lit / 2] = lit % 2 == 0;
    }

    #[inline]
    pub fn value(&self, lit: Lit) -> Value {
        match read(&self.values, lit) {
            OPEN => Value::Open,
            TRUE => Value::True,
            _ => Value::False,
        }
    }

    /// The trail's literals from here on may be new since the last call.
    pub fn take_cut(&mut self) -> usize {
        std::mem::replace(&mut self.cut, usize::MAX)
    }

    pub fn is_at_root(&self) -> bool {
        self.starts.is_empty()
    }

    /// How many levels there are.
    pub fn depth(&self) -> usize {
        self.starts.len()
    }

    /// How many of them are assumptions.
    pub fn assumed(&self) -> usize {
        self.assumed
    }

    /// Where a level starts in the trail.
    pub fn start(&self, level: usize) -> usize {
        if level == 0 { 0 } else { self.starts[level - 1] }
    }

    /// The level that this literal's variable was set at.
    pub fn level_of(&self, lit: Lit) -> usize {
        read(&self.level, lit / 2)
    }

    pub fn var_count(&self) -> usize {
        self.level.len()
    }

    pub fn activity(&self, var: usize) -> f64 {
        self.heap.activity(var)
    }

    /// Whether the variable would be tried as true first.
    pub fn liked(&self, var: usize) -> bool {
        self.phase[var]
    }

    /// Whether no variable that may be decided is open.
    pub fn is_total(&self) -> bool {
        self.trail.len() == self.level.len() || (0..self.level.len()).all(|it| self.is_fixed[it] || self.values[2 * it] != OPEN)
    }

    /// Adds a clause while any level is open. It gives the clause if all its literals are false.
    pub fn add_anywhere(&mut self, lits: &[Lit], is_kept: bool) -> Option<usize> {
        if self.is_closed {
            return None;
        }
        let mut all: Vec<Lit> = Vec::new();
        for &lit in lits.iter() {
            let is_settled = self.values[lit] != OPEN && self.level[lit / 2] == 0;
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
        let rank = |it: &Lit| if self.values[*it] == FALSE { self.level[*it / 2] } else { NONE };
        all.sort_by(|a, b| rank(b).cmp(&rank(a)));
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
        let rank = if is_kept { KEPT } else { self.spread(&all) };
        let clause = self.attach(&all, rank, NONE);
        if self.values[all[1]] != FALSE {
            return None;
        }
        let level = self.level[all[1] / 2];
        match self.value(first) {
            Value::False => return Some(clause),
            Value::Open => {
                if level < self.depth() {
                    self.implied.push((level, first, clause));
                }
                self.set(first, clause);
            }
            Value::True => {
                if self.level[first / 2] > level {
                    self.implied.push((level, first, clause));
                }
            }
        }
        None
    }

    /// Sets again what still follows after going back. It gives a clause that is false, if there is one.
    fn set_implied(&mut self) -> Option<usize> {
        self.is_due = false;
        for i in 0..self.implied.len() {
            let (_, lit, clause) = self.implied[i];
            match self.value(lit) {
                Value::Open => self.set(lit, clause),
                Value::False => {
                    self.is_due = true;
                    return Some(clause);
                }
                Value::True => {}
            }
        }
        if self.is_at_root() {
            self.implied.clear();
        }
        None
    }

    pub fn place(&self, lit: Lit) -> usize {
        read(&self.place, lit / 2)
    }

    fn size(&self, clause: usize) -> usize {
        read(&self.clauses, clause) as usize
    }

    fn lit(&self, clause: usize, k: usize) -> Lit {
        read(&self.clauses, clause + HEAD + k) as usize
    }

    fn lits(&self, clause: usize) -> Vec<Lit> {
        (0..self.size(clause)).map(|k| self.lit(clause, k)).collect()
    }

    fn store(&mut self, lits: &[Lit], rank: u32, id: usize) -> usize {
        let clause = self.clauses.len();
        self.clauses.push(lits.len() as u32);
        self.clauses.push(rank);
        self.clauses.push(if id == NONE { NO_ID } else { id as u32 });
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

    /// The clause that a variable was set for, or `NONE`.
    fn reason(&mut self, var: usize, costs: &Costs, sums: &Sums) -> usize {
        let reason = read(&self.reason, var);
        if reason >= SUMS && reason != NONE {
            let lit = if read(&self.values, 2 * var) == TRUE { 2 * var } else { 2 * var + 1 };
            self.reason[var] = if reason == COSTS {
                let lits = costs.explain(lit, read(&self.place, var));
                self.store_passing(&lits)
            } else {
                let lits = sums.explain(reason - SUMS, lit, self, read(&self.place, var));
                self.store_sum(&lits)
            };
        }
        read(&self.reason, var)
    }

    /// Its place in the log. Only those that are passing have none yet.
    fn id(&mut self, clause: usize) -> usize {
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
    fn note_from(&mut self, lits: &[Lit], clauses: &[usize]) -> usize {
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
                if self.level[lit / 2] == 0 && self.values[lit] == FALSE {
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
    pub fn note_answer(&mut self, answer: &[Lit], which: usize, clause: &[Lit], costs: &Costs, sums: &Sums) -> usize {
        if self.log.is_none() {
            return NONE;
        }
        let whole = self.note(answer, Why::Answer(which));
        for lit in answer.iter() {
            self.seen[*lit / 2] = true;
        }
        let mut from = vec![whole];
        self.trace(&mut from, costs, sums);
        self.note(clause, Why::Follows(from))
    }

    /// Goes back from the marked variables to what was decided, which it gives. `from` gets the reasons, and is put in
    /// the order that a proof needs.
    fn trace(&mut self, from: &mut Vec<usize>, costs: &Costs, sums: &Sums) -> Vec<Lit> {
        let mut decided = Vec::new();
        for at in (0..self.trail.len()).rev() {
            let lit = self.trail[at];
            let var = lit / 2;
            if !self.seen[var] {
                continue;
            }
            self.seen[var] = false;
            if self.level[var] == 0 {
                if let Some(log) = &self.log {
                    from.push(log.units[var]);
                }
                continue;
            }
            let reason = self.reason(var, costs, sums);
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
    pub fn core(&mut self, lit: Lit, costs: &Costs, sums: &Sums) -> (Vec<Lit>, usize) {
        self.seen[lit / 2] = true;
        let mut from = Vec::new();
        let decided = self.trace(&mut from, costs, sums);
        let mut clause = vec![negate(lit)];
        clause.extend(decided.iter().map(|it| negate(*it)));
        let id = self.note(&clause, Why::Follows(from));
        (clause, id)
    }

    /// Adds a clause that is never forgotten. Only level 0 may be open, and none of its literals is set.
    pub fn add_kept(&mut self, lits: &[Lit], id: usize) {
        self.attach(lits, KEPT, id);
    }

    /// Decides that this open literal is true.
    pub fn assume(&mut self, lit: Lit) {
        self.starts.push(self.trail.len());
        self.assumed = self.starts.len();
        self.set(lit, NONE);
    }

    /// Decides all of these at one level. It gives `false` if one is false already.
    pub fn assume_all(&mut self, lits: &[Lit]) -> bool {
        self.starts.push(self.trail.len());
        self.assumed = self.starts.len();
        for lit in lits.iter() {
            match self.value(*lit) {
                Value::Open => self.set(*lit, NONE),
                Value::False => return false,
                Value::True => {}
            }
        }
        true
    }

    /// Sets a literal because of what the answer would cost otherwise.
    pub fn set_for_costs(&mut self, lit: Lit, costs: &Costs) {
        if self.is_at_root() {
            let lits = costs.explain(lit, self.trail.len());
            let clause = self.store_passing(&lits);
            self.set(lit, clause);
        } else {
            self.set(lit, COSTS);
        }
    }

    /// Sets a literal because of what a sum would come to otherwise.
    pub fn set_for_sum(&mut self, lit: Lit, sum: usize, sums: &Sums) {
        if self.is_at_root() {
            let lits = sums.explain(sum, lit, self, self.trail.len());
            let clause = self.store_sum(&lits);
            self.set(lit, clause);
        } else {
            self.set(lit, SUMS + sum);
        }
    }

    /// Sets a literal for good, which is all that this clause has.
    pub fn set_unit(&mut self, lit: Lit, id: usize) {
        self.set(lit, NONE);
        if let Some(log) = &mut self.log {
            log.units[lit / 2] = id;
        }
    }

    pub fn set(&mut self, lit: Lit, reason: usize) {
        put(&mut self.place, lit / 2, self.trail.len());
        put(&mut self.values, lit, TRUE);
        put(&mut self.values, negate(lit), FALSE);
        put(&mut self.level, lit / 2, self.starts.len());
        put(&mut self.reason, lit / 2, reason);
        self.trail.push(lit);
        if self.starts.is_empty() && reason != NONE && self.log.is_some() {
            self.note_unit(lit);
        }
    }

    /// Notes why a literal holds for good, from its reason.
    fn note_unit(&mut self, lit: Lit) {
        let id = self.note_from(&[lit], &[self.reason[lit / 2]]);
        if let Some(log) = &mut self.log {
            log.units[lit / 2] = id;
        }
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

    fn attach(&mut self, lits: &[Lit], rank: u32, id: usize) -> usize {
        let clause = self.store(lits, rank, id);
        self.watch(clause);
        if rank != KEPT {
            self.learned += 1;
        }
        clause
    }

    fn watch(&mut self, clause: usize) {
        let (a, b) = (read(&self.clauses, clause + HEAD), read(&self.clauses, clause + HEAD + 1));
        let it = 2 * clause as u32 + (read(&self.clauses, clause) == 2) as u32;
        self.watches[a as usize].push(Watch { clause: it, other: b });
        self.watches[b as usize].push(Watch { clause: it, other: a });
    }

    /// How many levels these literals span. All levels of assumptions count as one.
    fn spread(&mut self, lits: &[Lit]) -> u32 {
        self.stamp += 1;
        let mut out = 0;
        for lit in lits.iter() {
            let level = read(&self.level, *lit / 2).max(self.assumed);
            if read(&self.stamps, level) != self.stamp {
                put(&mut self.stamps, level, self.stamp);
                out += 1;
            }
        }
        out.max(1)
    }

    /// Ranks a clause anew that was of use, if it is one that may be forgotten.
    fn rerank(&mut self, clause: usize) {
        let rank = read(&self.clauses, clause + 1);
        if rank > 2 && rank < PASSING_SUM {
            let lits = self.lits(clause);
            let now = self.spread(&lits).min(rank);
            put(&mut self.clauses, clause + 1, now);
        }
    }

    /// Gives a clause whose literals are all false, if there is one.
    pub fn propagate(&mut self) -> Option<usize> {
        if self.is_due {
            if let Some(it) = self.set_implied() {
                return Some(it);
            }
        }
        while self.next < self.trail.len() {
            let lit = negate(self.trail[self.next]);
            self.next += 1;
            let before = self.trail.len();
            let conflict = self.visit(lit);
            if self.log.is_some() && self.is_at_root() {
                for k in before..self.trail.len() {
                    self.note_unit(self.trail[k]);
                }
            }
            if conflict != NONE {
                return Some(conflict);
            }
        }
        None
    }

    /// Looks at the clauses that watch this literal, which is false now. It gives one that is false, or `NONE`.
    #[inline(never)]
    fn visit(&mut self, lit: Lit) -> usize {
        let mut watches = std::mem::take(&mut self.watches[lit]);
        self.work += watches.len() + 1;
        let depth = self.starts.len();
        let clauses = self.clauses.as_mut_slice();
        let values = self.values.as_mut_slice();
        let count = watches.len();
        let all = watches.as_mut_slice();
        let mut from = 0;
        let mut to = from;
        let mut conflict = NONE;
        while from < count {
            let watch = read(all, from);
            from = next(from);
            let mut first = watch.other as usize;
            let mut value = read(values, first);
            if value == TRUE {
                put(all, to, watch);
                to = next(to);
                continue;
            }
            let clause = (watch.clause >> 1) as usize;
            if watch.clause & 1 == 0 {
                let start = clause.wrapping_add(HEAD);
                let end = start.wrapping_add(read(clauses, clause) as usize);
                let Some(lits) = clauses.get_mut(start..end) else { break };
                first = read(lits, 0) as usize;
                if first == lit {
                    first = read(lits, 1) as usize;
                    put(lits, 0, first as u32);
                    put(lits, 1, lit as u32);
                }
                value = read(values, first);
                if value == TRUE {
                    put(all, to, Watch { clause: watch.clause, other: first as u32 });
                    to = next(to);
                    continue;
                }
                let mut k = 2;
                while k < lits.len() && read(values, read(lits, k) as usize) == FALSE {
                    k = next(k);
                }
                if k < lits.len() {
                    let now = read(lits, k);
                    put(lits, 1, now);
                    put(lits, k, lit as u32);
                    of(&mut self.watches, now as usize).push(Watch { clause: watch.clause, other: first as u32 });
                    continue;
                }
            }
            put(all, to, Watch { clause: watch.clause, other: first as u32 });
            to = next(to);
            if value == FALSE {
                conflict = clause;
                while from < count {
                    let watch = read(all, from);
                    put(all, to, watch);
                    to = next(to);
                    from = next(from);
                }
            } else {
                let var = first / 2;
                put(&mut self.place, var, self.trail.len());
                put(values, first, TRUE);
                put(values, first ^ 1, FALSE);
                put(&mut self.level, var, depth);
                put(&mut self.reason, var, clause);
                self.trail.push(first);
            }
        }
        watches.truncate(to);
        self.watches[lit] = watches;
        conflict
    }

    pub fn undo(&mut self, depth: usize) {
        if self.starts.len() <= depth {
            return;
        }
        let start = read(&self.starts, depth);
        while self.trail.len() > start {
            if let Some(lit) = self.trail.pop() {
                put(&mut self.values, lit, OPEN);
                put(&mut self.values, negate(lit), OPEN);
                put(&mut self.phase, lit / 2, lit % 2 == 0);
                put(&mut self.reason, lit / 2, NONE);
                if !read(&self.is_fixed, lit / 2) {
                    self.heap.insert(lit / 2);
                }
            }
        }
        self.starts.truncate(depth);
        self.implied.retain(|it| it.0 <= depth);
        self.is_due = !self.implied.is_empty();
        self.assumed = self.assumed.min(depth);
        self.next = start;
        self.cut = self.cut.min(start);
    }

    /// Whether the other literals of a learned clause imply this one. If so, then `used` gets the variables whose reasons
    /// that takes, and they count as seen. `known` gets all that it marks.
    fn is_implied(&mut self, lit: Lit, used: &mut Vec<usize>, known: &mut Vec<usize>, costs: &Costs, sums: &Sums) -> bool {
        // Variables with how much of their reason was looked at.
        let mut path: Vec<(usize, usize)> = vec![(lit / 2, 0)];
        while let Some((var, k)) = path.last().copied() {
            let reason = self.reason(var, costs, sums);
            if reason == NONE {
                break;
            }
            if k == self.size(reason) {
                path.pop();
                used.push(var);
                if !read(&self.seen, var) {
                    put(&mut self.seen, var, true);
                    known.push(var);
                }
                continue;
            }
            let last = path.len() - 1;
            path[last].1 += 1;
            let other = self.lit(reason, k) / 2;
            if other == var || read(&self.level, other) == 0 || read(&self.seen, other) {
                continue;
            }
            if read(&self.is_needed, other) {
                break;
            }
            path.push((other, 0));
        }
        for (var, _) in path.iter() {
            if !read(&self.is_needed, *var) {
                put(&mut self.is_needed, *var, true);
                known.push(*var);
            }
        }
        path.is_empty()
    }

    /// Learns from a clause that is false, goes back, and sets what follows.
    pub fn resolve(&mut self, conflict: usize, costs: &Costs, sums: &Sums) {
        self.conflicts += 1;
        // A clause of a loop may be false at an earlier level than this one.
        let top = (0..self.size(conflict)).map(|k| read(&self.level, self.lit(conflict, k) / 2)).max().unwrap_or(0);
        if top == 0 {
            self.note_from(&[], &[conflict]);
            self.is_closed = true;
            return;
        }
        self.undo(top);

        let mut learned: Vec<Lit> = vec![0];
        let mut marked: Vec<usize> = Vec::new();
        // The variables whose reasons this uses, if a proof is wanted.
        let mut used: Vec<usize> = Vec::new();
        let (mut open, mut at, mut clause) = (0, self.trail.len(), conflict);
        loop {
            self.rerank(clause);
            for k in 0..self.size(clause) {
                let lit = self.lit(clause, k);
                let var = lit / 2;
                // (a true literal here is the one that this clause implied)
                if read(&self.values, lit) == TRUE || read(&self.seen, var) || read(&self.level, var) == 0 {
                    continue;
                }
                put(&mut self.seen, var, true);
                marked.push(var);
                self.heap.bump(var);
                if read(&self.level, var) == top {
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
            clause = self.reason(lit / 2, costs, sums);
            used.push(lit / 2);
        }

        let mut kept = vec![learned[0]];
        for &lit in learned[1..].iter() {
            if read(&self.reason, lit / 2) == NONE || !self.is_implied(lit, &mut used, &mut marked, costs, sums) {
                kept.push(lit);
            }
        }
        for var in marked {
            put(&mut self.seen, var, false);
            put(&mut self.is_needed, var, false);
        }
        self.heap.decay();
        let mut id = NONE;
        if self.log.is_some() {
            used.sort_by(|a, b| read(&self.place, *a).cmp(&self.place[*b]));
            used.dedup();
            let mut from: Vec<usize> = used.iter().map(|it| read(&self.reason, *it)).collect();
            from.push(conflict);
            id = self.note_from(&kept, &from);
        }
        self.learn(kept, id);
    }

    /// Adds a clause of which only the first literal may be true, once it has gone back far enough.
    /// Gives its place, or `NONE` if it has just that literal.
    pub fn learn(&mut self, mut lits: Vec<Lit>, id: usize) -> usize {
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
            if read(&self.level, lits[k] / 2) > read(&self.level, lits[last] / 2) {
                last = k;
            }
        }
        lits.swap(1, last);
        self.undo(read(&self.level, lits[1] / 2));
        let (first, rank) = (lits[0], self.spread(&lits));
        let clause = self.attach(&lits, rank, id);
        self.set(first, clause);
        clause
    }

    /// Adds a clause that holds for a reason of its own. Its literals are false but for the first, which is open or
    /// false. Gives the clause if it is false.
    pub fn learn_here(&mut self, mut lits: Vec<Lit>, why: Why) -> Option<usize> {
        let id = self.note(&lits, why);
        if lits.is_empty() {
            // The last part of a proof can't be empty.
            self.note(&[], Why::Follows(vec![id]));
            self.is_closed = true;
            return None;
        }
        if lits.len() == 1 {
            self.learn(lits, id);
            return None;
        }
        // Watch those that were set last, so that going back opens them first.
        let is_false = self.values[lits[0]] == FALSE;
        for k in (if is_false { 0 } else { 1 })..2 {
            for i in k + 1..lits.len() {
                if self.level[lits[i] / 2] > self.level[lits[k] / 2] {
                    lits.swap(i, k);
                }
            }
        }
        let (first, rank) = (lits[0], self.spread(&lits));
        let clause = self.attach(&lits, rank, id);
        if is_false {
            return Some(clause);
        }
        self.set(first, clause);
        None
    }

    /// Forgets half of what was learned, every so many conflicts. Only level 0 may be open.
    pub fn forget(&mut self) {
        if self.is_due {
            // If one is false, then the next propagation finds that too.
            self.set_implied();
            if self.is_due {
                return;
            }
        }
        let is_full = self.conflicts >= self.until;
        if !is_full && self.wasted < 1_000_000 + self.clauses.len() / 2 {
            return;
        }
        let mut found: Vec<(u32, usize)> = Vec::new();
        let mut at = 0;
        while at < self.clauses.len() {
            let rank = self.clauses[at + 1];
            if is_full && rank > 2 && rank < PASSING_SUM {
                found.push((rank, at));
            }
            at += HEAD + self.size(at);
        }
        // The widest go first, and the oldest among those.
        found.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        for (_, clause) in found[..found.len() / 2].iter() {
            self.clauses[clause + 1] = PASSING;
        }
        if is_full {
            self.gap += 100;
            self.until = self.conflicts + self.gap;
        }

        // What is set by now needs no reason, and clauses that hold for good are of no use.
        for lit in self.trail.iter() {
            self.reason[*lit / 2] = NONE;
        }
        for it in self.watches.iter_mut() {
            it.clear();
        }
        let old = std::mem::take(&mut self.clauses);
        self.wasted = 0;
        self.learned = 0;
        let mut at = 0;
        while at < old.len() {
            let end = at + HEAD + old[at] as usize;
            let holds = old[at + HEAD..end].iter().any(|it| self.values[*it as usize] == TRUE);
            if old[at + 1] < PASSING_SUM && !holds {
                let clause = self.clauses.len();
                self.clauses.extend_from_slice(&old[at..end]);
                self.watch(clause);
                self.learned += (old[at + 1] != KEPT) as usize;
            }
            at = end;
        }
    }

    /// Never forgets this clause, for example since no answer may come twice.
    pub fn keep(&mut self, clause: usize) {
        if self.clauses[clause + 1] != KEPT {
            self.clauses[clause + 1] = KEPT;
            self.learned -= 1;
        }
    }

    /// A literal to decide on, or `None` if none is open.
    pub fn pick(&mut self) -> Option<Lit> {
        while let Some(var) = self.heap.pop() {
            if read(&self.values, 2 * var) == OPEN && !read(&self.is_fixed, var) {
                return Some(if read(&self.phase, var) { 2 * var } else { 2 * var + 1 });
            }
        }
        None
    }

    /// Puts back a variable that was picked and isn't decided after all.
    pub fn put_back(&mut self, var: usize) {
        self.heap.insert(var);
    }

    pub fn decide(&mut self, lit: Lit) {
        self.choices += 1;
        self.starts.push(self.trail.len());
        self.set(lit, NONE);
    }

    /// The literals that were decided, the last one first.
    pub fn decisions(&self) -> Vec<Lit> {
        self.starts.iter().rev().map(|it| self.trail[*it]).collect()
    }
}
