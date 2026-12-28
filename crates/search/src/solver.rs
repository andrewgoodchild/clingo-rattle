//! Conflict-driven clause learning, with two watched literals for each clause.
//!
//! All clauses are in one list of numbers. Each has its length, its rank and its place in the log, and then its literals.

use crate::Counters;
use crate::costs::Costs;
use crate::fast::{next, of, put, read, set_small, small};
use crate::heap::Heap;
use crate::proof::{Log, Why};
use crate::sums::Sums;
use crate::tallies::Tallies;

/// Twice a variable, plus one if it is negated.
pub type Lit = usize;

pub const NONE: usize = usize::MAX;

/// The reason of a literal that `Costs` can explain, if anyone asks.
const COSTS: usize = usize::MAX - 1;
/// From here on up to `COSTS`, a sum's number is added, and `Sums` can explain it.
const SUMS: usize = 1 << (usize::BITS - 2);
/// The same for `Tallies`, up to `SUMS`, and for `Cards`, up to `TALLIES`.
const TALLIES: usize = 3 << (usize::BITS - 4);
const CARDS: usize = 1 << (usize::BITS - 3);

/// How many numbers come before a clause's literals: how many there are, its rank with how often it was of use lately, and
/// its number in the proof. Without a proof, the last is where the search for a literal to watch goes on.
const HEAD: usize = 3;
/// So many bits of the second number are for the rank.
const RANK_BITS: u32 = 8;
const MOST_RANK: u32 = (1 << RANK_BITS) - 1;
const MOST_USES: u32 = 1 << 20;
const NO_ID: u32 = u32::MAX;
/// The rank of a clause that is never forgotten. For others it is how many levels it spans, at least 1.
const KEPT: u32 = 0;
/// The rank that a clause of another solver starts with, so that it is forgotten unless it is of use.
const FOREIGN: u32 = 3;
/// Learned clauses are shared if they have at most this rank, and no more literals than that.
const SHARED_RANK: u32 = 6;

/// How many conflicts there are before it forgets for the first time.
const GAP: usize = 2000;
const SHARED_SIZE: usize = 100;
/// Maximum foreign clauses imported per solver before the next forget.
const FOREIGN_BUDGET: usize = 2048;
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

// The compiler keeps only a few variables in registers, so the inner loops are functions of their own.

/// Goes past the clauses that hold because of the literal that is noted with them, and moves each this far to the front.
/// It gives the place of the first other one.
#[inline(never)]
fn pass(watches: &mut [Watch], values: &[u8], mut from: usize, gap: usize) -> usize {
    while let Some(it) = watches.get(from) {
        let watch = *it;
        match values.get(watch.other as usize) {
            Some(&TRUE) => {}
            _ => break,
        }
        put(watches, from.wrapping_sub(gap), watch);
        from = next(from);
    }
    from
}

/// The same without moving any.
#[inline(never)]
fn settled(watches: &[Watch], values: &[u8], mut from: usize) -> usize {
    while let Some(it) = watches.get(from) {
        match values.get(it.other as usize) {
            Some(&TRUE) => from = next(from),
            _ => break,
        }
    }
    from
}

/// Finds another literal to watch in place of this one, which is false. It gives the first literal, which is watched too, in
/// the upper half, and the new one in the lower half: this one again if there is none, or the first one if that is true.
/// `clause` is all of it with its head. If `is_noted`, that says where the last search ended, and this one starts there,
/// since what comes before was false then and often still is.
#[inline(never)]
fn rewatch(clause: &mut [u32], values: &[u8], lit: u32, is_noted: bool) -> u64 {
    let mut first = read(clause, HEAD);
    if first == lit {
        first = read(clause, HEAD + 1);
        put(clause, HEAD, first);
        put(clause, HEAD + 1, lit);
    }
    let both = (first as u64) << 32;
    if read(values, first as usize) == TRUE {
        return both | first as u64;
    }
    let start = if is_noted { read(clause, 2) as usize } else { HEAD + 2 };
    let mut k = start;
    let mut found = NONE;
    while let Some(it) = clause.get(k) {
        if read(values, *it as usize) != FALSE {
            found = k;
            break;
        }
        k = next(k);
    }
    if found == NONE {
        k = HEAD + 2;
        while k < start {
            if read(values, read(clause, k) as usize) != FALSE {
                found = k;
                break;
            }
            k = next(k);
        }
        if found == NONE {
            return both | lit as u64;
        }
    }
    let now = read(clause, found);
    put(clause, HEAD + 1, now);
    put(clause, found, lit);
    if is_noted {
        put(clause, 2, found as u32);
    }
    both | now as u64
}

#[derive(Clone)]
pub struct Solver {
    clauses: Vec<u32>,
    /// How many numbers in `clauses` are of no more use.
    /// How often the clauses have changed their places.
    pub moves: usize,
    wasted: usize,
    /// For each literal, the clauses to look at when it becomes false.
    watches: Vec<Vec<Watch>>,
    /// For each literal, `TRUE`, `FALSE` or `OPEN`.
    values: Vec<u8>,
    level: Vec<u32>,
    reason: Vec<usize>,
    phase: Vec<bool>,
    seen: Vec<bool>,
    /// While a clause is made shorter, the variables that can't be left out.
    is_needed: Vec<bool>,
    /// These are only kept so that their memory is used again: for `resolve`, and for `is_implied`.
    found: Vec<Lit>,
    /// How many levels the last clause in `found` depended on.
    rank: usize,
    marked: Vec<usize>,
    used: Vec<usize>,
    path: Vec<(usize, usize, usize)>,
    pub trail: Vec<Lit>,
    /// Where each variable is in the trail.
    place: Vec<u32>,
    /// Where each level starts in the trail.
    starts: Vec<usize>,
    next: usize,
    /// The shortest that the trail has been since `take_cut`.
    cut: usize,
    heap: Heap,
    /// The variables that are never decided, since others fix them.
    is_fixed: Vec<bool>,
    /// How many conflicts there are before it forgets again, and how many come between.
    until: usize,
    gap: usize,
    /// How often it has forgotten since the gap was as short as at first, and after how many times that is so again.
    times: usize,
    cycle: usize,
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
    stamps: Vec<u32>,
    stamp: u32,
    /// Literals that follow from a clause at an earlier level than the one where they were set: that level, the literal and
    /// the clause.
    implied: Vec<(usize, Lit, usize)>,
    /// Some of these may have to be set again.
    is_due: bool,
    pub conflicts: usize,
    pub choices: usize,
    /// For other solvers of the same problem: whether there are any, what was learned for them, and how much of the trail
    /// they know.
    is_sharing: bool,
    outbox: Vec<Vec<Lit>>,
    /// Hashes of recently imported foreign clauses, for deduplication and import budgeting.
    foreign_seen: std::collections::HashSet<u64>,
    foreign_taken: usize,
    /// Whether clauses are kept if they are often of use, and not if they span few levels. Then the search for a literal to
    /// watch goes on where the last one ended too. Both help most without costs, and with costs neither does.
    pub goes_by_use: bool,
    given: usize,
}

/// Whether the thread with this number tries the other sign of each variable first.
pub fn is_flipped(number: usize) -> bool {
    number % 4 == 2
}

impl Solver {
    pub fn new() -> Solver {
        Solver {
            clauses: Vec::new(),
            moves: 0,
            wasted: 0,
            watches: Vec::new(),
            values: Vec::new(),
            level: Vec::new(),
            reason: Vec::new(),
            phase: Vec::new(),
            seen: Vec::new(),
            is_needed: Vec::new(),
            found: Vec::new(),
            rank: 0,
            marked: Vec::new(),
            used: Vec::new(),
            path: Vec::new(),
            trail: Vec::new(),
            place: Vec::new(),
            starts: Vec::new(),
            next: 0,
            cut: 0,
            heap: Heap::new(),
            is_fixed: Vec::new(),
            until: GAP,
            gap: GAP,
            times: 0,
            cycle: 20,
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
            is_sharing: false,
            outbox: Vec::new(),
            foreign_seen: std::collections::HashSet::new(),
            foreign_taken: 0,
            goes_by_use: false,
            given: 0,
        }
    }

    fn next_stamp(&mut self) -> usize {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamps.fill(0);
            self.stamp = 1;
        }
        self.stamp as usize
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
        small(&self.level, lit / 2)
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
        let rank = |it: &Lit| if self.values[*it] == FALSE { small(&self.level, *it / 2) } else { NONE };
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

    /// Adds a clause that another solver has learned from the same problem. Only level 0 may be open.
    pub fn take_in(&mut self, lits: &[Lit]) {
        if self.is_closed || lits.iter().any(|it| self.values[*it] == TRUE) {
            return;
        }
        let mut left: Vec<Lit> = lits.iter().copied().filter(|it| self.values[*it] == OPEN).collect();
        match left.len() {
            0 => self.is_closed = true,
            1 => self.set_unit(left[0], NONE),
            _ => {
                if self.foreign_taken >= FOREIGN_BUDGET {
                    return;
                }
                left.sort_unstable();
                let mut h: u64 = 0x51_7C_C1_B7;
                for &lit in left.iter() {
                    h = (h.rotate_left(23) ^ lit as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                }
                if !self.foreign_seen.insert(h) {
                    return;
                }
                self.foreign_taken += 1;
                self.attach(&left, FOREIGN, NONE);
            }
        }
    }

    /// The short clauses that it has learned since the last call and that are only about the first variables, with all that
    /// holds for good. Only level 0 may be open.
    pub fn give_out(&mut self, vars: usize) -> Vec<Vec<Lit>> {
        let mut out: Vec<Vec<Lit>> = self.trail[self.given.min(self.trail.len())..].iter().filter(|it| **it < 2 * vars).map(|it| vec![*it]).collect();
        self.given = self.trail.len();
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

    /// Counts choices and conflicts from 0 again.
    pub fn recount(&mut self) {
        self.until = self.until.saturating_sub(self.conflicts);
        self.conflicts = 0;
        self.choices = 0;
    }

    /// Makes this solver go about it in a way of its own.
    pub fn vary(&mut self, number: usize) {
        self.heap.vary(number);
        if is_flipped(number) {
            for it in self.phase.iter_mut() {
                *it = !*it;
            }
        }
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
        small(&self.place, lit / 2)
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

    /// The clause that a variable was set for, or `NONE`.
    fn reason(&mut self, var: usize, counters: &Counters) -> usize {
        let reason = read(&self.reason, var);
        if reason >= CARDS && reason != NONE {
            let lit = if read(&self.values, 2 * var) == TRUE { 2 * var } else { 2 * var + 1 };
            self.reason[var] = if reason == COSTS {
                self.work += counters.costs.size();
                let lits = counters.costs.explain(lit, small(&self.place, var));
                self.store_passing(&lits)
            } else if reason >= SUMS {
                let lits = counters.sums.explain(reason - SUMS, lit, self, small(&self.place, var));
                self.store_sum(&lits)
            } else if reason >= TALLIES {
                self.work += counters.tallies.size(reason - TALLIES);
                let lits = counters.tallies.explain(reason - TALLIES, lit, self, small(&self.place, var));
                self.store_tally(&lits)
            } else {
                let lits = counters.cards.explain(reason - CARDS, lit, self, small(&self.place, var));
                self.store_passing(&lits)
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
    pub fn note_answer(&mut self, answer: &[Lit], which: usize, clause: &[Lit], counters: &Counters) -> usize {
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
    pub fn core(&mut self, lit: Lit, counters: &Counters) -> (Vec<Lit>, usize) {
        self.seen[lit / 2] = true;
        let mut from = Vec::new();
        let decided = self.trace(&mut from, counters);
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

    /// Sets a literal because of how many of a group's are true.
    pub fn set_for_tally(&mut self, lit: Lit, group: usize, tallies: &Tallies) {
        if self.is_at_root() {
            let lits = tallies.explain(group, lit, self, self.trail.len());
            let clause = self.store_tally(&lits);
            self.set(lit, clause);
        } else {
            self.set(lit, TALLIES + group);
        }
    }

    /// Sets a literal since enough others of a card are true.
    pub fn set_for_card(&mut self, lit: Lit, card: usize) {
        self.set(lit, if self.is_at_root() { NONE } else { CARDS + card });
    }

    /// Sets a literal for good, which is all that this clause has.
    pub fn set_unit(&mut self, lit: Lit, id: usize) {
        self.set(lit, NONE);
        if let Some(log) = &mut self.log {
            log.units[lit / 2] = id;
        }
    }

    pub fn set(&mut self, lit: Lit, reason: usize) {
        set_small(&mut self.place, lit / 2, self.trail.len());
        put(&mut self.values, lit, TRUE);
        put(&mut self.values, negate(lit), FALSE);
        set_small(&mut self.level, lit / 2, self.starts.len());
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
        let clause = self.store(lits, rank.min(MOST_RANK), id);
        self.watch(clause);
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
    fn rerank(&mut self, clause: usize) {
        let both = read(&self.clauses, clause + 1);
        let (rank, uses) = (both & MOST_RANK, both >> RANK_BITS);
        if rank > 2 && both < PASSING_SUM {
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
    fn visit(&mut self, lit: Lit) -> usize {
        let mut watches = std::mem::take(&mut self.watches[lit]);
        self.work += watches.len() + 1;
        let (mut from, mut gap) = (0, 0);
        let mut conflict = NONE;
        let is_noted = self.goes_by_use && self.log.is_none();
        loop {
            from = if gap == 0 { settled(&watches, &self.values, from) } else { pass(&mut watches, &self.values, from, gap) };
            if from >= watches.len() {
                break;
            }
            let watch = read(&watches, from);
            let clause = (watch.clause >> 1) as usize;
            let mut first = watch.other;
            if watch.clause & 1 == 0 {
                let end = clause.wrapping_add(HEAD).wrapping_add(read(&self.clauses, clause) as usize);
                let Some(all) = self.clauses.get_mut(clause..end) else { break };
                let found = rewatch(all, &self.values, lit as u32, is_noted);
                first = (found >> 32) as u32;
                let now = found as u32;
                if now != lit as u32 {
                    let place = if now == first { from.wrapping_sub(gap) } else { NONE };
                    let watch = Watch { clause: watch.clause, other: first };
                    if place == NONE {
                        of(&mut self.watches, now as usize).push(watch);
                        gap = next(gap);
                    } else {
                        put(&mut watches, place, watch);
                    }
                    from = next(from);
                    continue;
                }
            }
            put(&mut watches, from.wrapping_sub(gap), Watch { clause: watch.clause, other: first });
            from = next(from);
            if read(&self.values, first as usize) == FALSE {
                conflict = clause;
                break;
            }
            self.imply(first as usize, clause);
        }
        if gap > 0 {
            while from < watches.len() {
                let watch = read(&watches, from);
                put(&mut watches, from.wrapping_sub(gap), watch);
                from = next(from);
            }
            watches.truncate(from - gap);
        }
        self.watches[lit] = watches;
        conflict
    }

    /// Sets an open literal, without a word to the log.
    #[inline(never)]
    fn imply(&mut self, lit: Lit, reason: usize) {
        let var = lit >> 1;
        set_small(&mut self.place, var, self.trail.len());
        put(&mut self.values, lit, TRUE);
        put(&mut self.values, lit ^ 1, FALSE);
        set_small(&mut self.level, var, self.starts.len());
        put(&mut self.reason, var, reason);
        self.trail.push(lit);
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
    pub fn resolve(&mut self, conflict: usize, counters: &Counters) {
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
            for k in 0..size {
                let lit = self.lit(clause, k);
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

    /// Whether it is time to forget something.
    pub fn is_full(&self) -> bool {
        self.conflicts >= self.until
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
        let is_full = self.is_full();
        if !is_full && self.wasted < 1_000_000 + self.clauses.len() / 2 {
            return;
        }
        let mut found: Vec<((u32, u32), usize)> = Vec::new();
        let mut at = 0;
        while at < self.clauses.len() {
            let both = self.clauses[at + 1];
            let (rank, uses) = (both & MOST_RANK, both >> RANK_BITS);
            if is_full && rank > 2 && both < PASSING_SUM {
                found.push(((if self.goes_by_use { uses } else { 0 }, MOST_RANK - rank), at));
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
            self.gap += 100;
            self.times += 1;
            if self.times == self.cycle {
                self.gap = GAP;
                self.times = 0;
                self.cycle += self.cycle / 2;
            }
            self.until = self.conflicts + self.gap;
        }

        // What is set by now needs no reason, and clauses that hold for good are of no use.
        for lit in self.trail.iter() {
            self.reason[*lit / 2] = NONE;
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
        while read_at < total {
            let len = HEAD + self.clauses[read_at] as usize;
            let end = read_at + len;
            let holds = self.clauses[read_at + HEAD..end].iter().any(|it| self.values[*it as usize] == TRUE);
            if self.clauses[read_at + 1] < PASSING_SUM && !holds {
                if write_at != read_at {
                    self.clauses.copy_within(read_at..end, write_at);
                }
                self.watch(write_at);
                write_at += len;
            }
            read_at = end;
        }
        self.clauses.truncate(write_at);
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
