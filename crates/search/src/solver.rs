//! Conflict-driven clause learning, with two watched literals for each clause.
//!
//! All clauses are in one list of numbers. Each has its length, its rank and its place in the log, and then its literals.

mod clauses;
mod conflicts;

use crate::costs::Costs;
use crate::fast::{next, of, put, read, set_small, small};
use crate::heap::Heap;
use crate::proof::Log;
use crate::sums::{Sums, Then};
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

/// How many conflicts there are before it forgets for the first time, and how many if answers have costs. Then most of what
/// it learns is soon of no use, and looking at it takes longer than all else.
const GAP: usize = 2000;
const GAP_WITH_COSTS: usize = 500;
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

// The inner loops are functions of their own, which have enough registers for all of their variables.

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
    /// How often the clauses have changed their places.
    pub moves: usize,
    /// How many numbers in `clauses` are of no more use.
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
    /// These are only kept so that their memory is used again: for `resolve`, for `is_implied`, and for `reason`.
    found: Vec<Lit>,
    /// How many levels the last clause in `found` depended on.
    rank: usize,
    marked: Vec<usize>,
    used: Vec<usize>,
    path: Vec<(usize, usize, usize)>,
    why: Vec<Lit>,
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
    /// How many conflicts there are before it forgets again, how many come between, and how many did at first.
    until: usize,
    gap: usize,
    first_gap: usize,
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
            why: Vec::new(),
            trail: Vec::new(),
            place: Vec::new(),
            starts: Vec::new(),
            next: 0,
            cut: 0,
            heap: Heap::new(),
            is_fixed: Vec::new(),
            until: GAP,
            gap: GAP,
            first_gap: GAP,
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

    /// Counts choices and conflicts from 0 again.
    pub fn recount(&mut self) {
        self.until = self.until.saturating_sub(self.conflicts);
        self.conflicts = 0;
        self.choices = 0;
    }

    /// Suits what it keeps to whether answers have costs.
    pub fn suit(&mut self, has_costs: bool) {
        self.goes_by_use = !has_costs;
        self.first_gap = if has_costs { GAP_WITH_COSTS } else { GAP };
        (self.until, self.gap) = (self.first_gap, self.first_gap);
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
            let mut lits = Vec::new();
            costs.explain(lit, self.trail.len(), &mut lits);
            let clause = self.store_passing(&lits);
            self.set(lit, clause);
        } else {
            self.set(lit, COSTS);
        }
    }

    /// Sets a literal because of what a sum would come to otherwise.
    pub fn set_for_sum(&mut self, lit: Lit, sum: usize, sums: &Sums, then: Then) {
        if self.is_at_root() {
            let mut lits = Vec::new();
            sums.explain(sum, lit, self, then, &mut lits);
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
