//! Conflict-driven clause learning, with two watched literals for each clause.
//!
//! All clauses are in one list of numbers. Each has its length, its rank and its place in the log, and then its literals.

use crate::costs::Costs;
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

#[derive(Clone, Copy)]
struct Watch {
    /// Where the clause is, twice, and plus one if it has just two literals.
    clause: u32,
    /// Another of its literals. If that is true, the clause needn't be read.
    other: u32,
}

pub struct Solver {
    clauses: Vec<u32>,
    /// How many numbers in `clauses` are of no more use.
    wasted: usize,
    /// For each literal, the clauses to look at when it becomes false.
    watches: Vec<Vec<Watch>>,
    values: Vec<Value>,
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
    max_learned: usize,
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
            max_learned: 4000,
            work: 0,
            is_closed: false,
            log: None,
            version: 0,
            assumed: 0,
            stamps: vec![0],
            stamp: 0,
        }
    }

    pub fn add_var(&mut self) -> usize {
        let var = self.level.len();
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.values.push(Value::Open);
        self.values.push(Value::Open);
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

    pub fn value(&self, lit: Lit) -> Value {
        self.values[lit]
    }

    /// The trail's literals from here on may be new since the last call.
    pub fn take_cut(&mut self) -> usize {
        std::mem::replace(&mut self.cut, usize::MAX)
    }

    pub fn is_at_root(&self) -> bool {
        self.starts.is_empty()
    }

    pub fn place(&self, lit: Lit) -> usize {
        self.place[lit / 2]
    }

    fn size(&self, clause: usize) -> usize {
        self.clauses[clause] as usize
    }

    fn lit(&self, clause: usize, k: usize) -> Lit {
        self.clauses[clause + HEAD + k] as usize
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
        let reason = self.reason[var];
        if reason >= SUMS && reason != NONE {
            let lit = if self.values[2 * var] == Value::True { 2 * var } else { 2 * var + 1 };
            self.reason[var] = if reason == COSTS {
                let lits = costs.explain(lit, self.place[var]);
                self.store_passing(&lits)
            } else {
                let lits = sums.explain(reason - SUMS, lit, self, self.place[var]);
                self.store_sum(&lits)
            };
        }
        self.reason[var]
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
                if self.level[lit / 2] == 0 && self.values[lit] == Value::False {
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
        if self.starts.is_empty() && reason != NONE && self.log.is_some() {
            let id = self.note_from(&[lit], &[reason]);
            if let Some(log) = &mut self.log {
                log.units[lit / 2] = id;
            }
        }
        self.place[lit / 2] = self.trail.len();
        self.values[lit] = Value::True;
        self.values[negate(lit)] = Value::False;
        self.level[lit / 2] = self.starts.len();
        self.reason[lit / 2] = reason;
        self.trail.push(lit);
    }

    /// Adds a clause of the problem. Only level 0 may be open.
    pub fn add(&mut self, lits: &[Lit], why: Why) {
        if self.is_closed {
            return;
        }
        let mut kept: Vec<Lit> = Vec::new();
        for &lit in lits.iter() {
            if self.values[lit] == Value::True || kept.contains(&negate(lit)) {
                return;
            }
            if self.values[lit] == Value::Open && !kept.contains(&lit) {
                kept.push(lit);
            }
        }
        let mut id = self.note(lits, why);
        if kept.len() < lits.len() {
            if let Some(log) = &mut self.log {
                let gone = lits.iter().filter(|it| self.values[**it] == Value::False);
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
        let (a, b) = (self.clauses[clause + HEAD], self.clauses[clause + HEAD + 1]);
        let it = 2 * clause as u32 + (self.clauses[clause] == 2) as u32;
        self.watches[a as usize].push(Watch { clause: it, other: b });
        self.watches[b as usize].push(Watch { clause: it, other: a });
    }

    /// How many levels these literals span. All levels of assumptions count as one.
    fn spread(&mut self, lits: &[Lit]) -> u32 {
        self.stamp += 1;
        let mut out = 0;
        for lit in lits.iter() {
            let level = self.level[*lit / 2].max(self.assumed);
            if self.stamps[level] != self.stamp {
                self.stamps[level] = self.stamp;
                out += 1;
            }
        }
        out.max(1)
    }

    /// Ranks a clause anew that was of use, if it is one that may be forgotten.
    fn rerank(&mut self, clause: usize) {
        let rank = self.clauses[clause + 1];
        if rank > 2 && rank < PASSING_SUM {
            let lits = self.lits(clause);
            self.clauses[clause + 1] = self.spread(&lits).min(rank);
        }
    }

    /// Gives a clause whose literals are all false, if there is one.
    pub fn propagate(&mut self) -> Option<usize> {
        while self.next < self.trail.len() {
            let lit = negate(self.trail[self.next]);
            self.next += 1;
            let mut watches = std::mem::take(&mut self.watches[lit]);
            self.work += watches.len() + 1;
            let mut from = 0;
            let mut to;
            let mut conflict = None;
            // Until one moves away, each stays where it is.
            while from < watches.len() && self.values[watches[from].other as usize] == Value::True {
                from += 1;
            }
            to = from;
            while from < watches.len() {
                let watch = watches[from];
                from += 1;
                if self.values[watch.other as usize] == Value::True {
                    watches[to] = watch;
                    to += 1;
                    continue;
                }
                let clause = (watch.clause >> 1) as usize;
                let mut first = watch.other as usize;
                if watch.clause & 1 == 0 {
                    let size = self.clauses[clause] as usize;
                    let lits = &mut self.clauses[clause + HEAD..clause + HEAD + size];
                    if lits[0] as usize == lit {
                        lits.swap(0, 1);
                    }
                    first = lits[0] as usize;
                    if self.values[first] == Value::True {
                        watches[to] = Watch { clause: watch.clause, other: first as u32 };
                        to += 1;
                        continue;
                    }
                    let mut moved = false;
                    for k in 2..lits.len() {
                        if self.values[lits[k] as usize] != Value::False {
                            lits.swap(1, k);
                            let now = lits[1] as usize;
                            self.watches[now].push(Watch { clause: watch.clause, other: first as u32 });
                            moved = true;
                            break;
                        }
                    }
                    if moved {
                        continue;
                    }
                }
                watches[to] = Watch { clause: watch.clause, other: first as u32 };
                to += 1;
                if self.values[first] == Value::False {
                    conflict = Some(clause);
                    while from < watches.len() {
                        watches[to] = watches[from];
                        to += 1;
                        from += 1;
                    }
                } else {
                    self.set(first, clause);
                }
            }
            watches.truncate(to);
            self.watches[lit] = watches;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    pub fn undo(&mut self, depth: usize) {
        if self.starts.len() <= depth {
            return;
        }
        let start = self.starts[depth];
        while self.trail.len() > start {
            if let Some(lit) = self.trail.pop() {
                self.values[lit] = Value::Open;
                self.values[negate(lit)] = Value::Open;
                self.phase[lit / 2] = lit % 2 == 0;
                self.reason[lit / 2] = NONE;
                if !self.is_fixed[lit / 2] {
                    self.heap.insert(lit / 2);
                }
            }
        }
        self.starts.truncate(depth);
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
                if !self.seen[var] {
                    self.seen[var] = true;
                    known.push(var);
                }
                continue;
            }
            let last = path.len() - 1;
            path[last].1 += 1;
            let other = self.lit(reason, k) / 2;
            if other == var || self.level[other] == 0 || self.seen[other] {
                continue;
            }
            if self.is_needed[other] {
                break;
            }
            path.push((other, 0));
        }
        for (var, _) in path.iter() {
            if !self.is_needed[*var] {
                self.is_needed[*var] = true;
                known.push(*var);
            }
        }
        path.is_empty()
    }

    /// Learns from a clause that is false, goes back, and sets what follows.
    pub fn resolve(&mut self, conflict: usize, costs: &Costs, sums: &Sums) {
        // A clause of a loop may be false at an earlier level than this one.
        let top = (0..self.size(conflict)).map(|k| self.level[self.lit(conflict, k) / 2]).max().unwrap_or(0);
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
                if self.values[lit] == Value::True || self.seen[var] || self.level[var] == 0 {
                    continue;
                }
                self.seen[var] = true;
                marked.push(var);
                self.heap.bump(var);
                if self.level[var] == top {
                    open += 1;
                } else {
                    learned.push(lit);
                }
            }
            loop {
                at -= 1;
                if self.seen[self.trail[at] / 2] {
                    break;
                }
            }
            let lit = self.trail[at];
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
            if self.reason[lit / 2] == NONE || !self.is_implied(lit, &mut used, &mut marked, costs, sums) {
                kept.push(lit);
            }
        }
        for var in marked {
            self.seen[var] = false;
            self.is_needed[var] = false;
        }
        self.heap.decay();
        let mut id = NONE;
        if self.log.is_some() {
            used.sort_by(|a, b| self.place[*a].cmp(&self.place[*b]));
            used.dedup();
            let mut from: Vec<usize> = used.iter().map(|it| self.reason[*it]).collect();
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
            match self.values[lits[0]] {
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
            if self.level[lits[k] / 2] > self.level[lits[last] / 2] {
                last = k;
            }
        }
        lits.swap(1, last);
        self.undo(self.level[lits[1] / 2]);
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
        let is_false = self.values[lits[0]] == Value::False;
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

    /// Forgets half of what was learned, once there is too much of it. Only level 0 may be open.
    pub fn forget(&mut self) {
        let is_full = self.learned >= self.max_learned;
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
            self.max_learned += self.max_learned / 10;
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
            let holds = old[at + HEAD..end].iter().any(|it| self.values[*it as usize] == Value::True);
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

    /// Sets an open variable, or gives `false` if there is none.
    pub fn decide(&mut self) -> bool {
        while let Some(var) = self.heap.pop() {
            if self.values[2 * var] == Value::Open && !self.is_fixed[var] {
                self.starts.push(self.trail.len());
                self.set(if self.phase[var] { 2 * var } else { 2 * var + 1 }, NONE);
                return true;
            }
        }
        false
    }

    /// The literals that were decided, the last one first.
    pub fn decisions(&self) -> Vec<Lit> {
        self.starts.iter().rev().map(|it| self.trail[*it]).collect()
    }
}
