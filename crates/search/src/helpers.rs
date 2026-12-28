//! Lets other code take part in the search: it is told which literals become true, and may add clauses at any time.
//! `#edge` works like this too, and so do weight constraints that such code asks for.

use crate::solver::{Lit, NONE, Solver, Value, negate};

/// When a helper is asked to check an assignment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Checks {
    pub at_fixpoint: bool,
    pub at_total: bool,
}

/// While a search has a helper of others, only one thread works on it.
pub trait Helper: Send {
    /// Before the search starts. It may ask for literals to watch.
    fn init(&mut self, view: &mut View);

    /// These watched literals became true, in this order.
    fn propagate(&mut self, view: &mut View, changes: &[Lit]);

    /// The level's assignments are gone, of which it was told these.
    fn undo(&mut self, view: &mut View, changes: &[Lit]);

    fn check(&mut self, view: &mut View);

    fn checks(&self) -> Checks;

    /// A literal to decide on, or this one, which the search would take.
    fn decide(&mut self, _view: &mut View, usual: Lit) -> Lit {
        usual
    }

    /// Whether `decide` does anything.
    fn decides(&self) -> bool {
        false
    }

    /// Another one like it, for a search that goes on from the same point. Only those that are built in have to have one.
    fn copy(&self) -> Option<Box<dyn Helper>> {
        None
    }

    /// Whether `undo` is called after `check` too, even without changes.
    fn undoes_checks(&self) -> bool {
        false
    }

    /// What it wants of the search after all: `Some` if it can't go on.
    fn failure(&self) -> bool {
        false
    }
}

/// What a helper sees and does.
pub struct View<'a> {
    pub solver: &'a mut Solver,
    watches: &'a mut Vec<bool>,
    /// A clause that is false.
    pub conflict: Option<usize>,
    pub level: usize,
    pub is_init: bool,
    /// What literals cost, as a helper asks for before the search: a literal, a weight and a priority.
    pub costs: Vec<(Lit, i64, i64)>,
    /// Weight constraints that it asks for.
    pub linear: Vec<Linear>,
    /// Literals that it added.
    pub added: usize,
}

impl<'a> View<'a> {
    pub fn watch(&mut self, lit: Lit, is_on: bool) {
        while self.watches.len() <= lit {
            self.watches.push(false);
        }
        self.watches[lit] = is_on;
    }

    pub fn watches(&self, lit: Lit) -> bool {
        self.watches.get(lit).copied().unwrap_or(false)
    }

    /// Whether the helper may go on.
    pub fn add_clause(&mut self, lits: &[Lit], is_kept: bool) -> bool {
        if self.has_conflict() {
            return false;
        }
        self.conflict = self.solver.add_anywhere(lits, is_kept);
        !self.has_conflict()
    }

    /// Propagates clauses. It gives `false` if one is false.
    pub fn propagate(&mut self) -> bool {
        if !self.has_conflict() {
            self.conflict = self.solver.propagate();
        }
        !self.has_conflict()
    }

    pub fn has_conflict(&self) -> bool {
        self.conflict.is_some() || self.solver.is_closed
    }

    pub fn add_literal(&mut self, is_free: bool) -> Lit {
        self.added += 1;
        2 * if is_free { self.solver.add_var() } else { self.solver.add_fixed() }
    }
}

/// A helper, and what it was told.
#[derive(Clone)]
pub struct Helped {
    pub helper: Box<dyn Helper>,
    watches: Vec<bool>,
    /// How much of the trail it has seen.
    seen: usize,
    /// For each level at which it was told something, its number, where it starts, and the literals.
    told: Vec<(usize, usize, Vec<Lit>)>,
    /// How long the trail was at the last check.
    checked: usize,
    /// It is made anew for each search.
    pub is_built_in: bool,
}

impl Clone for Box<dyn Helper> {
    fn clone(&self) -> Box<dyn Helper> {
        match self.copy() {
            Some(it) => it,
            None => panic!("only what is built in is copied"),
        }
    }
}

impl Helped {
    pub fn new(helper: Box<dyn Helper>, is_built_in: bool) -> Helped {
        Helped { helper, watches: Vec::new(), seen: 0, told: Vec::new(), checked: NONE, is_built_in }
    }

    fn view<'a>(solver: &'a mut Solver, watches: &'a mut Vec<bool>) -> View<'a> {
        let level = solver.depth();
        View { solver, watches, conflict: None, level, is_init: false, costs: Vec::new(), linear: Vec::new(), added: 0 }
    }

    /// Starts it, and gives what it asks for: costs and weight constraints.
    pub fn init(&mut self, solver: &mut Solver) -> (Vec<(Lit, i64, i64)>, Vec<Linear>) {
        let mut view = Helped::view(solver, &mut self.watches);
        view.is_init = true;
        self.helper.init(&mut view);
        if view.conflict.is_some() {
            view.solver.is_closed = true;
        }
        let (costs, linear) = (std::mem::take(&mut view.costs), std::mem::take(&mut view.linear));
        self.seen = 0;
        (costs, linear)
    }

    /// The trail has been cut to this length.
    pub fn went_back(&mut self, solver: &mut Solver, cut: usize) {
        while let Some((level, start, changes)) = self.told.pop() {
            if start < cut {
                self.told.push((level, start, changes));
                break;
            }
            let mut view = Helped::view(solver, &mut self.watches);
            view.level = level;
            self.helper.undo(&mut view, &changes);
        }
        self.seen = self.seen.min(cut);
        if cut < NONE {
            self.checked = NONE;
        }
    }

    fn tell(&mut self, solver: &Solver, lits: &[Lit]) {
        let level = solver.depth();
        if level == 0 {
            return;
        }
        match self.told.last_mut() {
            Some(last) if last.0 == level => last.2.extend_from_slice(lits),
            _ => self.told.push((level, solver.start(level), lits.to_vec())),
        }
    }

    /// Tells it what is new. It gives a clause that is false, if there is one now.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<usize> {
        let mut changes = Vec::new();
        while self.seen < solver.trail.len() {
            let lit = solver.trail[self.seen];
            self.seen += 1;
            if self.watches.get(lit).copied().unwrap_or(false) {
                changes.push(lit);
            }
        }
        let length = solver.trail.len();
        if !changes.is_empty() {
            self.tell(solver, &changes);
            let mut view = Helped::view(solver, &mut self.watches);
            self.helper.propagate(&mut view, &changes);
            if view.conflict.is_some() {
                return view.conflict;
            }
        }
        if self.helper.checks().at_fixpoint && !solver.is_closed && solver.trail.len() == length && self.checked != length {
            return self.check(solver);
        }
        None
    }

    pub fn check(&mut self, solver: &mut Solver) -> Option<usize> {
        self.checked = solver.trail.len();
        if self.helper.undoes_checks() {
            self.tell(solver, &[]);
        }
        let mut view = Helped::view(solver, &mut self.watches);
        self.helper.check(&mut view);
        view.conflict
    }

    pub fn decide(&mut self, solver: &mut Solver, usual: Lit) -> Lit {
        let mut view = Helped::view(solver, &mut self.watches);
        self.helper.decide(&mut view, usual)
    }
}

/// An edge is there if its literal is true. There may be no cycle.
#[derive(Clone)]
pub struct Acyclic {
    /// From, to, and the literal.
    pub edges: Vec<(usize, usize, Lit)>,
    /// For each node, the edges that start there.
    pub from: Vec<Vec<usize>>,
}

impl Acyclic {
    pub fn new(edges: Vec<(usize, usize, Lit)>) -> Acyclic {
        let count = edges.iter().map(|it| it.0.max(it.1) + 1).max().unwrap_or(0);
        let mut from = vec![Vec::new(); count];
        for (i, it) in edges.iter().enumerate() {
            from[it.0].push(i);
        }
        Acyclic { edges, from }
    }

    /// The edges of a cycle through this one, if all are there.
    fn cycle(&self, edge: usize, holds: &dyn Fn(Lit) -> bool) -> Option<Vec<usize>> {
        let (start, goal, _) = self.edges[edge];
        // The edge that each node was reached by.
        let mut by = vec![NONE; self.from.len()];
        let mut work = vec![goal];
        while let Some(node) = work.pop() {
            if node == start {
                let mut out = vec![edge];
                let mut at = node;
                while at != goal {
                    out.push(by[at]);
                    at = self.edges[by[at]].0;
                }
                return Some(out);
            }
            for &it in self.from[node].iter() {
                let to = self.edges[it].1;
                if by[to] == NONE && to != goal && holds(self.edges[it].2) {
                    by[to] = it;
                    work.push(to);
                }
            }
        }
        None
    }

    /// Whether these literals give no cycle.
    pub fn holds(&self, holds: &dyn Fn(Lit) -> bool) -> bool {
        (0..self.edges.len()).all(|it| !holds(self.edges[it].2) || self.cycle(it, holds).is_none())
    }
}

impl Helper for Acyclic {
    fn copy(&self) -> Option<Box<dyn Helper>> {
        Some(Box::new(self.clone()))
    }

    fn init(&mut self, view: &mut View) {
        for i in 0..self.edges.len() {
            view.watch(self.edges[i].2, true);
        }
        let known = (0..self.edges.len()).filter(|it| view.solver.value(self.edges[*it].2) == Value::True).map(|it| self.edges[it].2);
        let known: Vec<Lit> = known.collect();
        self.propagate(view, &known);
    }

    fn propagate(&mut self, view: &mut View, changes: &[Lit]) {
        for i in 0..self.edges.len() {
            if !changes.contains(&self.edges[i].2) {
                continue;
            }
            let found = {
                let solver = &*view.solver;
                self.cycle(i, &|it| solver.value(it) == Value::True)
            };
            if let Some(all) = found {
                let clause: Vec<Lit> = all.iter().map(|it| negate(self.edges[*it].2)).collect();
                if !view.add_clause(&clause, false) {
                    return;
                }
            }
        }
    }

    fn undo(&mut self, _view: &mut View, _changes: &[Lit]) {}

    fn check(&mut self, _view: &mut View) {}

    fn checks(&self) -> Checks {
        Checks { at_fixpoint: false, at_total: false }
    }
}

/// `lit` holds exactly if the weights of the true literals come to at least the bound, or only one way round.
#[derive(Clone)]
pub struct Linear {
    pub lit: Lit,
    /// All weights are above 0.
    pub items: Vec<(Lit, i64)>,
    pub bound: i64,
    /// If `lit` is true, then the sum is enough.
    pub is_left: bool,
    /// If the sum is enough, then `lit` is true.
    pub is_right: bool,
}

impl Linear {
    pub fn new(lit: Lit, given: &[(Lit, i64)], mut bound: i64, is_left: bool, is_right: bool) -> Linear {
        let mut items = Vec::new();
        for &(lit, weight) in given.iter() {
            if weight > 0 {
                items.push((lit, weight));
            } else if weight < 0 {
                items.push((negate(lit), -weight));
                bound -= weight;
            }
        }
        Linear { lit, items, bound, is_left, is_right }
    }
}

impl Helper for Linear {
    fn copy(&self) -> Option<Box<dyn Helper>> {
        Some(Box::new(self.clone()))
    }

    fn init(&mut self, view: &mut View) {
        for i in 0..self.items.len() {
            view.watch(self.items[i].0, true);
            view.watch(negate(self.items[i].0), true);
        }
        view.watch(self.lit, true);
        view.watch(negate(self.lit), true);
        self.propagate(view, &[]);
    }

    fn propagate(&mut self, view: &mut View, _changes: &[Lit]) {
        // What is true for sure, and what may be.
        let (mut low, mut high) = (0i64, 0i64);
        for (lit, weight) in self.items.iter() {
            match view.solver.value(*lit) {
                Value::True => {
                    low += *weight;
                    high += *weight;
                }
                Value::Open => high += *weight,
                Value::False => {}
            }
        }
        let value = view.solver.value(self.lit);
        let need_trues = (self.is_right && low >= self.bound && value != Value::True)
            || (self.is_right && value == Value::False);
        let need_falses = (self.is_left && high < self.bound && value != Value::False)
            || (self.is_left && value == Value::True);
        if !need_trues && !need_falses {
            return;
        }
        let mut trues = Vec::new();
        let mut falses = Vec::new();
        if self.is_right && low >= self.bound && value != Value::True {
            trues = self.items.iter().filter(|it| view.solver.value(it.0) == Value::True).map(|it| negate(it.0)).collect();
            let mut clause = trues.clone();
            clause.push(self.lit);
            if !view.add_clause(&clause, false) {
                return;
            }
        }
        if self.is_left && high < self.bound && value != Value::False {
            falses = self.items.iter().filter(|it| view.solver.value(it.0) == Value::False).map(|it| it.0).collect();
            let mut clause = falses.clone();
            clause.push(negate(self.lit));
            if !view.add_clause(&clause, false) {
                return;
            }
        }
        let value = view.solver.value(self.lit);
        for i in 0..self.items.len() {
            let (lit, weight) = self.items[i];
            if view.solver.value(lit) != Value::Open {
                continue;
            }
            let clause = if self.is_right && value == Value::False && low + weight >= self.bound {
                if trues.is_empty() {
                    trues = self.items.iter().filter(|it| view.solver.value(it.0) == Value::True).map(|it| negate(it.0)).collect();
                }
                let mut clause = trues.clone();
                clause.extend([self.lit, negate(lit)]);
                clause
            } else if self.is_left && value == Value::True && high - weight < self.bound {
                if falses.is_empty() {
                    falses = self.items.iter().filter(|it| view.solver.value(it.0) == Value::False).map(|it| it.0).collect();
                }
                let mut clause = falses.clone();
                clause.extend([negate(self.lit), lit]);
                clause
            } else {
                continue;
            };
            if !view.add_clause(&clause, false) {
                return;
            }
        }
    }

    fn undo(&mut self, _view: &mut View, _changes: &[Lit]) {}

    fn check(&mut self, _view: &mut View) {}

    fn checks(&self) -> Checks {
        Checks { at_fixpoint: false, at_total: false }
    }
}

/// What a hint changes about when and how an atom is decided.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Modifier {
    Level,
    Sign,
    Factor,
    Init,
    True,
    False,
}

/// `#heuristic`.
#[derive(Clone)]
pub struct Hint {
    pub atom: usize,
    pub modifier: Modifier,
    pub bias: i64,
    pub priority: i64,
    /// It counts while these are true.
    pub when: Vec<Lit>,
}

/// The literal to decide on by these hints, with its `(level, score)`, or `None` if no active hint applies.
pub fn choose(hints: &[Hint], solver: &Solver) -> Option<(i64, f64, Lit)> {
    // For each atom with hints: its level, sign and factor, each with the priority that it is from.
    let mut found: Vec<(usize, [(i64, i64); 4])> = Vec::new();
    for it in hints.iter() {
        if solver.value(2 * it.atom) != Value::Open || !it.when.iter().all(|it| solver.value(*it) == Value::True) {
            continue;
        }
        let place = match found.iter().rposition(|a| a.0 == it.atom) {
            Some(place) => place,
            None => {
                found.push((it.atom, [(0, i64::MIN), (0, i64::MIN), (1, i64::MIN), (0, i64::MIN)]));
                found.len() - 1
            }
        };
        let sets: &[(usize, i64)] = match it.modifier {
            Modifier::Level => &[(0, it.bias)],
            Modifier::Sign => &[(1, it.bias)],
            Modifier::Factor => &[(2, it.bias)],
            Modifier::Init => &[(3, it.bias)],
            Modifier::True => &[(0, it.bias), (1, 1)],
            Modifier::False => &[(0, it.bias), (1, -1)],
        };
        for (what, value) in sets.iter() {
            let last = &mut found[place].1[*what];
            if it.priority >= last.1 {
                *last = (*value, it.priority);
            }
        }
    }
    // Atoms without a hint have level 0.
    let mut best: Option<(i64, f64, Lit)> = None;
    for (atom, [level, sign, factor, init]) in found.iter() {
        if level.0 < 0 || level.0 == 0 && factor.0 == 1 && init.0 == 0 {
            continue;
        }
        let score = (solver.activity(*atom) + init.0 as f64) * factor.0 as f64;
        let is_true = if sign.0 == 0 { solver.liked(*atom) } else { sign.0 > 0 };
        if best.is_none_or(|it| (level.0, score) > (it.0, it.1)) {
            best = Some((level.0, score, 2 * *atom + !is_true as usize));
        }
    }
    best
}

/// The sign that hints give an atom, if any.
pub fn sign(hints: &[Hint], solver: &Solver, atom: usize) -> Option<bool> {
    let mut out: Option<(i64, bool)> = None;
    for it in hints.iter() {
        if it.atom != atom || !it.when.iter().all(|it| solver.value(*it) == Value::True) {
            continue;
        }
        let sign = match it.modifier {
            Modifier::Sign if it.bias != 0 => it.bias > 0,
            Modifier::True => true,
            Modifier::False => false,
            _ => continue,
        };
        if out.is_none_or(|last| it.priority >= last.0) {
            out = Some((it.priority, sign));
        }
    }
    out.map(|it| it.1)
}

/// Whether an atom is to be decided only after all others (highest-priority active level hint is negative).
pub fn is_last(hints: &[Hint], solver: &Solver, atom: usize) -> bool {
    let mut best: Option<(i64, i64)> = None;
    for it in hints.iter() {
        if it.atom != atom
            || !matches!(it.modifier, Modifier::Level | Modifier::True | Modifier::False)
            || !it.when.iter().all(|it| solver.value(*it) == Value::True)
        {
            continue;
        }
        if best.is_none_or(|last| it.priority >= last.0) {
            best = Some((it.priority, it.bias));
        }
    }
    best.is_some_and(|(_, bias)| bias < 0)
}
