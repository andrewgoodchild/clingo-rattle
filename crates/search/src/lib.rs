//! Looks for stable models of a ground program. Nothing here is trusted by the proof of `stable`,
//! which checks each answer.
//!
//! Each atom is true exactly if a body that supports it is, which clauses say. `loops` rules out atoms that only
//! support each other. `sums` tells what atoms about sums say, in place of the rules for them if those are
//! many. If there are disjunctions, `smaller` tells whether a set is minimal. If answers have costs, `costs` rules out those that cost too much.
//!
//! There are two ways to the least cost, which take turns, so that a problem takes at most about twice as long as with the
//! better one. They share only the best answer. One looks for ever cheaper answers. The other assumes that nothing that
//! costs more is true, and raises what an answer costs at least each time that this fails.

mod components;
mod costs;
mod heap;
mod loops;
mod proof;
mod smaller;
mod solver;
mod sums;
mod tallies;

use costs::Costs;
use loops::Loops;
use minimal::{Either, Step};
use proof::{Goal, Log, Meaning, Why};
pub use proof::{Hidden, Names, Parts};
use solver::{Lit, NONE, Solver, Value, negate};
use stable::{Head, Rule};
use std::collections::HashMap;
use sums::Sums;
use tallies::Tallies;

/// How many conflicts it may take to make a core smaller.
const SHRINKING: usize = 1000;

/// How many clauses one way to the least cost looks at before it is the other's turn.
const TURN: usize = 10_000_000;

pub struct Answer {
    /// For each atom, whether it is true.
    pub model: Vec<bool>,
    /// Rules that derive each true atom from those before it, if there are no disjunctions.
    pub order: Vec<usize>,
    /// Otherwise, why no smaller set would do.
    pub steps: Vec<Step>,
    /// What it costs, by priority, with the highest one first.
    pub costs: Vec<i64>,
}

pub struct Search<'a> {
    ways: Vec<Way<'a>>,
    /// Whose turn it is.
    now: usize,
    names: &'a Names<'a>,
    is_proving: bool,
}

enum Event {
    Answer(Answer),
    /// There are no more answers.
    Done,
    /// Its turn is over.
    Pause,
}

struct Way<'a> {
    rules: &'a [Rule],
    eithers: &'a [Either],
    /// If there are disjunctions, for each atom the rules that it is a head of.
    rules_of: Vec<Vec<Support>>,
    names: &'a Names<'a>,
    atoms: usize,
    solver: Solver,
    loops: Loops,
    costs: Costs,
    sums: Sums,
    tallies: Tallies,
    /// Whether it assumes that nothing that costs more is true, as `assumed` says.
    is_rising: bool,
    assumed: Vec<Lit>,
    /// So many of these are true, unless it has gone back since.
    checked: usize,
    /// What the best answer so far costs.
    best: Option<Vec<i64>>,
    goal: Goal,
    /// The atoms that have names.
    named: Vec<usize>,
    meanings: Vec<Meaning>,
    lists: Vec<Vec<usize>>,
    /// How many answers it has found.
    answers: usize,
    restarts: usize,
    until_restart: usize,
}

/// A rule that an atom is a head of.
struct Support {
    /// Those of `eithers` come after the others.
    rule: usize,
    /// What the rule needs for this head.
    body: Lit,
    /// For a disjunction, the atom that says that this head is there and that its condition holds.
    whole: usize,
}

struct Builder {
    solver: Solver,
    /// A literal that is always true.
    yes: Lit,
    bodies: HashMap<(Vec<usize>, Vec<usize>), usize>,
    /// Each body's literal, and its positive atoms.
    found: Vec<(Lit, Vec<usize>)>,
    /// What each atom without a name stands for, if it isn't about a sum.
    hidden: Vec<Option<Meaning>>,
    /// Which atoms are about sums.
    kinds: Vec<Hidden>,
    /// Which of them the ground program's text has as `a : c`.
    is_wish: Vec<bool>,
    /// If a body has this sum, then it comes before the others in the meaning.
    leading: usize,
    /// What each variable means, if a proof is wanted.
    meanings: Vec<Meaning>,
    /// The atoms that are counted.
    lists: Vec<Vec<usize>>,
}

/// An atom without a name that isn't about a sum stands for `not` of another, or else a constant is left of that.
fn hidden(rules: &[Rule], names: &Names) -> Vec<Option<Meaning>> {
    let mut out = Vec::new();
    for (name, kind) in names.atoms.iter().zip(names.hidden.iter()) {
        out.push(if name.is_empty() && *kind == Hidden::No { Some(Meaning::Never) } else { None });
    }
    for rule in rules.iter() {
        if let Head::Atom(atom) = &rule.head {
            if out[*atom].is_some() {
                out[*atom] = Some(Meaning::All(rule.neg.iter().map(|it| (*it, false)).collect()));
            }
        }
    }
    out
}

impl Builder {
    fn add_var(&mut self, meaning: Meaning) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(meaning);
        }
        self.solver.add_var()
    }

    /// What a body means, without atoms that have no names.
    fn meaning(&self, rule: &Rule) -> Meaning {
        let mut all: Vec<(usize, bool)> = Vec::new();
        if self.solver.log.is_none() {
            return Meaning::Never;
        }
        // Sums come last, and those of conditional literals after all others, as in the ground program's text.
        let is_plain = |it: &usize| self.kinds[*it] == Hidden::No;
        for atom in rule.pos.iter().filter(|it| is_plain(*it)) {
            match &self.hidden[*atom] {
                None => all.push((*atom, true)),
                Some(Meaning::All(of)) if of.is_empty() => {}
                Some(Meaning::All(of)) => all.push((of[0].0, false)),
                Some(_) => return Meaning::Never,
            }
        }
        let mut sums: Vec<(usize, bool)> = Vec::new();
        sums.extend(rule.pos.iter().filter(|it| !is_plain(*it) && !self.is_wish[**it]).map(|it| (*it, true)));
        for atom in rule.neg.iter() {
            if !is_plain(atom) {
                sums.insert(if *atom == self.leading { 0 } else { sums.len() }, (*atom, false));
                continue;
            }
            match &self.hidden[*atom] {
                None => all.push((*atom, false)),
                Some(Meaning::All(of)) if of.is_empty() => return Meaning::Never,
                Some(Meaning::All(of)) if is_plain(&of[0].0) => all.push((of[0].0, true)),
                Some(Meaning::All(of)) => sums.push((of[0].0, true)),
                Some(_) => {}
            }
        }
        all.append(&mut sums);
        all.extend(rule.pos.iter().filter(|it| self.is_wish[**it]).map(|it| (*it, true)));
        Meaning::All(all)
    }

    /// Whether the body has `not` of an atom without a name that is always true. The ground program's text omits that rule.
    fn is_omitted(&self, rule: &Rule) -> bool {
        match self.meaning(rule) {
            Meaning::Never => true,
            _ => false,
        }
    }

    fn body(&mut self, rule: &Rule) -> usize {
        let key = (rule.pos.clone(), rule.neg.clone());
        if let Some(it) = self.bodies.get(&key) {
            return *it;
        }
        let mut lits: Vec<Lit> = Vec::new();
        lits.extend(rule.pos.iter().map(|it| 2 * *it));
        lits.extend(rule.neg.iter().map(|it| 2 * *it + 1));
        let lit = if lits.is_empty() {
            self.yes
        } else if lits.len() == 1 {
            lits[0]
        } else {
            let meaning = self.meaning(rule);
            let lit = 2 * self.add_var(meaning);
            let mut all = vec![lit];
            for it in lits {
                self.solver.add(&[negate(lit), it], Why::Meaning);
                all.push(negate(it));
            }
            self.solver.add(&all, Why::Meaning);
            lit
        };
        self.found.push((lit, rule.pos.clone()));
        self.bodies.insert(key, self.found.len() - 1);
        self.found.len() - 1
    }

    /// Literals that say whether at least 1, 2 and up to `most` of these are true. Each is fixed by them.
    fn count(&mut self, atoms: &[usize], most: usize) -> Vec<Lit> {
        let list = self.lists.len();
        self.lists.push(atoms.to_vec());
        let no = negate(self.yes);
        let mut row = vec![no; most + 1];
        row[0] = self.yes;
        for i in 0..atoms.len() {
            let lit = 2 * atoms[i];
            let mut next = row.clone();
            for j in 1..=most {
                let (same, less) = (row[j], row[j - 1]);
                if less == no {
                    break;
                }
                let it = 2 * self.add_var(Meaning::Count(list, i + 1, j));
                self.solver.add(&[negate(same), it], Why::Count);
                self.solver.add(&[negate(less), negate(lit), it], Why::Count);
                self.solver.add(&[negate(it), same, less], Why::Count);
                self.solver.add(&[negate(it), same, lit], Why::Count);
                next[j] = it;
            }
            row = next;
        }
        row
    }

    fn bounds(&mut self, body: Lit, atoms: &[usize], lower: usize, upper: usize, is_omitted: bool) {
        let why = || if is_omitted { Why::Meaning } else { Why::Bounds };
        let lits: Vec<Lit> = atoms.iter().map(|it| 2 * *it).collect();
        let not_body = negate(body);
        if lower > lits.len() || lower > upper {
            self.solver.add(&[not_body], why());
            return;
        }
        if lower == 1 {
            let mut all = vec![not_body];
            all.extend_from_slice(&lits);
            self.solver.add(&all, why());
        }
        let mut most = if lower > 1 { lower } else { 0 };
        if upper == 0 {
            for it in lits.iter() {
                self.solver.add(&[not_body, negate(*it)], why());
            }
        } else if upper == 1 && lits.len() <= 6 {
            for i in 0..lits.len() {
                for j in 0..i {
                    self.solver.add(&[not_body, negate(lits[i]), negate(lits[j])], why());
                }
            }
        } else if upper < lits.len() {
            most = most.max(upper + 1);
        }
        if most == 0 {
            return;
        }
        let row = self.count(atoms, most);
        if lower > 1 {
            self.solver.add(&[not_body, row[lower]], why());
        }
        if upper < most {
            self.solver.add(&[not_body, negate(row[upper + 1])], why());
        }
    }
}

/// Why the clauses hold that say what an atom about a sum means.
fn defined(kind: Hidden) -> Option<Why> {
    match kind {
        Hidden::No => None,
        Hidden::Item(sum, at) => Some(Why::Item(sum, at)),
        Hidden::Sum(sum, count, _) => Some(Why::Next(sum, count - 1)),
    }
}

/// If a sum has more atoms than this for each of its items, then `Sums` works it out, and otherwise its rules do. With
/// few, what the search learns about them makes up for the work.
const MOST_TOTALS: usize = 10;

/// Whether `Sums` works out what this atom says.
fn is_native(kind: Hidden, natives: &[bool]) -> bool {
    match kind {
        Hidden::Sum(sum, _, _) => natives[sum],
        _ => false,
    }
}

fn natives(names: &Names) -> Vec<bool> {
    let mut counts = vec![0; names.weights.len()];
    for it in names.hidden.iter() {
        if let Hidden::Sum(sum, _, _) = it {
            counts[*sum] += 1;
        }
    }
    // Only rules can tell what depends on itself.
    (0..counts.len()).map(|it| !names.recursive[it] && counts[it] > MOST_TOTALS * names.weights[it].len()).collect()
}

/// The number of each atom's loop, where an atom leads to what its rules need. One that is in no loop has a number of its
/// own.
fn loops_of(rules: &[Rule], eithers: &[Either], atoms: usize) -> Vec<usize> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); atoms];
    for rule in rules.iter() {
        match &rule.head {
            Head::Constraint => {}
            Head::Atom(atom) => edges[*atom].extend_from_slice(&rule.pos),
            Head::Among(choice) => choice.atoms.iter().for_each(|it| edges[*it].extend_from_slice(&rule.pos)),
        }
    }
    for it in eithers.iter() {
        it.heads.iter().for_each(|atom| edges[*atom].extend_from_slice(&it.pos));
    }
    let mut out = vec![0; atoms];
    for (i, all) in components::find(&edges).iter().enumerate() {
        all.iter().for_each(|it| out[*it] = i);
    }
    out
}

/// The restarts' lengths: 1, 1, 2, 1, 1, 2, 4, ..
fn luby(mut i: usize) -> usize {
    loop {
        let mut size = 1;
        while size < i + 1 {
            size = 2 * size + 1;
        }
        if size == i + 1 {
            return (size + 1) / 2;
        }
        i -= size / 2;
    }
}

impl<'a> Search<'a> {
    /// With `is_proving`, `proof` can tell why there are no more answers. If answers have costs, each is cheaper than the
    /// one before.
    pub fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool) -> Search<'a> {
        let has_costs = names.costs.iter().any(|it| it.is_some());
        Search {
            ways: vec![Way::new(rules, eithers, names, is_proving, has_costs)],
            now: 0,
            names,
            is_proving,
        }
    }

    /// The next answer, or `None` once there are no more.
    pub fn next(&mut self) -> Option<Answer> {
        loop {
            match self.ways[self.now].next() {
                Event::Answer(it) => {
                    for i in 0..self.ways.len() {
                        if i != self.now {
                            let goal = self.ways[self.now].goal.clone();
                            self.ways[i].improve(goal, &it.costs);
                        }
                    }
                    return Some(it);
                }
                Event::Done => return None,
                Event::Pause => {}
            }
            if self.ways.len() == 1 {
                let first = &self.ways[0];
                let mut other = Way::new(first.rules, first.eithers, self.names, self.is_proving, false);
                if let Some(costs) = &first.best {
                    other.improve(first.goal.clone(), costs);
                }
                self.ways.push(other);
            }
            self.now = 1 - self.now;
        }
    }

    /// Looks for all answers that cost no more than this from now on, which has to be the least that one costs. It takes
    /// the way that found this out.
    pub fn find_optima(&mut self, costs: &[i64]) {
        let (rules, eithers) = (self.ways[self.now].rules, self.ways[self.now].eithers);
        let mut way = Way::new(rules, eithers, self.names, self.is_proving, self.now == 0);
        way.costs.limit(costs, false);
        way.goal = Goal::Optima;
        self.ways = vec![way];
        self.now = 0;
    }

    /// The priorities of costs, with the highest one first.
    pub fn priorities(&self) -> &[i64] {
        &self.ways[0].costs.priorities
    }

    /// A proof that there are no more answers, once `next` has found none.
    pub fn proof(&self) -> Option<String> {
        let way = &self.ways[self.now];
        match &way.solver.log {
            Some(log) => log.text(&way.meanings, &way.lists, self.names, &way.goal),
            None => None,
        }
    }
}

impl<'a> Way<'a> {
    fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool, is_rising: bool) -> Way<'a> {
        let atoms = names.atoms.len();
        let natives = natives(names);
        let mut solver = Solver::new();
        if is_proving {
            solver.log = Some(Log::new());
        }
        let mut builder = Builder {
            solver,
            yes: 2 * atoms,
            bodies: HashMap::new(),
            found: Vec::new(),
            hidden: hidden(rules, names),
            kinds: names.hidden.to_vec(),
            is_wish: names.hidden.iter().map(|it| matches!(it, Hidden::Sum(sum, _, 0) if names.wishes[*sum])).collect(),
            leading: NONE,
            meanings: Vec::new(),
            lists: Vec::new(),
        };
        for atom in 0..atoms {
            let meaning = match &builder.hidden[atom] {
                None => Meaning::Atom(atom),
                Some(Meaning::All(of)) => Meaning::All(of.clone()),
                Some(_) => Meaning::Never,
            };
            let var = builder.add_var(meaning);
            if let Hidden::Sum(sum, count, _) = names.hidden[atom] {
                if natives[sum] && count < names.weights[sum].len() {
                    // Nothing in the search is about it.
                    builder.solver.fix(var);
                }
            }
        }
        builder.add_var(Meaning::All(Vec::new()));
        builder.solver.add(&[2 * atoms], Why::Meaning);

        let mut supports: Vec<Vec<usize>> = vec![Vec::new(); atoms];
        let mut rules_of: Vec<Vec<Support>> = Vec::new();
        rules_of.resize_with(if eithers.is_empty() { 0 } else { atoms }, Vec::new);
        for (i, rule) in rules[..rules.len() - names.extra].iter().enumerate() {
            if let Head::Atom(atom) = &rule.head {
                if is_native(names.hidden[*atom], &natives) {
                    continue;
                }
            }
            let body = builder.body(rule);
            let lit = builder.found[body].0;
            if !eithers.is_empty() {
                let heads = match &rule.head {
                    Head::Constraint => &[][..],
                    Head::Atom(atom) => std::slice::from_ref(atom),
                    Head::Among(choice) => &choice.atoms[..],
                };
                for atom in heads.iter() {
                    rules_of[*atom].push(Support { rule: i, body: lit, whole: *atom });
                }
            }
            let is_omitted = is_proving && builder.is_omitted(rule);
            match &rule.head {
                Head::Constraint => {
                    let why = if is_omitted { Why::Meaning } else { Why::Constraint };
                    builder.solver.add(&[negate(lit)], why);
                }
                Head::Atom(atom) => {
                    let is_plain = !is_omitted && builder.hidden[*atom].is_none();
                    let why = match defined(names.hidden[*atom]) {
                        Some(it) => it,
                        None if is_plain => Why::Rule,
                        None => Why::Meaning,
                    };
                    builder.solver.add(&[negate(lit), 2 * *atom], why);
                    supports[*atom].push(body);
                }
                Head::Among(choice) => {
                    for atom in choice.atoms.iter() {
                        supports[*atom].push(body);
                    }
                    builder.bounds(lit, &choice.atoms, choice.lower, choice.upper, is_omitted);
                }
            }
        }
        // What supports an atom while its loop is looked at: a head in the same loop may be false without it.
        let mut in_loops = supports.clone();
        let loop_of = if eithers.is_empty() { Vec::new() } else { loops_of(rules, eithers, atoms) };
        for (i, it) in eithers.iter().enumerate() {
            let parts = &names.parts[i];
            let mut rule = Rule { head: Head::Constraint, pos: it.pos.clone(), neg: it.neg.clone() };
            if builder.is_omitted(&rule) && is_proving {
                continue;
            }
            if let Some(some) = parts.some {
                rule.neg.push(some);
                builder.leading = some;
                let body = builder.body(&rule);
                builder.leading = NONE;
                builder.solver.add(&[negate(builder.found[body].0)], Why::Constraint);
            }
            for (k, atom) in parts.atoms.iter().enumerate() {
                let mut needs = it.neg.clone();
                needs.extend_from_slice(&parts.needs[k]);
                rule.neg = needs.clone();
                let body = builder.body(&rule);
                let lit = builder.found[body].0;
                rules_of[*atom].push(Support { rule: rules.len() + i, body: lit, whole: it.heads[k] });
                // The other heads. With another condition, this one isn't one of them.
                let others: Vec<usize> = (0..it.heads.len()).filter(|m| parts.atoms[*m] != *atom).map(|m| it.heads[m]).collect();
                // If a head has no condition, then its clause says all that the others would.
                if parts.some.is_some() || parts.needs[..k].iter().all(|it| !it.is_empty()) && parts.needs[k].is_empty() {
                    let mut clause = vec![negate(lit), 2 * *atom];
                    clause.extend(others.iter().map(|it| 2 * *it));
                    builder.solver.add(&clause, Why::Rule);
                }
                for (list, is_whole) in [(&mut supports, true), (&mut in_loops, false)] {
                    rule.neg = needs.clone();
                    rule.neg.extend(others.iter().filter(|it| is_whole || loop_of[**it] != loop_of[*atom]));
                    list[*atom].push(builder.body(&rule));
                }
            }
        }
        for atom in 0..atoms {
            if is_native(names.hidden[atom], &natives) {
                continue;
            }
            in_loops[atom].sort();
            in_loops[atom].dedup();
            supports[atom].sort();
            supports[atom].dedup();
            let mut clause = vec![2 * atom + 1];
            clause.extend(supports[atom].iter().map(|it| builder.found[*it].0));
            let why = match defined(names.hidden[atom]) {
                Some(it) => it,
                None if builder.hidden[atom].is_none() => Why::Loop(vec![atom]),
                None => Why::Meaning,
            };
            builder.solver.add(&clause, why);
        }
        let sums = Sums::new(names.weights, names.hidden, &natives);
        for (greater, less) in sums.pairs() {
            builder.solver.add(&[2 * greater + 1, 2 * less], Why::Total);
        }
        let costs = Costs::new(names.costs);
        for it in costs.cheap() {
            builder.solver.prefer(it);
        }
        let loops = Loops::new(in_loops, builder.found);
        Way {
            rules,
            eithers,
            rules_of,
            names,
            atoms,
            solver: builder.solver,
            loops,
            costs,
            sums,
            tallies: Tallies::new(),
            is_rising,
            assumed: Vec::new(),
            checked: 0,
            best: None,
            goal: if names.costs.iter().any(|it| it.is_some()) { Goal::Optimum(None) } else { Goal::All },
            named: (0..atoms).filter(|it| !names.atoms[*it].is_empty()).collect(),
            meanings: builder.meanings,
            lists: builder.lists,
            answers: 0,
            restarts: 0,
            until_restart: 100,
        }
    }

    /// Another way has found an answer that costs this.
    fn improve(&mut self, goal: Goal, costs: &[i64]) {
        self.goal = goal;
        self.costs.limit(costs, true);
    }

    /// Propagates until nothing follows, from clauses, loops or costs.
    fn settle(&mut self) -> Option<usize> {
        loop {
            if let Some(it) = self.solver.propagate() {
                return Some(it);
            }
            if self.solver.is_closed {
                return None;
            }
            let cut = self.solver.take_cut();
            if cut != NONE {
                self.checked = 0;
            }
            self.loops.went_back(cut);
            self.costs.went_back(cut);
            self.tallies.went_back(cut);
            self.sums.went_back(cut);
            let length = self.solver.trail.len();
            if let Some(it) = self.sums.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some(it) = self.tallies.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            // What is too much for the best answer would tell little about what an answer costs at least.
            let is_paying = !self.is_rising || self.solver.is_at_root();
            if let (true, Some(clause)) = (is_paying, self.costs.propagate(&mut self.solver)) {
                return Some(self.solver.store_passing(&clause));
            }
            if self.solver.trail.len() > length {
                continue;
            }
            let (clause, group) = self.loops.find(&self.solver)?;
            if let Some(it) = self.solver.learn_here(clause, Why::Loop(group)) {
                return Some(it);
            }
        }
    }

    /// The next answer, or `None` once there are no more.
    fn next(&mut self) -> Event {
        let end = self.solver.work + TURN;
        loop {
            if self.solver.is_closed {
                return Event::Done;
            }
            if let Some(conflict) = self.settle() {
                self.solver.resolve(conflict, &self.costs, &self.sums);
                self.until_restart = self.until_restart.saturating_sub(1);
                continue;
            }
            if self.solver.is_closed {
                return Event::Done;
            }
            if self.goal.is_optimum() && self.solver.work > end {
                return Event::Pause;
            }
            if self.until_restart == 0 {
                self.restarts += 1;
                self.until_restart = 100 * luby(self.restarts);
                self.solver.undo(0);
                self.solver.forget();
                self.grow(&[]);
                continue;
            }
            if self.is_rising && self.assume() {
                continue;
            }
            if self.solver.decide() {
                continue;
            }

            let mut model = Vec::new();
            for atom in 0..self.atoms {
                model.push(self.solver.value(2 * atom) == Value::True);
            }
            self.fill(&mut model);
            let costs = self.costs.of(&model);
            if self.costs.is_too_much(&costs) {
                // Some group has more true literals than its outputs can tell.
                self.solver.undo(0);
                if !self.grow(&[]) {
                    panic!("a cost is lost");
                }
                continue;
            }
            let mut steps = Vec::new();
            if !self.eithers.is_empty() {
                match smaller::find(self.rules, self.eithers, &model) {
                    Ok(it) => steps = it,
                    Err(inside) => {
                        let (clause, group) = self.unfounded(&model, &inside);
                        if let Some(conflict) = self.solver.learn_here(clause, Why::Loop(group)) {
                            self.solver.resolve(conflict, &self.costs, &self.sums);
                        }
                        self.until_restart = self.until_restart.saturating_sub(1);
                        continue;
                    }
                }
            }
            if let Goal::Optimum(best) = &mut self.goal {
                *best = Some(self.named.iter().copied().filter(|it| model[*it]).collect());
                self.costs.limit(&costs, true);
                self.best = Some(costs.clone());
            } else {
                self.exclude(&model);
            }
            if self.is_rising {
                // The new bound is only looked at there.
                self.solver.undo(0);
            }
            let order = if self.eithers.is_empty() { self.justify(&model) } else { Vec::new() };
            return Event::Answer(Answer { model, order, steps, costs });
        }
    }

    /// A clause which says that some atoms that a smaller closed set lacks need support from outside, and these atoms. All its
    /// literals are false.
    fn unfounded(&self, model: &[bool], inside: &[bool]) -> (Vec<Lit>, Vec<usize>) {
        let pos_of = |i: usize| match self.rules.get(i) {
            Some(it) => &it.pos,
            None => &self.eithers[i - self.rules.len()].pos,
        };
        // Whether the rule's body holds, and this head's condition if it has one.
        let holds = |it: &Support| {
            let (pos, neg) = match self.rules.get(it.rule) {
                Some(it) => (&it.pos, &it.neg),
                None => (&self.eithers[it.rule - self.rules.len()].pos, &self.eithers[it.rule - self.rules.len()].neg),
            };
            smaller::holds(pos, neg, model) && model[it.whole]
        };
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); model.len()];
        let is_lost = |atom: usize| model[atom] && !inside[atom];
        for atom in (0..model.len()).filter(|it| is_lost(*it)) {
            for it in self.rules_of[atom].iter() {
                if holds(it) {
                    edges[atom].extend(pos_of(it.rule).iter().copied().filter(|it| is_lost(*it)));
                }
            }
        }
        // The first component needs nothing of the others. All else that is lost may only follow from it.
        let mut group = components::find(&edges).into_iter().find(|it| is_lost(it[0])).unwrap_or_default();
        group.sort();
        let mut is_marked = vec![false; model.len()];
        for atom in group.iter() {
            is_marked[*atom] = true;
        }
        let mut clause = Vec::new();
        for atom in group.iter() {
            for it in self.rules_of[*atom].iter() {
                if pos_of(it.rule).iter().any(|it| is_marked[*it]) {
                    continue;
                }
                if !holds(it) {
                    clause.push(it.body);
                } else if it.rule >= self.rules.len() {
                    let i = it.rule - self.rules.len();
                    let heads = self.eithers[i].heads.iter().zip(self.names.parts[i].atoms.iter());
                    clause.extend(heads.into_iter().find(|it| model[*it.0] && !is_marked[*it.1]).map(|it| 2 * *it.0 + 1));
                }
            }
        }
        clause.sort();
        clause.dedup();
        clause.insert(0, 2 * group[0] + 1);
        (clause, group)
    }

    /// Works out the atoms that say what the first items of a sum come to. The search has done without them, but the rules
    /// that an answer is checked with have them.
    fn fill(&self, model: &mut [bool]) {
        let mut totals: Vec<Vec<i64>> = Vec::new();
        for items in self.names.weights.iter() {
            let mut all = vec![0];
            let mut total = 0;
            for (weight, atom, is_true) in items.iter() {
                if model[*atom] == *is_true {
                    total += *weight;
                }
                all.push(total);
            }
            totals.push(all);
        }
        for (atom, it) in self.names.hidden.iter().enumerate() {
            if let Hidden::Sum(sum, count, least) = it {
                model[atom] = totals[*sum][*count] >= *least;
            }
        }
    }

    /// Assumes one more literal. If one is false, then this learns why. It gives `false` if all are true.
    fn assume(&mut self) -> bool {
        if self.solver.is_at_root() {
            if self.grow(&[]) {
                return true;
            }
            let level = match self.costs.open_level() {
                Some(it) => it,
                None => {
                    self.is_rising = false;
                    return false;
                }
            };
            let open = self.costs.at(level).iter().filter(|it| self.solver.value(**it) == Value::Open);
            self.assumed = open.map(|it| negate(*it)).collect();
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
                    let (clause, id) = self.solver.core(lit, &self.costs, &self.sums);
                    let (clause, id) = self.shrink(lit, clause, id);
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

    /// Leaves out literals that a clause can do without, as far as that is quick to see. `last` is the assumption that was
    /// found false.
    fn shrink(&mut self, last: Lit, mut clause: Vec<Lit>, mut id: usize) -> (Vec<Lit>, usize) {
        // These contradict each other only with the last one, so they are needed.
        let mut needed = vec![last];
        let mut left = SHRINKING;
        loop {
            let mut order = needed.clone();
            order.extend(self.assumed.iter().filter(|it| clause.contains(&negate(**it)) && !needed.contains(it)));
            if order.len() == needed.len() {
                return (clause, id);
            }
            let found = match self.contradiction(&order, &mut left) {
                Some(it) => it,
                None => return (clause, id),
            };
            (clause, id) = self.solver.core(found, &self.costs, &self.sums);
            if needed.contains(&found) {
                return (clause, id);
            }
            needed.push(found);
        }
    }

    /// Assumes these in turn, and gives the first that is false then. It gives up if that takes more conflicts than are
    /// left.
    fn contradiction(&mut self, lits: &[Lit], left: &mut usize) -> Option<Lit> {
        self.solver.undo(0);
        self.checked = 0;
        loop {
            if let Some(conflict) = self.settle() {
                if *left == 0 {
                    return None;
                }
                *left -= 1;
                self.solver.resolve(conflict, &self.costs, &self.sums);
                continue;
            }
            if self.solver.is_closed {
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

    fn add_output(&mut self, group: usize, named: usize, least: usize) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(Meaning::Tally(named, least));
        }
        let var = self.solver.add_fixed();
        self.tallies.add_output(group, var);
        var
    }

    /// One of these literals has to be true, and each costs something, so this raises what an answer costs at least.
    fn relax(&mut self, clause: Vec<Lit>, id: usize) {
        if clause.len() == 1 {
            // (if it is an output, then `grow` sees that it is true)
            self.solver.learn(clause, id);
            return;
        }
        self.solver.add_kept(&clause, id);
        self.grow(&clause);
        let group = self.costs.splits.len();
        self.tallies.add(&clause);
        let named = self.name_group(&clause);
        let one = self.add_output(group, named, 1);
        let two = self.add_output(group, named, 2);
        let mut from: Vec<usize> = clause.iter().map(|it| self.solver.note(&[2 * one, negate(*it)], Why::Tally)).collect();
        from.push(id);
        let id = self.solver.note(&[2 * one], Why::Follows(from));
        self.solver.set_unit(2 * one, id);
        self.costs.split(&clause, named, vec![one, two]);

        // All that is counted in advance needs just one literal as its reason.
        let ones: Vec<Lit> = self.costs.splits.iter().map(|it| 2 * it.outputs[0]).collect();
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
        self.costs.given = 2 * all;
        self.name_version();
    }

    /// Tells the log how costs are counted from now on.
    fn name_version(&mut self) {
        if let Some(log) = &mut self.solver.log {
            log.versions.push(self.costs.splits.clone());
            self.solver.version = log.versions.len() - 1;
        }
    }

    /// Adds outputs to groups that need more, if one of these literals will cost less. Only level 0 may be open. It tells
    /// whether there were any.
    fn grow(&mut self, lits: &[Lit]) -> bool {
        let groups = self.tallies.short(lits, &self.solver);
        for &group in groups.iter() {
            let step = &self.costs.splits[group];
            let (named, least) = (step.group, step.outputs.len() + 1);
            let output = self.add_output(group, named, least);
            self.costs.grow(group, output);
        }
        if !groups.is_empty() {
            self.name_version();
        }
        !groups.is_empty()
    }

    /// Rules out this answer. All else follows from what was decided, so it is enough to change that.
    fn exclude(&mut self, model: &[bool]) {
        let clause: Vec<Lit> = self.solver.decisions().iter().map(|it| negate(*it)).collect();
        let mut id = NONE;
        if self.solver.log.is_some() {
            let answer: Vec<Lit> = self.named.iter().map(|it| if model[*it] { 2 * *it + 1 } else { 2 * *it }).collect();
            id = self.solver.note_answer(&answer, self.answers, &clause, &self.costs, &self.sums);
        }
        self.answers += 1;
        if clause.is_empty() {
            self.solver.is_closed = true;
            return;
        }
        self.solver.undo(clause.len() - 1);
        let clause = self.solver.learn(clause, id);
        if clause != NONE {
            self.solver.keep(clause);
        }
    }

    fn justify(&self, model: &[bool]) -> Vec<usize> {
        let mut order = Vec::new();
        let mut is_derived = vec![false; model.len()];
        let mut missing = vec![0; self.rules.len()];
        let mut users: Vec<Vec<usize>> = vec![Vec::new(); model.len()];
        let mut ready = Vec::new();
        for i in 0..self.rules.len() {
            let rule = &self.rules[i];
            if rule.pos.iter().any(|it| !model[*it]) || rule.neg.iter().any(|it| model[*it]) {
                missing[i] = NONE;
                continue;
            }
            missing[i] = rule.pos.len();
            for it in rule.pos.iter() {
                users[*it].push(i);
            }
            if rule.pos.is_empty() {
                ready.push(i);
            }
        }
        while let Some(i) = ready.pop() {
            let one: Vec<usize>;
            let heads: &[usize] = match &self.rules[i].head {
                Head::Constraint => &[],
                Head::Atom(atom) => {
                    one = vec![*atom];
                    &one
                }
                Head::Among(choice) => &choice.atoms,
            };
            let mut is_needed = false;
            for &atom in heads.iter() {
                if !model[atom] || is_derived[atom] {
                    continue;
                }
                is_derived[atom] = true;
                is_needed = true;
                for user in users[atom].iter() {
                    missing[*user] -= 1;
                    if missing[*user] == 0 {
                        ready.push(*user);
                    }
                }
            }
            if is_needed {
                order.push(i);
            }
        }
        order
    }
}
