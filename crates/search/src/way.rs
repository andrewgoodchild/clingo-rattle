//! One way through the search: it goes on until there is an answer, a restart is due, or there are no more answers.

mod rising;

use crate::{Answer, Counters, Event, Mode, Setup, TURN, helpers, inner, lemmas, smaller, team};
use crate::cards::Cards;
use crate::costs::Costs;
use crate::encode::{Bodies, Builder, Support, defined, grouped, hidden, is_native, loops_of, natives, pos_of};
use crate::helpers::{Acyclic, Helped};
use crate::inner::{Found, Inner};
use crate::loops::Loops;
use crate::order::Deriver;
use crate::proof::{Goal, Hidden, Log, Meaning, Names, Why};
use crate::solver::{Lit, NONE, Solver, Value, negate};
use crate::sums::Sums;
use crate::tallies::Tallies;
use minimal::Either;
use stable::{Head, Rule};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use tables::{Ids, Lists, components};

#[derive(Clone)]
pub(crate) struct Way<'a> {
    pub(crate) rules: &'a [Rule],
    pub(crate) eithers: &'a [Either],
    /// If there are disjunctions, for each atom the rules that it is a head of.
    pub(crate) rules_of: Vec<Vec<Support>>,
    pub(crate) names: &'a Names<'a>,
    pub(crate) atoms: usize,
    pub(crate) solver: Solver,
    pub(crate) loops: Loops,
    /// What the variables of bodies stand for, if someone wants to know what was learned.
    pub(crate) bodies: lemmas::Meanings,
    /// The atoms that `inner` is about, the number of each atom's loop, and what finds those of them without support.
    pub(crate) in_inner: Vec<usize>,
    pub(crate) loop_of: Vec<usize>,
    pub(crate) inner: Option<Inner>,
    /// Whether it looks before all variables are set, since it found something the last time.
    pub(crate) is_looking: bool,
    /// For `lost_clause`, the place of each atom in its list.
    pub(crate) marks: Vec<u32>,
    pub(crate) counters: Counters,
    /// Whether it assumes that nothing that costs more is true, as `assumed` says.
    pub(crate) is_rising: bool,
    pub(crate) assumed: Vec<Lit>,
    /// So many of these are true, unless it has gone back since.
    pub(crate) checked: usize,
    /// What the best answer so far costs.
    pub(crate) best: Option<Vec<i64>>,
    pub(crate) goal: Goal,
    /// The atoms that have names.
    pub(crate) meanings: Vec<Meaning>,
    pub(crate) lists: Vec<Vec<usize>>,
    /// How many answers it has found.
    pub(crate) answers: usize,
    /// The clauses that rule out the last answers, each with what was decided for it, and how often clauses had moved.
    pub(crate) excluded: Vec<(usize, Vec<Lit>)>,
    pub(crate) moves: usize,
    /// Whether nothing had to be decided for the last one, so that there is no other.
    pub(crate) was_forced: bool,
    pub(crate) restarts: usize,
    pub(crate) until_restart: usize,
    pub(crate) until_trade: usize,
    /// How long its next turn is.
    pub(crate) turn: usize,
    /// How many conflicts there are before the first restart, and whether each next one takes half as many again. Otherwise
    /// they go by Luby's sequence.
    pub(crate) pace: usize,
    pub(crate) is_slowing: bool,
    /// What says that another thread has ended the round.
    pub(crate) halt: Option<Arc<AtomicBool>>,
    pub(crate) seat: Option<team::Seat>,
    /// So many of the first variables mean the same in each way.
    pub(crate) shared: usize,
    pub(crate) setup: Setup,
    pub(crate) helpers: Vec<Helped>,
    /// So many of the setup's assumptions are true, unless it has gone back since.
    pub(crate) held: usize,
    /// Which of the assumptions contradict each other, once the search has ended because of that.
    pub(crate) core: Vec<Lit>,
    pub(crate) is_refuted: bool,
    pub(crate) known: Option<Vec<bool>>,
    /// A clause that is false.
    pub(crate) pending: Option<usize>,
    /// Variables that hints want last.
    pub(crate) late: Vec<usize>,
    pub(crate) settled: Option<Vec<Option<bool>>>,
    /// With helpers of others, or if someone wants to know what was learned, the first assumption, which says that an answer has to be new and cheaper than the best one.
    /// What is learned from that tells so, and once it is dropped, the search can go on with the same solver.
    pub(crate) tag: Lit,
    /// Once an answer was found.
    pub(crate) deriver: Option<Deriver>,
}

/// How many conflicts there are before this restart, if each takes half as many again as the one before.
fn slow(pace: usize, restart: usize) -> usize {
    let mut out = pace;
    for _ in 0..restart.min(50) {
        out += out / 2;
    }
    out
}

/// The restarts' lengths: 1, 1, 2, 1, 1, 2, 4, ..
pub(crate) fn luby(mut i: usize) -> usize {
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

impl<'a> Way<'a> {
    pub(crate) fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool, is_rising: bool, mut setup: Setup) -> Way<'a> {
        let atoms = names.hidden.len();
        let natives = natives(names, is_proving);
        let mut solver = Solver::new();
        solver.reserve(atoms + 1);
        if is_proving {
            solver.log = Some(Log::new());
        }
        let mut builder = Builder {
            solver,
            yes: 2 * atoms,
            bodies: Bodies { lits: Vec::new(), atoms: Lists::new(), counts: Vec::new(), ids: Ids::new() },
            hidden: if is_proving { hidden(rules, names) } else { Vec::new() },
            kinds: names.hidden,
            is_wish: (0..if is_proving { atoms } else { 0 }).map(|it| matches!(names.hidden.of(it), Hidden::Sum(sum, _, 0) if names.wishes[sum])).collect(),
            leading: NONE,
            meanings: Vec::new(),
            lists: Vec::new(),
            cards: Cards::new(),
        };
        for atom in 0..atoms {
            let meaning = match builder.hidden.get(atom).unwrap_or(&None) {
                None => Meaning::Atom(atom),
                Some(Meaning::All(of)) => Meaning::All(of.clone()),
                Some(_) => Meaning::Never,
            };
            let var = builder.add_var(meaning);
            if let Hidden::Sum(sum, count, _) = names.hidden.of(atom) {
                if natives[sum] && count < names.weights[sum].len() {
                    // Nothing in the search is about it.
                    builder.solver.fix(var);
                }
            }
        }
        builder.add_var(Meaning::All(Vec::new()));
        builder.solver.add(&[2 * atoms], Why::Meaning);
        for _ in 0..setup.extra {
            builder.add_var(Meaning::Never);
        }

        // Atoms, each with one of its bodies.
        let mut supports: Vec<(u32, u32)> = Vec::new();
        let mut rules_of: Vec<Vec<Support>> = Vec::new();
        rules_of.resize_with(if eithers.is_empty() { 0 } else { atoms }, Vec::new);
        // Constraints wait until it is known which bodies have variables.
        let mut forbidden: Vec<(usize, Why)> = Vec::new();
        for (i, rule) in rules[..rules.len() - names.extra].iter().enumerate() {
            if let Head::Atom(atom) = &rule.head {
                if is_native(names.hidden.of(*atom), &natives) {
                    continue;
                }
            }
            let is_omitted = is_proving && builder.is_omitted(rule);
            if let Head::Constraint = &rule.head {
                forbidden.push((i, if is_omitted { Why::Meaning } else { Why::Constraint }));
                continue;
            }
            let body = builder.body(rule);
            let lit = builder.bodies.lit(body);
            if !eithers.is_empty() {
                let heads = match &rule.head {
                    Head::Constraint => &[][..],
                    Head::Atom(atom) => std::slice::from_ref(atom),
                    Head::Among(choice) => &choice.atoms[..],
                };
                for atom in heads.iter() {
                    rules_of[*atom].push(Support { rule: i, body: lit });
                }
            }
            match &rule.head {
                Head::Constraint => {}
                Head::Atom(atom) => {
                    let is_plain = !is_proving || !is_omitted && builder.hidden[*atom].is_none();
                    let why = match defined(names.hidden.of(*atom)) {
                        Some(it) => it,
                        None if is_plain => Why::Rule,
                        None => Why::Meaning,
                    };
                    builder.solver.add(&[negate(lit), 2 * *atom], why);
                    supports.push((*atom as u32, body as u32));
                }
                Head::Among(choice) => {
                    supports.extend(choice.atoms.iter().map(|it| (*it as u32, body as u32)));
                    builder.bounds(lit, &choice.atoms, choice.lower, choice.upper, is_omitted);
                }
            }
        }
        for (i, why) in forbidden {
            builder.forbid(&rules[i], why);
        }
        // What supports an atom while its loop is looked at: a head in the same loop may be false without it.
        let mut in_loops = if eithers.is_empty() { Vec::new() } else { supports.clone() };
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
                builder.forbid(&rule, Why::Constraint);
                builder.leading = NONE;
            }
            for (k, atom) in parts.atoms.iter().enumerate() {
                let mut needs = it.neg.clone();
                needs.extend_from_slice(&parts.needs[k]);
                rule.neg = needs.clone();
                let body = builder.body(&rule);
                let lit = builder.bodies.lit(body);
                rules_of[*atom].push(Support { rule: rules.len() + i, body: lit });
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
                    list.push((*atom as u32, builder.body(&rule) as u32));
                }
            }
        }
        let supports = grouped(atoms, supports);
        let mut clause = Vec::new();
        for atom in 0..atoms {
            if is_native(names.hidden.of(atom), &natives) {
                continue;
            }
            clause.clear();
            clause.push(2 * atom + 1);
            clause.extend(supports.of(atom).iter().map(|it| builder.bodies.lit(*it as usize)));
            let why = match defined(names.hidden.of(atom)) {
                Some(it) => it,
                None if is_proving && builder.hidden[atom].is_none() => Why::Loop(vec![atom]),
                None => Why::Meaning,
            };
            builder.solver.add(&clause, why);
        }
        let sums = Sums::new(names.weights, names.hidden, &natives);
        for (greater, less) in sums.pairs() {
            builder.solver.add(&[2 * greater + 1, 2 * less], Why::Total);
        }
        for it in setup.clauses.iter() {
            builder.solver.add(it, Why::Meaning);
        }
        let mut helpers: Vec<Helped> = std::mem::take(&mut setup.helpers).into_iter().map(|it| Helped::new(it, false)).collect();
        for it in std::mem::take(&mut setup.linear) {
            helpers.push(Helped::new(Box::new(it), true));
        }
        if !setup.edges.is_empty() {
            helpers.push(Helped::new(Box::new(Acyclic::new(std::mem::take(&mut setup.edges))), true));
        }
        let mut weights = names.costs.to_vec();
        let mut at = 0;
        while at < helpers.len() && !builder.solver.is_closed {
            let solver = &mut builder.solver;
            // It is there to see what follows from facts.
            if solver.propagate().is_some() {
                solver.is_closed = true;
                break;
            }
            let (wanted, linear) = helpers[at].init(solver);
            for (lit, weight, priority) in wanted {
                let var = solver.add_var();
                solver.add_anywhere(&[2 * var + 1, lit], true);
                solver.add_anywhere(&[2 * var, negate(lit)], true);
                weights.push((var, weight, priority));
            }
            helpers.extend(linear.into_iter().map(|it| Helped::new(Box::new(it), true)));
            at += 1;
        }
        let has_costs = !weights.is_empty();
        builder.solver.goes_by_use = !has_costs;
        let mut costs = Costs::new(weights);
        if let Some(it) = &setup.bound {
            costs.limit(&it[..it.len().min(costs.priorities.len())], false);
        }
        for it in costs.cheap() {
            builder.solver.prefer(it);
        }
        let shared = builder.solver.var_count();
        let mut tag = NONE;
        if !is_rising && !is_proving && (setup.is_two_step || setup.lemmas.is_some() || helpers.iter().any(|it| !it.is_built_in)) {
            tag = 2 * builder.solver.add_var();
            setup.assumptions.insert(0, tag);
            costs.given = tag;
        }
        let mut cards = builder.cards;
        cards.start();
        let in_inner = inner::needed(atoms, &loop_of, &mut eithers.iter().enumerate().map(|(i, _)| &names.parts[i].atoms[..]));
        let loops = Loops::new(if eithers.is_empty() { supports } else { grouped(atoms, in_loops) }, &builder.bodies);
        let bodies = if setup.lemmas.is_some() { lemmas::meanings(&builder.bodies, atoms) } else { Default::default() };
        Way {
            bodies,
            rules,
            eithers,
            rules_of,
            in_inner,
            loop_of,
            inner: None,
            is_looking: false,
            marks: Vec::new(),
            names,
            atoms,
            solver: builder.solver,
            loops,
            counters: Counters { costs, sums, cards, tallies: Tallies::new() },
            is_rising,
            assumed: Vec::new(),
            checked: 0,
            best: None,
            goal: if has_costs && !setup.is_listing { Goal::Optimum(None) } else { Goal::All },
            meanings: builder.meanings,
            lists: builder.lists,
            answers: 0,
            excluded: Vec::new(),
            moves: 0,
            was_forced: false,
            deriver: None,
            restarts: 0,
            until_restart: 100,
            until_trade: team::TRADE,
            turn: if has_costs { TURN } else { team::ALONE },
            pace: 100,
            is_slowing: !has_costs,
            halt: None,
            seat: None,
            shared,
            setup,
            helpers,
            held: 0,
            core: Vec::new(),
            is_refuted: false,
            known: None,
            pending: None,
            late: Vec::new(),
            settled: None,
            tag,
        }
    }

    /// Notes what holds at the root, if that is so in all answers.
    pub(crate) fn note_settled(&mut self) {
        if !self.setup.is_settling || !self.setup.clauses.is_empty() || self.setup.bound.is_some() {
            return;
        }
        let solver = &self.solver;
        let of = |it: usize| if solver.value(2 * it) != Value::Open && solver.level_of(2 * it) == 0 { Some(solver.value(2 * it) == Value::True) } else { None };
        self.settled = Some((0..self.atoms).map(of).collect());
    }

    /// Looks for all answers that cost no more than this.
    pub(crate) fn go_on(&mut self, costs: &[i64], mode: Mode, project: Option<Vec<usize>>) {
        self.setup.assumptions.retain(|it| *it != self.tag);
        self.solver.add_anywhere(&[negate(self.tag)], true);
        self.tag = 2 * self.solver.add_var();
        self.setup.assumptions.insert(0, self.tag);
        self.counters.costs.given = self.tag;
        self.counters.costs.limit(costs, false);
        self.goal = Goal::Optima;
        self.setup.mode = mode;
        self.setup.project = project;
        self.held = 0;
        self.checked = 0;
        self.core.clear();
        self.is_refuted = false;
        self.known = None;
    }

    /// Another way has found an answer that costs this.
    pub(crate) fn improve(&mut self, goal: Goal, costs: &[i64]) {
        self.goal = goal;
        self.counters.costs.limit(costs, true);
        if self.is_rising {
            // The new bound is only looked at there.
            self.finish();
            if let Some(clause) = self.pending.take() {
                self.solver.remind(clause);
            }
        }
    }

    /// Propagates until nothing follows, from clauses, loops or costs.
    pub(crate) fn settle(&mut self) -> Option<usize> {
        if self.pending.is_some() {
            return self.pending.take();
        }
        'again: loop {
            if let Some(it) = self.solver.propagate() {
                return Some(it);
            }
            if self.solver.is_closed {
                return None;
            }
            let cut = self.solver.take_cut();
            if cut != NONE {
                self.checked = 0;
                self.held = 0;
            }
            for it in self.helpers.iter_mut() {
                it.went_back(&mut self.solver, cut);
            }
            self.loops.went_back(cut);
            self.counters.costs.went_back(cut);
            self.counters.tallies.went_back(cut);
            self.counters.sums.went_back(cut);
            self.counters.cards.went_back(cut);
            let length = self.solver.trail.len();
            if let Some(it) = self.counters.cards.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some(it) = self.counters.sums.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some(it) = self.counters.tallies.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            // What is too much for the best answer would tell little about what an answer costs at least.
            let is_paying = !self.is_rising || self.solver.is_at_root();
            if let (true, Some(clause)) = (is_paying, self.counters.costs.propagate(&mut self.solver)) {
                return Some(self.solver.store_passing(&clause));
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some((clause, group)) = self.loops.find(&self.solver) {
                if let Some(it) = self.solver.learn_here(clause, Why::Loop(group)) {
                    return Some(it);
                }
                continue;
            }
            for it in self.helpers.iter_mut() {
                let found = it.propagate(&mut self.solver);
                if found.is_some() {
                    return found;
                }
                if self.solver.trail.len() > length || self.solver.is_closed {
                    continue 'again;
                }
            }
            return None;
        }
    }

    /// Asks the helpers whether this is an answer. It gives `None` if so, and otherwise a clause that is false, if any.
    pub(crate) fn check(&mut self) -> Option<Option<usize>> {
        let length = self.solver.trail.len();
        for it in self.helpers.iter_mut() {
            if !it.helper.checks().at_total {
                continue;
            }
            let found = it.check(&mut self.solver);
            if found.is_some() || self.solver.is_closed || self.solver.trail.len() > length || !self.solver.is_total() {
                return Some(found);
            }
        }
        None
    }

    pub(crate) fn finish(&mut self) {
        self.solver.undo(0);
        let cut = self.solver.take_cut();
        if cut != NONE {
            self.loops.went_back(cut);
            self.counters.costs.went_back(cut);
            self.counters.tallies.went_back(cut);
            self.counters.sums.went_back(cut);
            self.counters.cards.went_back(cut);
            self.checked = 0;
            self.held = 0;
            for it in self.helpers.iter_mut() {
                it.went_back(&mut self.solver, cut);
            }
        }
    }

    pub(crate) fn is_stopped(&self) -> bool {
        self.helpers.iter().any(|it| it.helper.failure()) || self.setup.stop.as_ref().is_some_and(|it| it.load(Ordering::Relaxed))
    }

    /// Assumes the next of the setup's literals. If that is false, then this says which of them are to blame. It gives
    /// `false` if all are true.
    fn hold(&mut self) -> bool {
        while self.held < self.setup.assumptions.len() {
            let lit = self.setup.assumptions[self.held];
            match self.solver.value(lit) {
                Value::True => self.held += 1,
                Value::Open => {
                    self.solver.assume(lit);
                    return true;
                }
                Value::False => {
                    let (clause, _) = self.solver.core(lit, &self.counters);
                    self.core = clause.iter().map(|it| negate(*it)).collect();
                    self.core.sort();
                    self.core.dedup();
                    self.core.retain(|it| *it != self.tag);
                    self.is_refuted = true;
                    return true;
                }
            }
        }
        false
    }

    pub(crate) fn decide(&mut self) -> bool {
        let hints = &self.setup.hints;
        let hinted = if !hints.is_empty() { helpers::choose(hints, &self.solver) } else { None };
        let mut wanted = match hinted {
            Some((level, _, lit)) if level > 0 => Some(lit),
            _ => None,
        };
        if wanted.is_none() {
            while let Some(lit) = self.solver.pick() {
                if !hints.is_empty() && helpers::is_last(hints, &self.solver, lit / 2) {
                    self.late.push(lit / 2);
                    continue;
                }
                if let Some((0, score, hlit)) = hinted {
                    if score > self.solver.activity(lit / 2) {
                        self.solver.put_back(lit / 2);
                        wanted = Some(hlit);
                        break;
                    }
                }
                wanted = Some(match helpers::sign(hints, &self.solver, lit / 2) {
                    Some(it) => 2 * (lit / 2) + !it as usize,
                    None => lit,
                });
                break;
            }
            if wanted.is_none() {
                if let Some((_, _, hlit)) = hinted {
                    wanted = Some(hlit);
                }
            }
            for var in std::mem::take(&mut self.late) {
                if wanted.is_none() {
                    wanted = Some(match helpers::sign(hints, &self.solver, var) {
                        Some(it) => 2 * var + !it as usize,
                        None => 2 * var + !self.solver.liked(var) as usize,
                    });
                }
                self.solver.put_back(var);
            }
        }
        let usual = match wanted {
            Some(it) => it,
            None => return false,
        };
        let mut lit = usual;
        for it in self.helpers.iter_mut() {
            if it.helper.decides() {
                lit = it.decide(&mut self.solver, usual);
                if lit != usual {
                    break;
                }
            }
        }
        if self.solver.value(lit) != Value::Open {
            lit = usual;
        }
        if lit != usual {
            self.solver.put_back(usual / 2);
        }
        self.solver.decide(lit);
        true
    }

    /// The next answer, or `None` once there are no more.
    pub(crate) fn next(&mut self) -> Event {
        let end = self.solver.work + self.turn;
        loop {
            if self.solver.is_closed || self.is_refuted {
                return Event::Done;
            }
            if self.is_stopped() {
                return Event::Stopped;
            }
            if let Some(conflict) = self.settle() {
                self.resolve(conflict);
                self.until_restart = self.until_restart.saturating_sub(1);
                self.until_trade = self.until_trade.saturating_sub(1);
                continue;
            }
            if self.solver.is_closed {
                return Event::Done;
            }
            if self.is_halted() {
                return Event::Pause;
            }
            if (self.goal.is_optimum() || self.setup.threads > 1) && self.solver.work > end {
                if self.halt.is_none() {
                    self.turn += self.turn / 2;
                }
                return Event::Pause;
            }
            if self.until_trade == 0 {
                self.trade();
                continue;
            }
            if self.until_restart != 0 && self.solver.is_full() {
                // Going back each time would lose too much.
                self.solver.forget();
                continue;
            }
            if self.until_restart == 0 {
                self.restarts += 1;
                self.until_restart = if self.is_slowing { slow(self.pace, self.restarts) } else { self.pace * luby(self.restarts) };
                self.solver.undo(0);
                self.trade();
                self.solver.forget();
                self.grow(&[]);
                continue;
            }
            if self.held < self.setup.assumptions.len() && self.hold() {
                continue;
            }
            if self.is_rising && self.assume() {
                continue;
            }
            if self.is_looking {
                match self.look_inside() {
                    Found::Nothing => {}
                    Found::Stopped => return if self.is_halted() { Event::Pause } else { Event::Stopped },
                    Found::Lost(lost) => {
                        self.learn_lost(&lost);
                        continue;
                    }
                }
            }
            if self.decide() {
                continue;
            }
            if let Some(found) = self.check() {
                self.pending = found;
                continue;
            }
            if self.is_stopped() {
                return Event::Stopped;
            }

            match self.look_inside() {
                Found::Nothing => {}
                Found::Stopped => return if self.is_halted() { Event::Pause } else { Event::Stopped },
                Found::Lost(lost) => {
                    self.learn_lost(&lost);
                    continue;
                }
            }

            let mut model = Vec::new();
            for atom in 0..self.atoms {
                model.push(self.solver.value(2 * atom) == Value::True);
            }
            self.fill(&mut model);
            let solver = &self.solver;
            let costs = self.counters.costs.of(&|it| if it < model.len() { model[it] } else { solver.value(2 * it) == Value::True });
            if self.counters.costs.is_too_much(&costs) {
                // Some group has more true literals than its outputs can tell.
                self.solver.undo(0);
                if !self.grow(&[]) {
                    panic!("a cost is lost");
                }
                continue;
            }
            let mut steps = Vec::new();
            if !self.eithers.is_empty() {
                match smaller::find(self.rules, self.eithers, &model, &|| self.is_stopped() || self.is_halted()) {
                    None => return if self.is_stopped() { Event::Stopped } else { Event::Pause },
                    Some(Ok(it)) => steps = it,
                    Some(Err(inside)) => {
                        let lost: Vec<usize> = (0..self.atoms).filter(|it| model[*it] && !inside[*it]).collect();
                        self.learn_lost(&lost);
                        continue;
                    }
                }
            }
            if self.answers == 0 && self.best.is_none() {
                self.note_settled();
            }
            self.was_forced = self.solver.decisions().iter().all(|it| self.setup.assumptions.contains(it));
            if let Goal::Optimum(best) = &mut self.goal {
                *best = Some((0..self.atoms).filter(|it| self.names.is_named[*it] && model[*it]).collect());
                self.counters.costs.limit(&costs, true);
                self.best = Some(costs.clone());
            } else if self.setup.mode != Mode::Answers || self.setup.project.is_some() {
                self.advance(&model);
            } else {
                self.exclude(&model);
            }
            if self.is_rising {
                // The new bound is only looked at there.
                self.solver.undo(0);
            }
            let order = if self.eithers.is_empty() {
                let (rules, atoms) = (self.rules, model.len());
                self.deriver.get_or_insert_with(|| Deriver::new(rules, atoms)).order(&model)
            } else {
                Vec::new()
            };
            return Event::Answer(Answer { model, order, steps, costs, known: self.known.clone() });
        }
    }

    /// What finds those of these atoms that lack support.
    pub(crate) fn inner_of(&self, atoms: &[usize]) -> Inner {
        let (rules, eithers, parts) = (self.rules, self.eithers, self.names.parts);
        let given = inner::Given {
            rules_of: &self.rules_of,
            loop_of: &self.loop_of,
            heads: &|i| (&eithers[i].heads[..], &parts[i].atoms[..]),
            either: &|i| i.checked_sub(rules.len()),
            pos: &|i| pos_of(rules, eithers, i),
        };
        Inner::new(atoms, &given, &self.solver)
    }

    /// Atoms that lack support, in loops with several heads of a disjunction.
    fn look_inside(&mut self) -> Found {
        if self.in_inner.is_empty() {
            return Found::Nothing;
        }
        let mut inner = self.inner.take().unwrap_or_else(|| self.inner_of(&self.in_inner));
        let found = inner.find(&self.solver, &|| self.is_stopped() || self.is_halted());
        self.inner = Some(inner);
        self.is_looking = matches!(found, Found::Lost(_));
        found
    }

    /// Learns that some of these atoms, of which none is false, need support from elsewhere.
    fn learn_lost(&mut self, lost: &[usize]) {
        let (clause, group) = self.lost_clause(lost);
        if let Some(conflict) = self.solver.learn_here(clause, Why::Loop(group)) {
            self.resolve(conflict);
        }
        self.until_restart = self.until_restart.saturating_sub(1);
    }

    /// The clause which says that one of the atoms is false or has support, with the atoms.
    fn lost_clause(&mut self, lost: &[usize]) -> (Vec<Lit>, Vec<usize>) {
        const NOWHERE: u32 = u32::MAX;
        let mut marks = std::mem::take(&mut self.marks);
        marks.resize(self.atoms, NOWHERE);
        for (i, it) in lost.iter().enumerate() {
            marks[*it] = i as u32;
        }
        let is_true = |lit: Lit| self.solver.value(lit) == Value::True;
        let holds = |it: &Support| self.solver.value(it.body) != Value::False;
        let marked = |it: &Support, marks: &[u32]| -> Vec<usize> {
            let all = pos_of(self.rules, self.eithers, it.rule).iter().map(|it| marks[*it]);
            all.filter(|it| *it != NOWHERE).map(|it| it as usize).collect()
        };
        let mut edges: Vec<Vec<usize>> = Vec::new();
        for atom in lost.iter() {
            let all = self.rules_of[*atom].iter().filter(|it| holds(it));
            edges.push(all.flat_map(|it| marked(it, &marks)).collect());
        }
        // The first component needs nothing of the others. All else that is lost may only follow from it.
        let mut group: Vec<usize> = components::find(&edges).into_iter().next().unwrap_or_default().into_iter().map(|it| lost[it]).collect();
        group.sort();
        lost.iter().for_each(|it| marks[*it] = NOWHERE);
        group.iter().for_each(|it| marks[*it] = 0);
        let mut clause = Vec::new();
        for atom in group.iter() {
            for it in self.rules_of[*atom].iter() {
                if !marked(it, &marks).is_empty() {
                    continue;
                }
                if !holds(it) {
                    clause.push(it.body);
                } else if it.rule >= self.rules.len() {
                    let i = it.rule - self.rules.len();
                    let heads = self.eithers[i].heads.iter().zip(self.names.parts[i].atoms.iter());
                    clause.extend(heads.into_iter().find(|it| is_true(2 * *it.0) && marks[*it.1] == NOWHERE).map(|it| 2 * *it.0 + 1));
                }
            }
        }
        group.iter().for_each(|it| marks[*it] = NOWHERE);
        self.marks = marks;
        clause.sort();
        clause.dedup();
        let first = group.iter().find(|it| is_true(2 * **it)).unwrap_or(&group[0]);
        clause.insert(0, 2 * *first + 1);
        (clause, group)
    }

    /// Works out the atoms that say what the first items of a sum come to. The search has done without them, but the rules
    /// that an answer is checked with have them.
    pub(crate) fn fill(&self, model: &mut [bool]) {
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
        for (atom, it) in self.names.hidden.iter() {
            // What depends on itself has rules in the search, and these may be true with less, until that is found out.
            if let Hidden::Sum(sum, count, least) = it {
                if self.names.recursive[sum] {
                    continue;
                }
                model[atom] = totals[sum][count] >= least;
            }
        }
    }

    /// Rules out this answer. All else follows from what was decided, so it is enough to change that.
    fn exclude(&mut self, model: &[bool]) {
        let mut clause: Vec<Lit> = self.solver.decisions().iter().map(|it| negate(*it)).collect();
        let mut id = NONE;
        if self.solver.log.is_some() {
            let answer: Vec<Lit> = (0..self.atoms).filter(|it| self.names.is_named[*it]).map(|it| if model[it] { 2 * it + 1 } else { 2 * it }).collect();
            id = self.solver.note_answer(&answer, self.answers, &clause, &self.counters);
        }
        self.answers += 1;
        if clause.is_empty() {
            self.solver.is_closed = true;
            return;
        }
        self.solver.undo(clause.len() - 1);
        if self.moves != self.solver.moves {
            self.moves = self.solver.moves;
            self.excluded.clear();
        }
        // Whatever else began with the same decisions is ruled out by this, too.
        while let Some(last) = self.excluded.last() {
            if !last.1.ends_with(&clause) {
                break;
            }
            self.solver.drop(last.0);
            self.excluded.pop();
        }
        let decided = clause.clone();
        let clause = self.solver.learn(&mut clause, id);
        if clause != NONE {
            self.solver.keep(clause);
            self.excluded.push((clause, decided));
        }
    }

    /// Asks for an answer that tells more about the atoms that matter.
    fn advance(&mut self, model: &[bool]) {
        let atoms = self.setup.project.clone().unwrap_or_default();
        let mode = self.setup.mode;
        let known: Vec<bool> = match (&self.known, mode) {
            (Some(all), Mode::Brave) => all.iter().zip(atoms.iter()).map(|(it, atom)| *it || model[*atom]).collect(),
            (Some(all), Mode::Cautious) => all.iter().zip(atoms.iter()).map(|(it, atom)| *it && model[*atom]).collect(),
            _ => atoms.iter().map(|it| model[*it]).collect(),
        };
        let mut clause: Vec<Lit> = Vec::new();
        for (atom, it) in atoms.iter().zip(known.iter()) {
            match mode {
                Mode::Answers => clause.push(2 * *atom + *it as usize),
                Mode::Brave if !*it => clause.push(2 * *atom),
                Mode::Cautious if *it => clause.push(2 * *atom + 1),
                _ => {}
            }
        }
        if mode != Mode::Answers {
            self.known = Some(known);
        }
        self.answers += 1;
        if self.tag != NONE {
            clause.push(negate(self.tag));
        }
        if clause.is_empty() {
            self.solver.is_closed = true;
            return;
        }
        self.solver.add_later(&clause);
    }
}
