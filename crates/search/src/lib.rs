//! Looks for stable models of a ground program. Nothing here is trusted by the proof of `stable`,
//! which checks each answer.
//!
//! Each atom is true exactly if a body that supports it is, which clauses say. `loops` rules out atoms that only
//! support each other. `sums` tells what atoms about sums say, in place of the rules for them if those are
//! many. If there are disjunctions, `smaller` tells whether a set is minimal. If answers have costs, `costs` rules out those that cost too much.
//!
//! There are two ways to the least cost, which take turns, so that a problem takes at most about twice as long as with the
//! better one. They share only the best answer. One looks for ever cheaper answers. The other assumes that nothing that
//! costs more is true, and raises what an answer costs at least each time that this fails. It gets less time if it has far
//! to go.

mod cards;
mod costs;
mod encode;
mod fast;
mod fill;
mod heap;
pub mod helpers;
mod inner;
mod lemmas;
mod loops;
mod order;
mod proof;
mod smaller;
mod solver;
mod sums;
mod tallies;
mod team;
mod way;

use cards::Cards;
use costs::Costs;
pub use lemmas::Sink;
pub use helpers::{Checks, Helper, Hint, Linear, Modifier, View};
use minimal::{Either, Step};
use proof::Goal;
pub use proof::{Hidden, Kinds, Names, Parts};
pub use team::{Crew, Job, manner};
pub use solver::{Lit, Solver, Value, negate};
use solver::NONE;
pub use order::{Deriver, Follower};
use stable::{Head, Rule};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use sums::Sums;
use tables::components;
use tallies::Tallies;
pub use encode::Bodies;
use encode::Support;
use way::{Way, luby};

/// How many clauses one way to the least cost looks at before it is the other's turn. Each has half as much again the next
/// time.
const TURN: usize = if team::IS_HASTY { 4 } else { 500_000 };

/// A least cost is far from the best answer if it would take more turns like the last one than this, or more groups, and if
/// no fewer literals may still raise it than at first.
const FAR: i64 = 8;
/// How many times as much work the other way may do then. This doubles each time that it is still far, up to the second.
const SHARE: usize = 4;
const MOST_SHARE: usize = 64;

/// The strongly connected components of a graph, where each node has a list of others.
pub fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    components::find(edges)
}

pub struct Answer {
    /// For each atom, whether it is true.
    pub model: Vec<bool>,
    /// The same, with 64 atoms to a word.
    pub bits: Vec<u64>,
    /// If there are disjunctions, why no smaller set would do.
    pub steps: Vec<Step>,
    /// What it costs, by priority, with the highest one first.
    pub costs: Vec<i64>,
    /// With `Mode::Brave` and `Mode::Cautious`, what is known so far of each of the setup's atoms.
    pub known: Option<Vec<bool>>,
}

/// What to look for.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Mode {
    #[default]
    Answers,
    /// What is true in some answer.
    Brave,
    /// What is true in all.
    Cautious,
}

/// What else a search has to keep to. A proof can't tell of any of this.
#[derive(Default, Clone)]
pub struct Setup {
    pub assumptions: Vec<Lit>,
    /// From, to, and the literal that says that the edge is there.
    pub edges: Vec<(usize, usize, Lit)>,
    pub hints: Vec<Hint>,
    pub helpers: Vec<Box<dyn Helper>>,
    /// Answers that differ only elsewhere count as one. The other modes are about these too.
    pub project: Option<Vec<usize>>,
    pub mode: Mode,
    /// Whether costs only are shown, and nothing cheaper is looked for.
    pub is_listing: bool,
    /// Answers may cost no more than this.
    pub bound: Option<Vec<i64>>,
    /// Clauses that aren't in the program.
    pub clauses: Vec<Vec<Lit>>,
    pub linear: Vec<Linear>,
    /// So many variables come right after the one that is always true. Nothing is about them but what else is here.
    pub extra: usize,
    /// How many threads may work on it, and where they come from. With helpers of others it is just one.
    pub threads: usize,
    pub crew: Option<Arc<dyn Crew>>,
    /// Another thread sets it to end the search.
    pub stop: Option<Arc<AtomicBool>>,
    /// Whether to find out what holds in all answers, as far as propagation tells.
    pub is_settling: bool,
    /// Whether `find_optima` will be asked for all answers of the least cost.
    pub is_two_step: bool,
    /// Where to tell what was learned.
    pub lemmas: Option<Arc<dyn Sink>>,
}

impl Setup {
    fn is_plain(&self) -> bool {
        self.assumptions.is_empty()
            && self.edges.is_empty()
            && self.hints.is_empty()
            && self.helpers.is_empty()
            && self.project.is_none()
            && self.mode == Mode::Answers
            && !self.is_listing
            && self.bound.is_none()
            && self.clauses.is_empty()
            && self.linear.is_empty()
    }
}

/// How much work a search was.
#[derive(Clone, Copy, Default, Debug)]
pub struct Effort {
    pub choices: usize,
    pub conflicts: usize,
    pub restarts: usize,
    pub variables: usize,
    /// How many threads may work on it, and which of them found out how it ends.
    pub threads: usize,
    pub winner: usize,
    /// How many seconds all threads but the first were at work.
    pub helped: f64,
}

pub struct Search<'a> {
    ways: Vec<Way<'a>>,
    /// Whose turn it is.
    now: usize,
    names: &'a Names<'a>,
    is_proving: bool,
    /// What ways did that are gone.
    spent: Effort,
    /// There is only one way.
    is_single: bool,
    /// The least cost that was known when the way that raises it had its last turn, and whether that is far from the best
    /// answer.
    rose: Vec<i64>,
    is_far: bool,
    /// A priority, and how many literals might raise its least cost at first.
    open: Option<(usize, usize)>,
    /// How many times as much work the other way may do then.
    share: usize,
    threads: usize,
    /// Where threads come from, if there is to be more than one.
    crew: Option<Arc<dyn Crew>>,
    /// Whether each thread has a way of its own, and how long the next round is.
    is_team: bool,
    round: usize,
    winner: usize,
    helped: f64,
    pub is_stopped: bool,
}

enum Event {
    Answer(Answer),
    /// There are no more answers.
    Done,
    /// Its turn is over.
    Pause,
    Stopped,
}

/// What can tell why it set a literal, once that matters.
#[derive(Clone)]
struct Counters {
    costs: Costs,
    sums: Sums,
    cards: Cards,
    tallies: Tallies,
}

impl Counters {
    /// For a solver that only has clauses.
    fn none() -> Counters {
        Counters { costs: Costs::new(Vec::new()), sums: Sums::new(&[], &Kinds::new([].into_iter()), &[]), cards: Cards::new(), tallies: Tallies::new() }
    }
}

impl<'a> Search<'a> {
    /// With `is_proving`, `write_proof` can tell why there are no more answers. If answers have costs, each is cheaper than the
    /// one before.
    pub fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool) -> Search<'a> {
        Search::with(rules, eithers, names, is_proving, Setup::default())
    }

    pub fn with(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool, setup: Setup) -> Search<'a> {
        let has_costs = !names.costs.is_empty();
        let is_single = !setup.is_plain();
        let threads = setup.threads;
        let crew = setup.crew.clone().filter(|_| threads > 1);
        Search {
            ways: vec![Way::new(rules, eithers, names, is_proving, has_costs && !is_single, setup)],
            now: 0,
            names,
            is_proving,
            is_single,
            is_stopped: false,
            rose: Vec::new(),
            is_far: false,
            open: None,
            share: SHARE,
            threads,
            crew,
            is_team: false,
            round: 0,
            winner: 0,
            helped: 0.0,
            spent: Effort::default(),
        }
    }

    fn effort_of(way: &Way) -> Effort {
        Effort { choices: way.solver.choices, conflicts: way.solver.conflicts, restarts: way.restarts, variables: way.solver.var_count(), ..Effort::default() }
    }

    pub fn effort(&self) -> Effort {
        let mut out = self.spent;
        (out.threads, out.winner, out.helped) = (self.threads.max(1), self.winner, self.helped);
        for it in self.ways.iter() {
            let own = Search::effort_of(it);
            out.choices += own.choices;
            out.conflicts += own.conflicts;
            out.restarts += own.restarts;
            out.variables = own.variables;
        }
        out
    }

    /// What each atom is in all answers, as far as that was known when the first one was found.
    pub fn settled(&self) -> Option<&Vec<Option<bool>>> {
        self.ways.iter().find_map(|it| it.settled.as_ref())
    }

    /// What answers were found to cost at least, one after the other.
    pub fn lowers(&self) -> Vec<Vec<i64>> {
        if self.ways[0].is_rising { self.ways[0].counters.costs.lowers() } else { Vec::new() }
    }

    /// Which assumptions contradict each other, once there are no more answers. Without any, there would be none either way.
    pub fn core(&self) -> &[Lit] {
        &self.ways[self.now].core
    }

    /// Rules out answers in which all of these are false, from now on.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        for way in self.ways.iter_mut() {
            way.setup.clauses.push(lits.to_vec());
            way.solver.add_later(lits);
        }
    }

    /// The solver, for example to see what is settled already.
    pub fn solver(&self) -> &Solver {
        &self.ways[self.now].solver
    }

    /// Tells the helpers that all is undone.
    pub fn finish(&mut self) {
        for way in self.ways.iter_mut() {
            way.finish();
        }
    }

    /// The next answer, or `None` once there are no more.
    pub fn next(&mut self) -> Option<Answer> {
        loop {
            if self.is_team {
                match self.play() {
                    team::Outcome::Answer(it) => return Some(it),
                    team::Outcome::Done => return None,
                    team::Outcome::Stopped => {
                        self.is_stopped = true;
                        return None;
                    }
                    team::Outcome::Nothing => continue,
                }
            }
            match self.ways[self.now].next() {
                Event::Answer(it) => {
                    self.tell_cost(&it);
                    return Some(it);
                }
                Event::Done => return None,
                Event::Stopped => {
                    self.is_stopped = true;
                    return None;
                }
                Event::Pause => {}
            }
            if self.is_single || !self.ways[self.now].goal.is_optimum() {
                if self.may_team() {
                    self.start_team();
                }
                continue;
            }
            if self.ways.len() == 1 {
                let first = &self.ways[0];
                let setup = Setup {
                    stop: first.setup.stop.clone(),
                    clauses: first.setup.clauses.clone(),
                    is_settling: first.setup.is_settling,
                    is_two_step: first.setup.is_two_step,
                    threads: first.setup.threads,
                    crew: first.setup.crew.clone(),
                    lemmas: first.setup.lemmas.clone(),
                    ..Setup::default()
                };
                let mut other = Way::new(first.rules, first.eithers, self.names, self.is_proving, false, setup);
                if let Some(costs) = &first.best {
                    other.improve(first.goal.clone(), costs);
                }
                self.ways.push(other);
            }
            self.note_rise();
            // One that has far to go gets a part of the time only.
            let stays = self.now == 1 && self.is_far && self.ways[1].solver.work < self.share * self.ways[0].solver.work;
            if !stays {
                self.now = 1 - self.now;
            }
            if self.may_team() && self.ways.iter().map(|it| it.solver.work).sum::<usize>() > team::TOGETHER {
                self.start_team();
            }
        }
    }

    /// Finds out whether the way that raises the least cost is still far from the best answer, once its turn is over.
    fn note_rise(&mut self) {
        let Some(best) = self.ways.get(1).and_then(|it| it.best.as_ref()) else { return };
        if self.now != 0 || !self.ways[0].is_rising {
            return;
        }
        let costs = &self.ways[0].counters.costs;
        let now = costs.least();
        let level = (0..now.len()).find(|it| now[*it] != best[*it]).unwrap_or(0);
        // If each group has many literals, then few are left soon, however bad the best answer still is.
        let open = costs.at(level).len();
        let first = match self.open {
            Some((of, first)) if of == level => first,
            _ => open,
        };
        self.open = Some((level, first));
        if let (Some(before), Some(step)) = (self.rose.get(level), costs.last_step()) {
            let gap = best[level] - now[level];
            self.is_far = gap > FAR * (now[level] - before).max(step) && open >= first;
            self.share = if self.is_far { (2 * self.share).min(MOST_SHARE) } else { SHARE };
        }
        self.rose = now.to_vec();
    }

    /// Tells the other ways what this answer costs.
    fn tell_cost(&mut self, answer: &Answer) {
        for i in 0..self.ways.len() {
            if i != self.now {
                let goal = self.ways[self.now].goal.clone();
                self.ways[i].improve(goal, &answer.costs);
            }
        }
    }

    /// Finds out what follows without a decision, before the search.
    pub fn simplify(&mut self) {
        let way = &mut self.ways[0];
        if !way.setup.is_settling || !way.helpers.is_empty() || way.solver.is_closed {
            return;
        }
        way.pending = way.settle();
        if way.pending.is_none() && !way.solver.is_closed {
            way.note_settled();
        }
    }

    /// Whether the last answer was the last one there is, as far as that shows without a search.
    pub fn is_spent(&mut self) -> bool {
        let way = &mut self.ways[self.now];
        // Consequences may be complete before the answers are. As clingo does, this only looks at the answers.
        if way.setup.mode == Mode::Answers && (way.solver.is_closed || way.is_refuted) {
            return true;
        }
        if self.is_proving || way.helpers.iter().any(|it| !it.is_built_in) {
            return false;
        }
        if way.was_forced {
            return true;
        }
        // Answers that only differ elsewhere were ruled out along with the last one.
        if way.goal.is_optimum() || way.setup.mode != Mode::Answers || way.setup.project.is_none() {
            return false;
        }
        way.finish();
        let is_false = |way: &Way| way.setup.assumptions.iter().any(|it| way.solver.value(*it) == Value::False);
        way.pending = way.settle();
        way.pending.is_some() || way.solver.is_closed || is_false(way)
    }

    /// Changes what to look for, before the first answer.
    pub fn look_for(&mut self, mode: Mode, project: Option<Vec<usize>>) {
        for way in self.ways.iter_mut() {
            way.setup.mode = mode;
            way.setup.project = project.clone();
        }
    }

    /// Looks for all answers that cost no more than this from now on, which has to be the least that one costs. It takes
    /// the way that found this out.
    pub fn find_optima(&mut self, costs: &[i64], mode: Mode, project: Option<Vec<usize>>) {
        self.finish();
        self.is_team = false;
        self.ways.iter_mut().for_each(|it| it.halt = None);
        // One that can take its bound back keeps all that it has learned.
        let is_open = |it: &Way| it.tag != NONE && !it.solver.is_closed;
        let next = if is_open(&self.ways[self.now]) { Some(self.now) } else { self.ways.iter().position(is_open) };
        if let Some(next) = next {
            self.keep_only(next);
            self.is_single = true;
            return self.ways[0].go_on(costs, mode, project);
        }
        let spent = self.effort();
        let is_rising = self.now == 0 && !self.is_single;
        let old = &mut self.ways[self.now];
        let (rules, eithers) = (old.rules, old.eithers);
        let mut setup = std::mem::take(&mut old.setup);
        setup.helpers = std::mem::take(&mut old.helpers).into_iter().filter(|it| !it.is_built_in).map(|it| it.helper).collect();
        setup.mode = mode;
        setup.project = project;
        let mut way = Way::new(rules, eithers, self.names, self.is_proving, is_rising, setup);
        way.counters.costs.limit(costs, false);
        way.goal = Goal::Optima;
        self.ways = vec![way];
        self.spent = spent;
        self.now = 0;
    }

    /// The priorities of costs, with the highest one first.
    pub fn priorities(&self) -> &[i64] {
        &self.ways[0].counters.costs.priorities
    }

    /// For each loop with several heads of a disjunction, the problem that says whether its atoms support each other. Before
    /// the search.
    pub fn testers(&mut self) -> Vec<String> {
        let way = &mut self.ways[0];
        way.pending = way.settle();
        let mut loops: Vec<usize> = way.in_inner.iter().map(|it| way.loop_of[*it]).collect();
        loops.sort();
        loops.dedup();
        loops.iter().map(|it| way.inner_of(&way.in_inner.iter().copied().filter(|atom| way.loop_of[*atom] == *it).collect::<Vec<usize>>()).text()).collect()
    }

    /// Whether it can prove that there are no more answers, once `next` has found none.
    pub fn has_proof(&self) -> bool {
        self.ways[self.now].solver.log.as_ref().is_some_and(|it| it.end().is_some())
    }

    /// Whether it has answers that `write_proof` can list, though there may be more.
    pub fn has_answers(&self) -> bool {
        let way = &self.ways[self.now];
        way.solver.log.as_ref().is_some_and(|it| it.has_answers(&way.goal))
    }

    /// Writes that proof, or that these are answers if there may be more.
    pub fn write_proof(&self, out: &mut dyn std::io::Write) -> std::io::Result<()> {
        let way = &self.ways[self.now];
        match &way.solver.log {
            Some(log) => log.write(&way.meanings, &way.lists, self.names, &way.goal, out),
            None => Ok(()),
        }
    }
}
