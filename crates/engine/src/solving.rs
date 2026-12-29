//! Looks for the answers of a prepared program.

use crate::Prepared;
use crate::config::Config;
use search::{Answer, Deriver, Follower, Lit, Mode, Names, Search, Setup};
use stable::Follow;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// So many answers are checked as a whole. After that, only what differs from the one before is.
const FEW: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OptMode {
    Opt,
    Enum,
    OptN,
    Ignore,
}

/// An answer that was checked.
pub struct Model {
    /// It is the first, the second and so on.
    pub number: usize,
    pub truth: Vec<bool>,
    /// By priority, with the highest one first.
    pub costs: Vec<i64>,
    pub priorities: Vec<i64>,
    pub is_proven: bool,
    pub mode: Mode,
    /// For `Mode::Brave` and `Mode::Cautious`, each atom that may be a consequence, and whether it is one so far.
    pub known: Option<Vec<(usize, bool)>>,
}

impl Model {
    /// Whether an atom is in what is shown: the answer, or the consequences so far.
    pub fn has(&self, atom: usize) -> bool {
        match &self.known {
            Some(all) => all.iter().any(|it| it.0 == atom && it.1),
            None => self.truth.get(atom).copied().unwrap_or(false),
        }
    }

    pub fn holds(&self, lit: Lit) -> bool {
        match self.truth.get(lit / 2) {
            Some(it) => *it == (lit % 2 == 0),
            // The variable after all atoms is always true, and what doesn't exist never is.
            None => (lit / 2 == self.truth.len()) == (lit % 2 == 0),
        }
    }
}

/// How a solve call ended.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub is_sat: bool,
    pub is_exhausted: bool,
    pub is_interrupted: bool,
}

pub struct Solving<'a> {
    pub(crate) prepared: &'a Prepared,
    pub search: Search<'a>,
    pub(crate) limit: usize,
    pub(crate) is_alone: bool,
    pub(crate) is_two_step: bool,
    pub(crate) is_second: bool,
    pub(crate) mode: Mode,
    pub(crate) project: Option<Vec<usize>>,
    /// All models that were found.
    pub count: usize,
    /// Those of the second step.
    pub optimal: usize,
    pub best: Option<Vec<i64>>,
    /// This looks for nothing better than an answer that costs at most this.
    pub(crate) enough: Option<Vec<i64>>,
    pub outcome: Outcome,
    pub has_costs: bool,
    /// The last answer, once there were a few, along with why it is one.
    pub(crate) last: Option<(Follower, Follow<'a>)>,
    /// What clingo warns of here, since answers may not be what one expects of them.
    pub doubts: Vec<&'static str>,
}

/// What a solve call needs besides the program.
#[derive(Default)]
pub struct Request {
    pub assumptions: Vec<Lit>,
    pub helpers: Vec<Box<dyn search::Helper>>,
    pub stop: Option<Arc<AtomicBool>>,
    /// Where the search may get threads from.
    pub crew: Option<Arc<dyn search::Crew>>,
    pub is_proving: bool,
    /// Clauses that aren't in the program, and weight constraints.
    pub clauses: Vec<Vec<Lit>>,
    pub linear: Vec<search::Linear>,
    /// So many variables come after the atoms and the one that is always true, for these.
    pub extra: usize,
    /// Whether to find out what holds in all answers.
    pub is_settling: bool,
    /// Where to tell what was learned.
    pub lemmas: Option<Arc<dyn search::Sink>>,
    /// Whether no other call comes after this one. Only then does clingo look whether the last answer that was asked for
    /// was the last one there is.
    pub is_alone: bool,
}

impl<'a> Solving<'a> {
    pub fn new(prepared: &'a Prepared, names: &'a Names<'a>, config: &Config, request: Request) -> Result<Solving<'a>, String> {
        let choice = config.opt_mode()?;
        let mut has_costs = !names.costs.is_empty();
        let mut mode = config.mode()?;
        let mut project = config.projects(prepared.projected.is_some())?.map(|by_directive| {
            if by_directive {
                prepared.projected.clone().unwrap_or_default()
            } else {
                prepared.seen()
            }
        });
        if mode != Mode::Answers && project.is_none() {
            project = Some(prepared.projected.clone().unwrap_or_else(|| prepared.seen()));
        }
        let bound = config.bound()?;
        let mut is_two_step = has_costs && (choice.0 == OptMode::OptN || choice.0 == OptMode::Opt && mode != Mode::Answers);
        let mut assumptions = prepared.assumed.clone();
        assumptions.extend_from_slice(&request.assumptions);
        // In the first step, only the least cost matters.
        let late = (mode, project.clone());
        if is_two_step || has_costs && choice.0 == OptMode::Opt {
            mode = Mode::Answers;
            project = None;
        }
        let is_listing = (has_costs || !request.helpers.is_empty()) && choice.0 == OptMode::Enum;
        let setup = Setup {
            assumptions,
            edges: prepared.edges.clone(),
            hints: if config.is_domain() { prepared.hints.clone() } else { Vec::new() },
            helpers: request.helpers,
            project,
            mode,
            is_listing,
            bound,
            clauses: request.clauses,
            linear: request.linear,
            extra: request.extra,
            threads: config.threads(),
            crew: request.crew,
            stop: request.stop,
            is_settling: request.is_settling,
            is_two_step,
            lemmas: request.lemmas,
        };
        let mut limit = match config.models()? {
            Some(it) => it,
            None if has_costs && choice.0 != OptMode::Enum || late.0 != Mode::Answers => 0,
            None => 1,
        };
        let mut doubts = Vec::new();
        let is_optimizing = has_costs && choice.0 == OptMode::Opt;
        if is_optimizing && late.0 != Mode::Answers {
            doubts.push("Optimization: Consequences may depend on enumeration order.");
        }
        if let (true, Mode::Answers, Some(project)) = (is_optimizing, late.0, &late.1) {
            let mut is_projected = vec![false; prepared.count];
            project.iter().for_each(|it| is_projected[*it] = true);
            // An atom that only stands for another literal is as good as that one.
            let mut count = vec![0; prepared.count];
            for rule in prepared.rules.iter() {
                match &rule.head {
                    stable::Head::Atom(it) => count[*it] += 1,
                    stable::Head::Among(it) => it.atoms.iter().for_each(|it| count[*it] += 1),
                    _ => {}
                }
            }
            for rule in prepared.rules.iter() {
                if let (stable::Head::Atom(atom), [], []) = (&rule.head, &rule.pos[..], &rule.neg[..]) {
                    // It costs the same in every answer.
                    is_projected[*atom] = true;
                }
                if let (stable::Head::Atom(atom), [other], []) | (stable::Head::Atom(atom), [], [other]) = (&rule.head, &rule.pos[..], &rule.neg[..]) {
                    if count[*atom] == 1 && is_projected[*other] {
                        is_projected[*atom] = true;
                    }
                }
            }
            if prepared.costs.iter().any(|it| it.0 < prepared.count && !is_projected[it.0]) {
                doubts.push("Projection: Optimization may depend on enumeration order.");
            }
        }
        if config.models()?.is_some_and(|it| it > 0) {
            if is_optimizing {
                doubts.push("#models not 0: optimality of last model not guaranteed.");
            }
            if late.0 != Mode::Answers {
                doubts.push("#models not 0: last model may not cover consequences.");
            }
        }
        let mut search = Search::with(&prepared.rules, &prepared.eithers, names, request.is_proving, setup);
        if !has_costs && !search.priorities().is_empty() && choice.0 != OptMode::Ignore {
            // Only propagators have asked for costs.
            has_costs = true;
            is_two_step = choice.0 == OptMode::OptN || choice.0 == OptMode::Opt && mode != Mode::Answers;
            if is_two_step || choice.0 == OptMode::Opt {
                search.look_for(Mode::Answers, None);
            }
            if config.models()?.is_none() && choice.0 != OptMode::Enum {
                limit = 0;
            }
        }
        Ok(Solving {
            prepared,
            search,
            limit,
            is_alone: request.is_alone,
            is_two_step,
            is_second: !is_two_step,
            mode: late.0,
            project: late.1,
            count: 0,
            optimal: 0,
            best: None,
            enough: if choice.0 == OptMode::Enum { None } else { config.enough() },
            outcome: Outcome::default(),
            has_costs,
            last: None,
            doubts,
        })
    }

    /// Whether an answer costs so little that nobody asked for a better one.
    fn is_enough(&self) -> bool {
        match (&self.best, &self.enough) {
            (Some(best), Some(enough)) if !self.is_second || !self.is_two_step => best[..enough.len().min(best.len())] <= enough[..enough.len().min(best.len())],
            _ => false,
        }
    }

    /// Whether this is an answer. Only these checks are proved, so nothing gets out without one.
    fn is_answer(&mut self, answer: &mut Answer) -> bool {
        let (rules, eithers) = (&self.prepared.rules[..], &self.prepared.eithers);
        if !eithers.is_empty() {
            return minimal::check(rules, eithers, &answer.model, &answer.steps);
        }
        let atoms = answer.model.len();
        if self.count < FEW {
            let order = Deriver::new(rules, atoms).order(&answer.model);
            return stable::check(rules, &answer.model, &order);
        }
        let (follower, checked) = self.last.get_or_insert_with(|| (Follower::new(rules, atoms), Follow::new(rules, atoms)));
        if !(follower.follow(&answer.bits).iter().all(|it| checked.change(it)) && checked.settle()) {
            return false;
        }
        // This is the one that was checked.
        answer.model.copy_from_slice(checked.model());
        true
    }

    /// The next answer, or `None` if there are no more, enough were found, or something stopped it. `outcome` tells which.
    pub fn next(&mut self) -> Result<Option<Model>, String> {
        if self.outcome.is_exhausted || self.outcome.is_interrupted || self.is_enough() {
            return Ok(None);
        }
        let counted = if self.is_two_step { self.optimal } else { self.count };
        if self.is_second && self.limit > 0 && counted >= self.limit {
            self.outcome.is_exhausted = self.is_alone && self.search.is_spent();
            return Ok(None);
        }
        loop {
            let mut answer = match self.search.next() {
                Some(it) => it,
                None if self.search.is_stopped => {
                    self.outcome.is_interrupted = true;
                    return Ok(None);
                }
                None => {
                    if let (false, Some(best)) = (self.is_second, &self.best) {
                        // Now the least cost is known, so this looks for all that cost that.
                        self.is_second = true;
                        self.search.find_optima(best, self.mode, self.project.clone());
                        continue;
                    }
                    self.outcome.is_exhausted = true;
                    return Ok(None);
                }
            };
            if !self.is_answer(&mut answer) {
                return Err("internal error: the search proposed a model that isn't stable".to_string());
            }
            self.count += 1;
            self.outcome.is_sat = true;
            let is_proven = self.is_two_step && self.is_second;
            self.optimal += is_proven as usize;
            // The numbers start again with the answers that cost least.
            let number = if is_proven { self.optimal } else { self.count };
            let priorities = self.search.priorities().to_vec();
            if !answer.costs.is_empty() {
                self.best = Some(answer.costs.clone());
            }
            let known = match (answer.known, &self.project) {
                (Some(all), Some(atoms)) => Some(atoms.iter().copied().zip(all).collect()),
                _ => None,
            };
            let mode = if known.is_some() { self.mode } else { Mode::Answers };
            return Ok(Some(Model { number, truth: answer.model, costs: answer.costs, priorities, is_proven, mode, known }));
        }
    }
}
