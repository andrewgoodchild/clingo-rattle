//! Lets several threads work on the same problem.
//!
//! The search starts with one thread, since most problems are easy. If it takes longer, then the others go on from the
//! same point, each in a way of its own. They work in rounds. A round ends once one of them has found something, or has
//! done enough. Then each gets to know what the best answer costs, and the short clauses that the others have learned.

use crate::{Answer, Effort, Event, Search, Way};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// A part of the work that a thread does.
pub type Job<'a> = Box<dyn FnOnce() + Send + 'a>;

/// What has threads. How to start one depends on what the search is a part of.
pub trait Crew: Send + Sync {
    /// Does all of these at once, and comes back when all are done.
    fn run<'a>(&self, jobs: Vec<Job<'a>>);

    /// The seconds since some moment.
    fn now(&self) -> f64;
}

/// Whether threads start at once and trade after very little work, so that small programs can test them.
pub const IS_HASTY: bool = cfg!(feature = "hasty");

/// How many clauses the first thread looks at before the others start.
pub const ALONE: usize = if IS_HASTY { 3 } else { 3_000_000 };
/// How many each looks at in the first round, and at most in any.
const ROUND: usize = if IS_HASTY { 15 } else { 3_000_000 };
const LONGEST: usize = 60_000_000;

/// How many conflicts there are before the first restart, for one thread after the other.
const PACE: [usize; 4] = [100, 50, 200, 400];

/// How the thread with this number searches, in words.
pub fn manner(number: usize) -> String {
    let signs = if crate::solver::is_flipped(number) { ", the other sign first" } else { "" };
    let keep = crate::heap::KEEP[number % crate::heap::KEEP.len()];
    format!("restarts by Luby's sequence times {}, activity kept {keep}{signs}", PACE[number % PACE.len()])
}

/// What a round has come to.
pub enum Outcome {
    Answer(Answer),
    Done,
    Stopped,
    Nothing,
}

impl<'a> Search<'a> {
    /// Whether other threads may join.
    pub(crate) fn may_team(&self) -> bool {
        self.crew.is_some() && !self.is_proving && self.ways.iter().all(|it| it.helpers.iter().all(|it| it.is_built_in))
    }

    /// Makes as many ways as there are threads.
    pub(crate) fn start_team(&mut self) {
        let first = self.ways.len();
        let halt = Arc::new(AtomicBool::new(false));
        for i in first..self.threads {
            let mut way = self.ways[i % first].clone();
            way.vary(i / first);
            way.solver.recount();
            way.restarts = 0;
            self.ways.push(way);
        }
        for way in self.ways.iter_mut() {
            way.finish();
            way.solver.share();
            way.halt = Some(halt.clone());
        }
        self.round = ROUND;
        self.is_team = true;
    }

    /// Has each thread go on with its way.
    pub(crate) fn play(&mut self) -> Outcome {
        self.exchange();
        let round = self.round;
        self.round = (round + round / 4).min(LONGEST);
        if let Some(halt) = &self.ways[0].halt {
            halt.store(false, Ordering::Relaxed);
        }
        for way in self.ways.iter_mut() {
            way.turn = round;
        }
        let Some(crew) = self.crew.clone() else { return Outcome::Stopped };
        let mut events: Vec<(Event, f64)> = self.ways.iter().map(|_| (Event::Stopped, 0.0)).collect();
        let mut jobs: Vec<Job> = Vec::new();
        for (way, out) in self.ways.iter_mut().zip(events.iter_mut()) {
            let crew = crew.clone();
            jobs.push(Box::new(move || {
                let began = crew.now();
                let event = way.take_turn();
                *out = (event, crew.now() - began);
            }));
        }
        crew.run(jobs);
        let mut answers: Vec<(usize, Answer)> = Vec::new();
        self.helped += events[1..].iter().map(|it| it.1).sum::<f64>();
        for (i, (event, _)) in events.into_iter().enumerate() {
            match event {
                Event::Answer(it) => answers.push((i, it)),
                Event::Done => {
                    (self.now, self.winner) = (i, i);
                    return Outcome::Done;
                }
                Event::Stopped => return Outcome::Stopped,
                Event::Pause => {}
            }
        }
        if answers.is_empty() {
            return Outcome::Nothing;
        }
        Outcome::Answer(self.settle_answers(answers))
    }

    /// Goes on with the way that has found an answer. If a cheaper one is wanted, then the others go on too, and otherwise
    /// they come back only if the next one takes long too.
    fn settle_answers(&mut self, mut answers: Vec<(usize, Answer)>) -> Answer {
        answers.sort_by(|a, b| a.1.costs.cmp(&b.1.costs));
        let (from, best) = answers.swap_remove(0);
        (self.now, self.winner) = (from, from);
        if self.ways[from].goal.is_optimum() {
            self.tell_cost(&best);
        } else {
            self.keep_only(from);
        }
        best
    }

    /// Goes on with one way alone.
    pub(crate) fn keep_only(&mut self, which: usize) {
        let spent = self.effort();
        let way = self.ways.swap_remove(which);
        let own = Search::effort_of(&way);
        self.ways = vec![way];
        self.spent = Effort { choices: spent.choices - own.choices, conflicts: spent.conflicts - own.conflicts, restarts: spent.restarts - own.restarts, ..spent };
        self.now = 0;
        self.is_team = false;
        self.ways[0].halt = None;
        self.ways[0].turn = ALONE;
    }

    /// Has the ways pass on what they have learned. All of them go back to the start for that.
    fn exchange(&mut self) {
        // Once the least cost is known, the search for all answers goes on with one that has a tag. It may only have learned
        // what holds without the costs.
        let is_tagged = |it: &Way| it.tag != crate::NONE;
        let has_tag = self.ways.iter().any(is_tagged);
        let mut news = Vec::new();
        for way in self.ways.iter_mut() {
            way.finish();
            if let Some(clause) = way.pending.take() {
                way.solver.remind(clause);
            }
            let vars = way.shared;
            let own = way.solver.give_out(vars);
            news.push(if has_tag && !is_tagged(way) { Vec::new() } else { own });
        }
        for (i, way) in self.ways.iter_mut().enumerate() {
            for (_, all) in news.iter().enumerate().filter(|it| it.0 != i) {
                all.iter().for_each(|it| way.solver.take_in(it));
            }
        }
    }
}

impl<'a> Way<'a> {
    fn vary(&mut self, number: usize) {
        self.solver.vary(number);
        self.pace = PACE[number % PACE.len()];
    }

    fn take_turn(&mut self) -> Event {
        let out = self.next();
        if let (false, Some(halt)) = (matches!(out, Event::Pause) && self.is_halted(), &self.halt) {
            halt.store(true, Ordering::Relaxed);
        }
        out
    }

    /// Whether another thread has ended this round.
    pub(crate) fn is_halted(&self) -> bool {
        self.halt.as_ref().is_some_and(|it| it.load(Ordering::Relaxed))
    }
}
