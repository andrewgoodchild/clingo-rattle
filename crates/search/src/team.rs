//! Lets several threads work on the same problem.
//!
//! The search starts with one thread, since most problems are easy. If it takes longer, then the others go on from the
//! same point, each in a way of its own. They work in rounds. A round ends once one of them has found something, or has
//! done enough. Then each gets to know what the best answer costs. Whenever one restarts, it passes on the short clauses
//! that it has learned since, and takes in those of the others.

use crate::{Answer, Effort, Event, Lit, Search, Way};
use std::sync::{Arc, Mutex};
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
/// The same if answers have costs, where two ways take turns already and more of them help sooner.
pub const TOGETHER: usize = if IS_HASTY { 3 } else { 300_000 };
/// How many each looks at in the first round, and at most in any.
const ROUND: usize = if IS_HASTY { 15 } else { 3_000_000 };
const LONGEST: usize = 60_000_000;

/// How many conflicts there are before a thread trades clauses with the others again.
pub const TRADE: usize = if IS_HASTY { 3 } else { 100 };

/// How many conflicts there are before the first restart, for one thread after the other.
const PACE: [usize; 4] = [100, 50, 200, 400];

/// Whether the thread with this number restarts ever later. It keeps the clauses that are often of use then. That is better
/// for most hard problems without costs, and worse for most with costs. One thread in four does the other thing, for the
/// problems that are different.
pub fn is_slowing(number: usize, has_costs: bool) -> bool {
    (number % 4 == 3) == has_costs
}

/// For a problem with costs: whether the thread with this number raises the least cost that is possible, where the others
/// look for better answers, and which one of those that do the same it is. One in four is enough for that. It helps the
/// others only if it gets as far as the best answer.
fn role(thread: usize) -> (bool, usize) {
    if thread % 4 == 0 { (true, thread / 4) } else { (false, thread - thread / 4 - 1) }
}

/// How the thread with this number searches, in words.
pub fn manner(thread: usize, has_costs: bool) -> String {
    if !has_costs {
        return variation(thread, false);
    }
    let (is_rising, number) = role(thread);
    format!("{}, {}", if is_rising { "raises the bound" } else { "improves answers" }, variation(number, true))
}

fn variation(number: usize, has_costs: bool) -> String {
    let signs = if crate::solver::is_flipped(number) { ", the other sign first" } else { "" };
    let keep = crate::heap::KEEP[number % crate::heap::KEEP.len()];
    let when = if is_slowing(number, has_costs) { "ever later" } else { "by Luby's sequence" };
    format!("restarts {when}, first after {}, activity kept {keep}{signs}", PACE[number % PACE.len()])
}

/// What a thread has passed on in this round.
type News = Mutex<Vec<Arc<Vec<Lit>>>>;

/// A way's place among the others.
#[derive(Clone)]
pub struct Seat {
    all: Arc<Vec<News>>,
    own: usize,
    /// How much it has read of what each of the others has passed on.
    read: Vec<usize>,
    /// Whether what it learns holds for the others too.
    may_give: bool,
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
            let (from, number) = match (first, role(i)) {
                (2, (is_rising, number)) => (!is_rising as usize, number),
                _ => (i % first, i / first),
            };
            let mut way = self.ways[from].clone();
            way.vary(number);
            way.solver.recount();
            way.restarts = 0;
            self.ways.push(way);
        }
        let count = self.ways.len();
        let all: Arc<Vec<News>> = Arc::new((0..count).map(|_| Mutex::new(Vec::new())).collect());
        for (own, way) in self.ways.iter_mut().enumerate() {
            way.finish();
            way.solver.share();
            way.halt = Some(halt.clone());
            way.seat = Some(Seat { all: all.clone(), own, read: vec![0; count], may_give: true });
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
        let mut was_stopped = false;
        self.helped += events[1..].iter().map(|it| it.1).sum::<f64>();
        for (i, (event, _)) in events.into_iter().enumerate() {
            match event {
                Event::Answer(it) => answers.push((i, it)),
                Event::Done => {
                    (self.now, self.winner) = (i, i);
                    return Outcome::Done;
                }
                Event::Stopped => was_stopped = true,
                Event::Pause => {}
            }
        }
        if !answers.is_empty() {
            return Outcome::Answer(self.settle_answers(answers));
        }
        if was_stopped {
            return Outcome::Stopped;
        }
        Outcome::Nothing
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
        self.ways[0].solver.stop_sharing();
        self.ways[0].halt = None;
        self.ways[0].seat = None;
        self.ways[0].turn = ALONE;
    }

    /// Has the ways pass on what they have learned. If answers have costs, all of them go back to the start for that, since
    /// the bound is new.
    fn exchange(&mut self) {
        // Once the least cost is known, the search for all answers goes on with one that has a tag. It may only have learned
        // what holds without the costs.
        let is_tagged = |it: &Way| it.tag != crate::NONE;
        let has_tag = self.ways.iter().any(is_tagged);
        for way in self.ways.iter_mut() {
            if has_tag || way.goal.is_optimum() {
                way.finish();
                if let Some(clause) = way.pending.take() {
                    way.solver.remind(clause);
                }
            }
            let may_give = !has_tag || is_tagged(way);
            if let Some(seat) = &mut way.seat {
                seat.may_give = may_give;
            }
            way.give();
        }
        for way in self.ways.iter_mut() {
            way.take();
            if let Some(seat) = &mut way.seat {
                seat.read.fill(0);
            }
        }
        if let Some(seat) = &self.ways[0].seat {
            seat.all.iter().for_each(|it| it.lock().unwrap().clear());
        }
    }
}

impl<'a> Way<'a> {
    fn vary(&mut self, number: usize) {
        // It is a copy of the first thread's way, or of one with the same aim.
        self.is_slowing = is_slowing(number, !self.is_slowing);
        self.solver.goes_by_use = self.is_slowing;
        self.solver.vary(number);
        self.pace = PACE[number % PACE.len()];
    }

    /// Passes on what it has learned since the last time.
    fn give(&mut self) {
        let Some(seat) = &self.seat else { return };
        let news = self.solver.give_out(self.shared);
        if seat.may_give && !news.is_empty() {
            seat.all[seat.own].lock().unwrap().extend(news.into_iter().map(Arc::new));
        }
    }

    /// Learns what the others have passed on, up to a clause that is false now.
    fn take(&mut self) {
        let Some(seat) = &mut self.seat else { return };
        if self.pending.is_some() {
            return;
        }
        for (i, it) in seat.all.iter().enumerate().filter(|it| it.0 != seat.own) {
            let news: Vec<Arc<Vec<Lit>>> = {
                let all = it.lock().unwrap();
                all[seat.read[i]..].to_vec()
            };
            for it in news.iter() {
                seat.read[i] += 1;
                self.pending = self.solver.take_in(it);
                if self.pending.is_some() {
                    return;
                }
            }
        }
    }

    /// Trades clauses with the others. The search goes on where it is.
    pub(crate) fn trade(&mut self) {
        self.until_trade = TRADE;
        if self.seat.is_some() {
            self.give();
            self.take();
        }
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
