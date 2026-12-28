//! `clingo_solve_handle_t` and `clingo_model_t`. A search runs in the caller's thread, or in one of its own if the caller
//! doesn't want to wait.

use crate::app;
use crate::control::{Busy, Ctl, ctl};
use crate::crew::Threads;
use crate::glue::*;
use crate::propagate::{Adapter, taken};
use crate::stats::Numbers;
use crate::symbols::{Symbol, put, tag};
use engine::aspif::Statement;
use engine::backend::{inner, outer};
use engine::{Mode, Model, Outcome, Prepared, Request, Solving};
use search::Names;
use std::cell::RefCell;
use std::ffi::c_void;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

const ASYNC: u32 = 1;
const YIELD: u32 = 2;

const SAT: u32 = 1;
const UNSAT: u32 = 2;
const EXHAUSTED: u32 = 4;
const INTERRUPTED: u32 = 8;

const ON_MODEL: u64 = 0;
const ON_UNSAT: u64 = 1;
const ON_STATISTICS: u64 = 2;
const ON_FINISH: u64 = 3;

/// `clingo_model_t`, which is its `clingo_solve_control_t` too.
pub struct Found {
    pub model: Model,
    handle: *mut Handle,
    /// Symbols that users add.
    pub extra: Vec<Symbol>,
}

/// A search with all that it borrows, which stays where it is until the search is gone.
struct Run {
    solving: *mut Solving<'static>,
    names: *mut Names<'static>,
    prepared: *mut Prepared,
}

impl Run {
    fn new(prepared: Prepared, engine: &engine::Control, request: Request) -> Done<Run> {
        unsafe {
            let prepared = Box::into_raw(Box::new(prepared));
            let names = Box::into_raw(Box::new((*prepared).names()));
            match Solving::new(&*prepared, &*names, &engine.config, request) {
                Ok(it) => Ok(Run { solving: Box::into_raw(Box::new(it)), names, prepared }),
                Err(it) => {
                    drop(Box::from_raw(names));
                    drop(Box::from_raw(prepared));
                    Err(Fail::from(it))
                }
            }
        }
    }

    fn solving(&self) -> &mut Solving<'static> {
        unsafe { &mut *self.solving }
    }

    pub fn prepared(&self) -> &Prepared {
        unsafe { &*self.prepared }
    }
}

impl Drop for Run {
    fn drop(&mut self) {
        unsafe {
            drop(Box::from_raw(self.solving));
            drop(Box::from_raw(self.names));
            drop(Box::from_raw(self.prepared));
        }
    }
}

pub struct Handle {
    ctl: *mut Ctl,
    mode: u32,
    /// What to tell of models and of the end, or 0.
    notify: AtomicU64,
    data: u64,
    run: Run,
    /// The model that is there now.
    model: Option<Box<Found>>,
    last: Option<Box<Found>>,
    core: Vec<i32>,
    bits: u32,
    is_over: AtomicBool,
    /// The user was told of the end, too.
    is_told: AtomicBool,
    /// Without a thread, whether the search goes on now.
    is_stepping: AtomicBool,
    is_cancelled: AtomicBool,
    /// The user wants no more models.
    is_enough: bool,
    error: Option<Fail>,
    /// A clause that rules out the last model.
    excluded: Option<Vec<usize>>,
    failure: Rc<RefCell<Option<Fail>>>,
    /// How many lower bounds were told.
    lowers: usize,
    lower: Vec<i64>,
    began: f64,
    cpu: f64,
    first: f64,
    /// With a thread, what guards all this. The thread has it while it searches only if nobody waits for anything.
    monitor: *mut c_void,
    /// The thread has a model to show, or is done. This and the next are atomic although the monitor guards them: while
    /// one thread waits, a compiler could otherwise take it that nothing else writes them, and never look again.
    is_ready: AtomicBool,
    /// Whether the caller has waited for what is ready. Before that, it can't know of a model, so `resume` doesn't drop it.
    is_seen: AtomicBool,
    /// The thread may go on.
    may_go: AtomicBool,
    has_thread: bool,
}

impl Handle {
    pub fn is_over(&self) -> bool {
        self.is_over.load(Ordering::Acquire)
    }

    pub fn is_told(&self) -> bool {
        self.is_told.load(Ordering::Acquire)
    }

    /// Whether this call comes from a function that the search itself has called.
    pub fn is_inside(&self) -> bool {
        if self.monitor.is_null() { self.is_stepping.load(Ordering::SeqCst) } else { unsafe { glue_thread_is_own(self.monitor) } }
    }

    fn is_cancelled(&self) -> bool {
        self.is_cancelled.load(Ordering::Acquire)
    }

    fn ctl(&self) -> &'static mut Ctl {
        unsafe { ctl(self.ctl) }
    }

    /// Tells the user of something. It gives whether to go on.
    fn tell(&self, kind: u64, event: u64) -> Done<bool> {
        let notify = self.notify.load(Ordering::Acquire);
        if notify == 0 {
            return Ok(true);
        }
        let mut goes_on = true;
        match call(notify, &[kind, event, self.data, &mut goes_on as *mut bool as u64]) {
            Ok(()) => Ok(goes_on),
            Err(_) => Err(taken()),
        }
    }

    /// Searches for the next model. Once there is none, the search is over.
    fn step(&mut self) {
        self.is_stepping.store(true, Ordering::SeqCst);
        self.advance();
        self.is_stepping.store(false, Ordering::SeqCst);
    }

    fn advance(&mut self) {
        self.model = None;
        if self.is_over() {
            return;
        }
        let found = if self.is_cancelled() { Ok(None) } else { self.run.solving().next() };
        let failed = self.failure.borrow_mut().take();
        if failed.is_some() {
            self.error = failed;
            return self.finish();
        }
        if self.ctl().is_rising() {
            let all = self.run.solving().search.lowers();
            while self.lowers < all.len() {
                self.lower = all[self.lowers].clone();
                self.lowers += 1;
                let event = [self.lower.as_ptr() as u64, self.lower.len() as u64];
                if let Err(it) = self.tell(ON_UNSAT, event.as_ptr() as u64) {
                    self.error = Some(it);
                    return self.finish();
                }
            }
        }
        let model = match found {
            Ok(Some(it)) => it,
            Ok(None) => return self.finish(),
            Err(it) => {
                self.error = Some(Fail::from(it));
                return self.finish();
            }
        };
        if self.bits & SAT == 0 {
            self.first = glue_time() - self.began;
            self.ctl().fixed = self.run.solving().search.settled().cloned().unwrap_or_default();
        }
        self.bits |= SAT;
        if !self.ctl().has_enumeration_assumption() {
            self.block();
            self.excluded = Some((0..model.truth.len()).map(|it| 2 * it + model.truth[it] as usize).collect());
        }
        let handle: *mut Handle = self;
        let mut found = Box::new(Found { model, handle, extra: Vec::new() });
        let place = &mut *found as *mut Found;
        self.model = Some(found);
        let goes_on = match self.tell(ON_MODEL, place as u64) {
            Ok(it) => it,
            Err(it) => {
                self.error = Some(it);
                return self.finish();
            }
        };
        if self.ctl().app != 0 {
            if let Err(it) = app::print(self.ctl().app, unsafe { &mut *place }) {
                self.error = Some(it);
                return self.finish();
            }
        }
        if !goes_on {
            // It is shown still.
            self.is_cancelled.store(true, Ordering::Release);
            self.is_enough = true;
        }
    }

    /// Without the enumeration assumption, later calls don't find the models that the search has gone on from.
    fn block(&mut self) {
        if let Some(it) = self.excluded.take() {
            self.ctl().blocked.push(it);
        }
    }

    /// The model that was there becomes the last one.
    fn pass(&mut self) {
        if let Some(it) = self.model.take() {
            self.last = Some(it);
        }
    }

    fn finish(&mut self) {
        if self.is_over() {
            return;
        }
        let was_stepping = self.is_stepping.swap(true, Ordering::SeqCst);
        self.end();
        self.is_stepping.store(was_stepping, Ordering::SeqCst);
        self.is_told.store(true, Ordering::Release);
    }

    fn end(&mut self) {
        let outcome = self.run.solving().outcome;
        if outcome.is_exhausted {
            self.bits |= EXHAUSTED;
            let at = engine::Config::find("solve.enum_mode");
            if at.is_some_and(|it| self.ctl().engine.config.get(it).contains("record")) {
                self.block();
            }
            if self.bits & SAT == 0 {
                self.bits |= UNSAT;
                self.core = self.run.solving().search.core().iter().map(|it| outer(*it)).collect();
                self.ctl().is_conflicting = self.core.is_empty() && self.ctl().can_settle();
            }
        }
        if outcome.is_interrupted || self.is_cancelled() && !outcome.is_exhausted && !self.is_enough {
            self.bits |= INTERRUPTED;
        }
        self.run.solving().search.finish();
        self.failure.borrow_mut().take();
        self.count();
        self.is_over.store(true, Ordering::Release);
        let ctl = self.ctl();
        // Only those who are told of statistics can add to them.
        if self.notify.load(Ordering::Acquire) != 0 {
            let mut users = ctl.stats.users();
            let event = [&mut users[0] as *mut _ as u64, &mut users[1] as *mut _ as u64];
            let mut bits = self.bits;
            for (kind, event) in [(ON_STATISTICS, event.as_ptr() as u64), (ON_FINISH, &mut bits as *mut u32 as u64)] {
                if let Err(it) = self.tell(kind, event) {
                    if self.error.is_none() {
                        self.error = Some(it);
                    }
                }
            }
        }
        if ctl.app != 0 {
            let outcome = Outcome {
                is_sat: self.bits & SAT != 0,
                is_exhausted: self.bits & EXHAUSTED != 0,
                is_interrupted: self.bits & INTERRUPTED != 0,
            };
            app::finish(ctl.app, outcome, self.run.solving().search.effort(), glue_time() - self.began, self.first);
        }
    }

    /// Puts what this call was like into the statistics.
    fn count(&mut self) {
        let solving = self.run.solving();
        let effort = solving.search.effort();
        let prepared = self.run.prepared();
        let ctl = self.ctl();
        let solve = glue_time() - self.began;
        let numbers = Numbers {
            detail: ctl.engine.config.stats() as usize,
            atoms: prepared.count as f64,
            disjunctions: prepared.eithers.len() as f64,
            rules: (prepared.rules.len() + prepared.eithers.len()) as f64,
            choice_rules: prepared.rules.iter().filter(|it| matches!(it.head, stable::Head::Among(_))).count() as f64,
            variables: effort.variables as f64,
            choices: effort.choices as f64,
            conflicts: effort.conflicts as f64,
            restarts: effort.restarts as f64,
            threads: effort.threads as f64,
            winner: effort.winner as f64,
            models: solving.count as f64,
            optimal: solving.optimal as f64,
            call: (ctl.calls - 1) as f64,
            result: if self.bits & SAT != 0 { 1.0 } else if self.bits & UNSAT != 0 { 2.0 } else { 0.0 },
            is_exhausted: self.bits & EXHAUSTED != 0,
            costs: solving.best.iter().flatten().map(|it| *it as f64).collect(),
            lower: self.lower.iter().map(|it| *it as f64).collect(),
            total: solve + ctl.grounding,
            cpu: glue_cpu_time() - self.cpu,
            solving: solve,
            first: self.first,
        };
        ctl.grounding = 0.0;
        ctl.stats = ctl.stats.next(&numbers);
    }

    /// Without a thread, searches until there is a model to see or the search is over.
    fn wait(&mut self) {
        if self.is_inside() {
            return;
        }
        if self.monitor.is_null() {
            if self.model.is_none() && !self.is_over() {
                self.step();
            }
            return;
        }
        unsafe {
            glue_lock(self.monitor);
            while !self.is_ready.load(Ordering::Acquire) {
                glue_wait(self.monitor, -1.0);
            }
            self.is_seen.store(true, Ordering::Release);
            glue_unlock(self.monitor);
        }
    }

    fn resume(&mut self) {
        if self.is_inside() {
            return;
        }
        if self.monitor.is_null() {
            self.pass();
            return;
        }
        unsafe {
            glue_lock(self.monitor);
            if self.is_ready.load(Ordering::Acquire) && self.is_seen.load(Ordering::Acquire) && !self.is_over() {
                self.pass();
                self.is_ready.store(false, Ordering::Release);
                self.is_seen.store(false, Ordering::Release);
                self.may_go.store(true, Ordering::Release);
                glue_signal(self.monitor);
            }
            glue_unlock(self.monitor);
        }
    }

    fn cancel(&mut self) {
        // A thread still tells the user of the end once this is over, so its caller has to wait for that below.
        if self.is_over() && self.monitor.is_null() {
            return;
        }
        self.is_cancelled.store(true, Ordering::Release);
        if !self.is_over() {
            self.ctl().stop.store(true, Ordering::Relaxed);
        }
        if self.is_inside() {
            // The search ends once it goes on.
            return;
        }
        if self.monitor.is_null() {
            self.pass();
            self.finish();
            return;
        }
        unsafe {
            loop {
                glue_lock(self.monitor);
                while !self.is_ready.load(Ordering::Acquire) {
                    glue_wait(self.monitor, -1.0);
                }
                self.is_seen.store(true, Ordering::Release);
                let is_over = self.is_over();
                glue_unlock(self.monitor);
                if is_over {
                    return;
                }
                self.resume();
            }
        }
    }

    /// The error of the search, once.
    fn fault(&mut self) -> Done {
        match self.error.take() {
            Some(it) => {
                self.error = Some(Fail { code: it.code, text: it.text.clone() });
                Err(it)
            }
            None => Ok(()),
        }
    }
}

/// What the thread does.
unsafe extern "C" fn run(it: u64) {
    let it = unsafe { &mut *(it as *mut Handle) };
    loop {
        it.step();
        if let Some(error) = &mut it.error {
            // An exception of the user's language belongs to this thread, so others see its text only.
            error.code = if error.code == LOGIC { LOGIC } else { RUNTIME };
        }
        unsafe {
            if !it.is_over() && it.mode & YIELD == 0 {
                it.pass();
                continue;
            }
            glue_lock(it.monitor);
            it.is_ready.store(true, Ordering::Release);
            it.may_go.store(false, Ordering::Release);
            glue_signal(it.monitor);
            if it.is_over() {
                glue_unlock(it.monitor);
                return;
            }
            while !it.may_go.load(Ordering::Acquire) {
                glue_wait(it.monitor, -1.0);
            }
            glue_unlock(it.monitor);
        }
    }
}

impl Ctl {
    /// Whether it tells of lower bounds.
    fn is_rising(&self) -> bool {
        let at = engine::Config::find("solver.opt_strategy");
        at.is_some_and(|it| self.engine.config.get(it).starts_with("usc"))
    }

    /// Whether what a search finds out about atoms holds later too.
    fn can_settle(&self) -> bool {
        !self.engine.grounder.has_open_externals() && self.engine.assumed.is_empty()
    }

    fn solve(&mut self, mode: u32, assumptions: &[i32], notify: u64, data: u64) -> Done<*mut Handle> {
        if self.is_solving() {
            // As in clingo, a search that its caller holds goes on, but tells no one any more. Clingo's Python module counts
            // on that: it has dropped what the first call would tell by the time that it makes this one.
            let handle = unsafe { &*self.handle };
            if handle.mode != 0 {
                handle.notify.store(0, Ordering::Release);
            }
        }
        self.check_idle()?;
        self.catch_up();
        let it = self.during(Busy::Starting, |it| it.start(mode, assumptions, notify, data))?;
        self.handle = it;
        let handle = unsafe { &mut *it };
        if mode & ASYNC != 0 {
            handle.monitor = glue_monitor_new();
            let f: unsafe extern "C" fn(u64) = run_thread();
            handle.has_thread = !handle.monitor.is_null() && unsafe { glue_thread_start(handle.monitor, std::mem::transmute(f), it as u64) };
            if !handle.has_thread {
                handle.is_over.store(true, Ordering::Release);
                handle.is_told.store(true, Ordering::Release);
                handle.is_ready.store(true, Ordering::Release);
                handle.error = Some(Fail { code: RUNTIME, text: "a thread could not be started".to_string() });
            }
        } else if mode & YIELD == 0 {
            while !handle.is_over() {
                handle.step();
                handle.pass();
            }
        }
        Ok(it)
    }

    fn start(&mut self, mode: u32, assumptions: &[i32], notify: u64, data: u64) -> Done<*mut Handle> {
        let mut request = Request::default();
        for it in assumptions.iter() {
            // An atom that isn't there is false.
            request.assumptions.push(self.lit(*it)?);
        }
        if self.app != 0 && !self.is_replaced && app::is_solving(self.app) {
            app::begin(self.app, self.engine.config.opt_mode()?.0, self.engine.ignores_costs());
        }
        if !assumptions.is_empty() && !self.sinks.is_empty() {
            self.next_step();
            self.begin()?;
            self.publish()?;
            self.send(&[Statement::Assume(assumptions.to_vec())])?;
        }
        self.engine.take_lemmas()?;
        let prepared = self.prepare()?;
        self.is_outdated = false;
        let first = self.search(mode, prepared, request, notify, data)?;
        if !std::mem::replace(&mut self.is_outdated, false) {
            return Ok(first);
        }
        // A propagator has changed the program, so its search starts anew. What changes then is for the next one.
        unsafe { drop(Box::from_raw(first)) };
        self.catch_up();
        let mut request = Request::default();
        for it in assumptions.iter() {
            request.assumptions.push(self.lit(*it)?);
        }
        self.calls -= 1;
        let prepared = self.engine.prepare()?;
        self.search(mode, prepared, request, notify, data)
    }

    fn search(&mut self, mode: u32, prepared: Prepared, mut request: Request, notify: u64, data: u64) -> Done<*mut Handle> {
        request.lemmas = self.engine.lemma_writer(&prepared.shown)?;
        let failure = Rc::new(RefCell::new(None));
        let place: *mut Ctl = self;
        for it in self.propagators.iter() {
            request.helpers.push(Box::new(Adapter::new(it.clone(), place, failure.clone())));
        }
        request.stop = Some(self.stop.clone());
        request.crew = Some(Arc::new(Threads::default()));
        request.clauses = self.blocked.clone();
        if !self.propagators.is_empty() {
            self.numbers.start(prepared.count);
            request.clauses.append(&mut self.numbers.clauses());
            request.linear = self.numbers.weights();
            request.extra = self.numbers.extra();
        }
        request.is_settling = self.can_settle();
        request.is_alone = self.is_once && !self.engine.grounder.has_open_externals();
        self.calls += 1;
        self.fixed.clear();
        self.is_conflicting = false;
        let (began, cpu) = (glue_time(), glue_cpu_time());
        let run = Run::new(prepared, &self.engine, request);
        self.is_unsettled = self.engine.assumed.is_empty() && self.engine.grounder.has_open_externals();
        self.engine.assumed.clear();
        let failed = failure.borrow_mut().take();
        if let Some(it) = failed {
            return Err(it);
        }
        let run = run?;
        self.engine.write_inner(&mut run.solving().search)?;
        if self.app != 0 && !self.is_replaced && app::is_solving(self.app) {
            app::warn(self.app, &run.solving().doubts);
        }
        let it = Box::into_raw(Box::new(Handle {
            ctl: self,
            mode,
            notify: AtomicU64::new(notify),
            data,
            run,
            model: None,
            last: None,
            core: Vec::new(),
            bits: 0,
            is_over: AtomicBool::new(false),
            is_told: AtomicBool::new(false),
            is_stepping: AtomicBool::new(false),
            is_cancelled: AtomicBool::new(self.is_replaced || !app::is_solving(self.app)),
            is_enough: self.is_replaced || !app::is_solving(self.app),
            error: None,
            excluded: None,
            failure,
            lowers: 0,
            lower: Vec::new(),
            began,
            cpu,
            first: 0.0,
            monitor: std::ptr::null_mut(),
            is_ready: AtomicBool::new(false),
            is_seen: AtomicBool::new(false),
            may_go: AtomicBool::new(false),
            has_thread: false,
        }));
        unsafe {
            let search = &mut (*it).run.solving().search;
            search.simplify();
            self.fixed = search.settled().cloned().unwrap_or_default();
        }
        Ok(it)
    }
}

impl Ctl {
    /// Solves without anyone to tell, and gives the result's bits.
    pub fn solve_all(&mut self) -> Done<u32> {
        let it = self.solve(0, &[], 0, 0)?;
        let mut bits = 0;
        unsafe {
            let is_done = clingo_solve_handle_get(it, &mut bits);
            clingo_solve_handle_close(it);
            if is_done { Ok(bits) } else { Err(known()) }
        }
    }
}

fn run_thread() -> unsafe extern "C" fn(u64) {
    run
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_solve(
    it: *mut Ctl,
    mode: u32,
    assumptions: *const i32,
    size: usize,
    notify: u64,
    data: u64,
    out: *mut *mut Handle,
) -> bool {
    unsafe { put(out, ctl(it).solve(mode, slice(assumptions, size), notify, data)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_get(it: *mut Handle, out: *mut u32) -> bool {
    let it = unsafe { &mut *it };
    it.wait();
    unsafe { put(out, it.fault().map(|_| it.bits)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_wait(it: *mut Handle, timeout: f64, out: *mut bool) {
    let it = unsafe { &mut *it };
    unsafe { *out = true };
    if it.is_inside() {
        unsafe { *out = it.is_over() };
        return;
    }
    if it.monitor.is_null() {
        return it.wait();
    }
    unsafe {
        let end = glue_time() + timeout;
        glue_lock(it.monitor);
        while !it.is_ready.load(Ordering::Acquire) {
            let rest = if timeout < 0.0 { -1.0 } else { end - glue_time() };
            if timeout >= 0.0 && rest <= 0.0 {
                break;
            }
            glue_wait(it.monitor, rest);
        }
        *out = it.is_ready.load(Ordering::Acquire);
        // As in clingo, just asking with a timeout of 0 isn't waiting.
        it.is_seen.fetch_or(it.is_ready.load(Ordering::Acquire) && timeout != 0.0, Ordering::AcqRel);
        glue_unlock(it.monitor);
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_model(it: *mut Handle, out: *mut *const Found) -> bool {
    let it = unsafe { &mut *it };
    it.wait();
    let found = it.model.as_ref().map_or(std::ptr::null(), |it| &**it as *const Found);
    unsafe { put(out, it.fault().map(|_| found)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_last(it: *mut Handle, out: *mut *const Found) -> bool {
    let it = unsafe { &mut *it };
    it.wait();
    let is_over = it.is_over();
    let found = if is_over { it.last.as_mut() } else { None };
    if let Some(last) = found {
        // Nothing is better.
        last.model.is_proven = it.bits & EXHAUSTED != 0 && !last.model.costs.is_empty();
    }
    let found = if is_over { it.last.as_ref().map_or(std::ptr::null(), |it| &**it as *const Found) } else { std::ptr::null() };
    unsafe { put(out, it.fault().map(|_| found)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_core(it: *mut Handle, out: *mut *const i32, size: *mut usize) -> bool {
    let it = unsafe { &mut *it };
    it.wait();
    unsafe {
        *out = it.core.as_ptr();
        *size = it.core.len();
    }
    done(it.fault())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_resume(it: *mut Handle) -> bool {
    unsafe { (*it).resume() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_cancel(it: *mut Handle) -> bool {
    unsafe { (*it).cancel() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_handle_close(it: *mut Handle) -> bool {
    unsafe {
        if (*it).is_inside() {
            return done(wrong("a search can't be closed from inside"));
        }
        (*it).cancel();
        if (*it).has_thread {
            glue_thread_join((*it).monitor);
        }
        if !(*it).monitor.is_null() {
            glue_monitor_free((*it).monitor);
        }
        let place = (*it).ctl;
        // Another call may have come after one that is over.
        let is_last = ctl(place).handle == it;
        if is_last {
            ctl(place).handle = std::ptr::null_mut();
            // What interrupted this call isn't about the next one, unless the time is up. An interruption between two is.
            ctl(place).stop.store(app::is_late(ctl(place).app), Ordering::Relaxed);
            ctl(place).next_step();
        }
        drop(Box::from_raw(it));
        if is_last {
            ctl(place).catch_up();
        }
    }
    true
}

// Models.

impl Found {
    fn ctl(&self) -> &'static mut Ctl {
        unsafe { (*self.handle).ctl() }
    }

    fn prepared(&self) -> &Prepared {
        unsafe { (*self.handle).run.prepared() }
    }

    /// The symbols that these flags ask for.
    pub fn symbols(&self, show: u32) -> Vec<Symbol> {
        let (shown, atoms, terms, theory, complement) = (show & 2 != 0, show & 4 != 0, show & 8 != 0, show & 16 != 0, show & 32 != 0);
        let mut out = Vec::new();
        let prepared = self.prepared();
        let ctl = self.ctl();
        if shown || atoms {
            for atom in 0..prepared.count {
                // (names with `#` are of helpers)
                if !(prepared.shown[atom] || atoms && ctl.engine.grounder.has_plain_name(atom)) {
                    continue;
                }
                if self.model.has(atom) != complement {
                    out.extend(ctl.symbol_of(atom));
                }
            }
        }
        if (shown || terms) && !complement {
            let mut all: Vec<u32> = ctl.engine.shown_terms(&self.model);
            for (text, value, lits) in ctl.engine.outputs.iter() {
                if let (Some(it), true) = (value, ctl.engine.has_term(&self.model, text, lits)) {
                    all.push(*it);
                }
            }
            let mut seen: std::collections::HashSet<Symbol> = if atoms { out.iter().copied().collect() } else { Default::default() };
            for it in all {
                let it = ctl.symbol(it);
                if !atoms || seen.insert(it) {
                    out.push(it);
                }
            }
        }
        if theory && !complement {
            out.extend_from_slice(&self.extra);
        }
        out
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_type(it: *const Found, out: *mut i32) -> bool {
    unsafe {
        *out = match (*it).model.mode {
            Mode::Answers => 0,
            Mode::Brave => 1,
            Mode::Cautious => 2,
        };
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_number(it: *const Found, out: *mut u64) -> bool {
    unsafe { *out = (*it).model.number as u64 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_symbols_size(it: *const Found, show: u32, out: *mut usize) -> bool {
    unsafe { *out = (*it).symbols(show).len() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_symbols(it: *const Found, show: u32, out: *mut Symbol, size: usize) -> bool {
    unsafe {
        let all = (*it).symbols(show);
        if size < all.len() {
            return done(wrong("not enough space"));
        }
        std::ptr::copy_nonoverlapping(all.as_ptr(), out, all.len());
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_contains(it: *const Found, symbol: Symbol, out: *mut bool) -> bool {
    unsafe {
        let it = &*it;
        let ctl = it.ctl();
        *out = tag(symbol) == crate::symbols::FUN && {
            ctl.find(symbol).is_some_and(|atom| it.model.has(atom))
        };
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_is_true(it: *const Found, lit: i32, out: *mut bool) -> bool {
    unsafe { *out = lit != 0 && (*it).model.holds(inner(lit)) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_is_consequence(it: *const Found, lit: i32, out: *mut i32) -> bool {
    unsafe {
        let it = &*it;
        let atom = lit.unsigned_abs() as usize;
        *out = match &it.model.known {
            None => (lit != 0 && it.model.holds(inner(lit))) as i32,
            // Of the negation nothing is known to follow.
            Some(_) if lit <= 0 => 0,
            Some(all) => {
                let holds = all.iter().any(|it| it.0 + 1 == atom && it.1);
                let is_last = (*it.handle).is_over();
                match (it.model.mode, holds) {
                    (Mode::Cautious, true) => {
                        // It may still turn out not to be one, unless propagation has settled it.
                        let is_settled = it.ctl().fixed.get(atom - 1).is_some_and(|it| *it == Some(true));
                        if is_last || is_settled { 1 } else { 2 }
                    }
                    (Mode::Brave, false) if !is_last => 2,
                    (_, holds) => holds as i32,
                }
            }
        };
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_cost_size(it: *const Found, out: *mut usize) -> bool {
    unsafe { *out = (*it).model.costs.len() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_cost(it: *const Found, out: *mut i64, size: usize) -> bool {
    unsafe {
        let all = &(*it).model.costs;
        if size < all.len() {
            return done(wrong("not enough space"));
        }
        std::ptr::copy_nonoverlapping(all.as_ptr(), out, all.len());
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_priority(it: *const Found, out: *mut i32, size: usize) -> bool {
    unsafe {
        let all = &(*it).model.priorities;
        if size < all.len() {
            return done(wrong("not enough space"));
        }
        for (i, it) in all.iter().enumerate() {
            *out.add(i) = *it as i32;
        }
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_optimality_proven(it: *const Found, out: *mut bool) -> bool {
    unsafe { *out = (*it).model.is_proven };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_thread_id(_it: *const Found, out: *mut u32) -> bool {
    unsafe { *out = 0 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_extend(it: *mut Found, all: *const Symbol, size: usize) -> bool {
    unsafe { (*it).extra.extend_from_slice(slice(all, size)) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_model_context(it: *const Found, out: *mut *const Found) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_control_symbolic_atoms(it: *const Found, out: *mut *const Ctl) -> bool {
    unsafe { *out = (*(*it).handle).ctl };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_solve_control_add_clause(it: *mut Found, all: *const i32, size: usize) -> bool {
    unsafe {
        let run = &(*(*it).handle).run;
        let mut lits = Vec::new();
        for it in slice(all, size).iter() {
            let atom = it.unsigned_abs() as usize;
            if atom == 0 {
                return done(wrong("invalid literal"));
            }
            // Atoms that came later are false.
            if atom <= run.prepared().count {
                lits.push(inner(*it));
            } else if *it < 0 {
                return true;
            }
        }
        run.solving().search.add_clause(&lits);
    }
    true
}
