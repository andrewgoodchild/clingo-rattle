//! Propagators: code of others that takes part in the search. `Numbers` says which numbers its literals
//! have for others.

use crate::control::Ctl;
use crate::glue::*;
use crate::numbers::{Numbers, Weights};
use crate::symbols::put;
use search::{Checks, Helper, Linear, Lit, View};
use std::cell::RefCell;
use std::rc::Rc;

const INIT: usize = 0;
const PROPAGATE: usize = 1;
const UNDO: usize = 2;
const CHECK: usize = 3;
const DECIDE: usize = 4;

/// `clingo_propagator_t` and the data for its functions.
pub struct Propagator {
    pub f: [u64; 5],
    pub data: u64,
}

/// What a callback's pointers for the assignment and for control point to.
pub struct Cell {
    /// Null between callbacks.
    view: *mut View<'static>,
    ctl: *mut Ctl,
    /// The search takes only one thread. If more are asked for, then propagators see it as the last of these.
    threads: usize,
    check_mode: i32,
    undo_mode: i32,
}

pub struct Adapter {
    it: Rc<Propagator>,
    cell: Box<Cell>,
    failure: Rc<RefCell<Option<Fail>>>,
}

impl Cell {
    /// The numbers, with one for each variable that there is by now.
    fn numbers(&self, view: &View) -> &'static mut Numbers {
        let out = unsafe { &mut (*self.ctl).numbers };
        out.grow(view.solver.var_count());
        out
    }
}

impl Adapter {
    fn outers(&self, view: &View, lits: &[Lit]) -> Vec<i32> {
        let numbers = self.cell.numbers(view);
        lits.iter().map(|it| numbers.outer(*it)).collect()
    }

    pub fn new(it: Rc<Propagator>, ctl: *mut Ctl, failure: Rc<RefCell<Option<Fail>>>) -> Adapter {
        let threads = unsafe { (*ctl).engine.config.threads() };
        Adapter { it, cell: Box::new(Cell { view: std::ptr::null_mut(), ctl, threads, check_mode: 1, undo_mode: 0 }), failure }
    }

    /// Calls a function with the view in place.
    fn call(&mut self, which: usize, view: &mut View, more: &[u64], is_first: bool) {
        if self.it.f[which] == 0 || self.failure.borrow().is_some() {
            return;
        }
        let old = std::mem::replace(&mut self.cell.view, view as *mut View<'_> as *mut View<'static>);
        let cell = &mut *self.cell as *mut Cell as u64;
        let mut args = if is_first { vec![cell] } else { Vec::new() };
        args.extend_from_slice(more);
        let result = call(self.it.f[which], &args);
        self.cell.view = old;
        if result.is_err() && which != UNDO {
            // The error belongs to this thread, and the caller may be in another.
            *self.failure.borrow_mut() = Some(taken());
        }
    }
}

/// The error that a callback has set.
pub fn taken() -> Fail {
    let code = clingo_error_code();
    Fail { code: if code == 0 { RUNTIME } else { code }, text: unsafe { string(clingo_error_message()) } }
}

// A search that has one of these never shares its work among threads, and it has no `copy`. So all of its calls come from
// the thread that solves.
unsafe impl Send for Adapter {}

impl Helper for Adapter {
    fn init(&mut self, view: &mut View) {
        self.call(INIT, view, &[self.it.data], true);
    }

    fn propagate(&mut self, view: &mut View, changes: &[Lit]) {
        let all = self.outers(view, changes);
        self.call(PROPAGATE, view, &[all.as_ptr() as u64, all.len() as u64, self.it.data], true);
    }

    fn undo(&mut self, view: &mut View, changes: &[Lit]) {
        let all = self.outers(view, changes);
        self.call(UNDO, view, &[all.as_ptr() as u64, all.len() as u64, self.it.data], true);
    }

    fn check(&mut self, view: &mut View) {
        self.call(CHECK, view, &[self.it.data], true);
    }

    fn checks(&self) -> Checks {
        let mode = if self.it.f[CHECK] == 0 { 0 } else { self.cell.check_mode };
        Checks { at_total: mode & 1 != 0, at_fixpoint: mode & 2 != 0 }
    }

    fn decide(&mut self, view: &mut View, usual: Lit) -> Lit {
        let first = self.cell.numbers(view).outer(usual);
        let mut out = first;
        let cell = &mut *self.cell as *mut Cell as u64;
        let place = &mut out as *mut i32 as u64;
        self.call(DECIDE, view, &[self.cell.threads.saturating_sub(1) as u64, cell, first as u32 as u64, self.it.data, place], false);
        self.cell.numbers(view).inner(out).unwrap_or(usual)
    }

    fn decides(&self) -> bool {
        self.it.f[DECIDE] != 0
    }

    fn undoes_checks(&self) -> bool {
        self.cell.undo_mode == 1
    }

    fn failure(&self) -> bool {
        self.failure.borrow().is_some()
    }
}

/// The view that a callback has.
struct Seen<'a> {
    view: &'a mut View<'static>,
    numbers: &'a mut Numbers,
}

impl<'a> std::ops::Deref for Seen<'a> {
    type Target = View<'static>;

    fn deref(&self) -> &View<'static> {
        self.view
    }
}

impl<'a> std::ops::DerefMut for Seen<'a> {
    fn deref_mut(&mut self) -> &mut View<'static> {
        self.view
    }
}

impl<'a> Seen<'a> {
    fn outer(&self, lit: Lit) -> i32 {
        self.numbers.outer(lit)
    }

    /// Adds a variable, for later searches too if this is before the search.
    fn add(&mut self) -> i32 {
        let lit = self.view.add_literal(true);
        self.numbers.grow(self.view.solver.var_count());
        if self.view.is_init {
            self.numbers.keep(lit / 2);
        }
        self.outer(lit)
    }
}

unsafe fn view<'a>(it: *const Cell) -> Done<Seen<'a>> {
    unsafe {
        if (*it).view.is_null() {
            return wrong("this is only there while a propagator is called");
        }
        let view = &mut *(*it).view;
        let numbers = (*it).numbers(view);
        Ok(Seen { view, numbers })
    }
}

fn literal(view: &Seen, it: i32) -> Done<Lit> {
    view.numbers.inner(it)
}

unsafe fn with<T>(it: *const Cell, out: *mut T, f: impl FnOnce(&mut Seen) -> Done<T>) -> bool {
    unsafe { put(out, view(it).and_then(|mut it| f(&mut it))) }
}

fn is(view: &Seen, lit: i32, wanted: bool) -> Done<bool> {
    let lit = literal(view, lit)?;
    Ok(truth(view, lit) == if wanted { 1 } else { 2 })
}

/// 0 if it is open, 1 if it is true and 2 if it is false.
fn truth(view: &Seen, lit: Lit) -> i32 {
    match view.solver.value(lit) {
        search::Value::Open => 0,
        search::Value::True => 1,
        search::Value::False => 2,
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_decision_level(it: *const Cell) -> u32 {
    unsafe { view(it).map_or(0, |it| it.level as u32) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_root_level(it: *const Cell) -> u32 {
    unsafe { view(it).map_or(0, |it| it.solver.assumed() as u32) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_has_conflict(it: *const Cell) -> bool {
    unsafe { view(it).is_ok_and(|it| it.has_conflict()) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_has_literal(it: *const Cell, lit: i32) -> bool {
    unsafe { view(it).is_ok_and(|it| literal(&it, lit).is_ok()) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_level(it: *const Cell, lit: i32, out: *mut u32) -> bool {
    unsafe { with(it, out, |it| Ok(it.solver.level_of(literal(it, lit)?) as u32)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_decision(it: *const Cell, level: u32, out: *mut i32) -> bool {
    unsafe {
        with(it, out, |it| {
            let level = level as usize;
            if level > it.solver.depth() {
                return wrong("invalid level");
            }
            Ok(it.solver.trail.get(it.solver.start(level)).map_or(0, |lit| it.outer(*lit)))
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_is_fixed(it: *const Cell, lit: i32, out: *mut bool) -> bool {
    unsafe {
        with(it, out, |it| {
            let lit = literal(it, lit)?;
            Ok(truth(it, lit) != 0 && it.solver.level_of(lit) == 0)
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_is_true(it: *const Cell, lit: i32, out: *mut bool) -> bool {
    unsafe { with(it, out, |it| is(it, lit, true)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_is_false(it: *const Cell, lit: i32, out: *mut bool) -> bool {
    unsafe { with(it, out, |it| is(it, lit, false)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_truth_value(it: *const Cell, lit: i32, out: *mut i32) -> bool {
    unsafe {
        with(it, out, |it| {
            let lit = literal(it, lit)?;
            Ok(truth(it, lit))
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_size(it: *const Cell) -> usize {
    unsafe { view(it).map_or(0, |it| it.solver.var_count()) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_at(it: *const Cell, i: usize, out: *mut i32) -> bool {
    unsafe {
        with(it, out, |it| {
            if i >= it.solver.var_count() {
                return wrong("invalid offset");
            }
            // The one that is always true comes first.
            let first = it.numbers.atoms();
            Ok(it.outer(2 * if i == 0 { first } else if i <= first { i - 1 } else { i }))
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_is_total(it: *const Cell) -> bool {
    unsafe { view(it).is_ok_and(|it| it.solver.is_total()) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_trail_size(it: *const Cell, out: *mut u32) -> bool {
    unsafe { with(it, out, |it| Ok(it.solver.trail.len() as u32)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_trail_begin(it: *const Cell, level: u32, out: *mut u32) -> bool {
    unsafe {
        with(it, out, |it| {
            let level = level as usize;
            if level > it.solver.depth() { wrong("invalid level") } else { Ok(it.solver.start(level) as u32) }
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_trail_end(it: *const Cell, level: u32, out: *mut u32) -> bool {
    unsafe {
        with(it, out, |it| {
            let level = level as usize;
            match level.cmp(&it.solver.depth()) {
                std::cmp::Ordering::Less => Ok(it.solver.start(level + 1) as u32),
                std::cmp::Ordering::Equal => Ok(it.solver.trail.len() as u32),
                std::cmp::Ordering::Greater => wrong("invalid level"),
            }
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_assignment_trail_at(it: *const Cell, i: u32, out: *mut i32) -> bool {
    unsafe {
        with(it, out, |it| match it.solver.trail.get(i as usize) {
            Some(lit) => Ok(it.outer(*lit)),
            None => wrong("invalid offset"),
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_solver_literal(it: *const Cell, lit: i32, out: *mut i32) -> bool {
    unsafe {
        with(it, out, |it| {
            // Of the program, only atoms have literals.
            let var = lit.unsigned_abs() as usize;
            if var == 0 || var > it.numbers.atoms() {
                return wrong("invalid literal");
            }
            Ok(it.outer(engine::backend::inner(lit)))
        })
    }
}

/// The thread that searches.
unsafe fn last(it: *const Cell) -> u32 {
    unsafe { (*it).threads.saturating_sub(1) as u32 }
}

unsafe fn watch(it: *const Cell, lit: i32, is_on: bool) -> bool {
    let result = unsafe { view(it) }.and_then(|mut it| {
        let lit = literal(&it, lit)?;
        it.watch(lit, is_on);
        Ok(())
    });
    done(result)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_watch(it: *mut Cell, lit: i32) -> bool {
    unsafe { watch(it, lit, true) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_watch_to_thread(it: *mut Cell, lit: i32, thread: u32) -> bool {
    thread != unsafe { last(it) } || unsafe { watch(it, lit, true) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_remove_watch(it: *mut Cell, lit: i32) -> bool {
    unsafe { watch(it, lit, false) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_remove_watch_from_thread(it: *mut Cell, lit: i32, thread: u32) -> bool {
    thread != unsafe { last(it) } || unsafe { watch(it, lit, false) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_propagate_init_freeze_literal(_it: *mut Cell, _lit: i32) -> bool {
    // No variable is ever left out.
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_symbolic_atoms(it: *const Cell, out: *mut *const Ctl) -> bool {
    unsafe { *out = (*it).ctl };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_theory_atoms(it: *const Cell, out: *mut *const Ctl) -> bool {
    unsafe { *out = (*it).ctl };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_number_of_threads(it: *const Cell) -> i32 {
    unsafe { (*it).threads as i32 }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_set_check_mode(it: *mut Cell, mode: i32) {
    unsafe { (*it).check_mode = mode }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_get_check_mode(it: *const Cell) -> i32 {
    unsafe { (*it).check_mode }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_set_undo_mode(it: *mut Cell, mode: i32) {
    unsafe { (*it).undo_mode = mode }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_get_undo_mode(it: *const Cell) -> i32 {
    unsafe { (*it).undo_mode }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_propagate_init_assignment(it: *const Cell) -> *const Cell {
    it
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_literal(it: *mut Cell, _freeze: bool, out: *mut i32) -> bool {
    unsafe { with(it, out, |it| Ok(it.add())) }
}

unsafe fn clause(it: *mut Cell, all: *const i32, size: usize, kind: i32, out: *mut bool) -> bool {
    unsafe {
        with(it, out, |it| {
            let mut lits = Vec::new();
            for lit in slice(all, size).iter() {
                lits.push(literal(it, *lit)?);
            }
            // Of the bits, one says that it is kept, and the other that it is for this call only.
            if kind == 1 {
                it.numbers.add_clause(slice(all, size));
            }
            Ok(it.add_clause(&lits, kind & 1 != 0))
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_clause(it: *mut Cell, all: *const i32, size: usize, out: *mut bool) -> bool {
    unsafe { clause(it, all, size, 1, out) }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Weighted {
    lit: i32,
    weight: i32,
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_weight_constraint(
    it: *mut Cell,
    lit: i32,
    all: *const Weighted,
    size: usize,
    bound: i32,
    kind: i32,
    compare_equal: bool,
    out: *mut bool,
) -> bool {
    unsafe {
        with(it, out, |it| {
            let mut items = Vec::new();
            for a in slice(all, size).iter() {
                literal(it, a.lit)?;
                items.push((a.lit, a.weight as i64));
            }
            literal(it, lit)?;
            // The sum follows from the literal, the literal from the sum, or both.
            let (is_left, is_right) = (kind >= 0, kind <= 0);
            let mut all = vec![Weights { lit, items: items.clone(), bound: bound as i64, is_left, is_right }];
            if compare_equal {
                // As clasp does it: this alone makes it an equation only for a literal that is true.
                all.push(Weights { lit: -lit, items, bound: bound as i64 + 1, is_left, is_right });
            }
            for given in all {
                let items: Done<Vec<(Lit, i64)>> = given.items.iter().map(|(lit, weight)| Ok((literal(it, *lit)?, *weight))).collect();
                let made = Linear::new(literal(it, given.lit)?, &items?, given.bound, is_left, is_right);
                it.linear.push(made);
                it.numbers.add_weights(given);
            }
            Ok(!it.has_conflict())
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_add_minimize(it: *mut Cell, lit: i32, weight: i32, priority: i32) -> bool {
    let result = unsafe { view(it) }.and_then(|mut it| {
        let lit = literal(&it, lit)?;
        it.costs.push((lit, weight as i64, priority as i64));
        Ok(())
    });
    done(result)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_init_propagate(it: *mut Cell, out: *mut bool) -> bool {
    unsafe { with(it, out, |it| Ok(it.propagate())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_thread_id(it: *const Cell) -> u32 {
    unsafe { last(it) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_propagate_control_assignment(it: *const Cell) -> *const Cell {
    it
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_add_literal(it: *mut Cell, out: *mut i32) -> bool {
    unsafe { with(it, out, |it| Ok(it.add())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_add_watch(it: *mut Cell, lit: i32) -> bool {
    unsafe { watch(it, lit, true) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_has_watch(it: *const Cell, lit: i32) -> bool {
    unsafe { view(it).is_ok_and(|it| literal(&it, lit).is_ok_and(|lit| it.watches(lit))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_remove_watch(it: *mut Cell, lit: i32) {
    unsafe {
        watch(it, lit, false);
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_add_clause(it: *mut Cell, all: *const i32, size: usize, kind: i32, out: *mut bool) -> bool {
    unsafe { clause(it, all, size, kind, out) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_propagate_control_propagate(it: *mut Cell, out: *mut bool) -> bool {
    unsafe { with(it, out, |it| Ok(it.propagate())) }
}
