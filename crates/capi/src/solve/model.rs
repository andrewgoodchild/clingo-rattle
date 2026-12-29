//! What is asked about an answer.

use crate::control::{Ctl, ctl};
use crate::glue::*;
use crate::symbols::{Symbol, tag};
use super::{Handle, run};
use engine::{Mode, Model, Prepared};
use engine::backend::inner;

/// `clingo_model_t`, which is its `clingo_solve_control_t` too.
pub struct Found {
    pub model: Model,
    pub(super) handle: *mut Handle,
    /// Symbols that users add.
    pub extra: Vec<Symbol>,
}

impl Found {
    pub(super) fn ctl(&self) -> &'static mut Ctl {
        unsafe { (*self.handle).ctl() }
    }

    pub(super) fn prepared(&self) -> &Prepared {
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
