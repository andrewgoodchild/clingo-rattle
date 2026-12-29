//! The atoms of a control, and iterators over them.

use crate::glue::*;
use crate::symbols::{Symbol, function, put, signature, signature_of, tag};
use super::{Ctl, ctl};
use engine::backend::outer;

// Symbolic atoms. A place is a predicate's number, whether only its atoms are wanted, and an atom's place among these.
const END: u64 = u64::MAX;

pub(super) fn place(pred: usize, is_only: bool, at: usize) -> u64 {
    (is_only as u64) << 62 | (pred as u64) << 32 | at as u64
}

impl Ctl {
    fn seek(&self, mut pred: usize, is_only: bool, mut at: usize) -> u64 {
        let all = self.engine.grounder.signatures();
        loop {
            while let Some(it) = self.engine.grounder.atom_in(pred, at) {
                if self.engine.grounder.is_place(it, at) && all.iter().any(|it| it.0 == pred) {
                    return place(pred, is_only, at);
                }
                at += 1;
            }
            if is_only {
                return END;
            }
            match all.iter().find(|it| it.0 > pred) {
                Some(it) => (pred, at) = (it.0, 0),
                None => return END,
            }
        }
    }

    fn atom_at(&self, place: u64) -> Done<usize> {
        let (pred, at) = ((place >> 32 & 0x3FFF_FFFF) as usize, place as u32 as usize);
        match self.engine.grounder.atom_in(pred, at) {
            Some(it) if place != END => Ok(it),
            _ => wrong("invalid iterator"),
        }
    }

    pub(super) fn signature_of(name: &str, arity: usize) -> u64 {
        match name.strip_prefix('-') {
            Some(rest) => signature(rest, arity as u32, false),
            None => signature(name, arity as u32, true),
        }
    }

    /// This adds nothing to the engine's values, since it may be called from inside.
    pub fn symbol_of(&self, atom: usize) -> Option<Symbol> {
        let (name, args) = self.engine.grounder.parts_of(atom)?;
        let mut names = self.names.lock().unwrap();
        let args: Vec<Symbol> = args.iter().map(|it| names.symbol(*it, &self.engine.grounder.values)).collect();
        Some(match name.strip_prefix('-') {
            Some(rest) => function(rest, &args, false),
            None => function(name, &args, true),
        })
    }

    pub fn find(&mut self, symbol: Symbol) -> Option<usize> {
        if self.is_busy() {
            let grounder = &self.engine.grounder;
            return grounder.signatures().iter().flat_map(|it| grounder.atoms_in(it.0)).find(|it| self.symbol_of(*it) == Some(symbol));
        }
        let mut names = self.names.lock().unwrap();
        let value = names.value(symbol, &mut self.engine.grounder.values);
        self.engine.grounder.find(value)
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_size(it: *const Ctl, size: *mut usize) -> bool {
    unsafe {
        let grounder = &ctl(it).engine.grounder;
        *size = grounder.signatures().iter().map(|it| grounder.atoms_in(it.0).enumerate().filter(|it| grounder.is_place(it.1, it.0)).count()).sum();
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_begin(it: *const Ctl, wanted: *const u64, out: *mut u64) -> bool {
    unsafe {
        let it = ctl(it);
        *out = if wanted.is_null() {
            it.seek(0, false, 0)
        } else {
            let of = signature_of(*wanted);
            let name = format!("{}{}", if of.is_positive { "" } else { "-" }, of.text);
            let found = it.engine.grounder.signatures().iter().find(|it| it.1 == name && it.2 == of.arity as usize).map(|it| it.0);
            found.map_or(END, |pred| it.seek(pred, true, 0))
        };
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_end(_it: *const Ctl, out: *mut u64) -> bool {
    unsafe { *out = END };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_find(it: *const Ctl, symbol: Symbol, out: *mut u64) -> bool {
    unsafe {
        let it = ctl(it);
        *out = END;
        if tag(symbol) == crate::symbols::FUN {
            if let Some(atom) = it.find(symbol) {
                let (pred, at) = it.engine.grounder.place_of(atom);
                *out = place(pred, false, at);
            }
        }
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_iterator_is_equal_to(_it: *const Ctl, a: u64, b: u64, out: *mut bool) -> bool {
    // It doesn't matter how one got there.
    unsafe { *out = a == b || a != END && b != END && (a ^ b) & !(1 << 62) == 0 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_symbol(it: *const Ctl, at: u64, out: *mut Symbol) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.atom_at(at).map(|atom| it.symbol_of(atom).unwrap_or(0)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_is_fact(it: *const Ctl, at: u64, out: *mut bool) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.atom_at(at).map(|atom| it.engine.grounder.is_fact(atom)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_is_external(it: *const Ctl, at: u64, out: *mut bool) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.atom_at(at).map(|atom| it.engine.grounder.is_external(atom)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_literal(it: *const Ctl, at: u64, out: *mut i32) -> bool {
    unsafe { put(out, ctl(it).atom_at(at).map(|atom| outer(2 * atom))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_signatures_size(it: *const Ctl, size: *mut usize) -> bool {
    unsafe { *size = ctl(it).engine.grounder.signatures().len() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_signatures(it: *const Ctl, out: *mut u64, size: usize) -> bool {
    unsafe {
        let all = ctl(it).engine.grounder.signatures();
        if size < all.len() {
            return done(wrong("not enough space"));
        }
        for (i, it) in all.iter().enumerate() {
            *out.add(i) = Ctl::signature_of(it.1, it.2);
        }
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_next(it: *const Ctl, at: u64, out: *mut u64) -> bool {
    unsafe {
        let it = ctl(it);
        let next = it.atom_at(at).map(|_| it.seek((at >> 32 & 0x3FFF_FFFF) as usize, at >> 62 & 1 == 1, at as u32 as usize + 1));
        put(out, next)
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_symbolic_atoms_is_valid(it: *const Ctl, at: u64, out: *mut bool) -> bool {
    unsafe { *out = ctl(it).atom_at(at).is_ok() };
    true
}
