//! Theory atoms, their terms and elements.

use crate::control::{Ctl, ctl};
use crate::glue::*;
use crate::symbols::{put, stored};
use engine::backend::outer;
use grounder::{GroundElement, TheoryValue};

impl Ctl {
    fn term(&self, id: u32) -> Done<&TheoryValue> {
        self.engine.grounder.theory.terms.get(id as usize).ok_or_else(|| Fail { code: LOGIC, text: "invalid theory term".to_string() })
    }

    fn element(&self, id: u32) -> Done<&GroundElement> {
        self.engine.grounder.theory.elements.get(id as usize).ok_or_else(|| Fail { code: LOGIC, text: "invalid theory element".to_string() })
    }

    /// The place of the atom with this number among those of this step.
    fn theory_at(&self, id: u32) -> Done<usize> {
        self.engine.grounder.theory.current.get(id as usize).copied().ok_or_else(|| Fail { code: LOGIC, text: "invalid theory atom".to_string() })
    }

    fn literal_text(&self, atom: usize, is_positive: bool) -> String {
        let name = match self.engine.grounder.atom_of(atom) {
            Some((name, at)) => {
                let mut out = name.to_string();
                if !at.is_empty() {
                    self.engine.grounder.values.show_all(at, false, &mut out);
                }
                out
            }
            None => format!("#aux({})", atom + 1),
        };
        if is_positive { name } else { format!("not {name}") }
    }

    fn condition(&mut self, id: u32) -> Done<&Vec<i32>> {
        let lits = {
            let it = self.element(id)?;
            it.condition.iter().map(|it| outer(*it)).collect::<Vec<i32>>()
        };
        let id = id as usize;
        if self.conditions.len() <= id {
            self.conditions.resize_with(id + 1, || None);
        }
        // Where it is given to others, it has to stay.
        if self.conditions[id].as_ref().is_none_or(|it| **it != lits) {
            self.conditions[id] = Some(Box::new(lits));
        }
        match &self.conditions[id] {
            Some(it) => Ok(it),
            None => Err(known()),
        }
    }

    fn term_text(&self, id: u32) -> String {
        let mut out = String::new();
        self.engine.grounder.theory.show(id, &mut out);
        out
    }

    fn element_text(&self, id: u32) -> String {
        self.engine.grounder.theory.element_text(id, &|atom, is_positive| self.literal_text(atom, is_positive))
    }

    fn atom_text(&self, place: usize) -> String {
        self.engine.grounder.theory.atom_text(place, &|atom, is_positive| self.literal_text(atom, is_positive))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_term_type(it: *const Ctl, id: u32, out: *mut i32) -> bool {
    unsafe {
        put(
            out,
            ctl(it).term(id).map(|it| match it {
                TheoryValue::Tuple(_) => 0,
                TheoryValue::List(_) => 1,
                TheoryValue::Set(_) => 2,
                TheoryValue::Fun(_, _) => 3,
                TheoryValue::Num(_) => 4,
                TheoryValue::Sym(_) => 5,
            }),
        )
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_term_number(it: *const Ctl, id: u32, out: *mut i32) -> bool {
    unsafe {
        put(
            out,
            ctl(it).term(id).and_then(|it| match it {
                TheoryValue::Num(it) => Ok(*it as i32),
                _ => wrong("this theory term isn't a number"),
            }),
        )
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_term_name(it: *const Ctl, id: u32, out: *mut *const u8) -> bool {
    unsafe {
        put(
            out,
            ctl(it).term(id).and_then(|it| match it {
                TheoryValue::Sym(it) | TheoryValue::Fun(it, _) => Ok(stored(it)),
                _ => wrong("this theory term has no name"),
            }),
        )
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_term_arguments(it: *const Ctl, id: u32, out: *mut *const u32, size: *mut usize) -> bool {
    unsafe {
        done(ctl(it).term(id).and_then(|it| match it {
            TheoryValue::Fun(_, all) | TheoryValue::Tuple(all) | TheoryValue::List(all) | TheoryValue::Set(all) => {
                *out = all.as_ptr();
                *size = all.len();
                Ok(())
            }
            TheoryValue::Num(_) | TheoryValue::Sym(_) => {
                *out = std::ptr::null();
                *size = 0;
                Ok(())
            }
        }))
    }
}

/// Defines the pair of functions that give a text.
macro_rules! text {
    ($size:ident, $give:ident, $text:expr) => {
        #[unsafe(no_mangle)]
        #[inline(never)]
        pub unsafe extern "C" fn $size(it: *const Ctl, id: u32, size: *mut usize) -> bool {
            unsafe {
                let text: Done<String> = $text(ctl(it), id);
                put(size, text.map(|it| it.len() + 1))
            }
        }

        #[unsafe(no_mangle)]
        #[inline(never)]
        pub unsafe extern "C" fn $give(it: *const Ctl, id: u32, out: *mut u8, size: usize) -> bool {
            unsafe {
                let text: Done<String> = $text(ctl(it), id);
                done(text.and_then(|it| give(&it, out, size)))
            }
        }
    };
}

fn term_text(it: &mut Ctl, id: u32) -> Done<String> {
    it.term(id)?;
    Ok(it.term_text(id))
}

fn element_text(it: &mut Ctl, id: u32) -> Done<String> {
    it.element(id)?;
    Ok(it.element_text(id))
}

fn atom_text(it: &mut Ctl, id: u32) -> Done<String> {
    let place = it.theory_at(id)?;
    Ok(it.atom_text(place))
}

text!(clingo_theory_atoms_term_to_string_size, clingo_theory_atoms_term_to_string, term_text);
text!(clingo_theory_atoms_element_to_string_size, clingo_theory_atoms_element_to_string, element_text);
text!(clingo_theory_atoms_atom_to_string_size, clingo_theory_atoms_atom_to_string, atom_text);

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_element_tuple(it: *const Ctl, id: u32, out: *mut *const u32, size: *mut usize) -> bool {
    unsafe {
        done(ctl(it).element(id).map(|it| {
            *out = it.tuple.as_ptr();
            *size = it.tuple.len();
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_element_condition(it: *const Ctl, id: u32, out: *mut *const i32, size: *mut usize) -> bool {
    unsafe {
        done(ctl(it).condition(id).map(|it| {
            *out = it.as_ptr();
            *size = it.len();
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_element_condition_id(it: *const Ctl, id: u32, out: *mut i32) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.element(id).map(|_| ()).map(|_| it.engine.element_literal(id)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_size(it: *const Ctl, size: *mut usize) -> bool {
    unsafe { *size = ctl(it).engine.grounder.theory.current.len() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_atom_term(it: *const Ctl, id: u32, out: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.theory_at(id).map(|at| it.engine.grounder.theory.atoms[at].0.name))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_atom_elements(it: *const Ctl, id: u32, out: *mut *const u32, size: *mut usize) -> bool {
    unsafe {
        let it = ctl(it);
        done(it.theory_at(id).map(|at| {
            let all = &it.engine.grounder.theory.atoms[at].0.elements;
            *out = all.as_ptr();
            *size = all.len();
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_atom_has_guard(it: *const Ctl, id: u32, out: *mut bool) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.theory_at(id).map(|at| it.engine.grounder.theory.atoms[at].0.guard.is_some()))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_atom_guard(it: *const Ctl, id: u32, connective: *mut *const u8, term: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        done(it.theory_at(id).and_then(|at| match &it.engine.grounder.theory.atoms[at].0.guard {
            Some((operator, right)) => {
                *connective = stored(operator);
                *term = *right;
                Ok(())
            }
            None => wrong("this theory atom has no guard"),
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_theory_atoms_atom_literal(it: *const Ctl, id: u32, out: *mut i32) -> bool {
    unsafe {
        let it = ctl(it);
        put(out, it.theory_at(id).map(|at| it.engine.grounder.theory.atoms[at].1.map_or(0, |it| outer(2 * it))))
    }
}
