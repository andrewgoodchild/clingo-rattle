//! Adding rules and the like by hand, and telling observers of all that is added.

use crate::control::{Ctl, ctl};
use crate::glue::*;
use crate::symbols::{Names, Symbol, put, stored};
use engine::Control;
use engine::aspif::{Reifier, Statement, external_number, modifier_number};
use grounder::{External, GroundElement, GroundTheoryAtom, TheoryValue};
use search::Modifier;
use std::sync::Mutex;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Weighted {
    pub literal: i32,
    pub weight: i32,
}

/// Who is told of rules.
pub enum Sink {
    Observer([u64; 19], u64),
    /// The file, and what will be in it.
    Aspif(String, String),
    Reified(String, Reifier, String),
    /// In this format, rules come first, so all has to be there before it is written.
    Smodels(Vec<Statement>),
}

impl Sink {
    pub fn begin(&mut self, is_first: bool, is_incremental: bool) -> Done {
        match self {
            Sink::Observer(f, data) => {
                if is_first && f[0] != 0 {
                    call(f[0], &[is_incremental as u64, *data])?;
                }
                if f[1] != 0 { call(f[1], &[*data]) } else { Ok(()) }
            }
            Sink::Aspif(_, out) => {
                if is_first {
                    out.push_str(if is_incremental { "asp 1 0 0 incremental\n" } else { "asp 1 0 0\n" });
                }
                Ok(())
            }
            Sink::Smodels(_) if is_incremental || !is_first => fail("incremental programs not supported in smodels format"),
            Sink::Smodels(_) => Ok(()),
            Sink::Reified(_, _, out) => {
                if is_first && is_incremental {
                    out.push_str("tag(incremental).\n");
                }
                Ok(())
            }
        }
    }

    pub fn end(&mut self, engine: &Control) -> Done {
        let (file, text) = match self {
            Sink::Observer(f, data) => return if f[2] != 0 { call(f[2], &[*data]) } else { Ok(()) },
            Sink::Smodels(all) => {
                crate::glue::write(&engine.smodels(all).map_err(|text| Fail { code: RUNTIME, text })?);
                return Ok(());
            }
            Sink::Aspif(file, out) => {
                out.push_str("0\n");
                (file, out)
            }
            Sink::Reified(file, reifier, out) => {
                reifier.next_step();
                (file, out)
            }
        };
        if file.is_empty() {
            crate::glue::write(text);
            text.clear();
            return Ok(());
        }
        std::fs::write(&*file, &*text).map_err(|error| Fail { code: RUNTIME, text: format!("{file}: {error}") })
    }

    pub fn send(&mut self, all: &[Statement], engine: &Control, names: &Mutex<Names>) -> Done {
        let (f, data) = match self {
            Sink::Observer(f, data) => (f, *data),
            Sink::Aspif(_, out) => {
                let text = engine.aspif(all);
                out.push_str(text.strip_suffix("0\n").unwrap_or(&text));
                return Ok(());
            }
            Sink::Smodels(so_far) => {
                so_far.extend_from_slice(all);
                return Ok(());
            }
            Sink::Reified(_, reifier, out) => {
                out.push_str(&engine.reified(all, reifier));
                return Ok(());
            }
        };
        let pairs = |all: &[(i32, i32)]| -> Vec<Weighted> { all.iter().map(|it| Weighted { literal: it.0, weight: it.1 }).collect() };
        let mut tell = |at: usize, args: &[u64]| if f[at] == 0 { Ok(()) } else { call(f[at], args) };
        for it in all.iter() {
            match it {
                Statement::Rule { is_choice, heads, body } => {
                    tell(3, &[*is_choice as u64, heads.as_ptr() as u64, heads.len() as u64, body.as_ptr() as u64, body.len() as u64, data])?;
                }
                Statement::WeightRule { is_choice, heads, bound, body } => {
                    let body = pairs(body);
                    let head = heads.as_ptr() as u64;
                    tell(4, &[*is_choice as u64, head, heads.len() as u64, *bound as u32 as u64, body.as_ptr() as u64, body.len() as u64, data])?;
                }
                Statement::Minimize(priority, all) => {
                    let all = pairs(all);
                    tell(5, &[*priority as u32 as u64, all.as_ptr() as u64, all.len() as u64, data])?;
                }
                Statement::Project(all) => tell(6, &[all.as_ptr() as u64, all.len() as u64, data])?,
                Statement::OutputAtom(value, atom) => tell(7, &[names.lock().unwrap().symbol(*value, &engine.grounder.values), *atom as u64, data])?,
                Statement::OutputTerm(value, when) => {
                    tell(8, &[names.lock().unwrap().symbol(*value, &engine.grounder.values), when.as_ptr() as u64, when.len() as u64, data])?;
                }
                Statement::External(atom, value) => tell(9, &[*atom as u64, external_number(*value) as u64, data])?,
                Statement::Assume(all) => tell(10, &[all.as_ptr() as u64, all.len() as u64, data])?,
                Statement::Heuristic { atom, modifier, bias, priority, when } => {
                    let kind = modifier_number(*modifier) as u64;
                    tell(11, &[*atom as u64, kind, *bias as u32 as u64, *priority as u64, when.as_ptr() as u64, when.len() as u64, data])?;
                }
                Statement::Edge(from, to, when) => {
                    tell(12, &[*from as u32 as u64, *to as u32 as u64, when.as_ptr() as u64, when.len() as u64, data])?;
                }
                Statement::TheoryNumber(id, it) => tell(13, &[*id as u64, *it as u32 as u64, data])?,
                Statement::TheoryString(id, it) => tell(14, &[*id as u64, stored(it) as u64, data])?,
                Statement::TheoryCompound(id, kind, all) => {
                    tell(15, &[*id as u64, *kind as u32 as u64, all.as_ptr() as u64, all.len() as u64, data])?;
                }
                Statement::TheoryElement(id, terms, when) => {
                    tell(16, &[*id as u64, terms.as_ptr() as u64, terms.len() as u64, when.as_ptr() as u64, when.len() as u64, data])?;
                }
                Statement::TheoryAtom(atom, term, all, None) => {
                    tell(17, &[*atom as u64, *term as u64, all.as_ptr() as u64, all.len() as u64, data])?;
                }
                Statement::TheoryAtom(atom, term, all, Some((operator, right))) => {
                    tell(18, &[*atom as u64, *term as u64, all.as_ptr() as u64, all.len() as u64, *operator as u64, *right as u64, data])?;
                }
            }
        }
        Ok(())
    }
}

impl Ctl {
    /// Does something, of which observers are told in these words.
    fn direct(&mut self, given: Statement, act: impl FnOnce(&mut Ctl) -> Done) -> Done {
        self.check_idle()?;
        self.begin()?;
        self.publish()?;
        act(self)?;
        if !self.sinks.is_empty() {
            self.engine.skip(&mut self.cursor);
            self.send(&[given])?;
        }
        Ok(())
    }

    fn atoms(&mut self, all: &[u32]) -> Done<Vec<usize>> {
        all.iter().map(|it| self.atom(*it)).collect()
    }

    pub fn lits(&mut self, all: &[i32]) -> Done<Vec<usize>> {
        all.iter().map(|it| self.lit(*it)).collect()
    }

    fn weighted(&mut self, all: &[Weighted]) -> Done<Vec<(usize, i64)>> {
        all.iter().map(|it| Ok((self.lit(it.literal)?, it.weight as i64))).collect()
    }
}

fn pairs(all: &[Weighted]) -> Vec<(i32, i32)> {
    all.iter().map(|it| (it.literal, it.weight)).collect()
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_begin(it: *mut Ctl) -> bool {
    unsafe {
        let it = ctl(it);
        done(it.check_idle().and_then(|_| it.begin()))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_end(it: *mut Ctl) -> bool {
    let it = unsafe { ctl(it) };
    done(it.check_idle().and_then(|_| it.publish()))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_rule(it: *mut Ctl, choice: bool, head: *const u32, heads: usize, body: *const i32, size: usize) -> bool {
    unsafe {
        let (head, body) = (slice(head, heads).to_vec(), slice(body, size).to_vec());
        let given = Statement::Rule { is_choice: choice, heads: head.clone(), body: body.clone() };
        done(ctl(it).direct(given, |it| {
            let (head, body) = (it.atoms(&head)?, it.lits(&body)?);
            it.engine.add_rule(choice, &head, &body);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_weight_rule(it: *mut Ctl, choice: bool, head: *const u32, heads: usize, bound: i32, body: *const Weighted, size: usize) -> bool {
    unsafe {
        let (head, body) = (slice(head, heads).to_vec(), slice(body, size));
        let given = Statement::WeightRule { is_choice: choice, heads: head.clone(), bound, body: pairs(body) };
        done(ctl(it).direct(given, |it| {
            let (head, body) = (it.atoms(&head)?, it.weighted(body)?);
            it.engine.add_weight_rule(choice, &head, bound as i64, &body);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_minimize(it: *mut Ctl, priority: i32, all: *const Weighted, size: usize) -> bool {
    unsafe {
        let all = slice(all, size);
        done(ctl(it).direct(Statement::Minimize(priority, pairs(all)), |it| {
            let all = it.weighted(all)?;
            it.engine.add_minimize(priority as i64, &all);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_project(it: *mut Ctl, all: *const u32, size: usize) -> bool {
    unsafe {
        let all = slice(all, size).to_vec();
        done(ctl(it).direct(Statement::Project(all.clone()), |it| {
            let all = it.atoms(&all)?;
            it.engine.add_projection(&all);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_external(it: *mut Ctl, atom: u32, kind: i32) -> bool {
    let value = match kind {
        0 => External::Free,
        1 => External::True,
        2 => External::False,
        _ => External::Released,
    };
    unsafe {
        done(ctl(it).direct(Statement::External(atom, value), |it| {
            let atom = it.atom(atom)?;
            it.engine.grounder.declare(atom, value);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_assume(it: *mut Ctl, all: *const i32, size: usize) -> bool {
    unsafe {
        let all = slice(all, size).to_vec();
        done(ctl(it).direct(Statement::Assume(all.clone()), |it| {
            let all = it.lits(&all)?;
            it.engine.assumed.extend(all);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_heuristic(it: *mut Ctl, atom: u32, kind: i32, bias: i32, priority: u32, when: *const i32, size: usize) -> bool {
    let modifier = match kind {
        0 => Modifier::Level,
        1 => Modifier::Sign,
        2 => Modifier::Factor,
        3 => Modifier::Init,
        4 => Modifier::True,
        _ => Modifier::False,
    };
    unsafe {
        let when = slice(when, size).to_vec();
        let given = Statement::Heuristic { atom, modifier, bias, priority, when: when.clone() };
        done(ctl(it).direct(given, |it| {
            let (atom, when) = (it.atom(atom)?, it.lits(&when)?);
            it.engine.add_hint(atom, modifier, bias as i64, priority as i64, when);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_acyc_edge(it: *mut Ctl, from: i32, to: i32, when: *const i32, size: usize) -> bool {
    unsafe {
        let when = slice(when, size).to_vec();
        done(ctl(it).direct(Statement::Edge(from, to, when.clone()), |it| {
            let when = it.lits(&when)?;
            it.engine.add_edge(from as i64, to as i64, when);
            Ok(())
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_add_atom(it: *mut Ctl, symbol: *const Symbol, out: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        if let Err(it) = it.check_idle() {
            return done(Err(it));
        }
        let atom = if symbol.is_null() {
            Ok(it.engine.grounder.add_nameless())
        } else {
            let value = it.value(*symbol);
            it.engine.grounder.add_atom(value).ok_or_else(|| Fail { code: RUNTIME, text: "this symbol can't be an atom".to_string() })
        };
        put(out, atom.map(|it| it as u32 + 1))
    }
}

unsafe fn add_term(it: *mut Ctl, value: TheoryValue, out: *mut u32) -> bool {
    let it = unsafe { ctl(it) };
    unsafe { put(out, it.check_idle().map(|_| it.engine.grounder.theory.term(value))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_term_number(it: *mut Ctl, number: i32, out: *mut u32) -> bool {
    unsafe { add_term(it, TheoryValue::Num(number as i64), out) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_term_string(it: *mut Ctl, text: *const u8, out: *mut u32) -> bool {
    unsafe { add_term(it, TheoryValue::Sym(string(text)), out) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_term_sequence(it: *mut Ctl, kind: i32, all: *const u32, size: usize, out: *mut u32) -> bool {
    unsafe {
        let all = slice(all, size).to_vec();
        add_term(it, if kind == 0 { TheoryValue::Tuple(all) } else if kind == 1 { TheoryValue::Set(all) } else { TheoryValue::List(all) }, out)
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_term_function(it: *mut Ctl, name: *const u8, all: *const u32, size: usize, out: *mut u32) -> bool {
    unsafe { add_term(it, TheoryValue::Fun(string(name), slice(all, size).to_vec()), out) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_term_symbol(it: *mut Ctl, symbol: Symbol, out: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        if let Err(it) = it.check_idle() {
            return done(Err(it));
        }
        let value = it.value(symbol);
        let grounder = &mut it.engine.grounder;
        *out = grounder.theory.from_value(value, &grounder.values);
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_element(it: *mut Ctl, tuple: *const u32, terms: usize, when: *const i32, size: usize, out: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        if let Err(it) = it.check_idle() {
            return done(Err(it));
        }
        let tuple = slice(tuple, terms).to_vec();
        let element = it.lits(slice(when, size)).map(|when| {
            let condition = when;
            // The order in which they were given is the one that others will see.
            let id = it.engine.grounder.theory.element(GroundElement { tuple, condition });
            if it.conditions.len() <= id as usize {
                it.conditions.resize_with(id as usize + 1, || None);
            }
            id
        });
        put(out, element)
    }
}

unsafe fn add_theory_atom(it: *mut Ctl, atom: u32, name: u32, all: &[u32], guard: Option<(String, u32)>, out: *mut u32) -> bool {
    unsafe {
        let it = ctl(it);
        if let Err(it) = it.check_idle() {
            return done(Err(it));
        }
        let mut elements = all.to_vec();
        elements.sort();
        elements.dedup();
        let value = GroundTheoryAtom { name, elements, guard };
        let result = it.begin().and_then(|_| {
            // `CLINGO_ID_MAX` asks for a new atom, and 0 says that there is none.
            let wanted = if atom == 0 || atom == u32::MAX { None } else { Some(it.atom(atom)?) };
            Ok(it.engine.grounder.place_theory_atom(value, atom == 0, wanted).map_or(0, |it| it as u32 + 1))
        });
        if out.is_null() { done(result.map(|_| ())) } else { put(out, result) }
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_atom(it: *mut Ctl, atom: u32, name: u32, all: *const u32, size: usize, out: *mut u32) -> bool {
    unsafe { add_theory_atom(it, atom, name, slice(all, size), None, out) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_backend_theory_atom_with_guard(
    it: *mut Ctl,
    atom: u32,
    name: u32,
    all: *const u32,
    size: usize,
    operator: *const u8,
    right: u32,
    out: *mut u32,
) -> bool {
    unsafe { add_theory_atom(it, atom, name, slice(all, size), Some((string(operator), right)), out) }
}
