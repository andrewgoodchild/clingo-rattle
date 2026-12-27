//! `clingo_configuration_t`: the options as a tree. The options of all solvers are the same ones.

use crate::control::{Ctl, ctl};
use crate::glue::*;
use crate::kept;
use crate::symbols::put;
use engine::config::ENTRIES;

// Keys: the root, groups, solvers of the array, and options.
const ROOT: u32 = 0;
const GROUPS: [(&str, &str); 5] = [
    ("tester", "Tester Options"),
    ("solve", "Solve Options"),
    ("asp", "Asp Options"),
    ("solver", "Solver Options"),
    ("tester.solver", "Solver Options"),
];
const SOLVER: u32 = 4;
const TESTER_SOLVER: u32 = 5;
const THREADS: u32 = 100;
const FIRST: u32 = 1000;

/// Options of the tester's solver have keys of their own.
const TESTED: u32 = 2000;

fn kind_of(key: u32) -> Done<u32> {
    match key {
        SOLVER | TESTER_SOLVER => Ok(6),
        0..=3 => Ok(4),
        THREADS..FIRST => Ok(4),
        it if option(it).is_some() => Ok(1),
        _ => wrong("invalid key"),
    }
}

fn option(key: u32) -> Option<usize> {
    let at = (if key >= TESTED { key - TESTED } else { key.checked_sub(FIRST)? }) as usize;
    if at < ENTRIES.len() { Some(at) } else { None }
}

/// The names and keys below this one.
fn parts(key: u32) -> Vec<(&'static str, u32)> {
    let within = |prefix: &str, first: u32| -> Vec<(&'static str, u32)> {
        let mut out = Vec::new();
        for (i, it) in ENTRIES.iter().enumerate() {
            let rest = if prefix.is_empty() { Some(it.path) } else { it.path.strip_prefix(prefix) };
            if let Some(name) = rest.filter(|it| !it.contains('.')) {
                out.push((name, first + i as u32));
            }
        }
        out
    };
    match key {
        ROOT => {
            let mut out: Vec<(&'static str, u32)> = (0..4).map(|it| (GROUPS[it].0, it as u32 + 1)).collect();
            out.append(&mut within("", FIRST));
            out
        }
        1 => {
            let mut out = vec![("solver", TESTER_SOLVER)];
            out.append(&mut within("tester.", FIRST));
            out
        }
        2 => within("solve.", FIRST),
        3 => within("asp.", FIRST),
        TESTER_SOLVER => within("solver.", TESTED),
        SOLVER | THREADS..FIRST => within("solver.", FIRST),
        _ => Vec::new(),
    }
}

fn part(key: u32, i: usize) -> Done<(&'static str, u32)> {
    match parts(key).get(i) {
        Some(it) => Ok(*it),
        None => wrong("invalid key"),
    }
}

/// `a.b` is `b` of `a`, and `0` may be the first solver.
fn lookup(mut key: u32, path: &str) -> Option<u32> {
    for name in path.split('.') {
        key = match parts(key).iter().find(|it| it.0 == name) {
            Some(it) => it.1,
            None if key == SOLVER || key == TESTER_SOLVER => name.parse::<u32>().ok().filter(|it| *it < 64).map(|it| if key == SOLVER { THREADS + it } else { key })?,
            None => return None,
        };
    }
    Some(key)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_root(_it: *const Ctl, out: *mut u32) -> bool {
    unsafe { *out = ROOT };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_type(_it: *const Ctl, key: u32, out: *mut u32) -> bool {
    unsafe { put(out, kind_of(key)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_description(_it: *const Ctl, key: u32, out: *mut *const u8) -> bool {
    let text = match key {
        ROOT => Ok("Options"),
        1..=5 => Ok(GROUPS[key as usize - 1].1),
        THREADS..FIRST => Ok("Solver Options"),
        _ => match option(key) {
            Some(it) => Ok(ENTRIES[it].about),
            None => wrong("invalid key"),
        },
    };
    unsafe { put(out, text.map(kept)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_array_size(it: *const Ctl, key: u32, out: *mut usize) -> bool {
    let size = match key {
        SOLVER => Ok(unsafe { ctl(it) }.engine.config.threads()),
        TESTER_SOLVER => Ok(1),
        _ => wrong("not an array"),
    };
    unsafe { put(out, size) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_array_at(_it: *const Ctl, key: u32, i: usize, out: *mut u32) -> bool {
    let found = match key {
        SOLVER if i < 64 => Ok(THREADS + i as u32),
        TESTER_SOLVER if i == 0 => Ok(key),
        _ => wrong("not an array"),
    };
    unsafe { put(out, found) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_map_size(_it: *const Ctl, key: u32, out: *mut usize) -> bool {
    unsafe { *out = parts(key).len() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_map_has_subkey(_it: *const Ctl, key: u32, name: *const u8, out: *mut bool) -> bool {
    unsafe { *out = lookup(key, &string(name)).is_some() };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_map_subkey_name(_it: *const Ctl, key: u32, i: usize, out: *mut *const u8) -> bool {
    unsafe { put(out, part(key, i).map(|it| kept(it.0))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_map_at(_it: *const Ctl, key: u32, name: *const u8, out: *mut u32) -> bool {
    unsafe {
        let name = string(name);
        put(out, match lookup(key, &name) {
            Some(it) => Ok(it),
            None => wrong(&format!("invalid key: '{name}'")),
        })
    }
}

fn entry(key: u32) -> Done<usize> {
    match option(key) {
        Some(it) => Ok(it),
        None => wrong("not a value"),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_value_is_assigned(it: *const Ctl, key: u32, out: *mut bool) -> bool {
    // The tester's options have values only once someone has set them.
    unsafe { put(out, entry(key).map(|at| ctl(it).engine.config.is_set(at) || key < TESTED && ENTRIES[at].path != "tester.configuration")) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_value_get_size(it: *const Ctl, key: u32, out: *mut usize) -> bool {
    unsafe { put(out, entry(key).map(|at| terminated(ctl(it).engine.config.get(at)).len())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_value_get(it: *const Ctl, key: u32, out: *mut u8, size: usize) -> bool {
    unsafe { done(entry(key).and_then(|at| give(ctl(it).engine.config.get(at), out, size))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_configuration_value_set(it: *mut Ctl, key: u32, value: *const u8) -> bool {
    unsafe {
        let value = string(value);
        done(entry(key).and_then(|at| ctl(it).engine.config.set(at, &value).map_err(Fail::from)))
    }
}
