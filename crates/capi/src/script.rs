//! Scripts in languages that others have registered.

use crate::control::{Ctl, Location, collect};
use crate::glue::*;
use crate::symbols::Symbol;
use std::sync::Mutex;

/// `clingo_script_t`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Script {
    execute: u64,
    call: u64,
    callable: u64,
    main: u64,
    free: u64,
    version: *const u8,
}

struct Registered {
    name: String,
    script: Script,
    data: u64,
}

unsafe impl Send for Registered {}

static ALL: Mutex<Vec<Registered>> = Mutex::new(Vec::new());

/// Those that there are now. No lock is held while one runs, since it may use this library.
fn all() -> Vec<(String, Script, u64)> {
    match ALL.lock() {
        Ok(all) => all.iter().map(|it| (it.name.clone(), it.script, it.data)).collect(),
        Err(_) => Vec::new(),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_register_script(name: *const u8, script: *const Script, data: u64) -> bool {
    let it = Registered { name: unsafe { string(name) }, script: unsafe { *script }, data };
    if let Ok(mut all) = ALL.lock() {
        if all.is_empty() {
            let f: unsafe extern "C" fn() = free_all;
            unsafe { glue_at_exit(std::mem::transmute(f)) };
        }
        all.push(it);
    }
    true
}

/// Lets the languages clean up as the process ends. Python writes the rest of its output then.
unsafe extern "C" fn free_all() {
    for (_, it, data) in all() {
        if it.free != 0 {
            glue_call(it.free, data, 0, 0, 0, 0, 0, 0);
        }
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_script_version(name: *const u8) -> *const u8 {
    let name = unsafe { string(name) };
    all().iter().find(|it| it.0 == name).map_or(std::ptr::null(), |it| it.1.version)
}

/// The versions of the languages that a program may use.
pub fn version(name: &str) -> Option<String> {
    all().iter().find(|it| it.0 == name).map(|it| unsafe { string(it.1.version) })
}

/// Which script has a function of this name.
fn owner(name: &str) -> Done<Option<(Script, u64)>> {
    let text = terminated(name);
    for (_, it, data) in all() {
        let mut found = false;
        call(it.callable, &[text.as_ptr() as u64, &mut found as *mut bool as u64, data])?;
        if found {
            return Ok(Some((it, data)));
        }
    }
    Ok(None)
}

/// Calls a function of a script. It gives `None` if there is none of this name.
pub fn try_call(name: &str, args: &[Symbol], at: &Location) -> Option<Done<Vec<Symbol>>> {
    let (it, data) = match owner(name) {
        Ok(found) => found?,
        Err(it) => return Some(Err(it)),
    };
    let list = glue_list_new();
    let text = terminated(name);
    let is_done = glue_call(
        it.call,
        at as *const Location as u64,
        text.as_ptr() as u64,
        args.as_ptr() as u64,
        args.len() as u64,
        glue_list_adder(),
        list as u64,
        data,
    ) & 255
        != 0;
    Some(unsafe { collect(list, is_done) })
}

/// Runs the code of a `#script`.
pub fn run(it: &text::Script) -> Done {
    let (_, script, data) = match all().into_iter().find(|a| a.0 == it.language) {
        Some(found) => found,
        None => return fail(&format!("{}: error: {} support not available\n", it.place.text(), it.language)),
    };
    let location = Location::new(&it.place);
    let code = terminated(&it.code);
    call(script.execute, &[&location as *const Location as u64, code.as_ptr() as u64, data])
}

/// Runs the scripts' function `main`, if there is one.
pub fn main(ctl: *mut Ctl) -> Option<Done> {
    match owner("main") {
        Ok(None) => None,
        Ok(Some((it, data))) => Some(call(it.main, &[ctl as u64, data])),
        Err(it) => Some(Err(it)),
    }
}
