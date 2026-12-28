//! Clingo's C interface, as `clingo.h` declares it. Programs that use clingo's library can use this one instead.
//!
//! A pointer that the interface gives for a control's atoms, theory atoms, configuration or backend is the control's own.

mod app;
mod ast;
mod attributes;
mod backend;
mod configuration;
mod control;
mod crew;
mod glue;
mod kinds;
mod numbers;
mod parse;
mod propagate;
mod roots;
mod script;
mod solve;
mod stats;
mod symbols;
mod theory;
mod unparse;
mod unpool;

#[global_allocator]
static HEAP: system::System = system::System;

use glue::terminated;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_error_string(code: i32) -> *const u8 {
    symbols::stored(match code {
        0 => "success",
        1 => "runtime error",
        2 => "logic error",
        3 => "bad allocation",
        4 => "unknown error",
        _ => return std::ptr::null(),
    })
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_warning_string(code: i32) -> *const u8 {
    symbols::stored(match code {
        0 => "operation undefined",
        1 => "runtime error",
        2 => "atom undefined",
        3 => "file included",
        4 => "variable unbounded",
        5 => "global variable",
        6 => "other",
        _ => "unknown message code",
    })
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_version(major: *mut i32, minor: *mut i32, revision: *mut i32) {
    unsafe {
        *major = 5;
        *minor = 8;
        *revision = 0;
    }
}

/// Keeps a text for good, and gives it with a zero at its end.
pub fn kept(text: &str) -> *const u8 {
    let bytes = terminated(text);
    symbols::stored(std::str::from_utf8(&bytes[..bytes.len() - 1]).unwrap_or(""))
}

/// Nothing calls it. The compiler's optimizer starts from here.
pub fn main() {
    roots::all();
}
