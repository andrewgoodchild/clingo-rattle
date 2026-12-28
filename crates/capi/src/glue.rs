//! The functions of `c/glue.c`, and what all others here need: errors, C strings and calls of given functions.

use std::ffi::c_void;

unsafe extern "C" {
    pub safe fn glue_call(f: u64, a: u64, b: u64, c: u64, d: u64, e: u64, g: u64, h: u64) -> u64;
    pub unsafe fn glue_at_exit(f: u64);
    unsafe fn clingo_set_error(code: i32, message: *const u8);
    pub safe fn clingo_error_code() -> i32;
    pub safe fn clingo_error_message() -> *const u8;
    unsafe fn glue_write(text: *const u8, size: usize, is_error: i32);
    pub safe fn glue_list_new() -> *mut c_void;
    pub safe fn glue_list_adder() -> u64;
    pub unsafe fn glue_list_size(data: *mut c_void) -> usize;
    pub unsafe fn glue_list_at(data: *mut c_void, at: usize) -> u64;
    pub unsafe fn glue_list_free(data: *mut c_void);
    pub safe fn glue_monitor_new() -> *mut c_void;
    pub unsafe fn glue_monitor_free(data: *mut c_void);
    pub unsafe fn glue_lock(data: *mut c_void);
    pub unsafe fn glue_unlock(data: *mut c_void);
    pub unsafe fn glue_signal(data: *mut c_void);
    pub unsafe fn glue_wait(data: *mut c_void, seconds: f64) -> bool;
    pub unsafe fn glue_thread_start(data: *mut c_void, f: u64, argument: u64) -> bool;
    pub unsafe fn glue_thread_join(data: *mut c_void);
    pub unsafe fn glue_thread_is_own(data: *mut c_void) -> bool;
    pub unsafe fn glue_environment(name: *const u8) -> *const u8;
    pub safe fn glue_time() -> f64;
    pub safe fn glue_cpu_time() -> f64;
    pub unsafe fn glue_alarm_start(flag: *const u8, seconds: u32) -> *mut c_void;
    pub unsafe fn glue_alarm_cancel(alarm: *mut c_void);
}

pub const RUNTIME: i32 = 1;
pub const LOGIC: i32 = 2;

/// Why a function gives `false`.
pub struct Fail {
    /// 0 if the error is set already, by a function that this has called.
    pub code: i32,
    pub text: String,
}

pub type Done<T = ()> = Result<T, Fail>;

impl From<String> for Fail {
    fn from(text: String) -> Fail {
        Fail { code: RUNTIME, text }
    }
}

pub fn fail<T>(text: &str) -> Done<T> {
    Err(Fail { code: RUNTIME, text: text.to_string() })
}

pub fn wrong<T>(text: &str) -> Done<T> {
    Err(Fail { code: LOGIC, text: text.to_string() })
}

/// The error is set already.
pub fn known() -> Fail {
    Fail { code: 0, text: String::new() }
}

pub fn set_error(code: i32, text: &str) {
    let text = terminated(text);
    unsafe { clingo_set_error(code, text.as_ptr()) }
}

/// Turns a result into what the interface gives.
pub fn done(result: Done) -> bool {
    match result {
        Ok(()) => true,
        Err(it) => {
            if it.code != 0 {
                set_error(it.code, &it.text);
            }
            false
        }
    }
}

/// Bytes with a zero at the end.
pub fn terminated(text: &str) -> Vec<u8> {
    let mut out: Vec<u8> = text.bytes().filter(|it| *it != 0).collect();
    out.push(0);
    out
}

pub unsafe fn string(p: *const u8) -> String {
    if p.is_null() {
        return String::new();
    }
    let mut size = 0;
    while unsafe { *p.add(size) } != 0 {
        size += 1;
    }
    String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(p, size) }).to_string()
}

/// An array that may be null if it is empty.
pub unsafe fn slice<'a, T>(p: *const T, size: usize) -> &'a [T] {
    if size == 0 || p.is_null() { &[] } else { unsafe { std::slice::from_raw_parts(p, size) } }
}

/// Writes a string where the interface wants one, with the zero at its end.
pub unsafe fn give(text: &str, out: *mut u8, size: usize) -> Done {
    let text = terminated(text);
    if size < text.len() {
        return wrong("not enough space");
    }
    unsafe { std::ptr::copy_nonoverlapping(text.as_ptr(), out, text.len()) };
    Ok(())
}

pub fn write(text: &str) {
    unsafe { glue_write(text.as_ptr(), text.len(), 0) }
}

pub fn complain(text: &str) {
    unsafe { glue_write(text.as_ptr(), text.len(), 1) }
}

/// Calls a function that gives `false` if it has set an error.
pub fn call(f: u64, args: &[u64]) -> Done {
    let at = |i: usize| args.get(i).copied().unwrap_or(0);
    if glue_call(f, at(0), at(1), at(2), at(3), at(4), at(5), at(6)) & 255 != 0 { Ok(()) } else { Err(known()) }
}
