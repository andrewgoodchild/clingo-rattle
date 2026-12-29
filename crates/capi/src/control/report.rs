//! What is told to the user's logger, with places, and calls of the user's functions while grounding.

use crate::script;
use crate::glue::*;
use crate::symbols::{Names, Symbol, function, stored};
use grounder::values::{Caller, Values};
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub struct Logger {
    pub f: u64,
    pub data: u64,
    pub limit: u32,
    /// Codes of messages that aren't wanted.
    pub silent: Vec<i32>,
}

impl Logger {
    pub fn new(f: u64, data: u64, limit: u32) -> Logger {
        Logger { f, data, limit, silent: Vec::new() }
    }

    pub fn say(&mut self, code: i32, text: &str) {
        if self.limit == 0 || self.silent.contains(&code) {
            return;
        }
        self.limit -= 1;
        if self.f == 0 {
            complain(&format!("{}\n\n", text.trim_end_matches('\n')));
            return;
        }
        let bytes = terminated(text);
        glue_call(self.f, code as u64, bytes.as_ptr() as u64, self.data, 0, 0, 0, 0);
    }

    /// Tells of an error in a program, and gives what the interface says then.
    pub fn error(&mut self, text: &str, summary: &str) -> Fail {
        let mut is_over = false;
        for it in text.trim_end().split("\n\n") {
            is_over = self.limit == 0;
            self.say(1, &format!("{it}\n"));
        }
        Fail { code: RUNTIME, text: if is_over { "too many messages." } else { summary }.to_string() }
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Location {
    pub begin_file: *const u8,
    pub end_file: *const u8,
    pub begin_line: usize,
    pub end_line: usize,
    pub begin_column: usize,
    pub end_column: usize,
}

impl Location {
    /// With names of files that stay.
    pub unsafe fn kept(&self) -> Location {
        let (begin_file, end_file) = unsafe { (stored(&string(self.begin_file)), stored(&string(self.end_file))) };
        Location { begin_file, end_file, ..*self }
    }

    pub fn text(&self) -> String {
        let (from, to) = unsafe { (string(self.begin_file), string(self.end_file)) };
        let mut out = format!("{from}:{}:{}", self.begin_line, self.begin_column);
        if from != to {
            out.push_str(&format!("-{to}:{}:{}", self.end_line, self.end_column));
        } else if self.begin_line != self.end_line {
            out.push_str(&format!("-{}:{}", self.end_line, self.end_column));
        } else if self.begin_column != self.end_column {
            out.push_str(&format!("-{}", self.end_column));
        }
        out
    }

    pub fn new(at: &text::Place) -> Location {
        let at = match &at.0 {
            Some(it) => (**it).clone(),
            None => text::Span { file: "<internal>".to_string(), from: (1, 1), to: (1, 1), inside: None },
        };
        let file = stored(&at.file);
        Location {
            begin_file: file,
            end_file: file,
            begin_line: at.from.0,
            end_line: at.to.0,
            begin_column: at.from.1,
            end_column: at.to.1,
        }
    }
}

/// Calls the function that `clingo_control_ground` was given, or scripts, for `@f(..)`.
pub(super) struct Callback {
    pub(super) f: u64,
    pub(super) data: u64,
    pub(super) names: Arc<Mutex<Names>>,
}

/// An error that is set already. No other error has this text.
pub const KNOWN: &str = "\u{0}";

impl Caller for Callback {
    fn call(&mut self, name: &str, arguments: &[u32], at: &text::Place, values: &mut Values) -> Result<Vec<u32>, String> {
        let args: Vec<Symbol> = arguments.iter().map(|it| self.names.lock().unwrap().symbol(*it, values)).collect();
        let location = Location::new(at);
        let found = if self.f != 0 {
            let list = glue_list_new();
            let name = terminated(name);
            let is_done = glue_call(
                self.f,
                &location as *const Location as u64,
                name.as_ptr() as u64,
                args.as_ptr() as u64,
                args.len() as u64,
                self.data,
                glue_list_adder(),
                list as u64,
            ) & 255
                != 0;
            unsafe { collect(list, is_done) }
        } else {
            match script::try_call(name, &args, &location) {
                Some(it) => it,
                None => {
                    values.note_undefined(&(at.clone(), format!("function '{name}' not found")));
                    Ok(Vec::new())
                }
            }
        };
        let found = found.map_err(|it| if it.code == 0 { KNOWN.to_string() } else { it.text })?;
        Ok(found.iter().map(|it| self.names.lock().unwrap().value(*it, values)).collect())
    }
}

/// Takes what a callback has added to a list.
pub unsafe fn collect(list: *mut std::ffi::c_void, is_done: bool) -> Done<Vec<Symbol>> {
    unsafe {
        let all = (0..glue_list_size(list)).map(|i| glue_list_at(list, i)).collect();
        glue_list_free(list);
        if is_done { Ok(all) } else { Err(known()) }
    }
}
