//! `clingo_control_t`: a program with all that belongs to it.

use crate::ast::{self, Ast};
use crate::backend::Sink;
use crate::glue::*;
use crate::kinds;
use crate::numbers::Numbers;
use crate::propagate::Propagator;
use crate::script;
use crate::solve::Handle;
use crate::stats::{Stats, Tree};
use crate::symbols::{Names, Symbol, compare, function, put, signature, signature_of, stored, tag};
use engine::aspif::{Cursor, Statement, external_number, modifier_number};
use engine::backend::{inner, outer};
use engine::{Control, Prepared};
use grounder::External;
use grounder::values::{Caller, Values};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Mutex};

/// What a control is in the middle of while it calls a function of the user's. That one may call back, but then it can't
/// change the control.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Busy {
    No,
    Grounding,
    /// Observers are told of something.
    Telling,
    /// A search starts, and propagators get ready.
    Starting,
}

pub struct Ctl {
    pub engine: Control,
    /// One of `Busy`. It is atomic since calls from inside read it, of which the compiler doesn't know.
    busy: AtomicU8,
    /// What to change once the control is free.
    later: Vec<Box<dyn FnOnce(&mut Ctl)>>,
    /// While grounding, how many external atoms there were before that, and whether answers had costs. What a function of
    /// the user's says of others doesn't count, since the statements that they come from are only looked at later.
    before: Option<(usize, bool)>,
    /// A propagator has changed the program while the search was about to start.
    pub is_outdated: bool,
    /// Observers that were added while others were told of something, or while grounding.
    fresh: Vec<Sink>,
    /// A search's thread and its caller may both ask for symbols. Whoever has this may also add to the engine's values.
    pub names: Arc<Mutex<Names>>,
    pub log: Logger,
    pub propagators: Vec<Rc<Propagator>>,
    pub sinks: Vec<Sink>,
    pub cursor: Cursor,
    has_begun: bool,
    in_step: bool,
    is_step_over: bool,
    /// A search is over that couldn't settle anything since external atoms are open.
    pub is_unsettled: bool,
    pub stats: Tree,
    pub stop: Arc<AtomicBool>,
    pub handle: *mut Handle,
    /// Assumptions that count for the next solve call only.
    pub is_conflicting: bool,
    pub calls: usize,
    /// Observers have taken the place of the search.
    pub is_replaced: bool,
    has_enumeration_assumption: bool,
    has_cleanup: bool,
    pub is_single_shot: bool,
    /// The program is grounded and solved only once, and what is written as text says so.
    pub is_once: bool,
    /// How often parts were grounded.
    grounded: usize,
    /// The application that prints for this control.
    pub app: u64,
    /// For each theory element, the literals of its condition, once someone has asked.
    pub conditions: Vec<Option<Box<Vec<i32>>>>,
    /// What the last solve call has found out for good.
    pub fixed: Vec<Option<bool>>,
    /// Those of the program's scripts that were run.
    scripts: usize,
    /// Models that no later call may find again.
    pub blocked: Vec<Vec<usize>>,
    /// What propagators see, and what they have added for good.
    pub numbers: Numbers,
    /// The time that grounding took since the last solve call.
    pub grounding: f64,
    /// What users have a pointer to, so it stays in its place.
    pub whole_stats: Option<Box<Stats>>,
    /// The program part that trees are added to.
    pub part: (String, Vec<String>),
}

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

pub unsafe fn ctl<'a>(it: *const Ctl) -> &'a mut Ctl {
    unsafe { &mut *(it as *mut Ctl) }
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
struct Callback {
    f: u64,
    data: u64,
    names: Arc<Mutex<Names>>,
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

#[repr(C)]
pub struct Part {
    name: *const u8,
    params: *const Symbol,
    size: usize,
}

impl Ctl {
    pub fn new(log: Logger) -> Ctl {
        Ctl {
            engine: Control::new(),
            busy: AtomicU8::new(Busy::No as u8),
            later: Vec::new(),
            before: None,
            is_outdated: false,
            fresh: Vec::new(),
            names: Arc::new(Mutex::new(Names::default())),
            log,
            propagators: Vec::new(),
            sinks: Vec::new(),
            cursor: Cursor::default(),
            has_begun: false,
            in_step: false,
            is_step_over: false,
            is_unsettled: false,
            stats: Tree::new(),
            stop: Arc::new(AtomicBool::new(false)),
            handle: std::ptr::null_mut(),
            is_conflicting: false,
            calls: 0,
            is_replaced: false,
            has_enumeration_assumption: true,
            has_cleanup: true,
            is_single_shot: false,
            is_once: false,
            grounded: 0,
            app: 0,
            conditions: Vec::new(),
            fixed: Vec::new(),
            scripts: 0,
            blocked: Vec::new(),
            numbers: Numbers::default(),
            grounding: 0.0,
            whole_stats: None,
            part: ("base".to_string(), Vec::new()),
        }
    }

    pub fn symbol(&self, value: u32) -> Symbol {
        self.names.lock().unwrap().symbol(value, &self.engine.grounder.values)
    }

    pub fn value(&mut self, symbol: Symbol) -> u32 {
        self.names.lock().unwrap().value(symbol, &mut self.engine.grounder.values)
    }

    pub fn is_solving(&self) -> bool {
        !self.handle.is_null() && !unsafe { (*self.handle).is_told() }
    }

    /// Does something that calls the user's functions.
    pub fn during<T>(&mut self, what: Busy, act: impl FnOnce(&mut Ctl) -> T) -> T {
        let old = self.busy.swap(what as u8, Ordering::SeqCst);
        let out = act(self);
        self.busy.store(old, Ordering::SeqCst);
        if old == Busy::No as u8 && what != Busy::Starting {
            self.catch_up();
        }
        out
    }

    pub fn is_busy(&self) -> bool {
        self.busy.load(Ordering::SeqCst) != Busy::No as u8
    }

    /// Refuses what can't be done for a function of the user's while the control is in the middle of something.
    pub fn check_free(&self) -> Done {
        match self.busy.load(Ordering::SeqCst) {
            it if it == Busy::Grounding as u8 => wrong("the control must not be changed while it is grounding"),
            it if it == Busy::Telling as u8 => wrong("the control must not be changed by an observer"),
            it if it == Busy::Starting as u8 => wrong("the control must not be changed while a search starts"),
            _ => Ok(()),
        }
    }

    pub fn check_idle(&self) -> Done {
        self.check_free()?;
        if self.is_solving() { wrong("Program updates not supported!") } else { Ok(()) }
    }

    /// Changes something as soon as the control is free. A search that goes on doesn't know of it, but one that is about to
    /// start does, unless this is only `for_next`.
    fn change(&mut self, for_next: bool, act: impl FnOnce(&mut Ctl) + 'static) {
        if !self.is_busy() && !self.is_solving() {
            return act(self);
        }
        self.is_outdated |= !for_next && self.is(Busy::Starting);
        self.later.push(Box::new(act));
    }

    fn is(&self, what: Busy) -> bool {
        self.busy.load(Ordering::SeqCst) == what as u8
    }

    /// Changes an external atom. A search that goes on may rest on its value.
    fn change_external(&mut self, atom: Option<usize>, act: impl FnOnce(&mut Ctl) + 'static) -> Done {
        if !self.is_busy() {
            self.check_idle()?;
        }
        if let (Some(before), Some(at)) = (self.before, atom.and_then(|it| self.engine.grounder.external_place(it))) {
            if at >= before.0 {
                return Ok(());
            }
        }
        self.change(false, act);
        Ok(())
    }

    /// Changes what had to wait.
    pub fn catch_up(&mut self) {
        for it in std::mem::take(&mut self.later) {
            it(self);
        }
    }

    /// Tells observers that something will come, if they don't know yet.
    pub fn begin(&mut self) -> Done {
        if self.sinks.is_empty() || self.in_step {
            return Ok(());
        }
        let is_first = !self.has_begun;
        (self.has_begun, self.in_step) = (true, true);
        self.during(Busy::Telling, |it| it.begin_all(is_first))
    }

    /// Observers that were added meanwhile are told of the rest.
    fn take_fresh(&mut self) -> bool {
        let is_any = !self.fresh.is_empty();
        self.sinks.append(&mut self.fresh);
        is_any
    }

    fn begin_all(&mut self, is_first: bool) -> Done {
        for it in self.sinks.iter_mut() {
            let is_incremental = !self.is_single_shot && !(self.is_once && !matches!(it, Sink::Observer(..)));
            it.begin(is_first, is_incremental)?;
        }
        Ok(())
    }

    /// Adds an observer, which is told only of what comes from now on.
    pub fn add_sink(&mut self, it: Sink) {
        if self.sinks.is_empty() {
            self.engine.skip(&mut self.cursor);
        }
        self.sinks.push(it);
    }

    /// Gives observers all that is new.
    pub fn publish(&mut self) -> Done {
        self.take_fresh();
        if self.sinks.is_empty() {
            return Ok(());
        }
        let all = self.engine.statements(&mut self.cursor);
        if !all.is_empty() {
            self.begin()?;
        }
        self.send(&all)
    }

    pub fn send(&mut self, all: &[Statement]) -> Done {
        if all.is_empty() {
            return Ok(());
        }
        self.during(Busy::Telling, |it| {
            let names = it.names.clone();
            let mut told = 0;
            loop {
                it.sinks[told..].iter_mut().try_for_each(|sink| sink.send(all, &it.engine, &names))?;
                told = it.sinks.len();
                if !it.take_fresh() {
                    return Ok(());
                }
            }
        })
    }

    /// The step's rules are complete.
    pub fn end_step(&mut self) -> Done {
        self.begin()?;
        self.publish()?;
        if self.in_step {
            self.in_step = false;
            return self.during(Busy::Telling, |it| it.sinks.iter_mut().try_for_each(|sink| sink.end(&it.engine)));
        }
        Ok(())
    }

    pub fn load(&mut self, file: &str) -> Done {
        self.check_idle()?;
        match self.engine.load(file) {
            Ok(()) => self.after_reading(),
            Err(it) => Err(self.log.error(&it, "parsing failed")),
        }
    }

    /// While a search goes on, this only keeps the text for later grounding, as in clingo.
    pub fn add(&mut self, name: &str, parameters: &[String], source: &str) -> Done {
        if engine::is_aspif_header(source) {
            self.check_idle()?;
        } else if self.is(Busy::Grounding) || self.is(Busy::Telling) {
            engine::check(source).map_err(|it| self.log.error(&it, "parsing failed"))?;
            let (name, parameters, source) = (name.to_string(), parameters.to_vec(), source.to_string());
            self.change(true, move |it| {
                if let Err(error) = it.add(&name, &parameters, &source) {
                    it.log.say(1, &error.text);
                }
            });
            return Ok(());
        }
        match self.engine.add(name, parameters, source) {
            Ok(()) => self.after_reading(),
            Err(it) => Err(self.log.error(&it, "parsing failed")),
        }
    }

    /// Adds a statement that is given as a tree, by way of its text.
    pub fn add_tree(&mut self, it: &Ast) -> Done {
        self.check_free()?;
        if let Some(it) = ast::part(it) {
            self.part = it;
            return Ok(());
        }
        if it.kind() == kinds::COMMENT {
            return Ok(());
        }
        let place = it.place().map(|it| unsafe {
            let (from, to) = ((it.begin_line, it.begin_column), (it.end_line, it.end_column));
            Arc::new(text::Span { file: string(it.begin_file), from, to, inside: None })
        });
        let (name, parameters) = self.part.clone();
        match self.engine.add_placed(&name, &parameters, &it.exact(), text::Place(place)) {
            Ok(()) => Ok(()),
            Err(it) => Err(self.log.error(&it, "invalid ast")),
        }
    }

    /// Runs scripts that are new, and tells of files that were included twice.
    pub fn after_reading(&mut self) -> Done {
        self.tell_notes();
        while self.scripts < self.engine.program.scripts.len() {
            let it = self.engine.program.scripts[self.scripts].clone();
            self.scripts += 1;
            if let Err(it) = script::run(&it) {
                return Err(it);
            }
        }
        if self.engine.has_aspif() && !self.is_solving() { self.publish() } else { Ok(()) }
    }

    fn add_aspif(&mut self, source: &str, name: &str) -> Done {
        self.check_idle()?;
        match self.engine.read_aspif(source, name) {
            Ok(()) => self.after_reading(),
            Err(it) => Err(self.log.error(&it, "parsing failed")),
        }
    }

    pub fn ground(&mut self, parts: &[(String, Vec<Symbol>)], f: u64, data: u64) -> Done {
        self.check_idle()?;
        self.catch_up();
        self.during(Busy::Grounding, |it| {
            let out = it.ground_parts(parts, f, data);
            it.before = None;
            out
        })
    }

    fn ground_parts(&mut self, parts: &[(String, Vec<Symbol>)], f: u64, data: u64) -> Done {
        if self.is_single_shot && self.grounded > 0 {
            return wrong("incremental mode is not supported with --single-shot");
        }
        if parts.is_empty() {
            return Ok(());
        }
        if self.has_cleanup {
            self.cleanup();
        }
        self.next_step();
        self.begin()?;
        if self.sinks.is_empty() {
            // One that is added meanwhile is told of all that comes now.
            self.engine.skip(&mut self.cursor);
        }
        self.grounded += 1;
        self.before = Some((self.engine.grounder.externals.len(), !self.engine.grounder.costs().is_empty()));
        let began = glue_time();
        let mut given = Vec::new();
        for (name, params) in parts.iter() {
            given.push((name.clone(), params.iter().map(|it| self.value(*it)).collect::<Vec<u32>>()));
        }
        self.engine.grounder.values.caller = Some(Box::new(Callback { f, data, names: self.names.clone() }));
        let result = self.engine.ground(&given);
        self.engine.grounder.values.caller = None;
        self.tell_notes();
        self.grounding += glue_time() - began;
        match result {
            Ok(()) => self.publish(),
            Err(it) if it == KNOWN => Err(known()),
            Err(it) => Err(self.log.error(&it, "grounding stopped because of errors")),
        }
    }

    /// After a solve call, whatever comes belongs to a new step.
    pub fn next_step(&mut self) {
        if std::mem::replace(&mut self.is_step_over, false) {
            self.engine.grounder.theory.next_step();
        }
    }

    fn tell_notes(&mut self) {
        for it in self.engine.notes() {
            self.log.say(it.0, &it.1);
        }
    }

    pub fn has_enumeration_assumption(&self) -> bool {
        self.has_enumeration_assumption
    }

    pub fn prepare(&mut self) -> Done<Prepared> {
        self.next_step();
        self.end_step()?;
        self.is_step_over = true;
        Ok(self.engine.prepare()?)
    }

    /// Makes sure that atoms up to this number exist, and gives its place here.
    pub fn atom(&mut self, number: u32) -> Done<usize> {
        if number == 0 {
            return wrong("invalid atom");
        }
        while self.engine.grounder.atom_count() < number as usize {
            self.engine.grounder.add_nameless();
        }
        Ok(number as usize - 1)
    }

    pub fn lit(&mut self, it: i32) -> Done<usize> {
        self.atom(it.unsigned_abs())?;
        Ok(inner(it))
    }

    /// Drops atoms that can't be true any more, and makes facts of those that always are.
    fn cleanup(&mut self) {
        if std::mem::replace(&mut self.is_unsettled, false) {
            // (an error comes again when the next search starts)
            self.fixed = self.engine.settled().unwrap_or_default();
        }
        for (atom, value) in std::mem::take(&mut self.fixed).into_iter().enumerate() {
            if let Some(it) = value {
                self.engine.grounder.fix(atom, it);
            }
        }
    }
}

/// Rattle's library can't read the environment when it is loaded by another program, so the C part does.
pub fn take_folders() {
    if let Some(it) = crate::app::given(unsafe { glue_environment(b"CLINGOPATH\0".as_ptr()) }) {
        let _ = engine::loader::FOLDERS.set(it);
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_new(args: *const *const u8, size: usize, logger: u64, data: u64, limit: u32, out: *mut *mut Ctl) -> bool {
    unsafe {
        take_folders();
        let args: Vec<String> = slice(args, size).iter().map(|it| string(*it)).collect();
        let mut it = Ctl::new(Logger::new(logger, data, limit));
        let mut options = engine::options::Options::new();
        if let Err(error) = options.read(&args, &[]) {
            return done(fail(&error));
        }
        it.log.silent = options.silent;
        it.is_single_shot = options.is_single_shot;
        it.engine.program.constants = options.constants;
        it.engine.config = options.config;
        for text in options.shows.iter() {
            let _ = it.engine.add("base", &[], text);
        }
        *out = Box::into_raw(Box::new(it));
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_free(it: *mut Ctl) {
    if !it.is_null() {
        unsafe {
            let handle = (*it).handle;
            if (*it).is_busy() || !handle.is_null() && (*handle).is_inside() {
                // One of its own functions frees it. The control is still needed below that, so it stays.
                return;
            }
            if !handle.is_null() {
                crate::solve::clingo_solve_handle_close(handle);
            }
            drop(Box::from_raw(it));
        }
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_load(it: *mut Ctl, file: *const u8) -> bool {
    unsafe { done(ctl(it).load(&string(file))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_load_aspif(it: *mut Ctl, files: *const *const u8, size: usize) -> bool {
    unsafe {
        for file in slice(files, size).iter() {
            let name = string(*file);
            let result = match std::fs::read_to_string(&name) {
                Ok(text) => ctl(it).add_aspif(&text, &name),
                Err(error) => fail(&format!("{name}: {error}")),
            };
            if result.is_err() {
                return done(result);
            }
        }
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_add(it: *mut Ctl, name: *const u8, params: *const *const u8, size: usize, program: *const u8) -> bool {
    unsafe {
        let params: Vec<String> = slice(params, size).iter().map(|it| string(*it)).collect();
        done(ctl(it).add(&string(name), &params, &string(program)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_ground(it: *mut Ctl, parts: *const Part, size: usize, f: u64, data: u64) -> bool {
    unsafe {
        let parts: Vec<(String, Vec<Symbol>)> =
            slice(parts, size).iter().map(|it| (string(it.name), slice(it.params, it.size).to_vec())).collect();
        done(ctl(it).ground(&parts, f, data))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_cleanup(it: *mut Ctl) -> bool {
    let it = unsafe { ctl(it) };
    // Otherwise the next grounding does it.
    if it.check_idle().is_ok() {
        it.cleanup();
    }
    true
}

/// Whether this literal is an external atom's, and which.
unsafe fn external(it: *mut Ctl, literal: i32) -> Option<usize> {
    let it = unsafe { ctl(it) };
    let atom = literal.unsigned_abs() as usize;
    if atom == 0 || atom > it.engine.grounder.atom_count() { None } else { Some(atom - 1) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_assign_external(it: *mut Ctl, literal: i32, value: i32) -> bool {
    let known = unsafe { external(it, literal).filter(|atom| ctl(it).engine.grounder.is_known(*atom)) };
    let value = match (value, literal > 0) {
        (0, _) => External::Free,
        (1, true) | (2, false) => External::True,
        _ => External::False,
    };
    done(unsafe { ctl(it) }.change_external(known, move |it| {
        if let Some(atom) = known {
            it.engine.grounder.assign(atom, value);
        } else if literal != 0 {
            // Nothing else has this atom, so this makes it an external one.
            if let Ok(atom) = it.atom(literal.unsigned_abs()) {
                it.engine.grounder.declare(atom, value);
            }
        }
    }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_release_external(it: *mut Ctl, literal: i32) -> bool {
    let atom = unsafe { external(it, literal) };
    done(unsafe { ctl(it) }.change_external(atom, move |it| {
        if let Some(atom) = atom {
            it.engine.grounder.assign(atom, External::Released);
        }
    }))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_remove_minimize(it: *mut Ctl) -> bool {
    let it = unsafe { ctl(it) };
    // Costs that are only grounded after this call stay.
    if it.before.map_or_else(|| !it.engine.grounder.costs().is_empty(), |before| before.1) {
        it.change(false, |it| it.engine.remove_minimize());
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_update_project(it: *mut Ctl, atoms: *const u32, size: usize, append: bool) -> bool {
    let atoms = unsafe { slice(atoms, size) }.to_vec();
    if atoms.contains(&0) {
        return done(wrong("invalid atom"));
    }
    unsafe { ctl(it) }.change(false, move |it| {
        let all: Vec<usize> = atoms.iter().filter_map(|atom| it.atom(*atom).ok()).collect();
        if !append {
            it.engine.clear_projection();
        }
        it.engine.add_projection(&all);
    });
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_register_propagator(it: *mut Ctl, given: *const [u64; 5], data: u64, _sequential: bool) -> bool {
    unsafe {
        let given = *given;
        ctl(it).change(true, move |it| it.propagators.push(Rc::new(Propagator { f: given, data })));
        true
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_is_conflicting(it: *const Ctl) -> bool {
    let it = unsafe { ctl(it) };
    it.is_conflicting || it.engine.grounder.is_conflicting()
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_interrupt(it: *mut Ctl) {
    unsafe { ctl(it).stop.store(true, std::sync::atomic::Ordering::Relaxed) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn clingo_control_clasp_facade(_it: *mut Ctl, _out: *mut u64) -> bool {
    done(fail("there is no clasp here"))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_configuration(it: *mut Ctl, out: *mut *mut Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_set_enable_enumeration_assumption(it: *mut Ctl, enable: bool) -> bool {
    unsafe { ctl(it).has_enumeration_assumption = enable };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_get_enable_enumeration_assumption(it: *mut Ctl) -> bool {
    unsafe { ctl(it).has_enumeration_assumption }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_set_enable_cleanup(it: *mut Ctl, enable: bool) -> bool {
    unsafe { ctl(it).has_cleanup = enable };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_get_enable_cleanup(it: *mut Ctl) -> bool {
    unsafe { ctl(it).has_cleanup }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_get_const(it: *const Ctl, name: *const u8, out: *mut Symbol) -> bool {
    unsafe {
        let (it, name) = (ctl(it), string(name));
        // Whatever calls this from inside may be adding to the values, so this has its own.
        let mut values = Values::new();
        let found = grounder::constant(&it.engine.program, &name, &mut values);
        put(out, found.map_err(Fail::from).map(|value| match value {
            Some(value) => Names::default().symbol(value, &values),
            None => function(&name, &[], true),
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_has_const(it: *const Ctl, name: *const u8, out: *mut bool) -> bool {
    unsafe {
        let name = string(name);
        *out = ctl(it).engine.program.constants.iter().any(|it| it.name == name);
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_symbolic_atoms(it: *const Ctl, out: *mut *const Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_theory_atoms(it: *const Ctl, out: *mut *const Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_register_observer(it: *mut Ctl, given: *const [u64; 19], replace: bool, data: u64) -> bool {
    unsafe {
        let given = *given;
        let it = ctl(it);
        if it.is(Busy::Grounding) || it.is(Busy::Telling) {
            it.is_replaced |= replace;
            it.fresh.push(Sink::Observer(given, data));
            return true;
        }
        it.change(true, move |it| {
            it.is_replaced |= replace;
            it.add_sink(Sink::Observer(given, data));
        });
        true
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_register_backend(it: *mut Ctl, kind: u32, file: *const u8, replace: bool) -> bool {
    unsafe {
        if let Err(it) = ctl(it).check_idle() {
            return done(Err(it));
        }
        ctl(it).is_replaced |= replace;
        let file = string(file);
        if let Err(error) = std::fs::write(&file, "") {
            return done(fail(&format!("{file}: {error}")));
        }
        ctl(it).add_sink(match kind {
            4 => Sink::Aspif(file, String::new()),
            5 => return done(fail("the smodels format is not supported")),
            _ => Sink::Reified(file, engine::aspif::Reifier::new(kind & 2 != 0, kind & 1 != 0), String::new()),
        });
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_backend(it: *mut Ctl, out: *mut *mut Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_parse_term(source: *const u8, logger: u64, data: u64, limit: u32, out: *mut Symbol) -> bool {
    unsafe {
        let mut log = Logger::new(logger, data, limit);
        let mut control = Control::new();
        let result = match text::parse_term(&string(source)) {
            Err(it) => Err(log.error(&format!("<string>:{it}"), "syntax error")),
            Ok(term) => match grounder::value(&term, &mut control.grounder.values) {
                Ok(it) => Ok(Names::default().symbol(it, &control.grounder.values)),
                Err(_) => fail("evaluation error"),
            },
        };
        put(out, result)
    }
}

// Symbolic atoms. A place is a predicate's number, whether only its atoms are wanted, and an atom's place among these.
const END: u64 = u64::MAX;

fn place(pred: usize, is_only: bool, at: usize) -> u64 {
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

    fn signature_of(name: &str, arity: usize) -> u64 {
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

/// Sorts symbols as clingo does.
pub fn sort(all: &mut [Symbol]) {
    all.sort_by(|a, b| compare(*a, *b));
}

pub fn numbers(modifier: search::Modifier, value: External) -> (i32, i32) {
    (modifier_number(modifier), external_number(value))
}
