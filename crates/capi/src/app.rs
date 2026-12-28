//! `clingo_main`: the command line application, with a program's own options, main function and way to print models.

use crate::control::{Ctl, Logger, ctl};
use crate::glue::*;
use crate::script;
use crate::solve::Found;
use crate::symbols::{Symbol, function, number, number_of, tag};
use engine::Outcome;
use engine::aspif::Reifier;
use engine::options::{Extra, Options, Output, help};
use engine::printer::{Format, HOLE, Printer};
use grounder::External;
use search::Effort;
use std::sync::Arc;

const NAME: usize = 0;
const VERSION: usize = 1;
const LIMIT: usize = 2;
const MAIN: usize = 3;
const LOGGER: usize = 4;
const PRINTER: usize = 5;
const REGISTER: usize = 6;
const VALIDATE: usize = 7;

const SHOWN: u32 = 2;
const THEORY: u32 = 16;

/// `clingo_options_t`.
pub struct List {
    extras: Vec<Extra>,
    actions: Vec<Action>,
}

enum Action {
    Parse(u64, u64),
    Flag(*mut bool),
}

pub struct App {
    /// `clingo_application_t`, where nothing is 0.
    f: [u64; 8],
    data: u64,
    name: String,
    printer: Printer,
    /// Whether answers are printed.
    is_loud: bool,
    output: Output,
    began: f64,
    /// When the time is up.
    end: f64,
}

pub fn given(p: *const u8) -> Option<String> {
    if p.is_null() { None } else { Some(unsafe { string(p) }) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_options_add(
    it: *mut List,
    group: *const u8,
    option: *const u8,
    about: *const u8,
    parse: u64,
    data: u64,
    is_multi: bool,
    argument: *const u8,
) -> bool {
    unsafe {
        let it = &mut *it;
        it.add(string(group), &string(option), string(about), given(argument), false, is_multi);
        it.actions.push(Action::Parse(parse, data));
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_options_add_flag(it: *mut List, group: *const u8, option: *const u8, about: *const u8, target: *mut bool) -> bool {
    unsafe {
        let it = &mut *it;
        it.add(string(group), &string(option), string(about), None, true, false);
        it.actions.push(Action::Flag(target));
    }
    true
}

impl List {
    fn add(&mut self, group: String, option: &str, about: String, argument: Option<String>, is_flag: bool, is_multi: bool) {
        let mut parts = option.split(',');
        let long = parts.next().unwrap_or("").trim_end_matches('!').to_string();
        // Other parts say how important it is.
        let short = parts.find(|it| it.len() == 1).and_then(|it| it.chars().next());
        self.extras.push(Extra { group, option: long, short, about, argument, is_flag, is_multi });
    }
}

impl App {
    fn has(&self, which: usize) -> bool {
        self.f[which] != 0
    }

    fn write(&self, text: &str) {
        if self.is_loud && !text.is_empty() {
            write(text);
        }
    }

    fn complain(&self, text: &str) {
        complain(&format!("*** ERROR: ({}): {text}\n", self.name));
    }
}

/// Tells the user of these.
pub fn warn(it: u64, texts: &[&str]) {
    let it = unsafe { &*(it as *mut App) };
    for text in texts {
        complain(&format!("*** Warn : ({}): {text}\n", it.name));
    }
}

/// The start of a solve call.
pub fn begin(place: u64, mode: engine::OptMode, ignores_costs: bool) {
    let it = unsafe { &mut *(place as *mut App) };
    if ignores_costs {
        warn(place, &[engine::IGNORED]);
    }
    it.printer.now = glue_time() - it.began;
    let text = it.printer.begin(mode);
    it.write(&text);
}

unsafe extern "C" fn print_usual(text: *const String) -> bool {
    write(&format!("{}\n", unsafe { &*text }));
    true
}

pub fn is_solving(it: u64) -> bool {
    it == 0 || unsafe { &*(it as *const App) }.output == Output::Solve
}

pub fn print(it: u64, found: &mut Found) -> Done {
    let it = unsafe { &mut *(it as *mut App) };
    let atoms: Vec<String> = found.symbols(SHOWN | THEORY).iter().map(|it| crate::symbols::shown(*it)).collect();
    it.printer.now = glue_time() - it.began;
    if !it.has(PRINTER) || !it.is_loud || it.printer.format != Format::Plain {
        let text = it.printer.model(&found.model, &atoms);
        it.write(&text);
        return Ok(());
    }
    // What the application prints goes in between.
    let text = atoms.join(&it.printer.between);
    let whole = it.printer.model(&found.model, &[HOLE.to_string()]);
    match whole.split_once("\u{0}\n") {
        Some((before, after)) => {
            it.write(before);
            let f: unsafe extern "C" fn(*const String) -> bool = print_usual;
            let usual: u64 = unsafe { std::mem::transmute(f) };
            let done = call(it.f[PRINTER], &[found as *mut Found as u64, usual, &text as *const String as u64, it.data]);
            it.write(after);
            done.map_err(|_| crate::propagate::taken())
        }
        None => {
            it.write(&whole);
            Ok(())
        }
    }
}

/// Whether the application's time is up. The alarm may ring a little earlier than this clock says.
pub fn is_late(it: u64) -> bool {
    it != 0 && glue_time() > unsafe { &*(it as *const App) }.end - 0.01
}

pub fn finish(it: u64, outcome: Outcome, effort: Effort, solving: f64, first: f64) {
    let it = unsafe { &mut *(it as *mut App) };
    it.printer.now = glue_time() - it.began;
    it.printer.solving += solving;
    it.printer.worked(effort);
    if it.printer.first.is_none() && outcome.is_sat {
        it.printer.first = Some(first);
    }
    let text = it.printer.end(outcome);
    it.write(&text);
}

/// Runs a program that includes `<incmode>`, as clingo does.
fn incremental(ctl: &mut Ctl) -> Done {
    let mut constant = |name: &str| -> Done<Option<Symbol>> { Ok(ctl.engine.constant(name)?.map(|it| ctl.symbol(it))) };
    let is_number = |it: &Symbol| tag(*it) == 1;
    let least = constant("imin")?.filter(is_number).map_or(0, number_of);
    let most = constant("imax")?.filter(is_number).map_or(i32::MAX, number_of);
    let goal = constant("istop")?.map_or("SAT".to_string(), |it| crate::symbols::shown(it).trim_matches('"').to_string());
    let mut step = 0;
    let mut bits = 0;
    loop {
        // A search that ends at once doesn't look at the time.
        if is_late(ctl.app) {
            unsafe { &mut *(ctl.app as *mut App) }.printer.outcome.is_interrupted = true;
            return Ok(());
        }
        if step > 0 && bits & 8 != 0 {
            return Ok(());
        }
        let is_reached = match goal.as_str() {
            "SAT" => bits & 1 != 0,
            "UNSAT" => bits & 2 != 0,
            "UNKNOWN" => bits & 3 == 0,
            _ => false,
        };
        if step >= most || step > 0 && step >= least && is_reached {
            return Ok(());
        }
        let now = number(step);
        let mut parts = vec![("check".to_string(), vec![now])];
        if step > 0 {
            set(ctl, step - 1, External::Released);
            parts.push(("step".to_string(), vec![now]));
        } else {
            parts.push(("base".to_string(), Vec::new()));
        }
        ctl.ground(&parts, 0, 0)?;
        set(ctl, step, External::True);
        bits = ctl.solve_all()?;
        step += 1;
    }
}

/// Sets the external atom `query(step)`.
fn set(ctl: &mut Ctl, step: i32, value: External) {
    let query = ctl.value(function("query", &[number(step)], true));
    if let Some(atom) = ctl.engine.grounder.find(query) {
        ctl.engine.grounder.assign(atom, value);
    }
}

fn run(app: &mut App, it: *mut Ctl, options: &Options) -> Done {
    let ctl = unsafe { ctl(it) };
    // With only clingo's solver, there is no program of the user's to run.
    if app.has(MAIN) && !options.is_ground {
        let names: Vec<Vec<u8>> = options.files.iter().map(|it| terminated(it)).collect();
        let files: Vec<*const u8> = names.iter().map(|it| it.as_ptr()).collect();
        return call(app.f[MAIN], &[it as u64, files.as_ptr() as u64, files.len() as u64, app.data]);
    }
    if !options.is_ground {
        for file in options.files.iter() {
            ctl.load(file)?;
        }
    }
    if let Some(it) = script::main(it) {
        return it;
    }
    if ctl.engine.is_incremental {
        return incremental(ctl);
    }
    ctl.is_once = true;
    ctl.ground(&[("base".to_string(), Vec::new())], 0, 0)?;
    ctl.solve_all().map(|_| ())
}

/// The number after the last call, for errors that are set.
fn text_of(it: Fail) -> String {
    if it.code == 0 { crate::propagate::taken().text } else { it.text }
}

fn version_text(name: &str, version: &str) -> String {
    let language = |shown: &str, name: &str| match script::version(name) {
        Some(it) => format!("with {shown} {it}"),
        None => format!("without {shown}"),
    };
    format!(
        "{name} version {version}\nAddress model: 64-bit\n\nlibclingo version 5.8.0 (clingo-rattle)\nConfiguration: {}, {}\n\n\
         clingo-rattle's own search\nConfiguration: WITH_THREADS=1\n\nLicense: Apache-2.0\n",
        language("Python", "python"),
        language("Lua", "lua")
    )
}

fn start(f: [u64; 8], args: &[String], data: u64) -> i32 {
    crate::control::take_folders();
    let began = glue_time();
    let cpu = glue_cpu_time();
    let text = |which: usize, usual: &str| {
        if f[which] == 0 {
            return usual.to_string();
        }
        given(glue_call(f[which], data, 0, 0, 0, 0, 0, 0) as *const u8).unwrap_or_else(|| usual.to_string())
    };
    let (name, version) = (text(NAME, "clingo"), text(VERSION, "5.8.0"));
    let limit = if f[LIMIT] == 0 { 20 } else { glue_call(f[LIMIT], data, 0, 0, 0, 0, 0, 0) as u32 };
    let mut app = App { f, data, name, printer: Printer::new(), is_loud: true, output: Output::Solve, began, end: f64::INFINITY };
    let mut list = List { extras: Vec::new(), actions: Vec::new() };
    if app.has(REGISTER) {
        if let Err(it) = call(f[REGISTER], &[&mut list as *mut List as u64, data]) {
            app.complain(&text_of(it));
            return 1;
        }
    }
    let mut options = Options::of(&app.name);
    if let Err(it) = options.read(args, &list.extras) {
        app.complain(&it);
        if options.is_helpful {
            complain(&engine::options::hint(&app.name));
        }
        return options.code;
    }
    for (at, value) in options.given.iter() {
        let long = &list.extras[*at].option;
        let is_valid = match &list.actions[*at] {
            Action::Flag(target) => {
                let is_on = matches!(value.as_str(), "yes" | "1" | "true" | "on");
                unsafe { **target = is_on };
                is_on || matches!(value.as_str(), "no" | "0" | "false" | "off")
            }
            Action::Parse(f, data) => {
                let value = terminated(value);
                call(*f, &[value.as_ptr() as u64, *data]).is_ok()
            }
        };
        if !is_valid {
            app.complain(&options.invalid(value, long));
            return 1;
        }
    }
    if options.is_help {
        write(&format!("{} version {version}\n{}", app.name, help(&app.name, &list.extras)));
        return 0;
    }
    if options.is_portfolio {
        write(&engine::options::portfolio(options.config.threads()));
        return 0;
    }
    if options.is_version {
        write(&version_text(&app.name, &version));
        return 0;
    }
    if app.has(VALIDATE) {
        if let Err(it) = call(f[VALIDATE], &[data]) {
            app.complain(&text_of(it));
            return 1;
        }
    }
    app.printer = std::mem::replace(&mut options.printer, Printer::new());
    app.output = options.output;
    app.is_loud = options.output == Output::Solve && app.printer.format != Format::Silent;
    let given = options.files.clone();
    if options.files.is_empty() && (!app.has(MAIN) || options.is_ground) {
        options.files.push("-".to_string());
    }

    let mut log = Logger::new(f[LOGGER], data, limit);
    log.silent = options.silent.clone();
    let it = Box::into_raw(Box::new(Ctl::new(log)));
    let ctl = unsafe { ctl(it) };
    ctl.engine.config = options.config.clone();
    ctl.engine.asked = options.asked.clone();
    ctl.engine.loader.is_ground = options.is_ground;
    ctl.engine.program.constants = std::mem::take(&mut options.constants);
    ctl.is_single_shot = options.is_single_shot;
    for it in options.shows.iter() {
        // These are right, since they were looked at.
        let _ = ctl.engine.add("base", &[], it);
    }
    ctl.app = &mut app as *mut App as u64;
    // How the output looks depends on the problem's format.
    let loaded = if options.is_ground { options.files.iter().try_for_each(|it| ctl.load(it)) } else { Ok(()) };
    app.printer.variables = ctl.engine.loader.variables;
    let text = app.printer.head(&format!("{} version {version}", app.name), &given);
    app.write(&text);
    match options.output {
        Output::Intermediate => ctl.sinks.push(crate::backend::Sink::Aspif(String::new(), String::new())),
        Output::Smodels => ctl.sinks.push(crate::backend::Sink::Smodels(Vec::new())),
        Output::Reify => {
            let reifier = Reifier::new(options.has_steps, options.has_components);
            ctl.sinks.push(crate::backend::Sink::Reified(String::new(), reifier, String::new()));
        }
        _ => {}
    }
    let alarm = if options.time_limit > 0 {
        app.end = glue_time() + options.time_limit as f64;
        let flag = Arc::as_ptr(&ctl.stop) as *const u8;
        unsafe { glue_alarm_start(flag, options.time_limit as u32) }
    } else {
        std::ptr::null_mut()
    };
    let result = loaded.and_then(|_| run(&mut app, it, &options));
    if !alarm.is_null() {
        unsafe { glue_alarm_cancel(alarm) };
    }
    let mut code = 0;
    if let Err(it) = result {
        let mut text = text_of(it);
        if text.ends_with("support not available\n") {
            complain(&format!("{text}\n"));
            text = "fatal error".to_string();
        }
        app.complain(&text);
        code = 65;
    } else if options.output == Output::Text {
        let _ = ctl.engine.write_text(|it| {
            write(it);
            Ok(())
        });
    }
    let has_stats = ctl.engine.config.stats() > 0;
    unsafe {
        if !(*it).handle.is_null() {
            crate::solve::clingo_solve_handle_close((*it).handle);
        }
        drop(Box::from_raw(it));
    };
    let _ = cpu;
    let text = app.printer.summary(app.printer.call_count > 0, glue_time() - began, has_stats);
    app.write(&text);
    if code != 0 { code } else { app.printer.code() }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_main(it: *const [u64; 8], args: *const *const u8, size: usize, data: u64) -> i32 {
    unsafe {
        let args: Vec<String> = slice(args, size).iter().map(|it| string(*it)).collect();
        let table = if it.is_null() { [0; 8] } else { *it };
        start(table, &args, data)
    }
}

/// Clingo's own application. The first argument is its name.
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_main_(size: i32, args: *const *const u8) -> i32 {
    unsafe {
        let count = if size > 0 { size as usize } else { 0 };
        let args: Vec<String> = slice(args, count).iter().skip(1).map(|it| string(*it)).collect();
        start([0; 8], &args, 0)
    }
}
