//! `clingo [NUMBER] [OPTIONS] [FILES]` prints a program's stable models, as clingo does.
//! With `--text`, it prints the ground program instead. With `--proof FILE`, it writes why there are no more answers.
//! If answers have costs, it looks for a cheapest one, or for all of these with `--opt-mode=optN`.

mod watch;

use engine::aspif::{Cursor, Reifier};
use engine::options::{Options, Output};
use engine::printer::{Format, Printer};
use engine::{Control, Crew, Job, Outcome, Request, Solving};
use std::io::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use watch::Watch;

const FAILED: i32 = 65;

/// How many more messages about the program are printed, as in clingo.
static LEFT: AtomicUsize = AtomicUsize::new(20);

/// Whether another message may be printed, which it then counts as.
fn may_tell() -> bool {
    LEFT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |it| it.checked_sub(1)).is_ok()
}

/// Output that is written once there is enough of it.
struct Out {
    text: String,
    is_silent: bool,
}

impl Out {
    fn push(&mut self, text: &str) -> Result<(), String> {
        if self.is_silent {
            return Ok(());
        }
        self.text.push_str(text);
        if self.text.len() > 1 << 16 { self.flush() } else { Ok(()) }
    }

    fn flush(&mut self) -> Result<(), String> {
        let done = std::io::stdout().write_all(self.text.as_bytes()).map_err(|error| format!("can't write: {error}"));
        self.text.clear();
        done
    }
}

/// Threads for the search.
struct Threads {
    began: Instant,
}

impl Crew for Threads {
    fn run<'a>(&self, jobs: Vec<Job<'a>>) {
        std::thread::scope(|scope| {
            let mut jobs = jobs.into_iter();
            let own = jobs.next();
            for job in jobs {
                scope.spawn(move || job());
            }
            if let Some(job) = own {
                job();
            }
        });
    }

    fn now(&self) -> f64 {
        self.began.elapsed().as_secs_f64()
    }
}

struct App {
    control: Control,
    printer: Printer,
    out: Out,
    watch: Arc<Watch>,
    began: Instant,
    proof: Option<String>,
    is_quiet: bool,
    silent: Vec<i32>,
    calls: usize,
    is_single_shot: bool,
}

/// Prints what the user should know about the program.
fn warn(control: &mut Control, is_quiet: bool, silent: &[i32]) {
    for (code, text) in control.notes() {
        if !is_quiet && !silent.contains(&code) && may_tell() {
            eprintln!("{text}");
        }
    }
}

impl App {
    fn solve(&mut self) -> Result<Outcome, String> {
        warn(&mut self.control, self.is_quiet, &self.silent);
        if self.control.ignores_costs() && !self.is_quiet {
            eprintln!("*** Warn : (clingo): {}", engine::IGNORED);
        }
        self.calls += 1;
        self.printer.now = self.began.elapsed().as_secs_f64();
        self.out.push(&self.printer.begin(self.control.config.opt_mode()?.0))?;
        self.out.flush()?;
        self.watch.search();
        let began = Instant::now();
        self.control.is_proving = self.proof.is_some();
        self.control.take_lemmas()?;
        let prepared = self.control.prepare()?;
        let lemmas = self.control.lemma_writer(&prepared.shown)?;
        let names = prepared.names();
        let is_alone = self.is_single_shot || (!self.control.is_incremental && !self.control.grounder.has_open_externals());
        let request = Request { stop: Some(self.watch.stop.clone()), crew: Some(Arc::new(Threads { began: self.began })), is_proving: self.proof.is_some(), lemmas, is_alone, ..Request::default() };
        let mut solving = Solving::new(&prepared, &names, &self.control.config, request)?;
        self.control.write_inner(&mut solving.search)?;
        for it in solving.doubts.iter().filter(|_| !self.is_quiet) {
            eprintln!("*** Warn : (clingo): {it}");
        }
        while let Some(model) = solving.next()? {
            if self.printer.first.is_none() {
                self.printer.first = Some(began.elapsed().as_secs_f64());
            }
            let atoms = self.control.shown(&prepared, &model);
            self.printer.now = self.began.elapsed().as_secs_f64();
            self.out.push(&self.printer.model(&model, &atoms))?;
            // An answer that is only the best so far is worth seeing at once.
            if solving.has_costs {
                self.out.flush()?;
            }
        }
        self.printer.solving += began.elapsed().as_secs_f64();
        self.printer.worked(solving.search.effort());
        self.printer.now = self.began.elapsed().as_secs_f64();
        self.printer.has_limit &= !self.watch.is_signal.load(Ordering::Relaxed);
        self.out.push(&self.printer.end(solving.outcome))?;
        self.out.flush()?;
        self.watch.rest(Some(self.printer.clone()));
        if let Some(file) = &self.proof {
            match solving.search.proof() {
                Some(proof) => std::fs::write(file, &proof).map_err(|error| format!("{file}: {error}"))?,
                None if solving.outcome.is_exhausted => {
                    if !self.is_quiet {
                        eprintln!("no proof is written, since there is none for consequences and projected answers yet");
                    }
                }
                None => {
                    if !self.is_quiet {
                        eprintln!("no proof is written, since there may be more answers; with 0, this finds all");
                    }
                }
            }
        }
        Ok(solving.outcome)
    }

    fn run(&mut self) -> Result<(), String> {
        if self.control.is_incremental {
            return engine::incremental(self, |it| &mut it.control, |it| {
                let mut out = it.solve()?;
                // A search that ends at once doesn't look at this.
                if it.watch.stop.load(Ordering::Relaxed) {
                    out.is_interrupted = true;
                    it.printer.outcome.is_interrupted = true;
                }
                Ok(out)
            });
        }
        self.control.ground(&[("base".to_string(), Vec::new())]).map_err(ungrounded)?;
        warn(&mut self.control, self.is_quiet, &self.silent);
        self.solve().map(|_| ())
    }
}

fn version() -> &'static str {
    "clingo version 5.8.0 (clingo-rattle)\nConfiguration: without Python, without Lua, WITH_THREADS=1\n\nLicense: Apache-2.0\n"
}

fn run() -> Result<i32, String> {
    let began = Instant::now();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Ok(it) = std::env::var("CLINGOPATH") {
        let _ = engine::loader::FOLDERS.set(it);
    }
    let mut options = Options::of("clingo");
    if let Err(error) = options.read(&args, &[]) {
        eprintln!("*** ERROR: (clingo): {error}");
        if options.is_helpful {
            eprint!("{}", engine::options::hint("clingo"));
        }
        return Ok(options.code);
    }
    if options.is_help {
        print!("clingo version 5.8.0 (clingo-rattle)\n{}", engine::options::help("clingo", &[]));
        return Ok(0);
    }
    if options.is_portfolio {
        print!("{}", engine::options::portfolio(options.config.threads()));
        return Ok(0);
    }
    if options.is_version {
        print!("{}", version());
        return Ok(0);
    }
    let watch = Watch::new(began);
    let given = options.files.clone();
    if options.files.is_empty() {
        options.files.push("-".to_string());
    }
    let mut control = Control::new();
    control.config = options.config;
    control.asked = options.asked;
    control.loader.is_ground = options.is_ground;
    control.program.constants = options.constants;
    // How the output looks depends on the problem's format.
    let ground = if options.is_ground { options.files.iter().try_for_each(|it| control.load(it).map_err(unread)) } else { Ok(()) };
    options.printer.variables = control.loader.variables;
    let mut out = Out { text: String::new(), is_silent: options.output == Output::Solve && options.printer.format == Format::Silent };
    let head_emitted = options.output == Output::Solve && options.printer.format != Format::Json;
    if head_emitted {
        out.push(&options.printer.head("clingo version 5.8.0 (clingo-rattle)", &given))?;
        out.flush()?;
    }

    if options.time_limit > 0 {
        watch.limit(options.time_limit);
    }
    if head_emitted {
        watch.rest(Some(options.printer.clone()));
    }
    ground?;
    for it in options.shows.iter() {
        control.add("base", &[], it).map_err(unread)?;
    }
    if !options.is_ground {
        for file in options.files.iter() {
            control.load(file).map_err(unread)?;
        }
    }
    if let Some(it) = control.program.scripts.first() {
        return Err(told(&format!("{}: error: {} support not available", it.place.text(), it.language), "fatal error"));
    }
    if options.output != Output::Solve {
        let base = [("base".to_string(), Vec::new())];
        control.ground(&base).map_err(ungrounded)?;
        warn(&mut control, options.is_quiet_about_warnings, &options.silent);
        let text = match options.output {
            Output::Text => {
                control.write_text(|text| out.push(text))?;
                String::new()
            }
            Output::Reify => {
                let all = control.statements(&mut Cursor::default());
                control.reified(&all, &mut Reifier::new(options.has_steps, options.has_components))
            }
            Output::Smodels => {
                let all = control.statements(&mut Cursor::default());
                control.smodels(&all)?
            }
            _ => {
                control.write_aspif(|text| out.push(text))?;
                String::new()
            }
        };
        out.push(&text)?;
        out.flush()?;
        return Ok(0);
    }
    if !head_emitted {
        out.push(&options.printer.head("clingo version 5.8.0 (clingo-rattle)", &given))?;
        out.flush()?;
    }
    watch.rest(Some(options.printer.clone()));
    let mut app = App {
        control,
        printer: options.printer,
        out,
        watch,
        began,
        proof: options.proof,
        is_quiet: options.is_quiet_about_warnings,
        silent: options.silent,
        calls: 0,
        is_single_shot: options.is_single_shot,
    };
    let run_result = app.run();
    // From here on, this writes the end, and not the watch.
    app.watch.search();
    if let Err(error) = run_result {
        if !head_emitted {
            let has_stats = app.control.config.stats() > 0;
            let text = app.printer.summary(app.calls > 0, app.began.elapsed().as_secs_f64(), has_stats);
            let _ = app.out.push(&text);
            let _ = app.out.flush();
        }
        return Err(error);
    }
    let has_stats = app.control.config.stats() > 0;
    let text = app.printer.summary(app.calls > 0, app.began.elapsed().as_secs_f64(), has_stats);
    app.out.push(&text)?;
    app.out.flush()?;
    Ok(app.printer.code())
}

/// What is wrong with the program, and then what that means.
fn told(error: &str, summary: &str) -> String {
    let (mut out, mut is_over) = (Vec::new(), false);
    for it in error.trim_end().split("\n\n") {
        is_over = !may_tell();
        if !is_over {
            out.push(it);
        }
    }
    let summary = if is_over { "too many messages." } else { summary };
    format!("{}{SUMMARY}{summary}", out.join("\n\n"))
}

fn unread(error: String) -> String {
    told(&error, "parsing failed")
}

fn ungrounded(error: String) -> String {
    told(&error, "grounding stopped because of errors")
}

const SUMMARY: &str = "\n\n*** ERROR: (clingo): ";

fn main() {
    let code = match run() {
        Ok(it) => it,
        Err(error) if error.contains(SUMMARY) => {
            eprintln!("{error}");
            FAILED
        }
        Err(error) => {
            eprintln!("*** ERROR: (clingo): {error}");
            FAILED
        }
    };
    std::process::exit(code);
}
