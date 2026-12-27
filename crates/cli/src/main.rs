//! `clingo [NUMBER] [OPTIONS] [FILES]` prints a program's stable models, as clingo does.
//! With `--text`, it prints the ground program instead. With `--proof FILE`, it writes why there are no more answers.
//! If answers have costs, it looks for a cheapest one, or for all of these with `--opt-mode=optN`.

use engine::aspif::{Cursor, Reifier};
use engine::options::{Options, Output};
use engine::printer::{Format, Printer};
use engine::{Control, Outcome, Request, Solving};
use std::io::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

const FAILED: i32 = 65;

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

struct App {
    control: Control,
    printer: Printer,
    out: Out,
    stop: Arc<AtomicBool>,
    began: Instant,
    proof: Option<String>,
    is_quiet: bool,
}

/// Prints what the user should know about the program.
fn warn(control: &mut Control, is_quiet: bool) {
    for (_, text) in control.notes() {
        if !is_quiet {
            eprintln!("{text}");
        }
    }
}

impl App {
    fn solve(&mut self) -> Result<Outcome, String> {
        warn(&mut self.control, self.is_quiet);
        if self.control.ignores_costs() && !self.is_quiet {
            eprintln!("*** Warn : (clingo): {}", engine::IGNORED);
        }
        self.printer.now = self.began.elapsed().as_secs_f64();
        self.out.push(&self.printer.begin(self.control.config.opt_mode()?.0))?;
        self.out.flush()?;
        let began = Instant::now();
        self.control.is_proving = self.proof.is_some();
        let prepared = self.control.prepare()?;
        let names = prepared.names();
        let request = Request { stop: Some(self.stop.clone()), is_proving: self.proof.is_some(), ..Request::default() };
        let mut solving = Solving::new(&prepared, &names, &self.control.config, request)?;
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
        self.printer.effort = solving.search.effort();
        self.printer.now = self.began.elapsed().as_secs_f64();
        self.out.push(&self.printer.end(solving.outcome))?;
        self.out.flush()?;
        if let Some(file) = &self.proof {
            match solving.search.proof() {
                Some(proof) => std::fs::write(file, &proof).map_err(|error| format!("{file}: {error}"))?,
                None if solving.outcome.is_exhausted => eprintln!("no proof is written, since there is none for consequences and projected answers yet"),
                None => eprintln!("no proof is written, since there may be more answers; with 0, this finds all"),
            }
        }
        Ok(solving.outcome)
    }

    fn run(&mut self) -> Result<(), String> {
        if self.control.is_incremental {
            return engine::incremental(self, |it| &mut it.control, |it| it.solve());
        }
        self.control.ground(&[("base".to_string(), Vec::new())])?;
        warn(&mut self.control, self.is_quiet);
        self.solve().map(|_| ())
    }
}

fn version() -> &'static str {
    "clingo version 5.8.0 (clingo-rattle)\nConfiguration: without Python, without Lua, WITH_THREADS=0\n\nLicense: Apache-2.0\n"
}

fn run() -> Result<i32, String> {
    let began = Instant::now();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Ok(it) = std::env::var("CLINGOPATH") {
        let _ = engine::loader::FOLDERS.set(it);
    }
    let mut options = Options::new();
    options.read(&args, &[])?;
    if options.is_help {
        print!("clingo version 5.8.0 (clingo-rattle)\n{}", engine::options::help("clingo", &[]));
        return Ok(0);
    }
    if options.is_version {
        print!("{}", version());
        return Ok(0);
    }
    if options.files.is_empty() {
        options.files.push("-".to_string());
    }
    let mut out = Out { text: String::new(), is_silent: options.output == Output::Solve && options.printer.format == Format::Silent };
    if options.output == Output::Solve {
        out.push(&options.printer.head("clingo version 5.8.0 (clingo-rattle)", &options.files))?;
        out.flush()?;
    }

    let mut control = Control::new();
    control.config = options.config;
    control.loader.is_ground = options.is_ground;
    control.program.constants = options.constants;
    for file in options.files.iter() {
        control.load(file)?;
    }
    if let Some(it) = control.program.scripts.first() {
        return Err(format!("{}: error: {} support not available", it.place.text(), it.language));
    }
    if options.output != Output::Solve {
        let base = [("base".to_string(), Vec::new())];
        control.ground(&base)?;
        warn(&mut control, options.is_quiet_about_warnings);
        out.push(&match options.output {
            Output::Text => control.grounder.ground(&control.program).text(),
            Output::Reify => {
                let all = control.statements(&mut Cursor::default());
                control.reified(&all, &mut Reifier::new(options.has_steps, options.has_components))
            }
            Output::Smodels => {
                let all = control.statements(&mut Cursor::default());
                control.smodels(&all)?
            }
            _ => {
                let all = control.statements(&mut Cursor::default());
                format!("asp 1 0 0\n{}", control.aspif(&all))
            }
        })?;
        out.flush()?;
        return Ok(0);
    }
    let stop = Arc::new(AtomicBool::new(false));
    if options.time_limit > 0 {
        let (stop, limit) = (stop.clone(), options.time_limit);
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_secs(limit));
            stop.store(true, Ordering::Relaxed);
        });
    }
    let mut app = App { control, printer: options.printer, out, stop, began, proof: options.proof, is_quiet: options.is_quiet_about_warnings };
    app.run()?;
    let has_stats = app.control.config.stats() > 0;
    let text = app.printer.summary(true, app.began.elapsed().as_secs_f64(), has_stats);
    app.out.push(&text)?;
    app.out.flush()?;
    Ok(app.printer.code())
}

fn main() {
    let code = match run() {
        Ok(it) => it,
        Err(error) => {
            eprintln!("*** ERROR: (clingo): {error}");
            FAILED
        }
    };
    std::process::exit(code);
}
