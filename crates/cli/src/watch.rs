//! Ends the program early: once its time is up, or after a signal such as that of Ctrl-C.
//!
//! A search is told to stop, and then the program ends as usual. Nothing else can be stopped, so before a search, and
//! between two, this writes the end itself.

use engine::printer::{Format, Printer};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

// These are macOS's, as all that this is built for: there a set of signals is one number, and 1 is `SIG_BLOCK`.
unsafe extern "C" {
    fn pthread_sigmask(how: i32, set: *const u32, old: *mut u32) -> i32;
    fn sigwait(set: *const u32, signal: *mut i32) -> i32;
}

const BLOCK: i32 = 1;
/// `SIGINT` and `SIGTERM`.
const SIGNALS: u32 = 1 << (2 - 1) | 1 << (15 - 1);

/// Clingo's exit code if it was interrupted and knows nothing about answers.
const INTERRUPTED: i32 = 1;

pub struct Watch {
    /// Tells a search to stop.
    pub stop: Arc<AtomicBool>,
    pub is_signal: AtomicBool,
    began: Instant,
    is_searching: AtomicBool,
    /// What writes the end, if there is one to write. It is as it was after the last search.
    printer: Mutex<Option<Printer>>,
}

impl Watch {
    /// Has to come before all other threads, which then leave signals to this one.
    pub fn new(began: Instant) -> Arc<Watch> {
        let out = Arc::new(Watch {
            stop: Arc::new(AtomicBool::new(false)),
            is_signal: AtomicBool::new(false),
            began,
            is_searching: AtomicBool::new(false),
            printer: Mutex::new(None),
        });
        if unsafe { pthread_sigmask(BLOCK, &SIGNALS, std::ptr::null_mut()) } == 0 {
            let it = out.clone();
            std::thread::spawn(move || {
                let mut signal = 0i32;
                while unsafe { sigwait(&SIGNALS, &mut signal) } == 0 {
                    // Whoever asks twice doesn't want to wait.
                    if it.is_signal.swap(true, Ordering::Relaxed) {
                        std::process::exit(INTERRUPTED);
                    }
                    it.end();
                }
            });
        }
        out
    }

    /// Ends the program after so many seconds.
    pub fn limit(self: &Arc<Watch>, seconds: u64) {
        let it = self.clone();
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_secs(seconds));
            it.end();
        });
    }

    /// A search starts, which looks at `stop`.
    pub fn search(&self) {
        let _printer = self.printer.lock().unwrap();
        self.is_searching.store(true, Ordering::Relaxed);
    }

    /// No search goes on. If there is a printer, its output is written up to here.
    pub fn rest(&self, printer: Option<Printer>) {
        *self.printer.lock().unwrap() = printer;
        self.is_searching.store(false, Ordering::Relaxed);
    }

    fn end(&self) {
        let mut printer = self.printer.lock().unwrap();
        eprintln!("*** Info : (clingo): INTERRUPTED by signal!");
        self.stop.store(true, Ordering::Relaxed);
        if self.is_searching.load(Ordering::Relaxed) {
            return;
        }
        let Some(it) = &mut *printer else { std::process::exit(INTERRUPTED) };
        it.outcome.is_interrupted = true;
        it.has_limit &= !self.is_signal.load(Ordering::Relaxed);
        let text = it.summary(it.call_count > 0, self.began.elapsed().as_secs_f64(), false);
        if it.format != Format::Silent {
            print!("{text}");
            let _ = std::io::Write::flush(&mut std::io::stdout());
        }
        std::process::exit(it.code());
    }
}
