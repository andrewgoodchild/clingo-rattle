//! Threads for the search. They stay until it ends, and wait between its rounds. A library in Rattle can't start any itself,
//! so `c/glue.c` does.

use crate::glue::{glue_lock, glue_monitor_free, glue_monitor_new, glue_signal, glue_thread_join, glue_thread_start, glue_time, glue_unlock, glue_wait};
use search::{Crew, Job};
use std::ffi::c_void;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Default)]
pub struct Threads {
    helpers: Mutex<Vec<Box<Helper>>>,
}

/// A thread, and where it finds what to do next. All of this changes only while the monitor is locked.
struct Helper {
    monitor: *mut c_void,
    job: Mutex<Option<Job<'static>>>,
    is_busy: AtomicBool,
    is_over: AtomicBool,
}

// SAFETY: the monitor is made for several threads, and so is the rest.
unsafe impl Send for Helper {}
unsafe impl Sync for Helper {}

impl Helper {
    /// Changes something, and wakes who waits for that.
    fn tell(&self, change: impl FnOnce(&Helper)) {
        unsafe { glue_lock(self.monitor) };
        change(self);
        unsafe {
            glue_signal(self.monitor);
            glue_unlock(self.monitor);
        }
    }

    /// Waits until this gives something.
    fn wait<T>(&self, mut find: impl FnMut(&Helper) -> Option<T>) -> T {
        unsafe { glue_lock(self.monitor) };
        let found = loop {
            if let Some(it) = find(self) {
                break it;
            }
            unsafe { glue_wait(self.monitor, -1.0) };
        };
        unsafe { glue_unlock(self.monitor) };
        found
    }

    /// The next job, or `None` once there are no more.
    fn next(&self) -> Option<Job<'static>> {
        self.wait(|it| {
            let job = it.job.lock().unwrap().take();
            if job.is_some() || it.is_over.load(Ordering::Relaxed) { Some(job) } else { None }
        })
    }

    fn give(&self, job: Job<'static>) {
        self.tell(|it| {
            *it.job.lock().unwrap() = Some(job);
            it.is_busy.store(true, Ordering::Relaxed);
        });
    }
}

unsafe extern "C" fn work(it: u64) {
    // SAFETY: whoever frees it waits for this thread first.
    let helper = unsafe { &*(it as *const Helper) };
    while let Some(job) = helper.next() {
        job();
        helper.tell(|it| it.is_busy.store(false, Ordering::Relaxed));
    }
}

fn start() -> Option<Box<Helper>> {
    let monitor = glue_monitor_new();
    if monitor.is_null() {
        return None;
    }
    let helper = Box::new(Helper { monitor, job: Mutex::new(None), is_busy: AtomicBool::new(false), is_over: AtomicBool::new(false) });
    let f: unsafe extern "C" fn(u64) = work;
    let is_started = unsafe { glue_thread_start(monitor, std::mem::transmute(f), &*helper as *const Helper as u64) };
    if !is_started {
        unsafe { glue_monitor_free(monitor) };
        return None;
    }
    Some(helper)
}

impl Crew for Threads {
    fn run<'a>(&self, jobs: Vec<Job<'a>>) {
        let mut helpers = self.helpers.lock().unwrap();
        let mut own = Vec::new();
        let mut count = 0;
        for job in jobs {
            if own.is_empty() {
                own.push(job);
                continue;
            }
            if count == helpers.len() {
                match start() {
                    Some(it) => helpers.push(it),
                    None => {
                        // Without another thread, this one does it.
                        own.push(job);
                        continue;
                    }
                }
            }
            // SAFETY: what the job borrows lives longer than this call, which waits for all of them.
            helpers[count].give(unsafe { std::mem::transmute::<Job<'a>, Job<'static>>(job) });
            count += 1;
        }
        own.into_iter().for_each(|job| job());
        for it in helpers.iter().take(count) {
            it.wait(|it| if it.is_busy.load(Ordering::Relaxed) { None } else { Some(()) });
        }
    }

    fn now(&self) -> f64 {
        glue_time()
    }
}

impl Drop for Threads {
    fn drop(&mut self) {
        for it in self.helpers.lock().unwrap().iter() {
            it.tell(|it| it.is_over.store(true, Ordering::Relaxed));
            unsafe {
                glue_thread_join(it.monitor);
                glue_monitor_free(it.monitor);
            }
        }
    }
}
