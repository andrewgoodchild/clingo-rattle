//! Threads for the search. A library in Rattle can't start any itself, so `c/glue.c` does.

use crate::glue::{glue_monitor_free, glue_monitor_new, glue_thread_join, glue_thread_start, glue_time};
use search::{Crew, Job};

pub struct Threads;

unsafe extern "C" fn work(it: u64) {
    let job = unsafe { Box::from_raw(it as *mut Job<'static>) };
    (*job)();
}

impl Crew for Threads {
    fn run<'a>(&self, jobs: Vec<Job<'a>>) {
        let mut own = None;
        let mut started = Vec::new();
        for job in jobs {
            if own.is_none() {
                own = Some(job);
                continue;
            }
            let job = Box::into_raw(Box::new(job)) as u64;
            let monitor = glue_monitor_new();
            let f: unsafe extern "C" fn(u64) = work;
            if unsafe { glue_thread_start(monitor, std::mem::transmute(f), job) } {
                started.push(monitor);
            } else {
                // Without another thread, this one does it.
                unsafe {
                    work(job);
                    glue_monitor_free(monitor);
                }
            }
        }
        if let Some(job) = own {
            job();
        }
        // What the jobs borrow lives longer than this call, so it has to wait for all of them.
        for monitor in started {
            unsafe {
                glue_thread_join(monitor);
                glue_monitor_free(monitor);
            }
        }
    }

    fn now(&self) -> f64 {
        glue_time()
    }
}
