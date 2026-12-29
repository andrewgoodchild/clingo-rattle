//! Threads for the search. They stay until it ends, and wait between its rounds.

use engine::{Crew, Job};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{JoinHandle, Thread};
use std::time::Instant;

pub struct Threads {
    began: Instant,
    helpers: Mutex<Vec<Helper>>,
}

struct Helper {
    post: Arc<Post>,
    thread: JoinHandle<()>,
}

/// Where a thread finds what to do next.
struct Post {
    task: Mutex<Option<Task>>,
    is_over: AtomicBool,
}

struct Task {
    job: Job<'static>,
    left: Left,
}

/// One of the jobs that a caller waits for. It counts as done once this is dropped, also if it has failed.
struct Left(Arc<Round>);

struct Round {
    left: AtomicUsize,
    has_failed: AtomicBool,
    caller: Thread,
}

impl Drop for Left {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.0.has_failed.store(true, Ordering::Relaxed);
        }
        if self.0.left.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.0.caller.unpark();
        }
    }
}

/// Waits for all jobs once it is dropped, so that nothing they borrow can end before.
struct Wait(Arc<Round>);

impl Drop for Wait {
    fn drop(&mut self) {
        while self.0.left.load(Ordering::Acquire) != 0 {
            std::thread::park();
        }
    }
}

fn work(post: &Post) {
    loop {
        let task = post.task.lock().unwrap().take();
        if let Some(Task { job, left }) = task {
            job();
            drop(left);
        } else if post.is_over.load(Ordering::Acquire) {
            return;
        } else {
            std::thread::park();
        }
    }
}

impl Threads {
    pub fn new(began: Instant) -> Threads {
        Threads { began, helpers: Mutex::new(Vec::new()) }
    }
}

impl Crew for Threads {
    fn run<'a>(&self, jobs: Vec<Job<'a>>) {
        let mut jobs = jobs.into_iter();
        let Some(own) = jobs.next() else { return };
        let round = Arc::new(Round { left: AtomicUsize::new(jobs.len()), has_failed: AtomicBool::new(false), caller: std::thread::current() });
        let wait = Wait(round.clone());
        let mut helpers = self.helpers.lock().unwrap();
        for (i, job) in jobs.enumerate() {
            // SAFETY: `wait` ends only once the job is done and gone, and what it borrows outlives this call.
            let job = unsafe { std::mem::transmute::<Job<'a>, Job<'static>>(job) };
            if i == helpers.len() {
                let post = Arc::new(Post { task: Mutex::new(None), is_over: AtomicBool::new(false) });
                let own = post.clone();
                helpers.push(Helper { post, thread: std::thread::spawn(move || work(&own)) });
            }
            *helpers[i].post.task.lock().unwrap() = Some(Task { job, left: Left(round.clone()) });
            helpers[i].thread.thread().unpark();
        }
        own();
        drop(wait);
        if round.has_failed.load(Ordering::Relaxed) {
            panic!("a thread of the search has failed");
        }
    }

    fn now(&self) -> f64 {
        self.began.elapsed().as_secs_f64()
    }
}

impl Drop for Threads {
    fn drop(&mut self) {
        for it in std::mem::take(&mut *self.helpers.lock().unwrap()) {
            it.post.is_over.store(true, Ordering::Release);
            it.thread.thread().unpark();
            let _ = it.thread.join();
        }
    }
}
