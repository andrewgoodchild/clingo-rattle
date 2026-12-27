//! The variables, with the one that was most active of late on top.

use crate::fast::{next, put, read};

const ABSENT: usize = usize::MAX;

pub struct Heap {
    heap: Vec<usize>,
    place: Vec<usize>,
    activity: Vec<f64>,
    step: f64,
}

impl Heap {
    pub fn new() -> Heap {
        Heap {
            heap: Vec::new(),
            place: Vec::new(),
            activity: Vec::new(),
            step: 1.0,
        }
    }

    pub fn reserve(&mut self, count: usize) {
        self.heap.reserve(count);
        self.place.reserve(count);
        self.activity.reserve(count);
    }

    pub fn add(&mut self) {
        let var = self.place.len();
        self.place.push(ABSENT);
        self.activity.push(0.0);
        self.insert(var);
    }

    pub fn insert(&mut self, var: usize) {
        if read(&self.place, var) == ABSENT {
            put(&mut self.place, var, self.heap.len());
            self.heap.push(var);
            self.rise(self.heap.len() - 1);
        }
    }

    pub fn bump(&mut self, var: usize) {
        self.activity[var] += self.step;
        if read(&self.activity, var) > 1e100 {
            for it in self.activity.iter_mut() {
                *it *= 1e-100;
            }
            self.step *= 1e-100;
        }
        if read(&self.place, var) != ABSENT {
            self.rise(read(&self.place, var));
        }
    }

    pub fn activity(&self, var: usize) -> f64 {
        read(&self.activity, var) / self.step
    }

    pub fn decay(&mut self) {
        self.step /= 0.92;
    }

    pub fn pop(&mut self) -> Option<usize> {
        let last = self.heap.pop()?;
        if self.heap.is_empty() {
            put(&mut self.place, last, ABSENT);
            return Some(last);
        }
        let top = read(&self.heap, 0);
        put(&mut self.place, top, ABSENT);
        put(&mut self.heap, 0, last);
        put(&mut self.place, last, 0);
        self.sink();
        Some(top)
    }

    fn rise(&mut self, mut at: usize) {
        let (heap, place, activity) = (self.heap.as_mut_slice(), self.place.as_mut_slice(), self.activity.as_slice());
        let var = read(heap, at);
        let own = read(activity, var);
        while at > 0 {
            let above = at.wrapping_sub(1) >> 1;
            let other = read(heap, above);
            if read(activity, other) >= own {
                break;
            }
            put(heap, at, other);
            put(place, other, at);
            at = above;
        }
        put(heap, at, var);
        put(place, var, at);
    }

    fn sink(&mut self) {
        let (heap, place, activity) = (self.heap.as_mut_slice(), self.place.as_mut_slice(), self.activity.as_slice());
        let (mut at, var) = (0, read(heap, 0));
        let own = read(activity, var);
        loop {
            let mut below = next(at << 1);
            if below >= heap.len() {
                break;
            }
            let mut other = read(heap, below);
            let mut most = read(activity, other);
            if let Some(it) = heap.get(next(below)) {
                let its = read(activity, *it);
                if its > most {
                    below = next(below);
                    other = *it;
                    most = its;
                }
            }
            if most <= own {
                break;
            }
            put(heap, at, other);
            put(place, other, at);
            at = below;
        }
        put(heap, at, var);
        put(place, var, at);
    }
}
