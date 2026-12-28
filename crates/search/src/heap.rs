//! The variables, with the one that was most active of late on top.

use crate::fast::{next, read, set_small, small};

const ABSENT: usize = u32::MAX as usize;

/// How much of the variables' activity stays after a conflict, for one thread after the other.
pub const KEEP: [f64; 5] = [0.95, 0.92, 0.9, 0.97, 0.85];

#[derive(Clone)]
pub struct Heap {
    heap: Vec<u32>,
    place: Vec<u32>,
    activity: Vec<f64>,
    step: f64,
    /// What is left of an activity after a conflict.
    keep: f64,
}

impl Heap {
    pub fn new() -> Heap {
        Heap {
            heap: Vec::new(),
            place: Vec::new(),
            activity: Vec::new(),
            step: 1.0,
            keep: KEEP[0],
        }
    }

    /// Makes the order differ from that of others with other numbers.
    pub fn vary(&mut self, number: usize) {
        self.keep = KEEP[number % KEEP.len()];
        let scale = self.activity.iter().copied().fold(self.step, f64::max);
        let mut random = (number as u64).wrapping_add(1);
        for it in self.activity.iter_mut() {
            // (Knuth's generator)
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *it += scale * (random >> 44) as f64 / (1u64 << 20) as f64;
        }
        for i in (0..self.heap.len() / 2).rev() {
            self.sink(i);
        }
    }

    pub fn reserve(&mut self, count: usize) {
        self.heap.reserve(count);
        self.place.reserve(count);
        self.activity.reserve(count);
    }

    pub fn add(&mut self) {
        let var = self.place.len();
        self.place.push(ABSENT as u32);
        self.activity.push(0.0);
        self.insert(var);
    }

    pub fn insert(&mut self, var: usize) {
        if small(&self.place, var) == ABSENT {
            set_small(&mut self.place, var, self.heap.len());
            self.heap.push(var as u32);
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
        if small(&self.place, var) != ABSENT {
            self.rise(small(&self.place, var));
        }
    }

    pub fn activity(&self, var: usize) -> f64 {
        read(&self.activity, var) / self.step
    }

    pub fn decay(&mut self) {
        self.step /= self.keep;
    }

    pub fn pop(&mut self) -> Option<usize> {
        let last = self.heap.pop()? as usize;
        if self.heap.is_empty() {
            set_small(&mut self.place, last, ABSENT);
            return Some(last);
        }
        let top = small(&self.heap, 0);
        set_small(&mut self.place, top, ABSENT);
        set_small(&mut self.heap, 0, last);
        set_small(&mut self.place, last, 0);
        self.sink(0);
        Some(top)
    }

    fn rise(&mut self, mut at: usize) {
        let (heap, place, activity) = (self.heap.as_mut_slice(), self.place.as_mut_slice(), self.activity.as_slice());
        let var = small(heap, at);
        let own = read(activity, var);
        while at > 0 {
            let above = at.wrapping_sub(1) >> 1;
            let other = small(heap, above);
            if read(activity, other) >= own {
                break;
            }
            set_small(heap, at, other);
            set_small(place, other, at);
            at = above;
        }
        set_small(heap, at, var);
        set_small(place, var, at);
    }

    fn sink(&mut self, mut at: usize) {
        let (heap, place, activity) = (self.heap.as_mut_slice(), self.place.as_mut_slice(), self.activity.as_slice());
        let var = small(heap, at);
        let own = read(activity, var);
        loop {
            let mut below = next(at << 1);
            if below >= heap.len() {
                break;
            }
            let mut other = small(heap, below);
            let mut most = read(activity, other);
            if let Some(it) = heap.get(next(below)) {
                let its = read(activity, *it as usize);
                if its > most {
                    below = next(below);
                    other = *it as usize;
                    most = its;
                }
            }
            if most <= own {
                break;
            }
            set_small(heap, at, other);
            set_small(place, other, at);
            at = below;
        }
        set_small(heap, at, var);
        set_small(place, var, at);
    }
}
