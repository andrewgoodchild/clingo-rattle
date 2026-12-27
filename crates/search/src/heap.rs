//! The variables, with the one that was most active of late on top.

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

    pub fn add(&mut self) {
        let var = self.place.len();
        self.place.push(ABSENT);
        self.activity.push(0.0);
        self.insert(var);
    }

    pub fn insert(&mut self, var: usize) {
        if self.place[var] == ABSENT {
            self.place[var] = self.heap.len();
            self.heap.push(var);
            self.rise(self.heap.len() - 1);
        }
    }

    pub fn bump(&mut self, var: usize) {
        self.activity[var] += self.step;
        if self.activity[var] > 1e100 {
            for it in self.activity.iter_mut() {
                *it *= 1e-100;
            }
            self.step *= 1e-100;
        }
        if self.place[var] != ABSENT {
            self.rise(self.place[var]);
        }
    }

    pub fn decay(&mut self) {
        self.step /= 0.90;
    }

    pub fn pop(&mut self) -> Option<usize> {
        let last = self.heap.pop()?;
        if self.heap.is_empty() {
            self.place[last] = ABSENT;
            return Some(last);
        }
        let top = self.heap[0];
        self.place[top] = ABSENT;
        self.heap[0] = last;
        self.place[last] = 0;
        self.sink();
        Some(top)
    }

    fn rise(&mut self, mut at: usize) {
        let var = self.heap[at];
        while at > 0 {
            let above = (at - 1) / 2;
            if self.activity[self.heap[above]] >= self.activity[var] {
                break;
            }
            self.heap[at] = self.heap[above];
            self.place[self.heap[at]] = at;
            at = above;
        }
        self.heap[at] = var;
        self.place[var] = at;
    }

    fn sink(&mut self) {
        let (mut at, var) = (0, self.heap[0]);
        loop {
            let mut below = 2 * at + 1;
            if below >= self.heap.len() {
                break;
            }
            if below + 1 < self.heap.len()
                && self.activity[self.heap[below + 1]] > self.activity[self.heap[below]]
            {
                below += 1;
            }
            if self.activity[self.heap[below]] <= self.activity[var] {
                break;
            }
            self.heap[at] = self.heap[below];
            self.place[self.heap[at]] = at;
            at = below;
        }
        self.heap[at] = var;
        self.place[var] = at;
    }
}
