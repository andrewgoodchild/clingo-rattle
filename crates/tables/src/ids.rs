//! Finds the numbers of things that are stored elsewhere, by what they contain.

const EMPTY: u32 = u32::MAX;

pub fn hash(first: u32, rest: impl Iterator<Item = u32>) -> u64 {
    let step = |sum: u64, it: u32| (sum.rotate_left(23) ^ it as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let mut sum = step(0x51_7C_C1_B7, first);
    for it in rest {
        sum = step(sum, it);
    }
    sum ^ sum >> 32
}

/// A table with open addressing. It holds nothing but the numbers.
pub struct Ids {
    slots: Vec<u32>,
    count: usize,
}

impl Ids {
    pub fn new() -> Ids {
        Ids { slots: Vec::new(), count: 0 }
    }

    /// The number with this hash for which `is_it` holds.
    pub fn find(&self, hash: u64, is_it: impl Fn(u32) -> bool) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            let it = self.slots[at];
            if it == EMPTY {
                return None;
            }
            if is_it(it) {
                return Some(it);
            }
            at = (at + 1) & mask;
        }
    }

    /// Adds a number that isn't there yet. `hash_of` gives the hashes of the others.
    pub fn add(&mut self, hash: u64, id: u32, hash_of: impl Fn(u32) -> u64) {
        assert!(id != EMPTY, "table id overflow");
        if 3 * (self.count + 1) > 2 * self.slots.len() {
            let size = (2 * self.slots.len()).max(8);
            let old = std::mem::replace(&mut self.slots, vec![EMPTY; size]);
            for it in old {
                if it != EMPTY {
                    self.put(hash_of(it), it);
                }
            }
        }
        self.put(hash, id);
        self.count += 1;
    }

    fn put(&mut self, hash: u64, id: u32) {
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        while self.slots[at] != EMPTY {
            at = (at + 1) & mask;
        }
        self.slots[at] = id;
    }
}
