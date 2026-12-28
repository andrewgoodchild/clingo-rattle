//! Many lists of small numbers, one after the other in the same memory.

#[derive(Clone)]
pub struct Lists {
    /// Where each list starts, and where the last one ends.
    starts: Vec<u32>,
    items: Vec<u32>,
}

impl Lists {
    pub fn new() -> Lists {
        Lists { starts: vec![0], items: Vec::new() }
    }

    /// So many lists. `each` gives pairs of a list and an item, and the same ones each time that it is called.
    pub fn from(count: usize, each: impl Fn(&mut dyn FnMut(usize, usize))) -> Lists {
        let mut starts = vec![0; count + 1];
        each(&mut |list, _| starts[list + 1] += 1);
        for i in 0..count {
            starts[i + 1] += starts[i];
        }
        let mut items = vec![0; starts[count] as usize];
        // This moves each start to its list's end, which is where the next one starts.
        each(&mut |list, item| {
            items[starts[list] as usize] = item as u32;
            starts[list] += 1;
        });
        for i in (0..count).rev() {
            starts[i + 1] = starts[i];
        }
        starts[0] = 0;
        Lists { starts, items }
    }

    pub fn push(&mut self, all: impl Iterator<Item = usize>) {
        self.items.extend(all.map(|it| it as u32));
        self.starts.push(self.items.len() as u32);
    }

    pub fn of(&self, list: usize) -> &[u32] {
        &self.items[self.starts[list] as usize..self.starts[list + 1] as usize]
    }

    pub fn len(&self) -> usize {
        self.starts.len() - 1
    }
}
