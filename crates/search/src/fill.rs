//! An answer's atoms, along with those that the search does without.

use crate::proof::{Hidden, Names};
use crate::solver::{Solver, Value};

/// Some atoms say what the first items of a sum come to. The search has done without them, but the rules that an answer is
/// checked with have them. Few of them change from one answer to the next.
#[derive(Clone)]
pub struct Filler {
    /// The atoms that the search knows.
    known: Vec<u32>,
    /// For each sum, by the number of its first items: the atoms, by what they ask for.
    rows: Vec<Vec<Vec<(i64, u32)>>>,
    totals: Vec<Vec<i64>>,
    model: Vec<bool>,
    /// The same, with 64 atoms to a word.
    bits: Vec<u64>,
}

impl Filler {
    pub fn new(names: &Names) -> Filler {
        let mut rows: Vec<Vec<Vec<(i64, u32)>>> = names.weights.iter().map(|it| vec![Vec::new(); it.len() + 1]).collect();
        let mut is_known = vec![true; names.hidden.len()];
        for (atom, it) in names.hidden.iter() {
            // What depends on itself has rules in the search, and these may be true with less, until that is found out.
            if let Hidden::Sum(sum, count, least) = it {
                if !names.recursive[sum] {
                    rows[sum][count].push((least, atom as u32));
                    is_known[atom] = false;
                }
            }
        }
        let known = (0..is_known.len()).filter(|it| is_known[*it]).map(|it| it as u32).collect();
        rows.iter_mut().flatten().for_each(|it| it.sort_unstable());
        // Nothing comes to this, so all are false.
        let totals = names.weights.iter().map(|it| vec![i64::MIN; it.len() + 1]).collect();
        let atoms = names.hidden.len();
        Filler { known, rows, totals, model: vec![false; atoms], bits: vec![0; atoms.div_ceil(64)] }
    }

    /// The atoms of the answer that the search is at, and the same as bits.
    pub fn fill(&mut self, names: &Names, solver: &Solver) -> (Vec<bool>, Vec<u64>) {
        for &atom in self.known.iter() {
            let atom = atom as usize;
            let is_true = solver.value(2 * atom) == Value::True;
            if self.model[atom] != is_true {
                self.model[atom] = is_true;
                self.bits[atom / 64] ^= 1 << (atom % 64);
            }
        }
        for (sum, items) in names.weights.iter().enumerate() {
            let mut total = 0;
            for count in 0..=items.len() {
                if count > 0 {
                    let (weight, atom, is_true) = items[count - 1];
                    if self.model[atom] == is_true {
                        total += weight;
                    }
                }
                let old = std::mem::replace(&mut self.totals[sum][count], total);
                if old == total {
                    continue;
                }
                let row = &self.rows[sum][count];
                let place = |total: i64| row.partition_point(|it| it.0 <= total);
                let (from, to, is_true) = if old < total { (place(old), place(total), true) } else { (place(total), place(old), false) };
                for &(_, atom) in row[from..to].iter() {
                    let atom = atom as usize;
                    if self.model[atom] != is_true {
                        self.model[atom] = is_true;
                        self.bits[atom / 64] ^= 1 << (atom % 64);
                    }
                }
            }
        }
        (self.model.clone(), self.bits.clone())
    }
}
