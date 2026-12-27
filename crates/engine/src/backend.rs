//! Rules, costs and the like that are added by hand, with atoms and literals as numbers.

use crate::Control;
use search::{Hint, Lit, Modifier, negate};
use stable::{Choice, Head, Rule};
use std::collections::{BTreeMap, HashMap};

/// Splits literals into the atoms that have to be true and those that have to be false.
pub fn split(lits: &[Lit]) -> (Vec<usize>, Vec<usize>) {
    let (mut pos, mut neg): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
    for it in lits.iter() {
        let list = if it % 2 == 0 { &mut pos } else { &mut neg };
        if !list.contains(&(it / 2)) {
            list.push(it / 2);
        }
    }
    (pos, neg)
}

/// A literal of this program as the interface has it, where atoms start from 1.
pub fn outer(lit: Lit) -> i32 {
    let var = (lit / 2 + 1) as i32;
    if lit % 2 == 0 { var } else { -var }
}

pub fn inner(lit: i32) -> Lit {
    2 * (lit.unsigned_abs() as usize - 1) + (lit < 0) as usize
}

impl Control {
    pub fn add_rule(&mut self, is_choice: bool, heads: &[usize], body: &[Lit]) {
        let (pos, neg) = split(body);
        let mut heads = heads.to_vec();
        heads.sort();
        heads.dedup();
        if is_choice && heads.is_empty() {
            return;
        }
        if heads.len() > 1 && !is_choice {
            self.grounder.add_either(heads, pos, neg);
            return;
        }
        let head = match heads.first() {
            _ if is_choice => Head::Among(Choice { atoms: heads, lower: 0, upper: usize::MAX }),
            Some(it) => Head::Atom(*it),
            None => Head::Constraint,
        };
        self.grounder.add_rule(Rule { head, pos, neg });
    }

    /// An atom that is true if the weights of the literals that hold come to at least the bound.
    pub fn at_least(&mut self, body: &[(Lit, i64)], bound: i64) -> usize {
        let mut bound = bound;
        let mut items: BTreeMap<Lit, i64> = BTreeMap::new();
        for (lit, weight) in body.iter() {
            // What a negative weight takes away is there if its literal is false.
            if *weight > 0 {
                *items.entry(*lit).or_insert(0) += *weight;
            } else if *weight < 0 {
                bound -= *weight;
                *items.entry(negate(*lit)).or_insert(0) -= *weight;
            }
        }
        let mut items: Vec<(Lit, i64)> = items.into_iter().collect();
        items.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let mut rest = vec![0; items.len() + 1];
        for i in (0..items.len()).rev() {
            rest[i] = rest[i + 1] + items[i].1;
        }
        let mut known: HashMap<(usize, i64), usize> = HashMap::new();
        self.sum_from(&items, &rest, 0, bound, &mut known)
    }

    /// An atom for that the items from this one on come to at least `bound`.
    fn sum_from(&mut self, items: &[(Lit, i64)], rest: &[i64], at: usize, bound: i64, known: &mut HashMap<(usize, i64), usize>) -> usize {
        // All that can't be told apart by the rest have one atom.
        let key = if bound <= 0 { (usize::MAX, 0) } else if bound > rest[at] { (usize::MAX, 1) } else { (at, bound) };
        if let Some(it) = known.get(&key) {
            return *it;
        }
        let atom = self.grounder.add_nameless();
        known.insert(key, atom);
        if key == (usize::MAX, 0) {
            self.add_rule(false, &[atom], &[]);
        } else if key.0 != usize::MAX {
            let (lit, weight) = items[at];
            if bound <= rest[at + 1] {
                let without = self.sum_from(items, rest, at + 1, bound, known);
                self.add_rule(false, &[atom], &[2 * without]);
            }
            if bound <= weight {
                self.add_rule(false, &[atom], &[lit]);
            } else {
                let with = self.sum_from(items, rest, at + 1, bound - weight, known);
                self.add_rule(false, &[atom], &[lit, 2 * with]);
            }
        }
        atom
    }

    pub fn add_weight_rule(&mut self, is_choice: bool, heads: &[usize], bound: i64, body: &[(Lit, i64)]) {
        let it = self.at_least(body, bound);
        self.add_rule(is_choice, heads, &[2 * it]);
    }

    pub fn add_minimize(&mut self, priority: i64, body: &[(Lit, i64)]) {
        if body.is_empty() {
            // The priority is there even so.
            self.grounder.add_cost(0, priority);
        }
        for (lit, weight) in body.iter() {
            let cost = self.grounder.add_cost(*weight, priority);
            self.add_rule(false, &[cost], &[*lit]);
        }
    }

    pub fn add_projection(&mut self, atoms: &[usize]) {
        self.projected.get_or_insert_with(Vec::new).extend_from_slice(atoms);
    }

    pub fn add_hint(&mut self, atom: usize, modifier: Modifier, bias: i64, priority: i64, when: Vec<Lit>) {
        self.hints.push(Hint { atom, modifier, bias, priority, when });
    }

    pub fn add_edge(&mut self, from: i64, to: i64, when: Vec<Lit>) {
        self.links.push((from, to, when));
    }
}
