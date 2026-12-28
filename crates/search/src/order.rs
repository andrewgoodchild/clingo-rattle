//! The order in which rules derive an answer, for the check that each answer gets.

use crate::{Head, Rule};
use tables::Lists;

/// The rules that can derive something, as tables that are quick to go through for each answer.
#[derive(Clone)]
pub struct Deriver {
    rules: Vec<u32>,
    /// For each of these rules, what it needs to be false, how much it needs to be true, and what it can derive.
    neg: Lists,
    needs: Vec<u32>,
    heads: Lists,
    /// For each atom, those of these rules that need it, once for each time that they do.
    users: Lists,
    missing: Vec<u32>,
    is_derived: Vec<bool>,
    ready: Vec<u32>,
}

impl Deriver {
    pub fn new(rules: &[Rule], atoms: usize) -> Deriver {
        let mut it = Deriver {
            rules: Vec::new(),
            neg: Lists::new(),
            needs: Vec::new(),
            heads: Lists::new(),
            users: Lists::new(),
            missing: Vec::new(),
            is_derived: vec![false; atoms],
            ready: Vec::new(),
        };
        for (i, rule) in rules.iter().enumerate() {
            match &rule.head {
                Head::Constraint => continue,
                Head::Atom(atom) => it.heads.push([*atom].iter().copied()),
                Head::Among(choice) => it.heads.push(choice.atoms.iter().copied()),
            }
            it.rules.push(i as u32);
            it.neg.push(rule.neg.iter().copied());
            it.needs.push(rule.pos.len() as u32);
        }
        let all = &it.rules;
        it.users = Lists::from(atoms, |add| {
            for (k, i) in all.iter().enumerate() {
                rules[*i as usize].pos.iter().for_each(|atom| add(*atom, k));
            }
        });
        it
    }

    /// Rules that derive this model, each from what those before it derive. If it isn't founded, they don't derive all.
    pub fn order(&mut self, model: &[bool]) -> Vec<usize> {
        self.missing.clear();
        self.is_derived.fill(false);
        for (k, count) in self.needs.iter().enumerate() {
            // One that never gets ready has one more.
            let is_out = self.neg.of(k).iter().any(|it| model[*it as usize]);
            self.missing.push(*count + is_out as u32);
            if *count == 0 && !is_out {
                self.ready.push(k as u32);
            }
        }
        let mut order = Vec::new();
        while let Some(k) = self.ready.pop() {
            let mut is_needed = false;
            for &atom in self.heads.of(k as usize).iter() {
                let atom = atom as usize;
                if !model[atom] || self.is_derived[atom] {
                    continue;
                }
                self.is_derived[atom] = true;
                is_needed = true;
                for &user in self.users.of(atom).iter() {
                    let left = &mut self.missing[user as usize];
                    *left -= 1;
                    if *left == 0 {
                        self.ready.push(user);
                    }
                }
            }
            if is_needed {
                order.push(self.rules[k as usize] as usize);
            }
        }
        order
    }
}
