//! The order in which rules derive an answer, for the check that each answer gets.

use crate::{Head, Rule};
use stable::Change;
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

/// Finds out what differs from one answer to the next, for the check that only looks at that.
pub struct Follower {
    /// By rule.
    pos: Lists,
    neg: Lists,
    heads: Lists,
    /// By atom: the rules whose body needs it or needs it to be false, and those that can derive it.
    users: Lists,
    makers: Lists,
    model: Vec<bool>,
    /// The same, with 64 atoms to a word.
    bits: Vec<u64>,
    supports: Vec<u32>,
    /// One more than the highest rank of what the supporting rule needs.
    ranks: Vec<u32>,
    /// Atoms that have no support yet.
    is_open: Vec<bool>,
    open: Vec<u32>,
}

impl Follower {
    pub fn new(rules: &[Rule], atoms: usize) -> Follower {
        let heads_of = |rule: &Rule| match &rule.head {
            Head::Constraint => Vec::new(),
            Head::Atom(atom) => vec![*atom],
            Head::Among(choice) => choice.atoms.clone(),
        };
        let (mut pos, mut neg, mut heads) = (Lists::new(), Lists::new(), Lists::new());
        for rule in rules.iter() {
            pos.push(rule.pos.iter().copied());
            neg.push(rule.neg.iter().copied());
            heads.push(heads_of(rule).into_iter());
        }
        let users = Lists::from(atoms, |add| {
            for (i, rule) in rules.iter().enumerate() {
                if !matches!(rule.head, Head::Constraint) {
                    rule.pos.iter().chain(rule.neg.iter()).for_each(|atom| add(*atom, i));
                }
            }
        });
        let makers = Lists::from(atoms, |add| {
            for i in 0..rules.len() {
                heads.of(i).iter().for_each(|atom| add(*atom as usize, i));
            }
        });
        Follower {
            pos,
            neg,
            heads,
            users,
            makers,
            model: vec![false; atoms],
            bits: vec![0; atoms.div_ceil(64)],
            supports: vec![0; atoms],
            ranks: vec![0; atoms],
            is_open: vec![false; atoms],
            open: Vec::new(),
        }
    }

    /// Whether the rule applies, and the rank that this gives its head. What has no support yet doesn't count.
    fn rank(&self, rule: usize) -> Option<u32> {
        let mut rank = 0;
        for &it in self.pos.of(rule).iter() {
            let it = it as usize;
            if !self.model[it] || self.is_open[it] {
                return None;
            }
            rank = rank.max(self.ranks[it] + 1);
        }
        if self.neg.of(rule).iter().any(|it| self.model[*it as usize]) { None } else { Some(rank) }
    }

    fn reopen(&mut self, atom: usize) {
        if !self.is_open[atom] {
            self.is_open[atom] = true;
            self.open.push(atom as u32);
        }
    }

    /// The true atoms that one of these rules supports.
    fn backed(&self, atom: usize, out: &mut Vec<(usize, usize)>) {
        for &rule in self.users.of(atom).iter() {
            for &head in self.heads.of(rule as usize).iter() {
                let head = head as usize;
                if self.model[head] && self.supports[head] == rule && !self.is_open[head] {
                    out.push((head, rule as usize));
                }
            }
        }
    }

    /// What differs in this model, whose atoms are given as bits. If it isn't founded, then the changes won't pass.
    pub fn follow(&mut self, bits: &[u64]) -> Vec<Change> {
        let mut out = Vec::new();
        let mut changed: Vec<u32> = Vec::new();
        for (i, word) in bits.iter().enumerate() {
            let mut left = self.bits[i] ^ *word;
            self.bits[i] = *word;
            while left != 0 {
                changed.push(64 * i as u32 + left.trailing_zeros());
                left &= left - 1;
            }
        }
        for &atom in changed.iter() {
            let atom = atom as usize;
            self.model[atom] = !self.model[atom];
            if self.model[atom] {
                self.reopen(atom);
            } else {
                out.push(Change { atom, is_true: false, support: 0, rank: 0 });
            }
        }
        // What was derived by a rule that no longer applies.
        let mut near: Vec<(usize, usize)> = Vec::new();
        for &atom in changed.iter() {
            self.backed(atom as usize, &mut near);
            while let Some((head, rule)) = near.pop() {
                if !self.is_open[head] && self.rank(rule).is_none_or(|it| it > self.ranks[head]) {
                    self.reopen(head);
                }
            }
        }
        // And what rests on that. If another rule does as well, then nothing else changes.
        let mut at = 0;
        while at < self.open.len() {
            let atom = self.open[at] as usize;
            at += 1;
            self.backed(atom, &mut near);
            while let Some((head, _)) = near.pop() {
                self.reopen(head);
            }
        }
        let mut open = std::mem::take(&mut self.open);
        while let Some(atom) = open.pop() {
            let atom = atom as usize;
            if !self.is_open[atom] {
                continue;
            }
            let Some((rule, rank)) = self.makers.of(atom).iter().find_map(|it| self.rank(*it as usize).map(|rank| (*it, rank))) else { continue };
            self.is_open[atom] = false;
            out.push(Change { atom, is_true: true, support: rule as usize, rank: rank as usize });
            (self.supports[atom], self.ranks[atom]) = (rule, rank);
            for &user in self.users.of(atom).iter() {
                open.extend(self.heads.of(user as usize).iter().filter(|it| self.is_open[**it as usize]));
            }
        }
        open.clear();
        self.open = open;
        out
    }
}
