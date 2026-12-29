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
    /// By rule: what it needs, with those that have to be false at the end, how many come before these, and the heads.
    body: Lists,
    split: Vec<u32>,
    heads: Lists,
    /// By atom: the rules whose body needs it or needs it to be false, and those that can derive it.
    users: Lists,
    makers: Lists,
    model: Vec<bool>,
    /// The same, with 64 atoms to a word.
    bits: Vec<u64>,
    /// `NONE` for what is false.
    supports: Vec<u32>,
    /// These are higher than those of what the supporting rule needs. What is false has the rank that it had last.
    ranks: Vec<u32>,
    backing: Backing,
    /// Atoms that have no support yet.
    is_open: Vec<bool>,
    open: Vec<u32>,
    /// Atoms that nothing with support rests on, so that they can get any rank.
    is_free: Vec<bool>,
}

const NONE: u32 = u32::MAX;

/// For each atom, those of the rules that need it, or need it to be false, that support something now. These are far fewer
/// than all that mention it. Each place in a rule's body has links to the one before it and the one after it.
struct Backing {
    /// How many atoms each rule supports.
    counts: Vec<u32>,
    first: Vec<u32>,
    links: Vec<(u32, u32)>,
    /// The rule that each place belongs to.
    rules: Vec<u32>,
}

impl Backing {
    fn add(&mut self, rule: usize, body: &Lists) {
        self.counts[rule] += 1;
        if self.counts[rule] > 1 {
            return;
        }
        for (place, &atom) in body.places(rule).zip(body.of(rule)) {
            let next = std::mem::replace(&mut self.first[atom as usize], place as u32);
            self.links[place] = (NONE, next);
            if next != NONE {
                self.links[next as usize].0 = place as u32;
            }
        }
    }

    fn remove(&mut self, rule: usize, body: &Lists) {
        self.counts[rule] -= 1;
        if self.counts[rule] > 0 {
            return;
        }
        for (place, &atom) in body.places(rule).zip(body.of(rule)) {
            let (last, next) = self.links[place];
            if last == NONE {
                self.first[atom as usize] = next;
            } else {
                self.links[last as usize].1 = next;
            }
            if next != NONE {
                self.links[next as usize].0 = last;
            }
        }
    }
}

impl Follower {
    pub fn new(rules: &[Rule], atoms: usize) -> Follower {
        let heads_of = |rule: &Rule| match &rule.head {
            Head::Constraint => Vec::new(),
            Head::Atom(atom) => vec![*atom],
            Head::Among(choice) => choice.atoms.clone(),
        };
        let (mut body, mut heads) = (Lists::new(), Lists::new());
        for rule in rules.iter() {
            body.push(rule.pos.iter().chain(rule.neg.iter()).copied());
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
        let of_places: Vec<u32> = (0..rules.len()).flat_map(|i| body.places(i).map(move |_| i as u32)).collect();
        let backing = Backing { counts: vec![0; rules.len()], first: vec![NONE; atoms], links: vec![(NONE, NONE); of_places.len()], rules: of_places };
        Follower {
            body,
            split: rules.iter().map(|it| it.pos.len() as u32).collect(),
            heads,
            users,
            makers,
            model: vec![false; atoms],
            bits: vec![0; atoms.div_ceil(64)],
            supports: vec![NONE; atoms],
            ranks: vec![0; atoms],
            backing,
            is_open: vec![false; atoms],
            open: Vec::new(),
            is_free: vec![true; atoms],
        }
    }

    /// Whether the rule applies in this model.
    fn applies(&self, rule: usize) -> bool {
        let (pos, neg) = self.body.of(rule).split_at(self.split[rule] as usize);
        pos.iter().all(|it| self.model[*it as usize]) && !neg.iter().any(|it| self.model[*it as usize])
    }

    /// Whether the rule applies, and the rank that this gives its head. What has no support yet doesn't count.
    fn rank(&self, rule: usize) -> Option<u32> {
        let (pos, neg) = self.body.of(rule).split_at(self.split[rule] as usize);
        let mut rank = 0;
        for &it in pos.iter() {
            let it = it as usize;
            if !self.model[it] || self.is_open[it] {
                return None;
            }
            rank = rank.max(self.ranks[it] + 1);
        }
        if neg.iter().any(|it| self.model[*it as usize]) { None } else { Some(rank) }
    }

    fn reopen(&mut self, atom: usize) {
        if !self.is_open[atom] {
            self.is_open[atom] = true;
            self.open.push(atom as u32);
        }
    }

    fn support(&mut self, atom: usize, rule: u32) {
        let old = std::mem::replace(&mut self.supports[atom], rule);
        if old == rule {
            return;
        }
        if old != NONE {
            self.backing.remove(old as usize, &self.body);
        }
        if rule != NONE {
            self.backing.add(rule as usize, &self.body);
        }
    }

    /// The true atoms that a rule supports which mentions this atom.
    fn backed(&self, atom: usize, out: &mut Vec<(usize, usize)>) {
        let mut place = self.backing.first[atom];
        while place != NONE {
            let rule = self.backing.rules[place as usize];
            for &head in self.heads.of(rule as usize).iter() {
                let head = head as usize;
                if self.supports[head] == rule && !self.is_open[head] {
                    out.push((head, rule as usize));
                }
            }
            place = self.backing.links[place as usize].1;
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
                self.support(atom, NONE);
                self.is_free[atom] = true;
                out.push(Change { atom, is_true: false, support: 0, rank: 0 });
            }
        }
        // What was derived by a rule that no longer applies.
        let mut near: Vec<(usize, usize)> = Vec::new();
        for &atom in changed.iter() {
            self.backed(atom as usize, &mut near);
            while let Some((head, rule)) = near.pop() {
                if !self.is_open[head] && !self.applies(rule) {
                    self.reopen(head);
                }
            }
        }
        // If another rule derives it with the rank that it had, then what rests on it can stay as it is. Nothing rests on
        // what was false.
        self.close(&mut out);
        if self.open.is_empty() {
            return out;
        }
        // Otherwise that has to be derived anew.
        let mut at = 0;
        while at < self.open.len() {
            let atom = self.open[at] as usize;
            at += 1;
            self.backed(atom, &mut near);
            while let Some((head, _)) = near.pop() {
                self.reopen(head);
            }
        }
        // Nothing that has support rests on these now, so their ranks are free.
        self.open.iter().for_each(|it| self.is_free[*it as usize] = true);
        self.close(&mut out);
        // No rule has this number, so that the check fails.
        out.extend(self.open.iter().map(|it| Change { atom: *it as usize, is_true: true, support: usize::MAX, rank: 0 }));
        out
    }

    /// Finds support for what has none. What is left has none that fits its rank.
    fn close(&mut self, out: &mut Vec<Change>) {
        let mut open = std::mem::take(&mut self.open);
        // Those for which no rule was found, and how many rules there are to look at for them.
        let (mut waiting, mut size): (Vec<u32>, usize) = (Vec::new(), 0);
        while let Some(atom) = open.pop() {
            let atom = atom as usize;
            if !self.is_open[atom] {
                continue;
            }
            let (makers, old) = (self.makers.of(atom), self.ranks[atom]);
            let most = if self.is_free[atom] { u32::MAX } else { old };
            let Some((rule, rank)) = makers.iter().find_map(|it| self.rank(*it as usize).filter(|rank| *rank <= most).map(|rank| (*it, rank))) else {
                size += makers.len() + 1;
                waiting.push(atom as u32);
                continue;
            };
            // It keeps a higher rank, since the next answers may need that again. But loops mustn't raise it forever.
            let rank = if old as usize <= self.model.len() { rank.max(old) } else { rank };
            self.is_open[atom] = false;
            self.is_free[atom] = false;
            out.push(Change { atom, is_true: true, support: rule as usize, rank: rank as usize });
            self.support(atom, rule);
            self.ranks[atom] = rank;
            // One of those that wait may have a rule now. So either all are looked at again, or those that need this atom.
            let users = self.users.of(atom);
            if users.len() > size {
                open.append(&mut waiting);
                size = 0;
            } else {
                for &user in users.iter() {
                    open.extend(self.heads.of(user as usize).iter().filter(|it| self.is_open[**it as usize]));
                }
            }
        }
        waiting.retain(|it| self.is_open[*it as usize]);
        waiting.sort_unstable();
        waiting.dedup();
        self.open = waiting;
    }
}
