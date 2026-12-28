//! Totals of atoms that depend on the total itself, which are asked once all of these are known.

use crate::{Fate, Grounder, Line, Top};
use crate::heads::{Disjunction, Given};
use crate::values::Value;
use super::{Body, Hidden, Item, Mode};
use stable::{Head, Rule};
use std::collections::{HashMap, HashSet};
use text::Fold;

/// A sum that has to come to at least this, or must not.
pub(super) type Side = (usize, i64, bool);

impl Grounder {
    /// What reads an item in the answer is only right if the item doesn't depend on that. This goes by the atoms, since one
    /// step of a plan may depend on the step before it. Where an item does, new rules are written.
    pub fn check_asked(&mut self) -> Result<(), String> {
        if self.asked.is_empty() && self.eithers.iter().all(|it| it.heads.iter().all(|it| it.cond.0.is_empty())) {
            return Ok(());
        }
        let mut uses: Vec<Vec<usize>> = vec![Vec::new(); self.atoms.len()];
        let can_hold = |pos: &[usize], neg: &[usize]| {
            pos.iter().all(|it| self.atoms[*it].is_possible) && !neg.iter().any(|it| self.atoms[*it].is_fact)
        };
        for rule in self.rules.iter() {
            if self.may_hold(&rule) {
                rule.each_head(|it| uses[it].extend(rule.pos.iter().map(|it| *it as usize)));
            }
        }
        for it in self.eithers.iter() {
            if can_hold(&it.pos, &it.neg) {
                for i in 0..it.heads.len() {
                    uses[it.heads[i].atom].extend_from_slice(&it.pos);
                    uses[it.heads[i].atom].push(it.heads[(i + 1) % it.heads.len()].atom);
                }
            }
        }
        for it in self.asked.iter() {
            uses[it.head].extend_from_slice(&it.atoms);
        }
        let mut pairs = Vec::new();
        for (i, it) in self.eithers.iter().enumerate().filter(|it| can_hold(&it.1.pos, &it.1.neg)) {
            for head in it.heads.iter().filter(|it| can_hold(&it.cond.0, &it.cond.1)) {
                uses[head.atom].extend_from_slice(&head.cond.0);
                pairs.extend(head.cond.0.iter().map(|atom| (head.atom, *atom, i)));
            }
        }
        let mut component_of = vec![0; self.atoms.len()];
        for (i, all) in tables::components::find(&uses).iter().enumerate() {
            for it in all.iter() {
                component_of[*it] = i;
            }
        }
        pairs.retain(|it| component_of[it.0] == component_of[it.1]);
        let mut done = HashSet::new();
        let first = self.done.1;
        for i in pairs.into_iter().map(|it| it.2).filter(|it| *it >= first) {
            self.write_looped(i);
        }
        for it in std::mem::take(&mut self.asked) {
            let is_same = |atom: usize| component_of[it.head] == component_of[atom];
            if it.atoms.iter().any(|it| is_same(*it)) && done.insert(it.head) {
                self.write_asked(it.head, &it.sides, &is_same);
            }
        }
        if !done.is_empty() {
            // The rules that they had are only right without such a loop.
            let first = self.done.0;
            let fate = |rule: &Line| if matches!(rule.head, Top::Atom(it) if done.contains(&it)) { Fate::Goes } else { Fate::Stays };
            self.rules.sift(first, fate, |_| true, |_| true);
            for (head, body) in std::mem::take(&mut self.written) {
                self.rules.push(Rule { head: Head::Atom(head), pos: body.0, neg: body.1 });
            }
            self.has_false = true;
        }
        Ok(())
    }

    /// Writes a disjunction whose conditions depend on its heads. As clingo does it, an atom for a head with its condition
    /// takes the head's place, and the head needs both that and the condition.
    fn write_looped(&mut self, at: usize) {
        if self.eithers[at].shown.is_some() {
            return;
        }
        let heads = self.eithers[at].heads.clone();
        let mut whole = Vec::new();
        for (i, it) in heads.iter().enumerate() {
            if it.is_plain() {
                whole.push(it.atom);
                continue;
            }
            // Another disjunction may have the same head and condition, but not in a loop. So this atom is its own.
            let own = self.add_nameless();
            let (pos, neg) = it.cond.clone();
            for atom in self.eithers[at].needs[i].clone() {
                self.rules.push(Rule { head: Head::Constraint, pos: vec![own, atom], neg: Vec::new() });
            }
            for (head, more) in [(it.atom, own), (own, it.atom)] {
                let mut pos = pos.clone();
                pos.push(more);
                self.rules.push(Rule { head: Head::Atom(head), pos, neg: neg.clone() });
            }
            whole.push(own);
        }
        let given = |atom: &usize| Given { atom: *atom, cond: (Vec::new(), Vec::new()) };
        let it = &mut self.eithers[at];
        it.heads = whole.iter().map(given).collect();
        it.whole = whole;
        it.needs = vec![Vec::new(); heads.len()];
        it.some = None;
        it.shown = Some(heads);
        self.has_false = true;
    }

    /// Writes rules for a hidden atom that says that one of these sides holds, where some of the items depend on it. As
    /// Alviano, Faber and Gebser do it, an atom stands for `not` of such an item, and it is true too whenever the hidden
    /// atom is. So what the hidden atom needs has to hold for all smaller sets of atoms as well.
    fn write_asked(&mut self, head: usize, sides: &[Side], is_same: &dyn Fn(usize) -> bool) {
        let mut without: HashMap<usize, usize> = HashMap::new();
        for (sum, least, is_true) in sides.iter() {
            let sign = if *is_true { 1 } else { -1 };
            let mut least = if *is_true { *least } else { 1 - *least };
            let all: Vec<(i64, usize, bool)> = self.sums[*sum].weights();
            let mut items = Vec::new();
            for (i, (weight, atom, is_positive)) in all.into_iter().enumerate() {
                let weight = weight * sign;
                let cond: Body = match (weight > 0, is_positive) {
                    (true, true) => (vec![atom], Vec::new()),
                    (true, false) => (Vec::new(), vec![atom]),
                    (false, false) => (Vec::new(), vec![self.hidden(atom)]),
                    (false, true) if !is_same(atom) => (Vec::new(), vec![atom]),
                    (false, true) => {
                        let it = match without.get(&atom) {
                            Some(it) => *it,
                            None => self.without(atom, head, is_same),
                        };
                        without.insert(atom, it);
                        (vec![it], Vec::new())
                    }
                };
                if weight < 0 {
                    least -= weight;
                }
                let tuple = vec![self.values.add(Value::Num(weight.abs())), self.values.add(Value::Num(i as i64))];
                items.push(Item { weight: weight.abs(), tuple, conds: vec![cond] });
            }
            items.sort_by_key(|it| it.weight);
            let sum = self.sum(Fold::Sum, items);
            let mut body = (Vec::new(), Vec::new());
            if self.threshold((0, sum), least, true, Mode::Plain, &mut body) {
                self.written.push((head, body));
            }
            self.sums[sum].is_recursive = true;
        }
    }

    /// An atom that is true if this one isn't, and also if `head` is.
    fn without(&mut self, atom: usize, head: usize, is_same: &dyn Fn(usize) -> bool) -> usize {
        let it = self.add_nameless();
        let mut whole = self.holding(atom, is_same);
        whole.push(it);
        self.rules.push(Rule { head: Head::Atom(it), pos: Vec::new(), neg: vec![atom] });
        self.rules.push(Rule { head: Head::Atom(it), pos: vec![head], neg: Vec::new() });
        let given = |atom: usize| Given { atom, cond: (Vec::new(), Vec::new()) };
        let neg = vec![self.hidden(head)];
        self.eithers.push(Disjunction {
            heads: whole.iter().map(|it| given(*it)).collect(),
            needs: vec![Vec::new(); whole.len()],
            whole,
            some: None,
            pos: Vec::new(),
            neg,
            line: 0,
            shown: Some(Vec::new()),
        });
        it
    }

    /// Atoms of which one has to be true for this one to be. If this one stands for an item with several literals, these
    /// stand for its conditions. Each of them leads to its literals, so that no smaller set can have it without these.
    fn holding(&mut self, atom: usize, is_same: &dyn Fn(usize) -> bool) -> Vec<usize> {
        let (sum, item) = match self.kind_of(atom) {
            Hidden::Item(sum, item) => (sum, item),
            _ => return vec![atom],
        };
        let mut all = Vec::new();
        for (pos, neg) in self.sums[sum].items[item].conds.clone() {
            let own = self.add_nameless();
            for it in pos.iter() {
                if is_same(*it) {
                    self.written.push((*it, (vec![own], Vec::new())));
                } else {
                    self.rules.push(Rule { head: Head::Constraint, pos: vec![own], neg: vec![*it] });
                }
            }
            for it in neg.iter() {
                self.rules.push(Rule { head: Head::Constraint, pos: vec![own, *it], neg: Vec::new() });
            }
            self.rules.push(Rule { head: Head::Atom(own), pos, neg });
            all.push(own);
        }
        all
    }
}
