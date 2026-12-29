//! The heads of disjunctions and of choices with bounds, whose conditions may be open: `a : c ; b`.
//!
//! A disjunction reads them in the answer, like `not not c`. So a hidden atom stands for `a, not not c`, as one item of a
//! sum, and the disjunction gives that or another head. A choice with bounds becomes `{a} :- c.` for each of its elements,
//! and constraints about how many there are with a condition that holds.

use crate::compile::{Expr, Limit, Part};
use crate::join::{Join, Plan, eval};
use crate::totals::{Body, Item, Mode};
use crate::values::Value;
use crate::Grounder;
use stable::{Choice, Head, Rule};
use std::cmp::Ordering;
use std::collections::HashMap;
use text::{Fold, Rel};

/// A head, with its condition.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Given {
    pub atom: usize,
    pub cond: Body,
}

impl Given {
    pub fn is_plain(&self) -> bool {
        self.cond.0.is_empty() && self.cond.1.is_empty()
    }
}

#[derive(Clone)]
pub struct Disjunction {
    pub heads: Vec<Given>,
    /// For each head, the atom that says that it is there and that its condition holds.
    pub whole: Vec<usize>,
    /// For each head, the atoms that have to be false for its condition to hold.
    pub needs: Vec<Vec<usize>>,
    /// If all heads have conditions, the atom that says that one of these holds. Otherwise the body has to be false.
    pub some: Option<usize>,
    pub pos: Vec<usize>,
    pub neg: Vec<usize>,
    pub line: usize,
    /// The heads that its text has, if these aren't its heads. Without any, it only says what a hidden atom stands for.
    pub shown: Option<Vec<Given>>,
}

impl Grounder {
    /// The heads of a choice with bounds or of a disjunction, for one binding of its body's variables.
    fn given(&mut self, parts: &[Part], plans: &[Plan], binding: &[u32]) -> Vec<Given> {
        let mut out = Vec::new();
        for i in 0..parts.len() {
            let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, binding.to_vec());
            join.run(&plans[i].steps);
            let found = join.found;
            for local in found.chunks(binding.len().max(1)) {
                let cond = match self.body(&parts[i].conds, local) {
                    Some(it) if !it.0.iter().any(|atom| it.1.contains(atom)) => it,
                    _ => continue,
                };
                if let Some(at) = self.arguments(&parts[i].atom, local) {
                    let atom = self.atom(parts[i].atom.pred, &at);
                    out.push(Given { atom, cond });
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// Whether something from `low` to `high` meets all of these. As in clingo, there is something between any two values, so
    /// `1 < #count{..} < 2` can be met.
    fn can_meet(&self, low: u32, high: u32, guards: &[(Rel, u32)]) -> bool {
        // The ends of what is left, and whether they are out themselves.
        let (mut floor, mut ceiling) = ((low, false), (high, false));
        for (rel, value) in guards.iter() {
            let is_out = matches!(rel, Rel::Gt | Rel::Lt);
            if matches!(rel, Rel::Ge | Rel::Gt | Rel::Eq) {
                match self.values.compare(*value, floor.0) {
                    Ordering::Greater => floor = (*value, is_out),
                    Ordering::Equal => floor.1 = floor.1 || is_out,
                    Ordering::Less => {}
                }
            }
            if matches!(rel, Rel::Le | Rel::Lt | Rel::Eq) {
                match self.values.compare(*value, ceiling.0) {
                    Ordering::Less => ceiling = (*value, is_out),
                    Ordering::Equal => ceiling.1 = ceiling.1 || is_out,
                    Ordering::Greater => {}
                }
            }
        }
        match self.values.compare(floor.0, ceiling.0) {
            Ordering::Less => true,
            Ordering::Equal => !floor.1 && !ceiling.1,
            Ordering::Greater => false,
        }
    }

    /// Whether more atoms may turn out to be possible that a rule's head has conditions on. Then its bounds rule nothing out
    /// yet: in `2 {b; a : b}`, only `b` is possible at first, and it is what makes `a` possible. Clingo misses that, and
    /// loses the answer with both.
    pub(crate) fn is_gathering(&self) -> bool {
        self.is_trying && self.kept.is_none()
    }

    /// Whether atoms can be chosen so that this limit is met, as far as is known now of what is possible.
    pub(crate) fn may_choose(&mut self, limit: &Limit, plans: &[Plan], binding: &[u32]) -> bool {
        let total = &limit.total;
        let mut guards = Vec::new();
        for (rel, it) in total.guards.iter() {
            match eval(it, binding, &mut self.values) {
                Some(it) => guards.push((*rel, it)),
                None => return false,
            }
        }
        // Each tuple counts once. This tells which do in every answer.
        let mut tuples: HashMap<Vec<u32>, bool> = HashMap::new();
        for (i, member) in total.members.iter().enumerate() {
            let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, binding.to_vec());
            join.run(&plans[i].steps);
            let found = join.found;
            for local in found.chunks(binding.len().max(1)) {
                let Some(cond) = self.body(&member.conds, local) else { continue };
                let Some(tuple) = self.tuple(&member.tuple, local) else { continue };
                let is_chosen = match &limit.chosen[i] {
                    Some(it) => match self.arguments(it, local) {
                        Some(at) => self.tables[it.pred].find(&at).is_none_or(|it| !self.atoms[it].is_fact),
                        None => continue,
                    },
                    None => false,
                };
                let is_sure = !is_chosen && cond.0.is_empty() && cond.1.is_empty();
                let it = tuples.entry(tuple).or_insert(false);
                *it = *it || is_sure;
            }
        }
        let (low, high) = if matches!(total.fold, Fold::Min | Fold::Max) {
            // The best term of those that are there in every answer, and of all.
            let is_max = total.fold == Fold::Max;
            let none = self.values.add(if is_max { Value::Inf } else { Value::Sup });
            let (mut sure, mut best) = (none, none);
            for (tuple, is_sure) in tuples.iter() {
                let Some(first) = tuple.first() else { continue };
                if self.is_better(is_max, *first, best) {
                    best = *first;
                }
                if *is_sure && self.is_better(is_max, *first, sure) {
                    sure = *first;
                }
            }
            if is_max { (sure, best) } else { (best, sure) }
        } else {
            let (mut low, mut high) = (0i64, 0i64);
            for (tuple, is_sure) in tuples.iter() {
                let weight = match total.fold {
                    Fold::Count => 1,
                    _ => tuple.first().and_then(|it| self.values.number(*it)).unwrap_or(0),
                };
                if weight < 0 && total.fold == Fold::SumPlus {
                    continue;
                }
                low = low.saturating_add(if *is_sure { weight } else { weight.min(0) });
                high = high.saturating_add(if *is_sure { weight } else { weight.max(0) });
            }
            (self.values.add(Value::Num(low)), self.values.add(Value::Num(high)))
        };
        self.can_meet(low, high, &guards)
    }

    /// The term that looks like this atom.
    fn term(&mut self, atom: usize) -> u32 {
        let name = self.preds.names[self.atoms[atom].pred()].0.clone();
        let name = self.values.name(&name);
        let at = self.tables[self.atoms[atom].pred()].row(self.atoms[atom].row);
        let value = if at.is_empty() { Value::Sym(name) } else { Value::Fun(name, at) };
        self.values.add(value)
    }

    /// Writes a choice with bounds, for one binding of its body's variables.
    pub fn write_bounded(
        &mut self,
        (lower, parts, upper): (&Option<Expr>, &[Part], &Option<Expr>),
        plans: &[Plan],
        binding: &[u32],
        (pos, neg): Body,
        is_trying: bool,
    ) -> Result<(), String> {
        // Without a value for a bound there is no such rule.
        let mut guards = Vec::new();
        for (rel, expr) in [(Rel::Ge, lower), (Rel::Le, upper)] {
            if let Some(it) = expr {
                match eval(it, binding, &mut self.values) {
                    Some(it) => guards.push((rel, it)),
                    None => return Ok(()),
                }
            }
        }
        let given = self.given(parts, plans, binding);
        let count = given.chunk_by(|a, b| a.atom == b.atom).count() as i64;
        let sure = given.iter().filter(|it| it.is_plain() && self.atoms[it.atom].is_fact).count() as i64;
        let (low, high) = (self.values.add(Value::Num(sure)), self.values.add(Value::Num(count)));
        if !self.is_gathering() && !self.can_meet(low, high, &guards) {
            // No number of atoms is within the bounds. As in clingo, this rule makes none of them possible then.
            if !is_trying {
                self.rules.push(Rule { head: Head::Constraint, pos, neg });
            }
            return Ok(());
        }
        // What isn't a number is `#inf` as the lower bound here, or something above all numbers as the upper one.
        let number = |of: Rel| guards.iter().find(|it| it.0 == of).and_then(|it| self.values.number(it.1));
        let (lower, upper) = (number(Rel::Ge).unwrap_or(0).max(0), number(Rel::Le));
        let is_plain = given.iter().all(|it| it.is_plain());
        let is_against = |it: &Given| it.cond.0.iter().any(|it| neg.contains(it)) || it.cond.1.iter().any(|it| pos.contains(it));
        for it in given.iter() {
            if !is_against(it) {
                self.derive(it.atom);
            }
        }
        if is_trying {
            return Ok(());
        }
        let mut atoms: Vec<usize> = given.iter().filter(|it| it.is_plain()).map(|it| it.atom).collect();
        atoms.dedup();
        if is_plain {
            let head = Head::Among(Choice {
                atoms,
                lower: lower as usize,
                upper: upper.map_or(usize::MAX, |it| it as usize),
            });
            self.rules.push(Rule { head, pos, neg });
            return Ok(());
        }

        if !atoms.is_empty() {
            let head = Head::Among(Choice { atoms, lower: 0, upper: usize::MAX });
            self.rules.push(Rule { head, pos: pos.clone(), neg: neg.clone() });
        }
        for it in given.iter().filter(|it| !it.is_plain() && !is_against(it)) {
            let mut body = (pos.clone(), neg.clone());
            body.0.extend_from_slice(&it.cond.0);
            body.1.extend_from_slice(&it.cond.1);
            for it in [&mut body.0, &mut body.1] {
                it.sort();
                it.dedup();
            }
            let head = Head::Among(Choice { atoms: vec![it.atom], lower: 0, upper: usize::MAX });
            self.rules.push(Rule { head, pos: body.0, neg: body.1 });
        }

        let mut settled = 0;
        let mut items: Vec<Item> = Vec::new();
        for same in given.chunk_by(|a, b| a.atom == b.atom) {
            let atom = same[0].atom;
            let mut conds: Vec<Body> = Vec::new();
            for it in same.iter() {
                let (mut pos, neg) = it.cond.clone();
                if !self.atoms[atom].is_fact {
                    pos.push(atom);
                    pos.sort();
                    pos.dedup();
                }
                if !neg.contains(&atom) {
                    conds.push((pos, neg));
                }
            }
            if conds.iter().any(|it| it.0.is_empty() && it.1.is_empty()) {
                settled += 1;
            } else if !conds.is_empty() {
                conds.sort();
                conds.dedup();
                let tuple = vec![self.term(atom)];
                items.push(Item { weight: 1, tuple, conds });
            }
        }
        items.sort_by(|a, b| a.tuple.cmp(&b.tuple));
        let sum = self.sum(Fold::Count, items);
        for (least, is_enough) in [(Some(lower), false), (upper.map(|it| it + 1), true)] {
            if let Some(least) = least {
                let mut body = (pos.clone(), neg.clone());
                if self.threshold((settled, sum), least, is_enough, Mode::Plain, &mut body) {
                    self.rules.push(Rule { head: Head::Constraint, pos: body.0, neg: body.1 });
                }
            }
        }
        Ok(())
    }

    /// Writes a disjunction, for one binding of its body's variables.
    pub fn write_either(&mut self, line: usize, parts: &[Part], plans: &[Plan], binding: &[u32], (pos, neg): Body, is_trying: bool) {
        let heads = self.given(parts, plans, binding);
        if heads.iter().any(|it| it.is_plain() && self.atoms[it.atom].is_fact) {
            return;
        }
        for it in heads.iter() {
            self.derive(it.atom);
        }
        if is_trying {
            return;
        }
        let head = match &heads[..] {
            [] => Head::Constraint,
            [it] if it.is_plain() => {
                if pos.is_empty() && neg.is_empty() {
                    self.atoms[it.atom].is_fact = true;
                }
                Head::Atom(it.atom)
            }
            _ => {
                let (mut whole, mut needs) = (Vec::new(), Vec::new());
                for it in heads.iter() {
                    let mut all: Vec<usize> = Vec::new();
                    for atom in it.cond.0.iter() {
                        all.push(self.hidden(*atom));
                    }
                    all.extend_from_slice(&it.cond.1);
                    whole.push(if it.is_plain() { it.atom } else { self.whole(it.atom, all.clone()) });
                    needs.push(all);
                }
                let some = if heads.iter().any(|it| it.is_plain()) { None } else { self.some(&heads) };
                self.eithers.push(Disjunction { heads, whole, needs, some, pos, neg, line, shown: None });
                return;
            }
        };
        self.rules.push(Rule { head, pos, neg });
    }

    fn whole(&mut self, atom: usize, needs: Vec<usize>) -> usize {
        let tuple = vec![self.values.add(Value::Num(1))];
        let sum = self.sum(Fold::Count, vec![Item { weight: 1, tuple, conds: vec![(vec![atom], needs)] }]);
        self.item(sum)
    }

    fn some(&mut self, heads: &[Given]) -> Option<usize> {
        let mut conds: Vec<Body> = heads.iter().map(|it| it.cond.clone()).collect();
        conds.sort();
        conds.dedup();
        let tuple = vec![self.values.add(Value::Num(1))];
        let sum = self.sum(Fold::Count, vec![Item { weight: 1, tuple, conds }]);
        let mut body = (Vec::new(), Vec::new());
        self.threshold((0, sum), 1, true, Mode::Plain, &mut body);
        body.0.pop()
    }
}

/// Rules which say that a head is there and that its condition holds if the hidden atom for both is true. The other way
/// round, the sum's own rule says it.
pub fn whole_rules(all: &[Disjunction], atoms: usize) -> Vec<Rule> {
    let mut out = Vec::new();
    let mut is_done = vec![false; atoms];
    for it in all.iter() {
        for i in 0..it.heads.len() {
            let whole = it.whole[i];
            if it.heads[i].is_plain() || is_done[whole] {
                continue;
            }
            is_done[whole] = true;
            out.push(Rule { head: Head::Atom(it.heads[i].atom), pos: vec![whole], neg: Vec::new() });
            for atom in it.needs[i].iter() {
                out.push(Rule { head: Head::Constraint, pos: vec![whole, *atom], neg: Vec::new() });
            }
        }
    }
    out
}
