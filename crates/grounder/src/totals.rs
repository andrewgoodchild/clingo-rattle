//! Turns aggregates into rules. That the first items of a sum come to at least some number is an atom of its own,
//! which follows from such atoms for one item less.
//!
//! That `#max` is at least some term says that an item counts whose first term is. So this is a `#count` of these items
//! that has to come to at least 1, and `#min` is the same with the order turned around.

use crate::compile::{Expr, Total};
use crate::join::{Join, Plan, compares, eval};
use crate::values::Value;
use crate::write::{after_colon, literals};
use crate::{Atom, Grounder, HIDDEN};
use stable::{Head, Rule};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use text::{Fold, Rel};

/// What an atom without a name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hidden {
    /// This atom isn't hidden.
    No,
    /// `not` of this atom.
    Not(usize),
    /// Some condition of a sum's item holds.
    Item(usize, usize),
    /// The first items of a sum come to at least this.
    Sum(usize, usize, i64),
}

/// The positive and negative atoms of a condition.
pub type Body = (Vec<usize>, Vec<usize>);

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Item {
    pub weight: i64,
    pub tuple: Vec<u32>,
    /// It counts if one of these holds.
    pub conds: Vec<Body>,
}

/// Items whose conditions aren't settled by facts. Many aggregates may share one.
pub struct Sum {
    fold: u8,
    items: Vec<Item>,
    /// The least and the greatest total of the first items, for each number of them.
    low: Vec<i64>,
    high: Vec<i64>,
    /// For each item, an atom and whether it has to be true.
    signs: Vec<(usize, bool)>,
    atoms: HashMap<(usize, i64), usize>,
    /// Some rule needs it for an atom that its items may depend on.
    pub is_recursive: bool,
}

impl Sum {
    /// Drops the hidden atoms from this one on, whose rules are gone.
    pub fn forget(&mut self, first: usize) {
        self.atoms.retain(|_, it| *it < first);
        if self.signs.iter().any(|it| it.0 >= first) {
            self.signs.clear();
        }
    }

    /// A weight, an atom, and whether that has to be true for the item to count.
    pub fn weights(&self) -> Vec<(i64, usize, bool)> {
        self.items.iter().zip(self.signs.iter()).map(|(item, sign)| (item.weight, sign.0, sign.1)).collect()
    }
}

pub type Key = (u8, Vec<Item>);

/// How a rule is about to use an aggregate.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// None of its items can depend on the rule's head.
    Plain,
    /// Some may, so it holds only if it does without the head.
    Recursive,
    /// Some may, but it has `not`, and so it is read in the answer.
    InAnswer,
    /// This only looks whether the rule may derive something, while some items are still missing.
    Trying,
    /// The same, for one that rules nothing out yet.
    Skipped,
}

/// The items of a `#min` or a `#max`, with their first terms.
pub struct Extreme {
    is_max: bool,
    /// The best first term that is there in every answer, or else what an aggregate without items gives.
    settled: u32,
    open: Vec<(u32, Item)>,
}

/// A condition in a body whose atoms may depend on its own rule's head.
pub struct Asked {
    pub sum: usize,
    pub atoms: Vec<usize>,
    pub line: usize,
}

/// What a body's `a : c` leaves: these literals, and these sums of `-1 : c` and `1 : a`, each of which has to come to at
/// least the number next to it. It is `None` if it can't hold.
pub type Wish = Option<(Body, Vec<(usize, i64)>)>;

/// What all bindings of a rule share: for an aggregate and the values that it uses, its settled part and its sum. For
/// `#min` and `#max`, the second number is that of an `Extreme`, and for a conditional literal, that of a `Wish`.
pub type Seen = HashMap<(usize, Vec<u32>), (i64, usize)>;

const MOST_ATOMS: usize = 20_000_000;
const MOST_TOTALS: usize = 1_000_000;

impl Grounder {
    pub fn add_hidden(&mut self, hidden: Hidden) -> usize {
        self.atoms.push(Atom {
            pred: HIDDEN,
            at: Vec::new(),
            is_possible: true,
            is_fact: false,
            hidden,
        });
        self.opposite.push(None);
        self.atoms.len() - 1
    }

    /// The part of the total that is the same in every answer, and the sum of the rest.
    pub fn total(
        &mut self,
        which: usize,
        total: &Total,
        plans: &[Plan],
        binding: &[u32],
        mode: Mode,
        line: usize,
        seen: &mut Seen,
    ) -> Result<(i64, usize), String> {
        let key = (which, total.uses.iter().map(|it| binding[*it]).collect::<Vec<u32>>());
        if let Some(it) = seen.get(&key) {
            return Ok(*it);
        }
        if total.fold == Fold::All {
            let wish = self.wish(total, plans, binding, mode, line)?;
            self.wishes.push(wish);
            seen.insert(key, (0, self.wishes.len() - 1));
            return Ok((0, self.wishes.len() - 1));
        }
        // Each tuple counts once, whichever of its conditions hold.
        let mut places: HashMap<Vec<u32>, usize> = HashMap::new();
        let mut items: Vec<(Item, bool)> = Vec::new();
        for i in 0..total.members.len() {
            let member = &total.members[i];
            let mut join = Join::new(&self.tables, &mut self.values, binding.to_vec());
            join.run(&plans[i].steps);
            let found = join.found;
            for local in found.chunks(binding.len().max(1)) {
                let cond = match self.body(&member.conds, local) {
                    Some(it) => it,
                    None => continue,
                };
                let tuple = match self.tuple(&member.tuple, local) {
                    Some(it) => it,
                    None => continue,
                };
                let weight = match total.fold {
                    Fold::Count => 1,
                    // Without a first term, it is ignored.
                    Fold::Min | Fold::Max if tuple.is_empty() => continue,
                    Fold::Min | Fold::Max => 1,
                    _ => match tuple.first().and_then(|it| self.values.number(*it)) {
                        Some(it) if it > 0 || it < 0 && total.fold == Fold::Sum => it,
                        _ => continue,
                    },
                };
                if weight < 0 && mode == Mode::Recursive {
                    return Err(format!(
                        "line {line}: a `#sum` that depends on its own rule's head can't have negative numbers yet"
                    ));
                }
                let place = match places.get(&tuple) {
                    Some(it) => *it,
                    None => {
                        places.insert(tuple.clone(), items.len());
                        let conds = Vec::new();
                        items.push((Item { weight, tuple, conds }, false));
                        items.len() - 1
                    }
                };
                if cond.0.is_empty() && cond.1.is_empty() {
                    items[place].1 = true;
                }
                items[place].0.conds.push(cond);
            }
        }
        if matches!(total.fold, Fold::Min | Fold::Max) {
            let id = self.extreme(total.fold == Fold::Max, items);
            seen.insert(key, (0, id));
            return Ok((0, id));
        }
        let mut settled = 0;
        let mut open = Vec::new();
        for (mut item, is_settled) in items {
            if is_settled {
                settled += item.weight;
                continue;
            }
            item.conds.sort();
            item.conds.dedup();
            open.push(item);
        }
        // Small numbers first make for fewer different totals of the first items.
        open.sort_by(|a, b| (a.weight.abs(), a.weight, &a.tuple).cmp(&(b.weight.abs(), b.weight, &b.tuple)));
        let sum = self.sum(total.fold, open);
        seen.insert(key, (settled, sum));
        Ok((settled, sum))
    }

    fn wish(&mut self, total: &Total, plans: &[Plan], binding: &[u32], mode: Mode, line: usize) -> Result<Wish, String> {
        // For the values of its variables, the instances of the condition, and those with the literal too.
        let mut places: HashMap<Vec<u32>, usize> = HashMap::new();
        let mut groups: Vec<(Vec<Body>, Vec<Body>)> = Vec::new();
        for i in 0..total.members.len() {
            let member = &total.members[i];
            let mut join = Join::new(&self.tables, &mut self.values, binding.to_vec());
            join.run(&plans[i].steps);
            let found = join.found;
            for local in found.chunks(binding.len().max(1)) {
                let (cond, tuple) = match (self.body(&member.conds, local), self.tuple(&member.tuple, local)) {
                    (Some(cond), Some(tuple)) => (cond, tuple),
                    _ => continue,
                };
                let place = *places.entry(tuple[1..].to_vec()).or_insert(groups.len());
                if place == groups.len() {
                    groups.push((Vec::new(), Vec::new()));
                }
                let is_asked = self.values.number(tuple[0]) == Some(1);
                let list = if is_asked { &mut groups[place].0 } else { &mut groups[place].1 };
                if !list.contains(&cond) {
                    list.push(cond);
                }
            }
        }
        let mut body: Body = (Vec::new(), Vec::new());
        let mut sums = Vec::new();
        let (one, less) = (self.values.add(Value::Num(1)), self.values.add(Value::Num(-1)));
        for (asked, met) in groups {
            for cond in asked {
                let mut left = besides(&cond, &met);
                if left.iter().any(|it| it.0.is_empty() && it.1.is_empty()) {
                    continue;
                }
                let is_settled = cond.0.is_empty() && cond.1.is_empty();
                if is_settled && left.is_empty() {
                    return Ok(None);
                }
                if is_settled && left.len() == 1 {
                    let (mut pos, mut neg) = left.remove(0);
                    body.0.append(&mut pos);
                    body.1.append(&mut neg);
                    continue;
                }
                let current: Vec<usize> =
                    cond.0.iter().copied().filter(|it| self.tables[self.atoms[*it].pred].is_current).collect();
                let mut items = Vec::new();
                if !is_settled {
                    items.push(Item { weight: -1, tuple: vec![less], conds: vec![cond] });
                }
                if !left.is_empty() {
                    left.sort();
                    items.push(Item { weight: 1, tuple: vec![one], conds: left });
                }
                let least = if is_settled { 1 } else { 0 };
                let sum = self.sum(Fold::Sum, items);
                if mode == Mode::Recursive && !current.is_empty() {
                    self.asked.push(Asked { sum, atoms: current, line });
                }
                sums.push((sum, least));
            }
        }
        Ok(Some((body, sums)))
    }

    fn extreme(&mut self, is_max: bool, items: Vec<(Item, bool)>) -> usize {
        let mut settled = self.values.add(if is_max { Value::Inf } else { Value::Sup });
        let mut open = Vec::new();
        for (mut item, is_settled) in items {
            let first = item.tuple[0];
            if !is_settled {
                item.conds.sort();
                item.conds.dedup();
                open.push((first, item));
            } else if self.is_better(is_max, first, settled) {
                settled = first;
            }
        }
        // What isn't better than the settled term makes no difference.
        open.retain(|it| self.is_better(is_max, it.0, settled));
        // The best come first.
        open.sort_by(|a, b| {
            let order = self.values.compare(a.0, b.0);
            (if is_max { order.reverse() } else { order }).then_with(|| a.1.tuple.cmp(&b.1.tuple))
        });
        self.extremes.push(Extreme { is_max, settled, open });
        self.extremes.len() - 1
    }

    fn is_better(&self, is_max: bool, a: u32, b: u32) -> bool {
        self.values.compare(a, b) == if is_max { Ordering::Greater } else { Ordering::Less }
    }

    /// Adds to the body that a `#max` is at least this, or that it isn't. For a `#min`, it is at most this. If it is
    /// `strict`, then it has to be better. This returns whether the body can still hold.
    fn reach(&mut self, which: usize, value: u32, strict: bool, is_true: bool, mode: Mode, body: &mut Body) -> bool {
        let it = &self.extremes[which];
        let is_enough = |term: u32| if strict { self.is_better(it.is_max, term, value) } else { !self.is_better(it.is_max, value, term) };
        if is_enough(it.settled) {
            return is_true;
        }
        let mut items = Vec::new();
        for (first, item) in it.open.iter() {
            if !is_enough(*first) {
                break;
            }
            items.push(item.clone());
        }
        if items.is_empty() {
            return !is_true;
        }
        // The same items are one sum, whichever aggregate they are from. A proof needs that.
        items.sort_by(|a, b| a.tuple.cmp(&b.tuple));
        let sum = self.sum(Fold::Count, items);
        self.threshold((0, sum), 1, is_true, mode, body)
    }

    fn tuple(&mut self, all: &[Expr], binding: &[u32]) -> Option<Vec<u32>> {
        let mut out = Vec::new();
        for it in all.iter() {
            out.push(eval(it, binding, &mut self.values)?);
        }
        Some(out)
    }

    pub fn sum(&mut self, fold: Fold, items: Vec<Item>) -> usize {
        let fold = match fold {
            // Of the others, only the items above are left.
            Fold::Count | Fold::Min | Fold::Max | Fold::All => 0,
            Fold::Sum => 1,
            Fold::SumPlus => 2,
        };
        let key = (fold, items);
        if let Some(it) = self.sum_ids.get(&key) {
            return *it;
        }
        let id = self.sums.len();
        self.sum_ids.insert(key.clone(), id);
        let items = key.1;
        let (mut low, mut high) = (vec![0], vec![0]);
        for i in 0..items.len() {
            low.push(low[i] + items[i].weight.min(0));
            high.push(high[i] + items[i].weight.max(0));
        }
        self.sums.push(Sum {
            fold,
            items,
            low,
            high,
            signs: Vec::new(),
            atoms: HashMap::new(),
            is_recursive: false,
        });
        id
    }

    /// Writes the rules that say when an item counts.
    fn write_items(&mut self, sum: usize) {
        for i in 0..self.sums[sum].items.len() {
            let conds = self.sums[sum].items[i].conds.clone();
            let sign = match &conds[..] {
                [(pos, neg)] if pos.len() == 1 && neg.is_empty() => (pos[0], true),
                [(pos, neg)] if neg.len() == 1 && pos.is_empty() => (neg[0], false),
                _ => {
                    let id = self.add_hidden(Hidden::Item(sum, i));
                    for (pos, neg) in conds {
                        self.rules.push(Rule { head: Head::Atom(id), pos, neg });
                    }
                    (id, true)
                }
            };
            self.sums[sum].signs.push(sign);
        }
    }

    /// The atom that says whether a sum's only item counts, if its condition has several literals.
    pub fn item(&mut self, sum: usize) -> usize {
        if self.sums[sum].signs.is_empty() {
            self.write_items(sum);
        }
        self.sums[sum].signs[0].0
    }

    /// Adds to the body that the first `count` items come to at least `least`, or that they don't. Then it returns
    /// whether the body can still hold. New atoms go to `left`, since they need rules.
    fn require(&mut self, sum: usize, count: usize, least: i64, is_true: bool, body: &mut Body, left: &mut Vec<(usize, i64)>) -> bool {
        if self.sums[sum].low[count] >= least {
            return is_true;
        }
        if self.sums[sum].high[count] < least {
            return !is_true;
        }
        let id = match self.sums[sum].atoms.get(&(count, least)) {
            Some(it) => *it,
            None => {
                let id = self.add_hidden(Hidden::Sum(sum, count, least));
                self.sums[sum].atoms.insert((count, least), id);
                left.push((count, least));
                id
            }
        };
        if is_true { body.0.push(id) } else { body.1.push(id) }
        true
    }

    /// Adds to the body that the total is at least this, or isn't.
    pub fn threshold(&mut self, total: (i64, usize), least: i64, is_true: bool, mode: Mode, body: &mut Body) -> bool {
        let (settled, sum) = total;
        let count = self.sums[sum].items.len();
        if mode == Mode::Trying {
            let it = &self.sums[sum];
            return if is_true { it.high[count] >= least - settled } else { it.low[count] < least - settled };
        }
        if self.sums[sum].signs.is_empty() && count > 0 {
            self.write_items(sum);
        }
        let mut left = Vec::new();
        let mut own: Body = (Vec::new(), Vec::new());
        let can_hold = self.require(sum, count, least - settled, is_true, &mut own, &mut left);
        if mode != Mode::Plain {
            self.sums[sum].is_recursive = true;
        }
        if mode == Mode::InAnswer {
            // It isn't enough here that it holds because of the rule's own head, but `not not` allows that.
            for it in own.0.drain(..).collect::<Vec<usize>>() {
                own.1.push(self.hidden(it));
            }
        }
        body.0.append(&mut own.0);
        body.1.append(&mut own.1);
        while let Some((count, least)) = left.pop() {
            let head = self.sums[sum].atoms[&(count, least)];
            let weight = self.sums[sum].items[count - 1].weight;
            let (item, is_true) = self.sums[sum].signs[count - 1];
            // With a negative number, it is without the item that less is needed of the others.
            let (always, sometimes) = (least.max(least - weight), least.min(least - weight));
            let mut one: Body = (Vec::new(), Vec::new());
            if self.require(sum, count - 1, always, true, &mut one, &mut left) {
                self.rules.push(Rule { head: Head::Atom(head), pos: one.0, neg: one.1 });
            }
            let mut one: Body = (Vec::new(), Vec::new());
            if self.require(sum, count - 1, sometimes, true, &mut one, &mut left) {
                if is_true != (weight > 0) {
                    one.1.push(item);
                } else if !is_true && self.atoms[item].pred != HIDDEN && self.tables[self.atoms[item].pred].is_current {
                    // The item needs `not` of the atom, so what holds without the item needs `not not`, and no rule for it.
                    let opposite = self.hidden(item);
                    one.1.push(opposite);
                } else {
                    one.0.push(item);
                }
                self.rules.push(Rule { head: Head::Atom(head), pos: one.0, neg: one.1 });
            }
        }
        can_hold
    }

    /// Adds an aggregate's guards to the body, and returns whether it can still hold.
    pub fn guards(&mut self, given: &Total, total: (i64, usize), binding: &[u32], mode: Mode, body: &mut Body, line: usize) -> Result<bool, String> {
        if given.fold == Fold::All {
            let ((mut pos, mut neg), sums) = match self.wishes[total.1].clone() {
                Some(it) => it,
                None => return Ok(false),
            };
            body.0.append(&mut pos);
            body.1.append(&mut neg);
            return Ok(sums.into_iter().all(|(sum, least)| self.threshold((0, sum), least, true, mode, body)));
        }
        for (rel, expr) in given.guards.iter() {
            let value = match eval(expr, binding, &mut self.values) {
                Some(it) => it,
                None => return Ok(false),
            };
            let is_max = given.fold == Fold::Max;
            let can_hold = match self.values.number(value) {
                _ if is_max || given.fold == Fold::Min => match (rel, is_max) {
                    (Rel::Ge, true) | (Rel::Le, false) => self.reach(total.1, value, false, true, mode, body),
                    (Rel::Gt, true) | (Rel::Lt, false) => self.reach(total.1, value, true, true, mode, body),
                    (Rel::Lt, true) | (Rel::Gt, false) => self.reach(total.1, value, false, false, mode, body),
                    (Rel::Le, true) | (Rel::Ge, false) => self.reach(total.1, value, true, false, mode, body),
                    (Rel::Eq, _) => self.reach(total.1, value, false, true, mode, body) && self.reach(total.1, value, true, false, mode, body),
                    (Rel::Ne, _) => return Err(format!("line {line}: internal error: `!=` is left of an aggregate")),
                },
                None => {
                    // Every number compares with it in the same way.
                    let zero = self.values.add(Value::Num(0));
                    compares(self.values.compare(zero, value), *rel)
                }
                Some(it) => match rel {
                    Rel::Ge => self.threshold(total, it, true, mode, body),
                    Rel::Gt => self.threshold(total, it + 1, true, mode, body),
                    Rel::Lt => self.threshold(total, it, false, mode, body),
                    Rel::Le => self.threshold(total, it + 1, false, mode, body),
                    Rel::Eq => self.threshold(total, it, true, mode, body) && self.threshold(total, it + 1, false, mode, body),
                    Rel::Ne => return Err(format!("line {line}: internal error: `!=` is left of an aggregate")),
                },
            };
            if self.atoms.len() > MOST_ATOMS {
                return Err(format!("line {line}: this aggregate has too many different totals"));
            }
            if !can_hold {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A sum counts on it that its condition doesn't depend on whether the sum is enough, and a disjunction reads its heads'
    /// conditions in the answer, which is only right if they don't depend on the heads. This goes by the atoms, since one
    /// step of a plan may depend on the step before it.
    pub fn check_asked(&self) -> Result<(), String> {
        if self.asked.is_empty() && self.eithers.iter().all(|it| it.heads.iter().all(|it| it.cond.0.is_empty())) {
            return Ok(());
        }
        let mut uses: Vec<Vec<usize>> = vec![Vec::new(); self.atoms.len()];
        let can_hold = |pos: &[usize], neg: &[usize]| {
            pos.iter().all(|it| self.atoms[*it].is_possible) && !neg.iter().any(|it| self.atoms[*it].is_fact)
        };
        for rule in self.rules.iter() {
            let heads = match &rule.head {
                Head::Constraint => &[][..],
                Head::Atom(it) => std::slice::from_ref(it),
                Head::Among(choice) => &choice.atoms[..],
            };
            if can_hold(&rule.pos, &rule.neg) {
                for it in heads.iter() {
                    uses[*it].extend_from_slice(&rule.pos);
                }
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
        let mut pairs = Vec::new();
        for it in self.asked.iter() {
            for total in self.sums[it.sum].atoms.values() {
                uses[*total].extend_from_slice(&it.atoms);
                pairs.extend(it.atoms.iter().map(|atom| (*total, *atom, it.line, false)));
            }
        }
        for it in self.eithers.iter().filter(|it| can_hold(&it.pos, &it.neg)) {
            for head in it.heads.iter().filter(|it| can_hold(&it.cond.0, &it.cond.1)) {
                uses[head.atom].extend_from_slice(&head.cond.0);
                pairs.extend(head.cond.0.iter().map(|atom| (head.atom, *atom, it.line, true)));
            }
        }
        let mut component_of = vec![0; self.atoms.len()];
        for (i, all) in crate::components::find(&uses).iter().enumerate() {
            for it in all.iter() {
                component_of[*it] = i;
            }
        }
        match pairs.iter().find(|it| component_of[it.0] == component_of[it.1]) {
            Some((_, _, line, true)) => {
                Err(format!("line {line}: a condition in a disjunction can't depend on the disjunction's heads yet"))
            }
            Some(it) => Err(format!(
                "line {}: a condition in a body can't depend on its own rule's head yet, only what is before the `:` can",
                it.2
            )),
            None => Ok(()),
        }
    }

    /// Each value that the total may have.
    pub fn candidates(&mut self, fold: Fold, total: (i64, usize), line: usize) -> Result<Vec<u32>, String> {
        if matches!(fold, Fold::Min | Fold::Max) {
            let it = &self.extremes[total.1];
            let mut all: Vec<u32> = it.open.iter().map(|it| it.0).collect();
            all.push(it.settled);
            // The same terms are next to each other.
            all.dedup();
            return Ok(all);
        }
        let mut all = BTreeSet::new();
        all.insert(total.0);
        for item in self.sums[total.1].items.iter() {
            let more: Vec<i64> = all.iter().map(|it| it + item.weight).collect();
            all.extend(more);
            if all.len() > MOST_TOTALS {
                return Err(format!("line {line}: this aggregate has too many different totals"));
            }
        }
        Ok(all.into_iter().map(|it| self.values.add(Value::Num(it))).collect())
    }

    /// What clingo writes for a sum that has to come to at least 0, if it is one of a conditional literal: `a:c`.
    pub fn wish_texts(&self, names: &[String]) -> Vec<Option<String>> {
        self.sums.iter().map(|it| self.wish_text(it, names)).collect()
    }

    fn wish_text(&self, sum: &Sum, names: &[String]) -> Option<String> {
        let (cond, met) = match &sum.items[..] {
            [less] => (less, &[][..]),
            [less, one] if one.weight == 1 && one.tuple.len() == 1 => (less, &one.conds[..]),
            _ => return None,
        };
        if sum.fold != 1 || cond.weight != -1 || cond.tuple.len() != 1 || cond.conds.len() != 1 {
            return None;
        }
        let mut heads = Vec::new();
        for it in met.iter() {
            let mut literals = self.literal_texts(it, names);
            if literals.len() != 1 {
                return None;
            }
            heads.append(&mut literals);
        }
        // Several are from one literal with a pool or an interval, so all but their arguments is the same.
        let head = match &heads[..] {
            [] => "#false".to_string(),
            [one] => one.clone(),
            _ => {
                let (start, _) = heads[0].split_once('(')?;
                let mut arguments = Vec::new();
                for it in heads.iter() {
                    arguments.push(it.strip_prefix(start)?.strip_prefix('(')?.strip_suffix(')')?);
                }
                format!("{start}({})", arguments.join(";"))
            }
        };
        Some(format!("{head}{}", after_colon(&self.literal_texts(&cond.conds[0], names).join(","))))
    }

    fn literal_texts(&self, body: &Body, names: &[String]) -> Vec<String> {
        literals(body, names, &|it| self.atoms[it].hidden)
    }

    /// Each sum as clingo writes it, once all atoms have names.
    pub fn sum_texts(&self, names: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        for sum in self.sums.iter() {
            let mut text = ["#count{", "#sum{", "#sum+{"][sum.fold as usize].to_string();
            let mut is_first = true;
            for item in sum.items.iter() {
                for cond in item.conds.iter() {
                    if !is_first {
                        text.push(';');
                    }
                    is_first = false;
                    for i in 0..item.tuple.len() {
                        if i > 0 {
                            text.push(',');
                        }
                        self.values.show(item.tuple[i], &mut text);
                    }
                    text.push_str(&after_colon(&self.literal_texts(cond, names).join(",")));
                }
            }
            text.push('}');
            out.push(text);
        }
        out
    }
}

/// What each of these asks for besides the condition, without those that ask for all that a shorter one does.
fn besides(cond: &Body, met: &[Body]) -> Vec<Body> {
    let mut all: Vec<Body> = Vec::new();
    for (pos, neg) in met.iter() {
        let left = (
            pos.iter().copied().filter(|it| !cond.0.contains(it)).collect(),
            neg.iter().copied().filter(|it| !cond.1.contains(it)).collect(),
        );
        if !all.contains(&left) {
            all.push(left);
        }
    }
    let size = |it: &Body| it.0.len() + it.1.len();
    let is_part = |a: &Body, b: &Body| a.0.iter().all(|it| b.0.contains(it)) && a.1.iter().all(|it| b.1.contains(it));
    all.iter().filter(|it| !all.iter().any(|a| size(a) < size(it) && is_part(a, it))).cloned().collect()
}

/// How to find a rule's bindings: some steps, and then perhaps an aggregate that gives a value to a variable.
pub struct Phase {
    pub plan: Plan,
    pub total: Option<(usize, usize)>,
}

/// The aggregate and the variable that it can bind now.
pub fn next_total(totals: &[Total], bound: &[bool]) -> Option<(usize, usize)> {
    for (i, it) in totals.iter().enumerate() {
        if it.is_negated || !it.uses.iter().all(|it| bound[*it]) {
            continue;
        }
        for (rel, expr) in it.guards.iter() {
            if let (Rel::Eq, Expr::Var(var)) = (rel, expr) {
                if !bound[*var] {
                    return Some((i, *var));
                }
            }
        }
    }
    None
}

/// Extends each binding with each value that the total may have.
pub fn extend(
    grounder: &mut Grounder,
    totals: &[Total],
    plans: &[Vec<Plan>],
    (which, var): (usize, usize),
    found: &[u32],
    width: usize,
    mode: Mode,
    line: usize,
    seen: &mut Seen,
) -> Result<Vec<u32>, String> {
    let mut out = Vec::new();
    for binding in found.chunks(width) {
        let total = grounder.total(which, &totals[which], &plans[which], binding, mode, line, seen)?;
        for value in grounder.candidates(totals[which].fold, total, line)? {
            let at = out.len();
            out.extend_from_slice(binding);
            out[at + var] = value;
        }
    }
    Ok(out)
}
