//! Turns aggregates into rules. That the first items of a sum come to at least some number is an atom of its own,
//! which follows from such atoms for one item less.
//!
//! That `#max` is at least some term says that an item counts whose first term is. So this is a `#count` of these items
//! that has to come to at least 1, and `#min` is the same with the order turned around.

use crate::compile::{Expr, Counted, Total};
use crate::join::{Join, Plan, compares, eval};
use crate::heads::{Disjunction, Given};
use crate::values::Value;
use crate::write::{after_colon, literals};
use crate::{Atom, Fate, Grounder, HIDDEN, Line, Top};
use stable::{Head, Rule};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet};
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
    /// A sum comes to something else than this, in a rule whose head its items may depend on.
    Differs(usize, i64),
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
    /// The atoms that say that the total is something else.
    others: HashMap<i64, usize>,
    /// Some rule needs it for an atom that its items may depend on.
    pub is_recursive: bool,
}

impl Sum {
    /// Drops the hidden atoms from this one on, whose rules are gone.
    pub fn forget(&mut self, first: usize) {
        self.atoms.retain(|_, it| *it < first);
        self.others.retain(|_, it| *it < first);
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

/// A sum that has to come to at least this, or must not.
type Side = (usize, i64, bool);

/// A hidden atom that is true if one of these sides holds, and whose rules read some items in the answer that may depend
/// on this atom.
pub struct Asked {
    head: usize,
    sides: Vec<Side>,
    /// What the items stand for.
    atoms: Vec<usize>,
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
        let row = if hidden == Hidden::Not(usize::MAX) { 0 } else { self.kinds.len() as u32 };
        if row > 0 {
            self.kinds.push(hidden);
        }
        self.atoms.push(Atom {
            pred: HIDDEN as u32,
            row,
            is_possible: true,
            is_fact: false,
            is_old: true,
            is_external: false,
        });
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
            let wish = self.wish(total, plans, binding);
            self.wishes.push(wish);
            seen.insert(key, (0, self.wishes.len() - 1));
            return Ok((0, self.wishes.len() - 1));
        }
        // Each tuple counts once, whichever of its conditions hold.
        let mut places: HashMap<Vec<u32>, usize> = HashMap::new();
        let mut items: Vec<(Item, bool)> = Vec::new();
        for i in 0..total.members.len() {
            let member = &total.members[i];
            let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, binding.to_vec());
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
                    Fold::Min | Fold::Max | Fold::Sum | Fold::SumPlus if tuple.is_empty() => {
                        self.values.note(crate::values::UNDEFINED, format!("{}: info: empty tuple ignored\n", member.place.text()));
                        continue;
                    }
                    Fold::Min | Fold::Max => 1,
                    _ => match tuple.first().and_then(|it| self.values.number(*it)) {
                        Some(it) if it > 0 || it < 0 && total.fold == Fold::Sum => it,
                        Some(0) => continue,
                        _ => {
                            let mut text = String::new();
                            for (i, it) in tuple.iter().enumerate() {
                                text.push_str(if i == 0 { "" } else { "," });
                                self.values.show(*it, &mut text);
                            }
                            self.values.note(crate::values::UNDEFINED, format!("{}: info: tuple ignored:\n  {text}\n", member.place.text()));
                            continue;
                        }
                    },
                };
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

    /// What is left of a member's condition for each binding, with its tuple but for the first term. Or only for the first.
    fn instances(&mut self, member: &Counted, plan: &Plan, binding: &[u32], is_first: bool) -> Vec<(Body, Vec<u32>)> {
        let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, binding.to_vec());
        join.is_first = is_first;
        join.run(&plan.steps);
        let found = join.found;
        let mut out = Vec::new();
        for local in found.chunks(binding.len().max(1)) {
            if let Some(cond) = self.body(&member.conds, local) {
                if let Some(tuple) = self.tuple(&member.tuple[1..], local) {
                    out.push((cond, tuple));
                }
            }
        }
        out
    }

    fn wish(&mut self, total: &Total, plans: &[Plan], binding: &[u32]) -> Wish {
        // The instances of the condition, and those with the literal too, each with the values of its variables.
        let is_asked = |member: &Counted| matches!(member.tuple.first(), Some(Expr::Const(it)) if self.values.number(*it) == Some(1));
        let asked: Vec<bool> = total.members.iter().map(is_asked).collect();
        let mut found: Vec<Vec<(Body, Vec<u32>)>> = Vec::new();
        found.resize_with(asked.len(), Vec::new);
        for i in (0..asked.len()).filter(|it| !asked[*it]) {
            found[i] = self.instances(&total.members[i], &plans[i], binding, false);
        }
        let is_met = found.iter().any(|it| !it.is_empty());
        for i in (0..asked.len()).filter(|it| asked[*it]) {
            // Without an instance where the literal holds too, one that surely holds is enough.
            if !is_met && self.instances(&total.members[i], &plans[i], binding, true).iter().any(|it| it.0.0.is_empty() && it.0.1.is_empty()) {
                return None;
            }
            found[i] = self.instances(&total.members[i], &plans[i], binding, false);
        }
        let mut places: HashMap<Vec<u32>, usize> = HashMap::new();
        let mut groups: Vec<(Vec<Body>, Vec<Body>)> = Vec::new();
        for (i, all) in found.into_iter().enumerate() {
            for (cond, tuple) in all {
                let place = *places.entry(tuple).or_insert(groups.len());
                if place == groups.len() {
                    groups.push((Vec::new(), Vec::new()));
                }
                let list = if asked[i] { &mut groups[place].0 } else { &mut groups[place].1 };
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
                    return None;
                }
                if is_settled && left.len() == 1 {
                    let (mut pos, mut neg) = left.remove(0);
                    body.0.append(&mut pos);
                    body.1.append(&mut neg);
                    continue;
                }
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
                sums.push((sum, least));
            }
        }
        Some((body, sums))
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
        let hash = sum_hash(fold, &items);
        if let Some(bucket) = self.sum_ids.get(&hash) {
            for &id in bucket.iter() {
                if self.sums[id].fold == fold && self.sums[id].items == items {
                    return id;
                }
            }
        }
        let id = self.sums.len();
        self.sum_ids.entry(hash).or_default().push(id);
        let (mut low, mut high) = (vec![0i64], vec![0i64]);
        for i in 0..items.len() {
            low.push(low[i].saturating_add(items[i].weight.min(0)));
            high.push(high[i].saturating_add(items[i].weight.max(0)));
        }
        self.sums.push(Sum {
            fold,
            items,
            low,
            high,
            signs: Vec::new(),
            atoms: HashMap::new(),
            others: HashMap::new(),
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
        // What may depend on the head, and makes the total smaller.
        let current = if mode == Mode::Recursive { self.current(sum, -1) } else { Vec::new() };
        if !is_true && !current.is_empty() {
            // Then `not` isn't enough, so this asks how large the total is with all numbers turned around.
            let sum = self.turned(sum);
            return self.threshold((-settled, sum), 1 - least, true, mode, body);
        }
        let mut left = Vec::new();
        let mut own: Body = (Vec::new(), Vec::new());
        let can_hold = self.require(sum, count, least - settled, is_true, &mut own, &mut left);
        if mode != Mode::Plain {
            self.sums[sum].is_recursive = true;
        }
        if let (false, Some(head)) = (current.is_empty(), own.0.first()) {
            self.asked.push(Asked { head: *head, sides: vec![(sum, least - settled, true)], atoms: current });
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
                } else if !is_true && self.atoms[item].pred() != HIDDEN && self.tables[self.atoms[item].pred()].is_current {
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
        for (i, (rel, expr)) in given.guards.iter().enumerate() {
            let is_split = mode == Mode::Recursive && given.split.get(i) == Some(&true);
            let value = match eval(expr, binding, &mut self.values) {
                Some(it) => it,
                None => return Ok(false),
            };
            let is_max = given.fold == Fold::Max;
            let can_hold = match self.values.number(value) {
                _ if is_split && (is_max || given.fold == Fold::Min) => self.misses(total.1, value, body),
                Some(it) if is_split => self.differs(total, it, body),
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

    /// The atoms of items that may depend on the head whose rule is written now, if their number has this sign.
    fn current(&mut self, sum: usize, sign: i64) -> Vec<usize> {
        let is_current = |it: usize| {
            let pred = self.atoms[it].pred();
            pred < self.tables.len() && self.tables[pred].is_current
        };
        let mut is_any = false;
        for item in self.sums[sum].items.iter().filter(|it| it.weight * sign > 0) {
            is_any = is_any || item.conds.iter().any(|it| it.0.iter().any(|it| is_current(*it)));
        }
        if !is_any {
            return Vec::new();
        }
        if self.sums[sum].signs.is_empty() {
            self.write_items(sum);
        }
        let it = &self.sums[sum];
        it.items.iter().zip(it.signs.iter()).filter(|(item, sign_of)| item.weight * sign > 0 && sign_of.1).map(|it| it.1.0).collect()
    }

    /// The same sum with all numbers turned around.
    fn turned(&mut self, sum: usize) -> usize {
        let is_count = self.sums[sum].fold == 0;
        let mut items = self.sums[sum].items.clone();
        for item in items.iter_mut() {
            item.weight = -item.weight;
            let weight = self.values.add(Value::Num(item.weight));
            if is_count { item.tuple.insert(0, weight) } else { item.tuple[0] = weight }
        }
        self.sum(Fold::Sum, items)
    }

    /// Adds to the body that the total isn't this number, where its items may depend on the rule's head.
    fn differs(&mut self, (settled, sum): (i64, usize), value: i64, body: &mut Body) -> bool {
        let value = value - settled;
        let count = self.sums[sum].items.len();
        let (low, high) = (self.sums[sum].low[count], self.sums[sum].high[count]);
        if value < low || value > high || low == high {
            return value != low;
        }
        self.sums[sum].is_recursive = true;
        if let Some(it) = self.sums[sum].others.get(&value) {
            body.0.push(*it);
            return true;
        }
        let head = self.add_hidden(Hidden::Differs(sum, value));
        self.sums[sum].others.insert(value, head);
        body.0.push(head);
        let mut atoms = self.current(sum, 1);
        atoms.append(&mut self.current(sum, -1));
        let sides = vec![(sum, value + 1, true), (sum, value, false)];
        for (sum, least, is_true) in sides.iter() {
            let mut body = (Vec::new(), Vec::new());
            if self.threshold((0, *sum), *least, *is_true, Mode::Plain, &mut body) {
                self.rules.push(Rule { head: Head::Atom(head), pos: body.0, neg: body.1 });
            }
        }
        if !atoms.is_empty() {
            self.asked.push(Asked { head, sides, atoms });
        }
        true
    }

    /// The same for a `#min` or a `#max`. It holds if some item is better, or if none is as good. So each that is as good
    /// counts -1, and a better one makes up for all of these.
    fn misses(&mut self, which: usize, value: u32, body: &mut Body) -> bool {
        let it = &self.extremes[which];
        if self.is_better(it.is_max, it.settled, value) {
            return true;
        }
        let is_settled = it.settled == value;
        let (better, same): (Vec<_>, Vec<_>) = it.open.iter().filter(|it| !self.is_better(self.extremes[which].is_max, value, it.0)).cloned().partition(|it| it.0 != value);
        // If a settled item is as good, then only a better one helps.
        let count = if is_settled { 1 } else { same.len() as i64 };
        let mut items = Vec::new();
        for (weight, all) in [(count.max(1), better), (-1, same)] {
            if weight < 0 && is_settled {
                continue;
            }
            for (_, mut item) in all {
                item.tuple.insert(0, self.values.add(Value::Num(weight)));
                item.weight = weight;
                items.push(item);
            }
        }
        items.sort_by(|a, b| (a.weight.abs(), a.weight, &a.tuple).cmp(&(b.weight.abs(), b.weight, &b.tuple)));
        let sum = self.sum(Fold::Sum, items);
        self.threshold((0, sum), if is_settled { 1 } else { 0 }, true, Mode::Recursive, body)
    }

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
        literals(body, names, &|it| self.kind_of(it))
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

/// Hashes `(fold, items)` so `sum_ids` can deduplicate sums without cloning every `Vec<Item>`.
fn sum_hash(fold: u8, items: &[Item]) -> u64 {
    let mut sum: u64 = 0x51_7C_C1_B7 ^ (fold as u64);
    let mix = |s: u64, v: u64| (s.rotate_left(23) ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    sum = mix(sum, items.len() as u64);
    for item in items.iter() {
        sum = mix(sum, item.weight as u64);
        sum = mix(sum, item.tuple.len() as u64);
        for &t in item.tuple.iter() {
            sum = mix(sum, t as u64);
        }
        sum = mix(sum, item.conds.len() as u64);
        for (pos, neg) in item.conds.iter() {
            sum = mix(sum, pos.len() as u64);
            for &p in pos.iter() {
                sum = mix(sum, p as u64);
            }
            sum = mix(sum, neg.len() as u64);
            for &n in neg.iter() {
                sum = mix(sum, n as u64);
            }
        }
    }
    sum ^ (sum >> 32)
}

/// What each of these asks for besides the condition, without those that ask for all that a shorter one does.
fn besides(cond: &Body, met: &[Body]) -> Vec<Body> {
    let mut seen: std::collections::HashSet<Body> = std::collections::HashSet::new();
    let mut all: Vec<Body> = Vec::new();
    for (pos, neg) in met.iter() {
        let left = (
            pos.iter().copied().filter(|it| !cond.0.contains(it)).collect(),
            neg.iter().copied().filter(|it| !cond.1.contains(it)).collect(),
        );
        if seen.insert(left.clone()) {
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
