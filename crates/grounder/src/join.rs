//! Finds the bindings of a rule's variables that meet its conditions.

use crate::Atom;
use crate::compile::{Cond, Expr, Pattern, Spot};
use crate::values::{Value, Values};
use std::cmp::Ordering;
use tables::{Ids, hash};
use text::{Op, Place, Rel};

pub const UNBOUND: u32 = u32::MAX;

const NONE: u32 = u32::MAX;

/// The atoms of a predicate. Each has a row for its arguments.
pub struct Table {
    arity: usize,
    /// Its component has been grounded, so no more atoms will come.
    pub settled: bool,
    /// Its component is being grounded, so its atoms may depend on a rule that is written now.
    pub is_current: bool,
    rows: Vec<u32>,
    /// The atom of each row.
    atoms: Vec<u32>,
    ids: Ids,
    /// The rows of the atoms that some rule may derive, in the order that they were found.
    list: Vec<u32>,
    indexes: Vec<Index>,
    /// The first `old` of the list were there before the last round, and those up to `now` came in it.
    pub old: usize,
    pub now: usize,
}

/// The places in the list of the atoms that have the same values at `places`.
struct Index {
    places: Vec<usize>,
    /// Finds a group of such atoms.
    ids: Ids,
    /// The last atom of each group.
    last: Vec<u32>,
    /// For each atom, the one before it in its group.
    before: Vec<u32>,
}

impl Table {
    pub fn new(arity: usize) -> Table {
        Table {
            arity,
            settled: false,
            is_current: false,
            rows: Vec::new(),
            atoms: Vec::new(),
            ids: Ids::new(),
            list: Vec::new(),
            indexes: Vec::new(),
            old: 0,
            now: 0,
        }
    }

    pub fn row(&self, row: u32) -> &[u32] {
        &self.rows[row as usize * self.arity..(row as usize + 1) * self.arity]
    }

    /// The arguments of an atom in the list.
    fn args(&self, at: usize) -> &[u32] {
        self.row(self.list[at])
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    /// An atom in the list.
    pub fn atom(&self, at: usize) -> usize {
        self.atoms[self.list[at] as usize] as usize
    }

    pub fn atoms(&self) -> impl Iterator<Item = usize> {
        self.list.iter().map(|it| self.atoms[*it as usize] as usize)
    }

    /// All that have a row.
    pub fn known(&self) -> impl Iterator<Item = usize> {
        self.atoms.iter().map(|it| *it as usize)
    }

    pub fn find(&self, args: &[u32]) -> Option<usize> {
        self.ids.find(hash(0, args.iter().copied()), |it| self.row(it) == args).map(|it| self.atoms[it as usize] as usize)
    }

    /// Gives a row to an atom that has none yet.
    pub fn add(&mut self, args: &[u32], atom: usize) -> u32 {
        let row = self.atoms.len() as u32;
        self.atoms.push(atom as u32);
        self.rows.extend_from_slice(args);
        let (rows, arity) = (&self.rows, self.arity);
        self.ids.add(hash(0, args.iter().copied()), row, |it| {
            hash(0, rows[it as usize * arity..(it as usize + 1) * arity].iter().copied())
        });
        row
    }

    pub fn derive(&mut self, row: u32) {
        self.list.push(row);
    }

    fn index_on(&mut self, places: &[usize]) -> usize {
        for i in 0..self.indexes.len() {
            if self.indexes[i].places == places {
                return i;
            }
        }
        self.indexes.push(Index { places: places.to_vec(), ids: Ids::new(), last: Vec::new(), before: Vec::new() });
        self.indexes.len() - 1
    }

    pub fn update_indexes(&mut self) {
        let (rows, list, arity) = (&self.rows, &self.list, self.arity);
        for index in self.indexes.iter_mut() {
            let Index { places, ids, last, before } = index;
            let value = |at: u32, place: usize| rows[list[at as usize] as usize * arity + place];
            let hash_of = |at: u32| hash(0, places.iter().map(|it| value(at, *it)));
            while before.len() < list.len() {
                let at = before.len() as u32;
                let hash = hash_of(at);
                match ids.find(hash, |it| places.iter().all(|place| value(last[it as usize], *place) == value(at, *place))) {
                    Some(it) => {
                        before.push(last[it as usize]);
                        last[it as usize] = at;
                    }
                    None => {
                        let group = last.len() as u32;
                        last.push(at);
                        before.push(NONE);
                        ids.add(hash, group, |it| hash_of(last[it as usize]));
                    }
                }
            }
        }
    }

    /// The last atom with this key at the index's places.
    fn last(&self, index: &Index, key: &[u32]) -> u32 {
        let is_it = |it: u32| {
            let args = self.args(index.last[it as usize] as usize);
            index.places.iter().zip(key).all(|(place, value)| args[*place] == *value)
        };
        index.ids.find(hash(0, key.iter().copied()), is_it).map_or(NONE, |it| index.last[it as usize])
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    Old,
    New,
    All,
}

pub enum Step {
    Scan {
        pred: usize,
        args: Vec<Expr>,
        index: Option<usize>,
        places: Vec<usize>,
        part: Part,
    },
    Test(Expr, Rel, Expr),
    /// Matches the first with the value of the second.
    Assign(Expr, Expr),
    Range(Expr, Expr, Expr),
    /// Fast O(1) check that an already-bound expression is a number in `low..=high`.
    InRange(Expr, Expr, Expr),
    /// Pushed-down negative literal check: fails if the atom is already a fact.
    NotFact(Pattern),
    /// Pushed-down `not not` check for a settled predicate: fails if the atom cannot be possible.
    NotAbsent(Pattern),
    Call(Expr, String, Vec<Expr>, Place),
}

pub struct Plan {
    pub steps: Vec<Step>,
}

fn is_bound(expr: &Expr, bound: &[bool]) -> bool {
    match expr {
        Expr::Const(_) => true,
        Expr::Var(it) => bound[*it],
        Expr::Fun(_, all) => all.iter().all(|it| is_bound(it, bound)),
        Expr::Bin(_, a, b, _) => is_bound(a, bound) && is_bound(b, bound),
        Expr::Neg(a, _) | Expr::Not(a, _) | Expr::Abs(a, _) => is_bound(a, bound),
    }
}

/// Whether matching this with a value binds each of its variables.
fn can_match(expr: &Expr, bound: &[bool]) -> bool {
    match expr {
        Expr::Const(_) | Expr::Var(_) => true,
        Expr::Fun(_, all) => all.iter().all(|it| can_match(it, bound)),
        _ => is_bound(expr, bound),
    }
}

fn bind(expr: &Expr, bound: &mut [bool]) {
    match expr {
        Expr::Const(_) => {}
        Expr::Var(it) => bound[*it] = true,
        Expr::Fun(_, all) => {
            for it in all.iter() {
                bind(it, bound);
            }
        }
        Expr::Bin(_, a, b, _) => {
            bind(a, bound);
            bind(b, bound);
        }
        Expr::Neg(a, _) | Expr::Not(a, _) | Expr::Abs(a, _) => bind(a, bound),
    }
}

/// Whether it is a number that can be divided by.
fn is_factor(expr: &Expr, values: &Values) -> bool {
    match expr {
        Expr::Const(it) => match values.number(*it) {
            Some(it) => it != 0,
            None => false,
        },
        _ => false,
    }
}

/// Turns `value = expr` into `variable = ..`, if the expression is linear in its one unbound variable.
fn solve(value: &Expr, expr: &Expr, bound: &[bool], values: &Values) -> Option<(Expr, Expr)> {
    let (mut value, mut expr) = (value.clone(), expr.clone());
    loop {
        match expr {
            Expr::Var(_) => return Some((expr, value)),
            Expr::Neg(a, _) => {
                value = Expr::Neg(Box::new(value), None);
                expr = *a;
            }
            Expr::Bin(Op::Add, a, b, _) => {
                if is_bound(&b, bound) {
                    value = Expr::Bin(Op::Sub, Box::new(value), b, None);
                    expr = *a;
                } else if is_bound(&a, bound) {
                    value = Expr::Bin(Op::Sub, Box::new(value), a, None);
                    expr = *b;
                } else {
                    return None;
                }
            }
            Expr::Bin(Op::Sub, a, b, _) => {
                if is_bound(&b, bound) {
                    value = Expr::Bin(Op::Add, Box::new(value), b, None);
                    expr = *a;
                } else if is_bound(&a, bound) {
                    value = Expr::Bin(Op::Sub, a, Box::new(value), None);
                    expr = *b;
                } else {
                    return None;
                }
            }
            Expr::Bin(Op::Mul, a, b, _) => {
                // The original equation is tested too, so a remainder is caught there.
                if is_factor(&b, values) {
                    value = Expr::Bin(Op::Div, Box::new(value), b, None);
                    expr = *a;
                } else if is_factor(&a, values) {
                    value = Expr::Bin(Op::Div, Box::new(value), a, None);
                    expr = *b;
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
}

/// Orders the conditions so that each can use what those before it bind. `bound` starts with what is bound already,
/// and ends with all that is. `parts` has a part of the table for each positive atom, in order.
pub fn plan(conds: &[Cond], parts: &[Part], bound: &mut [bool], tables: &mut [Table], values: &Values) -> Plan {
    let mut left: Vec<usize> = (0..conds.len()).collect();
    plan_left(conds, &mut left, parts, bound, tables, values)
}

fn is_pure_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Const(_) | Expr::Var(_) => true,
        Expr::Fun(_, all) => all.iter().all(is_pure_expr),
        _ => false,
    }
}

/// As `plan` does, for the conditions at the places in `left`. It leaves there those that need another variable.
pub fn plan_left(
    conds: &[Cond],
    left: &mut Vec<usize>,
    parts: &[Part],
    bound: &mut [bool],
    tables: &mut [Table],
    values: &Values,
) -> Plan {
    let mut steps = Vec::new();
    let mut part_of = Vec::new();
    let mut count = 0;
    for i in 0..conds.len() {
        let mut part = Part::All;
        if let Cond::Pos(_) = &conds[i] {
            if count < parts.len() {
                part = parts[count];
            }
            count += 1;
        }
        part_of.push(part);
    }
    left.retain(|it| match &conds[*it] {
        Cond::Neg(nots, atom) => {
            (*nots == 1 || tables[atom.pred].settled) && atom.args.iter().all(is_pure_expr)
        }
        _ => true,
    });

    loop {
        // What costs nothing goes first.
        let mut done = Vec::new();
        for &i in left.iter() {
            let mut found = true;
            match &conds[i] {
                Cond::Compare(a, rel, b) => {
                    if is_bound(a, bound) && is_bound(b, bound) {
                        steps.push(Step::Test(a.clone(), *rel, b.clone()));
                    } else if *rel != Rel::Eq {
                        found = false;
                    } else if is_bound(b, bound) && can_match(a, bound) {
                        steps.push(Step::Assign(a.clone(), b.clone()));
                        bind(a, bound);
                    } else if is_bound(a, bound) && can_match(b, bound) {
                        steps.push(Step::Assign(b.clone(), a.clone()));
                        bind(b, bound);
                    } else {
                        let solved = if is_bound(b, bound) {
                            solve(b, a, bound, values)
                        } else if is_bound(a, bound) {
                            solve(a, b, bound, values)
                        } else {
                            None
                        };
                        match solved {
                            Some((var, value)) => {
                                bind(&var, bound);
                                steps.push(Step::Assign(var, value));
                                steps.push(Step::Test(a.clone(), *rel, b.clone()));
                            }
                            None => found = false,
                        }
                    }
                }
                Cond::Range(a, low, high) => {
                    if is_bound(low, bound) && is_bound(high, bound) && is_bound(a, bound) {
                        steps.push(Step::InRange(a.clone(), low.clone(), high.clone()));
                    } else {
                        found = false;
                    }
                }
                Cond::Neg(1, atom) => {
                    if atom.args.iter().all(|it| is_bound(it, bound)) {
                        steps.push(Step::NotFact(atom.clone()));
                    } else {
                        found = false;
                    }
                }
                Cond::Neg(_, atom) => {
                    if tables[atom.pred].settled && atom.args.iter().all(|it| is_bound(it, bound)) {
                        steps.push(Step::NotAbsent(atom.clone()));
                    } else {
                        found = false;
                    }
                }
                _ => found = false,
            }
            if found {
                done.push(i);
            }
        }
        if !done.is_empty() {
            left.retain(|it| !done.contains(it));
            continue;
        }

        // Then the scan that should find least, or an interval.
        let mut best: Option<(usize, usize)> = None;
        for &i in left.iter() {
            let cost = match &conds[i] {
                Cond::Pos(atom) => {
                    if !atom.args.iter().all(|it| can_match(it, bound)) {
                        continue;
                    }
                    let table = &tables[atom.pred];
                    let size = match part_of[i] {
                        Part::New => table.now - table.old,
                        Part::Old => table.old,
                        Part::All => table.now,
                    };
                    let known = atom.args.iter().filter(|it| is_bound(it, bound)).count();
                    if part_of[i] == Part::New {
                        // Each round has little that is new, so all else follows from it.
                        size / 16
                    } else if known == atom.args.len() {
                        0
                    } else {
                        (size >> (3 * known).min(30)) + 1
                    }
                }
                Cond::Range(a, low, high) => {
                    if !is_bound(low, bound) || !is_bound(high, bound) || !can_match(a, bound) {
                        continue;
                    }
                    match (low, high) {
                        (Expr::Const(lo), Expr::Const(hi)) => match (values.number(*lo), values.number(*hi)) {
                            (Some(lo), Some(hi)) if hi >= lo => hi.saturating_sub(lo).saturating_add(1).min(usize::MAX as i64) as usize,
                            (Some(_), Some(_)) => 0,
                            _ => 1024,
                        },
                        _ => 1024,
                    }
                }
                Cond::Call(a, _, args, _) => {
                    if !args.iter().all(|it| is_bound(it, bound)) || !can_match(a, bound) {
                        continue;
                    }
                    64
                }
                _ => continue,
            };
            let is_better = match best {
                Some((_, least)) => cost < least,
                None => true,
            };
            if is_better {
                best = Some((i, cost));
            }
        }
        let i = match best {
            Some((i, _)) => i,
            None => break,
        };
        left.retain(|it| *it != i);
        match &conds[i] {
            Cond::Pos(atom) => {
                let places: Vec<usize> = (0..atom.args.len()).filter(|it| is_bound(&atom.args[*it], bound)).collect();
                let index = if places.is_empty() { None } else { Some(tables[atom.pred].index_on(&places)) };
                steps.push(Step::Scan {
                    pred: atom.pred,
                    args: atom.args.clone(),
                    index,
                    places,
                    part: part_of[i],
                });
                for it in atom.args.iter() {
                    bind(it, bound);
                }
            }
            Cond::Range(a, low, high) => {
                steps.push(Step::Range(a.clone(), low.clone(), high.clone()));
                bind(a, bound);
            }
            Cond::Call(a, name, args, at) => {
                steps.push(Step::Call(a.clone(), name.clone(), args.clone(), at.clone()));
                bind(a, bound);
            }
            _ => {}
        }
    }
    Plan { steps }
}

/// The names of variables that nothing binds.
pub fn unsafe_vars(vars: &[String], used: &[bool], bound: &[bool]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for i in 0..vars.len() {
        if used[i] && !bound[i] && !vars[i].starts_with("computed ") {
            out.push(vars[i].trim().to_string());
        }
    }
    if out.is_empty() && (0..vars.len()).any(|i| used[i] && !bound[i]) {
        out.push("an expression".to_string());
    }
    out
}

pub fn mark_vars(expr: &Expr, used: &mut [bool]) {
    bind(expr, used);
}

pub fn mark_pattern(atom: &Pattern, used: &mut [bool]) {
    for it in atom.args.iter() {
        bind(it, used);
    }
}

pub fn mark_cond(cond: &Cond, used: &mut [bool]) {
    match cond {
        Cond::Pos(atom) | Cond::Neg(_, atom) => mark_pattern(atom, used),
        Cond::Compare(a, _, b) => {
            bind(a, used);
            bind(b, used);
        }
        Cond::Range(a, b, c) => {
            bind(a, used);
            bind(b, used);
            bind(c, used);
        }
        Cond::Call(a, _, args, _) => {
            bind(a, used);
            args.iter().for_each(|it| bind(it, used));
        }
    }
}

/// As a 32-bit `int`, which wraps.
fn wrap(value: i64) -> i64 {
    value as i32 as i64
}

fn power(base: i64, exponent: i64) -> Option<i64> {
    if exponent < 0 {
        return match base {
            0 => None,
            1 => Some(1),
            -1 => Some(if exponent % 2 == 0 { 1 } else { -1 }),
            _ => Some(0),
        };
    }
    let (mut result, mut square, mut left) = (1i64, wrap(base), exponent);
    while left > 0 {
        if left % 2 == 1 {
            result = wrap(result.wrapping_mul(square));
        }
        square = wrap(square.wrapping_mul(square));
        left /= 2;
    }
    Some(result)
}

fn compute(op: Op, a: i64, b: i64) -> Option<i64> {
    Some(wrap(match op {
        Op::Add => a.wrapping_add(b),
        Op::Sub => a.wrapping_sub(b),
        Op::Mul => a.wrapping_mul(b),
        Op::Div => {
            if b == 0 {
                return None;
            }
            a.wrapping_div(b)
        }
        Op::Mod => {
            if b == 0 {
                return None;
            }
            a.wrapping_rem(b)
        }
        Op::Pow => power(a, b)?,
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
    }))
}

/// `None` if it isn't defined, such as `a + 1` or `1 / 0`.
pub fn eval(expr: &Expr, binding: &[u32], values: &mut Values) -> Option<u32> {
    match expr {
        Expr::Const(it) => Some(*it),
        Expr::Var(it) => Some(binding[*it]),
        Expr::Fun(name, all) => {
            let start = values.start();
            for it in all.iter() {
                match eval(it, binding, values) {
                    Some(it) => values.push(it),
                    None => {
                        values.drop_from(start);
                        return None;
                    }
                }
            }
            Some(values.finish(*name, start))
        }
        Expr::Neg(a, at) => {
            let of = eval(a, binding, values)?;
            let found = values.negated(of);
            told(found, at, values)
        }
        _ => {
            let number = eval_number(expr, binding, values)?;
            Some(values.add(Value::Num(number)))
        }
    }
}

/// Notes that something isn't defined, if that is so, once for each place in the program.
fn told<T>(found: Option<T>, at: &Spot, values: &mut Values) -> Option<T> {
    if let (None, Some(it)) = (&found, at) {
        values.note_undefined(it);
    }
    found
}

/// A number that an operation at this place needs.
fn operand(expr: &Expr, at: &Spot, binding: &[u32], values: &mut Values) -> Option<i64> {
    let found = eval_number(expr, binding, values);
    // Otherwise, a message about what is inside is there already.
    if matches!(expr, Expr::Const(_) | Expr::Var(_) | Expr::Fun(_, _)) { told(found, at, values) } else { found }
}

fn eval_number(expr: &Expr, binding: &[u32], values: &mut Values) -> Option<i64> {
    match expr {
        Expr::Const(it) => values.number(*it),
        Expr::Var(it) => values.number(binding[*it]),
        Expr::Fun(_, _) => None,
        Expr::Bin(op, a, b, at) => {
            let a = operand(a, at, binding, values)?;
            let b = operand(b, at, binding, values)?;
            told(compute(*op, a, b), at, values)
        }
        Expr::Neg(a, at) => Some(wrap(operand(a, at, binding, values)?.wrapping_neg())),
        Expr::Not(a, at) => Some(!operand(a, at, binding, values)?),
        Expr::Abs(a, at) => Some(wrap(operand(a, at, binding, values)?.wrapping_abs())),
    }
}

pub fn compares(order: Ordering, rel: Rel) -> bool {
    match rel {
        Rel::Eq => order == Ordering::Equal,
        Rel::Ne => order != Ordering::Equal,
        Rel::Lt => order == Ordering::Less,
        Rel::Le => order != Ordering::Greater,
        Rel::Gt => order == Ordering::Greater,
        Rel::Ge => order != Ordering::Less,
    }
}

pub struct Join<'a> {
    pub tables: &'a [Table],
    pub atoms: &'a [Atom],
    pub values: &'a mut Values,
    pub binding: Vec<u32>,
    /// The variables that were bound, in order.
    trail: Vec<usize>,
    /// Each binding that was found, one after the other.
    pub found: Vec<u32>,
    /// Atoms that have yet to be visited, for all scans that go on.
    waiting: Vec<u32>,
    /// Stop with the first binding.
    pub is_first: bool,
}

impl<'a> Join<'a> {
    pub fn new(tables: &'a [Table], atoms: &'a [Atom], values: &'a mut Values, binding: Vec<u32>) -> Join<'a> {
        Join {
            tables,
            atoms,
            values,
            binding,
            trail: Vec::new(),
            found: Vec::new(),
            waiting: Vec::new(),
            is_first: false,
        }
    }

    fn undo(&mut self, to: usize) {
        while self.trail.len() > to {
            if let Some(it) = self.trail.pop() {
                self.binding[it] = UNBOUND;
            }
        }
    }

    fn matches(&mut self, expr: &Expr, value: u32) -> bool {
        match expr {
            Expr::Const(it) => *it == value,
            Expr::Var(it) => {
                if self.binding[*it] == UNBOUND {
                    self.binding[*it] = value;
                    self.trail.push(*it);
                    return true;
                }
                self.binding[*it] == value
            }
            Expr::Fun(name, all) => {
                let start = match self.values.arguments_of(value, *name, all.len()) {
                    Some(it) => it,
                    None => return false,
                };
                for i in 0..all.len() {
                    if !self.matches(&all[i], self.values.argument(start + i)) {
                        return false;
                    }
                }
                true
            }
            _ => eval(expr, &self.binding, self.values) == Some(value),
        }
    }

    pub fn run(&mut self, steps: &[Step]) {
        if steps.is_empty() {
            self.found.extend_from_slice(&self.binding);
            return;
        }
        let rest = &steps[1..];
        let mark = self.trail.len();
        match &steps[0] {
            Step::Test(a, rel, b) => {
                let a = eval(a, &self.binding, self.values);
                let b = eval(b, &self.binding, self.values);
                if let (Some(a), Some(b)) = (a, b) {
                    if compares(self.values.compare(a, b), *rel) {
                        self.run(rest);
                    }
                }
            }
            Step::Assign(pattern, value) => {
                if let Some(value) = eval(value, &self.binding, self.values) {
                    if self.matches(pattern, value) {
                        self.run(rest);
                    }
                    self.undo(mark);
                }
            }
            Step::Range(pattern, low, high) => {
                let low = eval_number(low, &self.binding, self.values);
                let high = eval_number(high, &self.binding, self.values);
                if let (Some(low), Some(high)) = (low, high) {
                    let mut at = low;
                    while at <= high && !self.is_done() {
                        let value = self.values.add(Value::Num(at));
                        if self.matches(pattern, value) {
                            self.run(rest);
                        }
                        self.undo(mark);
                        if at == high {
                            break;
                        }
                        at += 1;
                    }
                }
            }
            Step::InRange(expr, low, high) => {
                if let (Some(val), Some(low), Some(high)) = (
                    eval_number(expr, &self.binding, self.values),
                    eval_number(low, &self.binding, self.values),
                    eval_number(high, &self.binding, self.values),
                ) {
                    if low <= val && val <= high {
                        self.run(rest);
                    }
                }
            }
            Step::NotFact(atom) => {
                let mut args = Vec::with_capacity(atom.args.len());
                for it in atom.args.iter() {
                    match eval(it, &self.binding, self.values) {
                        Some(v) => args.push(v),
                        None => return,
                    }
                }
                if !self.tables[atom.pred].find(&args).is_some_and(|id| self.atoms[id].is_fact) {
                    self.run(rest);
                }
            }
            Step::NotAbsent(atom) => {
                let mut args = Vec::with_capacity(atom.args.len());
                for it in atom.args.iter() {
                    match eval(it, &self.binding, self.values) {
                        Some(v) => args.push(v),
                        None => return,
                    }
                }
                if self.tables[atom.pred].find(&args).is_some_and(|id| self.atoms[id].is_possible) {
                    self.run(rest);
                }
            }
            Step::Call(pattern, name, args, at) => {
                let mut given = Vec::new();
                for it in args.iter() {
                    match eval(it, &self.binding, self.values) {
                        Some(it) => given.push(it),
                        None => return,
                    }
                }
                for value in self.values.call(name, &given, at) {
                    if self.matches(pattern, value) {
                        self.run(rest);
                    }
                    self.undo(mark);
                }
            }
            Step::Scan {
                pred,
                args,
                index,
                places,
                part,
            } => {
                let tables = self.tables;
                let table = &tables[*pred];
                let (from, to) = match part {
                    Part::Old => (0, table.old),
                    Part::New => (table.old, table.now),
                    Part::All => (0, table.now),
                };
                let index = match index {
                    Some(it) => &table.indexes[*it],
                    None => {
                        for at in from..to {
                            self.visit(args, table.args(at), rest);
                            self.undo(mark);
                            if self.is_done() {
                                return;
                            }
                        }
                        return;
                    }
                };
                let start = self.values.start();
                for place in places.iter() {
                    match eval(&args[*place], &self.binding, self.values) {
                        Some(it) => self.values.push(it),
                        None => {
                            self.values.drop_from(start);
                            return;
                        }
                    }
                }
                let mut at = table.last(index, self.values.since(start));
                self.values.drop_from(start);
                // The last come first, so this turns them round.
                let start = self.waiting.len();
                while at != NONE && at as usize >= from {
                    if (at as usize) < to {
                        self.waiting.push(at);
                    }
                    at = index.before[at as usize];
                }
                while self.waiting.len() > start && !self.is_done() {
                    if let Some(at) = self.waiting.pop() {
                        self.visit(args, table.args(at as usize), rest);
                        self.undo(mark);
                    }
                }
            }
        }
    }

    fn is_done(&self) -> bool {
        self.is_first && !self.found.is_empty()
    }

    fn visit(&mut self, args: &[Expr], values: &[u32], rest: &[Step]) {
        for i in 0..args.len() {
            if !self.matches(&args[i], values[i]) {
                return;
            }
        }
        self.run(rest);
    }
}
