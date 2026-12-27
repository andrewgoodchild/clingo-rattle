//! Finds the bindings of a rule's variables that meet its conditions.

use crate::compile::{Cond, Expr, Pattern};
use crate::values::{Value, Values};
use std::cmp::Ordering;
use std::collections::HashMap;
use text::{Op, Rel};

pub const UNBOUND: u32 = u32::MAX;

/// The atoms of a predicate that some rule may derive, in the order that they were found.
pub struct Table {
    /// Its component has been grounded, so no more atoms will come.
    pub settled: bool,
    /// Its component is being grounded, so its atoms may depend on a rule that is written now.
    pub is_current: bool,
    pub list: Vec<usize>,
    pub args: Vec<Vec<u32>>,
    pub ids: HashMap<Vec<u32>, usize>,
    indexes: Vec<Index>,
    /// `list[..old]` was there before the last round, and `list[old..now]` came in it.
    pub old: usize,
    pub now: usize,
}

/// The places in a table of the atoms that have these values at `places`.
struct Index {
    places: Vec<usize>,
    found: HashMap<Vec<u32>, Vec<u32>>,
    upto: usize,
}

impl Table {
    pub fn new() -> Table {
        Table {
            settled: false,
            is_current: false,
            list: Vec::new(),
            args: Vec::new(),
            ids: HashMap::new(),
            indexes: Vec::new(),
            old: 0,
            now: 0,
        }
    }

    fn index_on(&mut self, places: &[usize]) -> usize {
        for i in 0..self.indexes.len() {
            if self.indexes[i].places == places {
                return i;
            }
        }
        self.indexes.push(Index {
            places: places.to_vec(),
            found: HashMap::new(),
            upto: 0,
        });
        self.indexes.len() - 1
    }

    pub fn update_indexes(&mut self) {
        for index in self.indexes.iter_mut() {
            while index.upto < self.args.len() {
                let args = &self.args[index.upto];
                let key: Vec<u32> = index.places.iter().map(|it| args[*it]).collect();
                index.found.entry(key).or_insert_with(Vec::new).push(index.upto as u32);
                index.upto += 1;
            }
        }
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
}

pub struct Plan {
    pub steps: Vec<Step>,
}

fn is_bound(expr: &Expr, bound: &[bool]) -> bool {
    match expr {
        Expr::Const(_) => true,
        Expr::Var(it) => bound[*it],
        Expr::Fun(_, all) => all.iter().all(|it| is_bound(it, bound)),
        Expr::Bin(_, a, b) => is_bound(a, bound) && is_bound(b, bound),
        Expr::Neg(a) | Expr::Not(a) | Expr::Abs(a) => is_bound(a, bound),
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
        Expr::Bin(_, a, b) => {
            bind(a, bound);
            bind(b, bound);
        }
        Expr::Neg(a) | Expr::Not(a) | Expr::Abs(a) => bind(a, bound),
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
            Expr::Neg(a) => {
                value = Expr::Neg(Box::new(value));
                expr = *a;
            }
            Expr::Bin(Op::Add, a, b) => {
                if is_bound(&b, bound) {
                    value = Expr::Bin(Op::Sub, Box::new(value), b);
                    expr = *a;
                } else if is_bound(&a, bound) {
                    value = Expr::Bin(Op::Sub, Box::new(value), a);
                    expr = *b;
                } else {
                    return None;
                }
            }
            Expr::Bin(Op::Sub, a, b) => {
                if is_bound(&b, bound) {
                    value = Expr::Bin(Op::Add, Box::new(value), b);
                    expr = *a;
                } else if is_bound(&a, bound) {
                    value = Expr::Bin(Op::Sub, a, Box::new(value));
                    expr = *b;
                } else {
                    return None;
                }
            }
            Expr::Bin(Op::Mul, a, b) => {
                // The original equation is tested too, so a remainder is caught there.
                if is_factor(&b, values) {
                    value = Expr::Bin(Op::Div, Box::new(value), b);
                    expr = *a;
                } else if is_factor(&a, values) {
                    value = Expr::Bin(Op::Div, Box::new(value), a);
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
        Cond::Neg(_, _) => false,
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
                        steps.push(Step::Range(a.clone(), low.clone(), high.clone()));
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
                    16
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
    let (mut result, mut square, mut left) = (1, base, exponent);
    while left > 0 {
        if left % 2 == 1 {
            result = wrap(result * square);
        }
        square = wrap(square * square);
        left /= 2;
    }
    Some(result)
}

fn compute(op: Op, a: i64, b: i64) -> Option<i64> {
    Some(wrap(match op {
        Op::Add => a + b,
        Op::Sub => a - b,
        Op::Mul => a * b,
        Op::Div => {
            if b == 0 {
                return None;
            }
            a / b
        }
        Op::Mod => {
            if b == 0 {
                return None;
            }
            a % b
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
            let mut args = Vec::new();
            for it in all.iter() {
                args.push(eval(it, binding, values)?);
            }
            Some(values.add(Value::Fun(*name, args)))
        }
        Expr::Neg(a) => {
            let of = eval(a, binding, values)?;
            values.negated(of)
        }
        _ => {
            let number = eval_number(expr, binding, values)?;
            Some(values.add(Value::Num(number)))
        }
    }
}

fn eval_number(expr: &Expr, binding: &[u32], values: &mut Values) -> Option<i64> {
    match expr {
        Expr::Const(it) => values.number(*it),
        Expr::Var(it) => values.number(binding[*it]),
        Expr::Fun(_, _) => None,
        Expr::Bin(op, a, b) => {
            let a = eval_number(a, binding, values)?;
            let b = eval_number(b, binding, values)?;
            compute(*op, a, b)
        }
        Expr::Neg(a) => Some(wrap(-eval_number(a, binding, values)?)),
        Expr::Not(a) => Some(!eval_number(a, binding, values)?),
        Expr::Abs(a) => Some(wrap(eval_number(a, binding, values)?.abs())),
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
    pub values: &'a mut Values,
    pub binding: Vec<u32>,
    /// The variables that were bound, in order.
    trail: Vec<usize>,
    /// Each binding that was found, one after the other.
    pub found: Vec<u32>,
}

impl<'a> Join<'a> {
    pub fn new(tables: &'a [Table], values: &'a mut Values, binding: Vec<u32>) -> Join<'a> {
        Join {
            tables,
            values,
            binding,
            trail: Vec::new(),
            found: Vec::new(),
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
                let args = match self.values.get(value) {
                    Value::Fun(other, args) if other == name && args.len() == all.len() => args.clone(),
                    _ => return false,
                };
                for i in 0..all.len() {
                    if !self.matches(&all[i], args[i]) {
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
                    while at <= high {
                        let value = self.values.add(Value::Num(at));
                        if self.matches(pattern, value) {
                            self.run(rest);
                        }
                        self.undo(mark);
                        at += 1;
                    }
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
                            self.visit(args, &table.args[at], rest);
                            self.undo(mark);
                        }
                        return;
                    }
                };
                let mut key = Vec::new();
                for place in places.iter() {
                    match eval(&args[*place], &self.binding, self.values) {
                        Some(it) => key.push(it),
                        None => return,
                    }
                }
                if let Some(all) = index.found.get(&key) {
                    let start = all.partition_point(|it| (*it as usize) < from);
                    for at in all[start..].iter() {
                        if *at as usize >= to {
                            break;
                        }
                        self.visit(args, &table.args[*at as usize], rest);
                        self.undo(mark);
                    }
                }
            }
        }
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
