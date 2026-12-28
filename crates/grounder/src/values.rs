//! Ground terms, each stored once and named by a number.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use tables::{Ids, hash};
use text::{Place, Term};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Value<'a> {
    Inf,
    Num(i64),
    /// The name starts with `-` if the term is negated, here and in `Fun`. `()` is the constant without a name.
    Sym(u32),
    Str(u32),
    /// A tuple has the empty name.
    Fun(u32, &'a [u32]),
    Sup,
}

/// How a value is stored.
#[derive(Clone, Copy)]
enum Slot {
    Inf,
    Num(i64),
    Sym(u32),
    Str(u32),
    /// The name, where the arguments start, and how many there are.
    Fun(u32, u32, u32),
    Sup,
}

/// Runs a script's function, and gives the terms that it returns.
pub trait Caller {
    fn call(&mut self, name: &str, arguments: &[u32], at: &Place, values: &mut Values) -> Result<Vec<u32>, String>;
}

pub struct Values {
    all: Vec<Slot>,
    /// The arguments of all functions, one after the other.
    arguments: Vec<u32>,
    ids: Ids,
    /// The arguments of functions that are being computed.
    stack: Vec<u32>,
    names: Vec<String>,
    name_ids: HashMap<String, u32>,
    pub caller: Option<Box<dyn Caller>>,
    /// What went wrong in a script.
    pub error: Option<String>,
    /// Messages for the user, each with clingo's code for its kind.
    pub notes: Vec<(i32, String)>,
    noted: HashSet<String>,
}

/// Clingo's codes for messages.
pub const UNDEFINED: i32 = 0;
pub const ATOM_UNDEFINED: i32 = 2;
pub const FILE_INCLUDED: i32 = 3;
pub const OTHER: i32 = 6;

fn kind(value: &Value) -> u8 {
    match value {
        Value::Inf => 0,
        Value::Num(_) => 1,
        Value::Sym(_) => 2,
        Value::Str(_) => 3,
        Value::Fun(_, _) => 4,
        Value::Sup => 5,
    }
}

fn value_in<'a>(all: &'a [Slot], arguments: &'a [u32], id: u32) -> Value<'a> {
    match all[id as usize] {
        Slot::Inf => Value::Inf,
        Slot::Num(it) => Value::Num(it),
        Slot::Sym(it) => Value::Sym(it),
        Slot::Str(it) => Value::Str(it),
        Slot::Fun(name, start, size) => Value::Fun(name, &arguments[start as usize..(start + size) as usize]),
        Slot::Sup => Value::Sup,
    }
}

fn hash_of(value: Value) -> u64 {
    let kind = kind(&value) as u32;
    match value {
        Value::Inf | Value::Sup => hash(kind, [].into_iter()),
        Value::Num(it) => hash(kind, [it as u32, (it >> 32) as u32].into_iter()),
        Value::Sym(it) | Value::Str(it) => hash(kind, [it].into_iter()),
        Value::Fun(name, all) => hash(name ^ 0x5555_5555, all.iter().copied()),
    }
}

impl Values {
    pub fn new() -> Values {
        Values {
            all: Vec::new(),
            arguments: Vec::new(),
            ids: Ids::new(),
            stack: Vec::new(),
            names: Vec::new(),
            name_ids: HashMap::new(),
            caller: None,
            error: None,
            notes: Vec::new(),
            noted: HashSet::new(),
        }
    }

    pub fn note_undefined(&mut self, it: &(Place, String)) {
        // Rules are tried more than once, so each place is told of only once.
        let text = format!("{}: info: operation undefined:\n  {}\n", it.0.text(), it.1);
        self.note(UNDEFINED, text);
    }

    pub fn note(&mut self, code: i32, text: String) {
        if self.noted.insert(text.clone()) {
            self.notes.push((code, text));
        }
    }

    /// From now on, places count as new again.
    pub fn forget_notes(&mut self) {
        self.noted.clear();
    }

    pub fn call(&mut self, name: &str, arguments: &[u32], at: &Place) -> Vec<u32> {
        if self.error.is_some() {
            return Vec::new();
        }
        let mut caller = match self.caller.take() {
            Some(it) => it,
            None => {
                self.note_undefined(&(at.clone(), format!("function '{name}' not found")));
                return Vec::new();
            }
        };
        let found = caller.call(name, arguments, at, self);
        self.caller = Some(caller);
        found.unwrap_or_else(|error| {
            self.error = Some(error);
            Vec::new()
        })
    }

    pub fn len(&self) -> usize {
        self.all.len()
    }

    pub fn name_of(&self, id: u32) -> &str {
        &self.names[id as usize]
    }

    /// The value as a term of a program.
    pub fn term(&self, id: u32) -> Term {
        match self.get(id) {
            Value::Inf => Term::Inf,
            Value::Sup => Term::Sup,
            Value::Num(it) => Term::Num(it),
            Value::Str(it) => Term::Str(self.names[it as usize].clone()),
            Value::Sym(it) => {
                let name = &self.names[it as usize];
                if name.is_empty() { Term::Fun(String::new(), Vec::new()) } else { Term::Sym(name.clone()) }
            }
            Value::Fun(name, all) => Term::Fun(self.names[name as usize].clone(), all.iter().map(|it| self.term(*it)).collect()),
        }
    }

    pub fn name(&mut self, text: &str) -> u32 {
        if let Some(id) = self.name_ids.get(text) {
            return *id;
        }
        let id = self.names.len() as u32;
        self.names.push(text.to_string());
        self.name_ids.insert(text.to_string(), id);
        id
    }

    pub fn add(&mut self, value: Value) -> u32 {
        let hash = hash_of(value);
        if let Some(id) = self.ids.find(hash, |it| self.get(it) == value) {
            return id;
        }
        let slot = match value {
            Value::Inf => Slot::Inf,
            Value::Num(it) => Slot::Num(it),
            Value::Sym(it) => Slot::Sym(it),
            Value::Str(it) => Slot::Str(it),
            Value::Fun(name, all) => {
                let start = self.arguments.len() as u32;
                self.arguments.extend_from_slice(all);
                Slot::Fun(name, start, all.len() as u32)
            }
            Value::Sup => Slot::Sup,
        };
        self.store(hash, slot)
    }

    fn store(&mut self, hash: u64, slot: Slot) -> u32 {
        let id = self.all.len() as u32;
        self.all.push(slot);
        let (all, arguments) = (&self.all, &self.arguments);
        self.ids.add(hash, id, |it| hash_of(value_in(all, arguments, it)));
        id
    }

    /// Starts a function whose arguments are given to `push`. Others can start and end in between.
    pub fn start(&self) -> usize {
        self.stack.len()
    }

    pub fn push(&mut self, it: u32) {
        self.stack.push(it);
    }

    pub fn since(&self, start: usize) -> &[u32] {
        &self.stack[start..]
    }

    /// Gives up the function that started here.
    pub fn drop_from(&mut self, start: usize) {
        self.stack.truncate(start);
    }

    /// The function that started here.
    pub fn finish(&mut self, name: u32, start: usize) -> u32 {
        let value = Value::Fun(name, &self.stack[start..]);
        let hash = hash_of(value);
        let id = match self.ids.find(hash, |it| self.get(it) == value) {
            Some(it) => it,
            None => {
                let slot = Slot::Fun(name, self.arguments.len() as u32, (self.stack.len() - start) as u32);
                self.arguments.extend_from_slice(&self.stack[start..]);
                self.store(hash, slot)
            }
        };
        self.stack.truncate(start);
        id
    }

    pub fn get(&self, id: u32) -> Value<'_> {
        value_in(&self.all, &self.arguments, id)
    }

    /// Where the arguments of a function with this name and so many of them are.
    pub fn arguments_of(&self, id: u32, name: u32, count: usize) -> Option<usize> {
        match self.all[id as usize] {
            Slot::Fun(other, start, size) if other == name && size as usize == count => Some(start as usize),
            _ => None,
        }
    }

    pub fn argument(&self, at: usize) -> u32 {
        self.arguments[at]
    }

    pub fn number(&self, id: u32) -> Option<i64> {
        match self.get(id) {
            Value::Num(it) => Some(it),
            _ => None,
        }
    }

    /// `-a` for `a`, and the other way round. Only numbers, constants and functions have it.
    pub fn negated(&mut self, id: u32) -> Option<u32> {
        let (name, arguments) = match self.get(id) {
            Value::Num(it) => {
                let number = (-it) as i32 as i64;
                return Some(self.add(Value::Num(number)));
            }
            Value::Sym(name) => (name, None),
            Value::Fun(name, arguments) => (name, Some(arguments.to_vec())),
            _ => return None,
        };
        let text = self.names[name as usize].clone();
        let name = match text.strip_prefix('-') {
            Some(rest) => self.name(rest),
            None => self.name(&format!("-{text}")),
        };
        Some(match arguments {
            None => self.add(Value::Sym(name)),
            Some(arguments) => self.add(Value::Fun(name, &arguments)),
        })
    }

    fn compare_names(&self, a: u32, b: u32) -> Ordering {
        self.names[a as usize].cmp(&self.names[b as usize])
    }

    fn is_negated(&self, name: u32) -> bool {
        self.names[name as usize].starts_with('-')
    }

    /// Clingo's order: numbers, constants, strings, then functions by arity, name and arguments. Among constants and
    /// among functions, those with a sign come last. Iterative so deeply nested terms never overflow the stack.
    pub fn compare(&self, a: u32, b: u32) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let mut stack = vec![(a, b)];
        while let Some((a, b)) = stack.pop() {
            if a == b {
                continue;
            }
            let (va, vb) = (self.get(a), self.get(b));
            let order = match (va, vb) {
                (Value::Num(a), Value::Num(b)) => a.cmp(&b),
                (Value::Sym(a), Value::Sym(b)) => {
                    self.is_negated(a).cmp(&self.is_negated(b)).then(self.compare_names(a, b))
                }
                (Value::Str(a), Value::Str(b)) => self.compare_names(a, b),
                (Value::Fun(f, xs), Value::Fun(g, ys)) => {
                    if f != g && self.is_negated(f) != self.is_negated(g) {
                        self.is_negated(f).cmp(&self.is_negated(g))
                    } else if xs.len() != ys.len() {
                        xs.len().cmp(&ys.len())
                    } else if f != g {
                        self.compare_names(f, g)
                    } else {
                        for i in (0..xs.len()).rev() {
                            if xs[i] != ys[i] {
                                stack.push((xs[i], ys[i]));
                            }
                        }
                        Ordering::Equal
                    }
                }
                _ => kind(&va).cmp(&kind(&vb)),
            };
            if order != Ordering::Equal {
                return order;
            }
        }
        Ordering::Equal
    }

    pub fn show(&self, id: u32, out: &mut String) {
        enum Part {
            Val(u32),
            Text(&'static str),
        }
        let mut stack = vec![Part::Val(id)];
        while let Some(part) = stack.pop() {
            match part {
                Part::Text(text) => out.push_str(text),
                Part::Val(id) => match self.get(id) {
                    Value::Inf => out.push_str("#inf"),
                    Value::Sup => out.push_str("#sup"),
                    Value::Num(it) => out.push_str(&it.to_string()),
                    Value::Sym(it) => {
                        let name = &self.names[it as usize];
                        out.push_str(name);
                        if name.is_empty() || name == "-" {
                            out.push_str("()");
                        }
                    }
                    Value::Str(it) => {
                        out.push('"');
                        for c in self.names[it as usize].chars() {
                            match c {
                                '\n' => out.push_str("\\n"),
                                '\\' => out.push_str("\\\\"),
                                '"' => out.push_str("\\\""),
                                _ => out.push(c),
                            }
                        }
                        out.push('"');
                    }
                    Value::Fun(name, arguments) => {
                        let name = &self.names[name as usize];
                        let is_tuple = name.is_empty() || name == "-";
                        out.push_str(name);
                        out.push('(');
                        stack.push(Part::Text(if is_tuple && arguments.len() == 1 { ",)" } else { ")" }));
                        for i in (0..arguments.len()).rev() {
                            stack.push(Part::Val(arguments[i]));
                            if i > 0 {
                                stack.push(Part::Text(","));
                            }
                        }
                    }
                },
            }
        }
    }

    pub fn show_all(&self, arguments: &[u32], is_tuple: bool, out: &mut String) {
        out.push('(');
        for i in 0..arguments.len() {
            if i > 0 {
                out.push(',');
            }
            self.show(arguments[i], out);
        }
        if is_tuple && arguments.len() == 1 {
            out.push(',');
        }
        out.push(')');
    }
}
