//! Ground terms, each stored once and named by a number.

use std::cmp::Ordering;
use std::collections::HashMap;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Value {
    Inf,
    Num(i64),
    /// The name starts with `-` if the term is negated, here and in `Fun`. `()` is the constant without a name.
    Sym(u32),
    Str(u32),
    /// A tuple has the empty name.
    Fun(u32, Vec<u32>),
    Sup,
}

pub struct Values {
    all: Vec<Value>,
    ids: HashMap<Value, u32>,
    names: Vec<String>,
    name_ids: HashMap<String, u32>,
}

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

impl Values {
    pub fn new() -> Values {
        Values {
            all: Vec::new(),
            ids: HashMap::new(),
            names: Vec::new(),
            name_ids: HashMap::new(),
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
        if let Some(id) = self.ids.get(&value) {
            return *id;
        }
        let id = self.all.len() as u32;
        self.all.push(value.clone());
        self.ids.insert(value, id);
        id
    }

    pub fn get(&self, id: u32) -> &Value {
        &self.all[id as usize]
    }

    pub fn number(&self, id: u32) -> Option<i64> {
        match self.get(id) {
            Value::Num(it) => Some(*it),
            _ => None,
        }
    }

    /// `-a` for `a`, and the other way round. Only numbers, constants and functions have it.
    pub fn negated(&mut self, id: u32) -> Option<u32> {
        let (name, arguments) = match self.get(id) {
            Value::Num(it) => {
                let number = (-*it) as i32 as i64;
                return Some(self.add(Value::Num(number)));
            }
            Value::Sym(name) => (*name, None),
            Value::Fun(name, arguments) => (*name, Some(arguments.clone())),
            _ => return None,
        };
        let text = self.names[name as usize].clone();
        let name = match text.strip_prefix('-') {
            Some(rest) => self.name(rest),
            None => self.name(&format!("-{text}")),
        };
        Some(match arguments {
            None => self.add(Value::Sym(name)),
            Some(arguments) => self.add(Value::Fun(name, arguments)),
        })
    }

    fn compare_names(&self, a: u32, b: u32) -> Ordering {
        self.names[a as usize].cmp(&self.names[b as usize])
    }

    fn is_negated(&self, name: u32) -> bool {
        self.names[name as usize].starts_with('-')
    }

    /// Clingo's order: numbers, constants, strings, then functions by arity, name and arguments. Among constants and
    /// among functions, those with a sign come last.
    pub fn compare(&self, a: u32, b: u32) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let (a, b) = (self.get(a), self.get(b));
        match (a, b) {
            (Value::Num(a), Value::Num(b)) => a.cmp(b),
            (Value::Sym(a), Value::Sym(b)) => {
                self.is_negated(*a).cmp(&self.is_negated(*b)).then(self.compare_names(*a, *b))
            }
            (Value::Str(a), Value::Str(b)) => self.compare_names(*a, *b),
            (Value::Fun(f, xs), Value::Fun(g, ys)) => {
                if self.is_negated(*f) != self.is_negated(*g) {
                    return self.is_negated(*f).cmp(&self.is_negated(*g));
                }
                if xs.len() != ys.len() {
                    return xs.len().cmp(&ys.len());
                }
                if f != g {
                    return self.compare_names(*f, *g);
                }
                for i in 0..xs.len() {
                    let order = self.compare(xs[i], ys[i]);
                    if order != Ordering::Equal {
                        return order;
                    }
                }
                Ordering::Equal
            }
            _ => kind(a).cmp(&kind(b)),
        }
    }

    pub fn show(&self, id: u32, out: &mut String) {
        match self.get(id) {
            Value::Inf => out.push_str("#inf"),
            Value::Sup => out.push_str("#sup"),
            Value::Num(it) => out.push_str(&it.to_string()),
            Value::Sym(it) => {
                let name = &self.names[*it as usize];
                out.push_str(name);
                if name.is_empty() || name == "-" {
                    out.push_str("()");
                }
            }
            Value::Str(it) => {
                out.push('"');
                for c in self.names[*it as usize].chars() {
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
                let name = &self.names[*name as usize];
                out.push_str(name);
                self.show_all(arguments, name.is_empty() || name == "-", out);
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
