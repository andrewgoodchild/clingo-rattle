//! Theory atoms. Their terms and elements are stored once and named by numbers, as the interface for propagators has them.

use crate::compile::{Cond, Expr, TheoryExpr};
use crate::join::{Join, Plan};
use crate::values::{Value, Values};
use crate::{Atom, Grounder, Hidden, THEORY};
use std::collections::{HashMap, HashSet};
use stable::{Head, Rule};
use text::{Operator, TermDef, TheoryTerm};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TheoryValue {
    Num(i64),
    /// Also a string, with its quotes.
    Sym(String),
    /// An operator is a function too.
    Fun(String, Vec<u32>),
    Tuple(Vec<u32>),
    List(Vec<u32>),
    Set(Vec<u32>),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct GroundElement {
    pub tuple: Vec<u32>,
    /// Twice each atom, plus one if it has `not`.
    pub condition: Vec<usize>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct GroundTheoryAtom {
    pub name: u32,
    pub elements: Vec<u32>,
    pub guard: Option<(String, u32)>,
}

#[derive(Clone, Default)]
pub struct Theory {
    pub terms: Vec<TheoryValue>,
    pub elements: Vec<GroundElement>,
    /// Each with the atom that says whether it holds. A directive has none.
    pub atoms: Vec<(GroundTheoryAtom, Option<usize>)>,
    /// The places of those that this step has.
    pub current: Vec<usize>,
    is_current: HashSet<usize>,
    term_ids: HashMap<TheoryValue, u32>,
    element_ids: HashMap<GroundElement, u32>,
    atom_ids: HashMap<GroundTheoryAtom, usize>,
}

impl Theory {
    pub fn term(&mut self, value: TheoryValue) -> u32 {
        if let Some(it) = self.term_ids.get(&value) {
            return *it;
        }
        self.terms.push(value.clone());
        self.term_ids.insert(value, self.terms.len() as u32 - 1);
        self.terms.len() as u32 - 1
    }

    pub fn element(&mut self, value: GroundElement) -> u32 {
        if let Some(it) = self.element_ids.get(&value) {
            return *it;
        }
        self.elements.push(value.clone());
        self.element_ids.insert(value, self.elements.len() as u32 - 1);
        self.elements.len() as u32 - 1
    }

    /// The place of this atom, and whether it is new.
    pub fn atom(&mut self, value: GroundTheoryAtom) -> (usize, bool) {
        let (place, is_new) = match self.atom_ids.get(&value) {
            Some(it) => (*it, false),
            None => {
                self.atoms.push((value.clone(), None));
                self.atom_ids.insert(value, self.atoms.len() - 1);
                (self.atoms.len() - 1, true)
            }
        };
        if self.is_current.insert(place) {
            self.current.push(place);
        }
        (place, is_new)
    }

    /// Forgets all atoms but this many.
    pub fn forget(&mut self, count: usize) {
        self.atoms.truncate(count);
        self.atom_ids.retain(|_, it| *it < count);
        self.current.retain(|it| *it < count);
        self.is_current.retain(|it| *it < count);
    }

    /// A new step starts, which has no atoms yet.
    pub fn next_step(&mut self) {
        self.current.clear();
        self.is_current.clear();
    }

    pub fn show_all(&self, all: &[u32], out: &mut String) {
        for i in 0..all.len() {
            if i > 0 {
                out.push(',');
            }
            self.show(all[i], out);
        }
    }

    pub fn show(&self, id: u32, out: &mut String) {
        let (open, all, close) = match &self.terms[id as usize] {
            TheoryValue::Num(it) => {
                out.push_str(&it.to_string());
                return;
            }
            TheoryValue::Sym(it) => {
                out.push_str(it);
                return;
            }
            TheoryValue::Fun(name, all) => {
                // Only names made entirely of operator characters (or `not`) are theory operators;
                // classically negated function names like `-f` are regular function terms.
                let is_operator = name == "not"
                    || (!name.is_empty()
                        && name.bytes().all(|b| b"/!<=>+-*\\?&@|:;~^.".contains(&b)));
                if is_operator && all.len() <= 2 {
                    out.push('(');
                    if all.len() == 2 {
                        self.show(all[0], out);
                    }
                    // `not` would run into what is beside it.
                    if name == "not" && all.len() == 2 {
                        out.push(' ');
                    }
                    out.push_str(name);
                    if name == "not" {
                        out.push(' ');
                    }
                    if let Some(it) = all.last() {
                        self.show(*it, out);
                    }
                    out.push(')');
                    return;
                }
                out.push_str(name);
                ("(", all, ")")
            }
            TheoryValue::Tuple(all) => ("(", all, if all.len() == 1 { ",)" } else { ")" }),
            TheoryValue::List(all) => ("[", all, "]"),
            TheoryValue::Set(all) => ("{", all, "}"),
        };
        out.push_str(open);
        self.show_all(all, out);
        out.push_str(close);
    }

    /// The theory's term for a term of the program.
    pub fn from_value(&mut self, id: u32, values: &Values) -> u32 {
        let value = match values.get(id) {
            Value::Num(it) => TheoryValue::Num(it),
            Value::Fun(name, all) => {
                let all: Vec<u32> = all.iter().map(|it| self.from_value(*it, values)).collect();
                let name = values.name_of(name);
                if name.is_empty() { TheoryValue::Tuple(all) } else { TheoryValue::Fun(name.to_string(), all) }
            }
            Value::Sym(name) if values.name_of(name).is_empty() => TheoryValue::Tuple(Vec::new()),
            _ => {
                let mut text = String::new();
                values.show(id, &mut text);
                TheoryValue::Sym(text)
            }
        };
        self.term(value)
    }
}

/// Applies operators by how tightly they bind.
pub fn resolve(term: &TheoryTerm, def: &TermDef) -> Result<TheoryTerm, String> {
    let all = |list: &[TheoryTerm]| list.iter().map(|it| resolve(it, def)).collect::<Result<Vec<TheoryTerm>, String>>();
    Ok(match term {
        TheoryTerm::Fun(name, list) => TheoryTerm::Fun(name.clone(), all(list)?),
        TheoryTerm::Tuple(list) => TheoryTerm::Tuple(all(list)?),
        TheoryTerm::List(list) => TheoryTerm::List(all(list)?),
        TheoryTerm::Set(list) => TheoryTerm::Set(all(list)?),
        TheoryTerm::Mixed(list) => {
            let find = |name: &str, is_unary: bool| -> Result<&Operator, String> {
                def.operators.iter().find(|it| it.name == name && it.is_unary == is_unary).ok_or_else(|| {
                    let kind = if is_unary { "unary" } else { "binary" };
                    format!("missing definition for {kind} operator `{name}` in the theory term `{}`", def.name)
                })
            };
            let mut done: Vec<TheoryTerm> = Vec::new();
            let mut waiting: Vec<&Operator> = Vec::new();
            for (i, (operators, term)) in list.iter().enumerate() {
                for (k, name) in operators.iter().enumerate() {
                    let it = find(name, i == 0 || k > 0)?;
                    while let Some(last) = waiting.last() {
                        // One in front of a term waits for that.
                        if it.is_unary || last.priority < it.priority || last.priority == it.priority && it.is_right {
                            break;
                        }
                        apply(last, &mut done);
                        waiting.pop();
                    }
                    waiting.push(it);
                }
                done.push(resolve(term, def)?);
            }
            while let Some(it) = waiting.pop() {
                apply(it, &mut done);
            }
            done.pop().unwrap_or(TheoryTerm::Tuple(Vec::new()))
        }
        _ => term.clone(),
    })
}

fn apply(operator: &Operator, done: &mut Vec<TheoryTerm>) {
    let count = if operator.is_unary { 1 } else { 2 };
    let list = done.split_off(done.len() - count);
    done.push(TheoryTerm::Fun(operator.name.clone(), list));
}

impl Theory {
    /// An element as text, with the names of its condition's atoms.
    pub fn element_text(&self, id: u32, literal: &dyn Fn(usize, bool) -> String) -> String {
        let it = &self.elements[id as usize];
        let mut out = String::new();
        self.show_all(&it.tuple, &mut out);
        let all: Vec<String> = it.condition.iter().map(|it| literal(*it / 2, *it % 2 == 0)).collect();
        if !all.is_empty() || it.tuple.is_empty() {
            out.push_str(": ");
            out.push_str(&all.join(","));
        }
        out
    }

    /// A whole atom as text.
    pub fn atom_text(&self, place: usize, literal: &dyn Fn(usize, bool) -> String) -> String {
        let (atom, _) = &self.atoms[place];
        let mut out = "&".to_string();
        self.show(atom.name, &mut out);
        out.push('{');
        let all: Vec<String> = atom.elements.iter().map(|it| self.element_text(*it, literal)).collect();
        out.push_str(&all.join("; "));
        out.push('}');
        if let Some((operator, term)) = &atom.guard {
            out.push_str(operator);
            self.show(*term, &mut out);
        }
        out
    }
}

impl Grounder {
    fn theory_value(&mut self, term: &TheoryExpr, binding: &[u32]) -> Option<u32> {
        let mut all = |list: &[TheoryExpr]| -> Option<Vec<u32>> {
            let mut out = Vec::new();
            for it in list.iter() {
                out.push(self.theory_value(it, binding)?);
            }
            Some(out)
        };
        let value = match term {
            TheoryExpr::Num(it) => TheoryValue::Num(*it),
            TheoryExpr::Sym(it) => TheoryValue::Sym(it.clone()),
            TheoryExpr::Fun(name, list) => TheoryValue::Fun(name.clone(), all(list)?),
            TheoryExpr::Tuple(list) => TheoryValue::Tuple(all(list)?),
            TheoryExpr::List(list) => TheoryValue::List(all(list)?),
            TheoryExpr::Set(list) => TheoryValue::Set(all(list)?),
            TheoryExpr::Term(it) => {
                let id = crate::join::eval(it, binding, &mut self.values)?;
                return Some(self.theory.from_value(id, &self.values));
            }
        };
        Some(self.theory.term(value))
    }

    /// The atom for one binding of the rule's variables: `None` if a term isn't defined, and inside, `None` for a directive.
    pub fn theory_atom(&mut self, it: &crate::compile::TheoryUse, plans: &[Plan], binding: &[u32]) -> Option<Option<usize>> {
        let mut name = Vec::new();
        for it in it.args.iter() {
            let id = crate::join::eval(it, binding, &mut self.values)?;
            name.push(self.theory.from_value(id, &self.values));
        }
        let name = self.theory.term(if name.is_empty() { TheoryValue::Sym(it.name.clone()) } else { TheoryValue::Fun(it.name.clone(), name) });
        let guard = match &it.guard {
            Some((operator, term)) => Some((operator.clone(), self.theory_value(term, binding)?)),
            None => None,
        };
        let mut elements = Vec::new();
        for (member, plan) in it.members.iter().zip(plans.iter()) {
            let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, binding.to_vec());
            join.run(&plan.steps);
            let found = join.found;
            for local in found.chunks(binding.len().max(1)) {
                let condition = match self.body(&member.conds, local) {
                    Some(it) => it.0.iter().map(|it| 2 * *it).chain(it.1.iter().map(|it| 2 * *it + 1)).collect(),
                    None => continue,
                };
                let mut tuple = Vec::new();
                for it in member.tuple.iter() {
                    tuple.extend(self.theory_value(it, local));
                }
                if tuple.len() == member.tuple.len() {
                    elements.push(self.theory.element(GroundElement { tuple, condition }));
                }
            }
        }
        elements.sort();
        elements.dedup();
        let (place, is_new) = self.theory.atom(GroundTheoryAtom { name, elements, guard });
        if it.is_directive {
            return Some(None);
        }
        if is_new {
            self.name_theory_atom(place);
        }
        Some(self.theory.atoms[place].1)
    }

    /// Makes an atom that says whether the theory atom at this place holds.
    pub fn name_theory_atom(&mut self, place: usize) {
        self.atoms.push(Atom {
            pred: THEORY as u32,
            row: place as u32,
            is_possible: true,
            is_fact: false,
            is_old: true,
            is_external: false,
        });
        self.theory.atoms[place].1 = Some(self.atoms.len() - 1);
    }

    /// Adds a theory's atom by hand. `wanted` is the atom that has to say whether it holds, if that matters.
    pub fn place_theory_atom(&mut self, value: GroundTheoryAtom, is_directive: bool, wanted: Option<usize>) -> Option<usize> {
        let (place, _) = self.theory.atom(value);
        if is_directive {
            return self.theory.atoms[place].1;
        }
        match (self.theory.atoms[place].1, wanted) {
            (None, Some(it)) => self.theory.atoms[place].1 = Some(it),
            (None, None) => self.name_theory_atom(place),
            (Some(a), Some(b)) if a != b => {
                // Both have to say the same.
                for (head, body) in [(a, b), (b, a)] {
                    self.add_rule(Rule { head: Head::Atom(head), pos: vec![body], neg: Vec::new() });
                }
                return wanted;
            }
            _ => {}
        }
        self.theory.atoms[place].1
    }
}

/// The conditions of all elements.
pub fn conditions(all: &[crate::compile::TheoryUse]) -> Vec<&Cond> {
    all.iter().flat_map(|it| it.members.iter()).flat_map(|it| it.conds.iter()).collect()
}

/// Marks the variables of a theory's term.
pub fn mark(term: &TheoryExpr, used: &mut [bool]) {
    match term {
        TheoryExpr::Term(it) => crate::join::mark_vars(it, used),
        TheoryExpr::Fun(_, all) | TheoryExpr::Tuple(all) | TheoryExpr::List(all) | TheoryExpr::Set(all) => {
            all.iter().for_each(|it| mark(it, used));
        }
        TheoryExpr::Num(_) | TheoryExpr::Sym(_) => {}
    }
}

/// Marks the variables outside of the elements.
pub fn mark_outer(it: &crate::compile::TheoryUse, used: &mut [bool]) {
    it.args.iter().for_each(|it: &Expr| crate::join::mark_vars(it, used));
    if let Some((_, term)) = &it.guard {
        mark(term, used);
    }
}
