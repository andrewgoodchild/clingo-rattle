//! Theories: their definitions, and atoms such as `&diff{a - b} <= 3`.

use crate::{Literal, Term};

#[derive(Clone, PartialEq, Debug)]
pub enum TheoryTerm {
    Num(i64),
    Str(String),
    Sym(String),
    Inf,
    Sup,
    Var(String),
    Fun(String, Vec<TheoryTerm>),
    Tuple(Vec<TheoryTerm>),
    List(Vec<TheoryTerm>),
    Set(Vec<TheoryTerm>),
    /// Terms, each after its operators. All but the first one's first operator are in front of one term only.
    Mixed(Vec<(Vec<String>, TheoryTerm)>),
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryElement {
    pub tuple: Vec<TheoryTerm>,
    pub condition: Vec<Literal>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryAtom {
    pub place: crate::Place,
    /// Its name, perhaps with arguments.
    pub name: Term,
    pub elements: Vec<TheoryElement>,
    pub guard: Option<(String, TheoryTerm)>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Operator {
    pub name: String,
    pub priority: i64,
    pub is_unary: bool,
    pub is_right: bool,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TermDef {
    pub name: String,
    pub operators: Vec<Operator>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Head,
    Body,
    Any,
    Directive,
}

#[derive(Clone, PartialEq, Debug)]
pub struct AtomDef {
    pub name: String,
    pub arity: usize,
    /// The definition for the terms of its elements.
    pub elements: String,
    /// The operators of its guard, and the definition for the term there.
    pub guard: Option<(Vec<String>, String)>,
    pub kind: Kind,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryDef {
    pub name: String,
    pub terms: Vec<TermDef>,
    pub atoms: Vec<AtomDef>,
}

/// Adds the names of the variables, each once.
pub fn variables(term: &TheoryTerm, out: &mut Vec<String>) {
    match term {
        TheoryTerm::Var(it) => {
            if !out.contains(it) {
                out.push(it.clone());
            }
        }
        TheoryTerm::Fun(_, all) | TheoryTerm::Tuple(all) | TheoryTerm::List(all) | TheoryTerm::Set(all) => {
            all.iter().for_each(|it| variables(it, out));
        }
        TheoryTerm::Mixed(all) => all.iter().for_each(|it| variables(&it.1, out)),
        _ => {}
    }
}
