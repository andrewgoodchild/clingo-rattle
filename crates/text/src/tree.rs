//! A program's text as trees, whose nodes know where they are. They are what clingo's grammar gives, before any of it is
//! brought into the form that `Program` has.

pub use crate::lexer::Loc;
use crate::theory::Kind;
use crate::{Fold, Op, Rel};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sign {
    Minus,
    Complement,
    Absolute,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub at: Loc,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Num(i64),
    Str(String),
    Inf,
    Sup,
    /// A name without parentheses.
    Sym(String),
    Var(String),
    /// `_`, with a number of its own.
    Unnamed(usize),
    Fun(String, Vec<Expr>),
    Tuple(Vec<Expr>),
    /// `@f(1)`.
    Call(String, Vec<Expr>),
    /// At least two terms.
    Pool(Vec<Expr>),
    /// `|a;b|` has a pool in it.
    Unary(Sign, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    Range(Box<Expr>, Box<Expr>),
}

/// A term that has the form of an atom.
#[derive(Clone, Debug)]
pub struct Atom {
    pub term: Expr,
    /// Where it is, which is where all of its parts are for clingo.
    pub at: Loc,
}

#[derive(Clone, Debug)]
pub enum Test {
    Bool(bool),
    Atom(Atom),
    Compare(Expr, Vec<(Rel, Expr)>),
}

#[derive(Clone, Debug)]
pub struct Lit {
    pub at: Loc,
    /// `not` this many times, which is at most 2. `#true` and `#false` have none, as it is in their value.
    pub nots: u8,
    pub test: Test,
}

/// `literal : condition`, or a literal at a place that allows this.
#[derive(Clone, Debug)]
pub struct Conditional {
    pub at: Loc,
    pub literal: Lit,
    pub condition: Vec<Lit>,
}

#[derive(Clone, Debug)]
pub enum Members {
    /// `{a : b; c}`.
    Set(Vec<Conditional>),
    /// `1,X : a : b`, in a head.
    Head(Vec<(Vec<Expr>, Conditional)>),
    /// `1,X : a, b`, in a body.
    Body(Vec<(Vec<Expr>, Vec<Lit>)>),
}

#[derive(Clone, Debug)]
pub struct Aggregate {
    pub at: Loc,
    /// The same without a guard on its left.
    pub own: Loc,
    pub fold: Fold,
    pub members: Members,
    /// `term rel total`.
    pub left: Option<(Rel, Expr)>,
    /// `total rel term`.
    pub right: Option<(Rel, Expr)>,
}

#[derive(Clone, Debug)]
pub enum Item {
    Literal(Lit),
    Conditional(Conditional),
    Aggregate(Loc, u8, Aggregate),
    Theory(Loc, u8, TheoryAtom),
}

#[derive(Clone, Debug)]
pub enum Head {
    Literal(Lit),
    Either(Loc, Vec<Conditional>),
    Aggregate(Aggregate),
    Theory(TheoryAtom),
}

#[derive(Clone, Debug)]
pub struct TheoryTerm {
    pub at: Loc,
    pub kind: TheoryKind,
}

#[derive(Clone, Debug)]
pub enum TheoryKind {
    Num(i64),
    Str(String),
    Inf,
    Sup,
    Sym(String),
    Var(String),
    Fun(String, Vec<TheoryTerm>),
    Tuple(Vec<TheoryTerm>),
    List(Vec<TheoryTerm>),
    Set(Vec<TheoryTerm>),
    /// Terms, each after its operators.
    Mixed(Vec<(Vec<String>, TheoryTerm)>),
}

#[derive(Clone, Debug)]
pub struct TheoryAtom {
    /// Where its name and arguments are.
    pub at: Loc,
    /// From the `&` to the end of the guard.
    pub whole: Loc,
    pub name: Expr,
    pub elements: Vec<(Vec<TheoryTerm>, Vec<Lit>)>,
    pub guard: Option<(String, TheoryTerm)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arity {
    Unary,
    Left,
    Right,
}

#[derive(Clone, Debug)]
pub struct OperatorDef {
    pub at: Loc,
    pub name: String,
    pub priority: i64,
    pub arity: Arity,
}

#[derive(Clone, Debug)]
pub struct TermDef {
    pub at: Loc,
    pub name: String,
    pub operators: Vec<OperatorDef>,
}

#[derive(Clone, Debug)]
pub struct AtomDef {
    pub at: Loc,
    pub name: String,
    pub arity: i64,
    /// The definition for the terms of its elements.
    pub elements: String,
    pub guard: Option<(Vec<String>, String)>,
    pub kind: Kind,
}

/// `p/2` or `-p/2`.
#[derive(Clone, Debug)]
pub struct Signature {
    pub is_negative: bool,
    pub name: String,
    pub arity: i64,
}

/// A part of the text, by lines and columns, and by bytes.
#[derive(Clone, Copy, Debug)]
pub struct Extent {
    pub loc: Loc,
    pub at: usize,
    pub end: usize,
}

/// `weight@priority, more`.
#[derive(Clone, Debug)]
pub struct Cost {
    pub weight: Expr,
    pub priority: Option<Expr>,
    pub more: Vec<Expr>,
    /// Where the weight and the priority are.
    pub at: Loc,
    pub whole: Extent,
}

#[derive(Clone, Debug)]
pub enum Statement {
    /// Without a head it is a constraint.
    Rule(Option<Head>, Vec<Item>),
    Weak(Vec<Item>, Cost),
    /// One element of `#minimize`, or of `#maximize`, which is a gain.
    Optimize { is_gain: bool, cost: Cost, body: Vec<Lit> },
    /// `#show.` has none.
    ShowSignature(Option<Signature>),
    Show(Expr, Vec<Item>),
    Defined(Signature),
    ProjectSignature(Signature),
    Project(Atom, Vec<Item>),
    Edge(Vec<(Expr, Expr)>, Vec<Item>),
    Heuristic { atom: Atom, body: Vec<Item>, bias: Expr, priority: Option<Expr>, modifier: Expr },
    Const { name: String, value: Expr, is_default: bool },
    External { atom: Atom, body: Vec<Item>, value: Option<Expr> },
    Program(String, Vec<(Loc, String)>),
    Script { language: String, code: String },
    Theory { name: String, terms: Vec<TermDef>, atoms: Vec<AtomDef> },
    Include { name: String, is_builtin: bool },
}
