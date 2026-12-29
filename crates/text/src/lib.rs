//! Reads the text of a logic program into rules. Nothing here is trusted by the proof of `stable`.

pub mod lexer;
mod lower;
pub mod parser;
mod show;
mod states;
mod theory;
pub mod tree;
mod unnamed;
mod wording;

pub use lower::{Reader, parse, parse_part, parse_placed, parse_term, place_of};
use std::sync::Arc;
pub use unnamed::without_unnamed;
pub use theory::{variables as theory_variables, AtomDef, Kind, Operator, TermDef, TheoryAtom, TheoryDef, TheoryElement, TheoryTerm};

/// Where something is in a file, with lines and columns from 1. `to` is the place after its end.
#[derive(Clone, Debug)]
pub struct Span {
    pub file: String,
    pub from: (usize, usize),
    pub to: (usize, usize),
    pub inside: Option<Box<Inside>>,
}

/// What a rule has, for messages about it.
#[derive(Clone, Debug, Default)]
pub struct Inside {
    pub text: String,
    /// Its variables, with where each one is first. Each `_` is one too, such as `_1`.
    pub variables: Vec<(String, Place)>,
    /// Where the weight of a cost is.
    pub weight: Option<Place>,
}

impl Span {
    /// As clingo writes it: `file:1:3-6`.
    pub fn text(&self) -> String {
        let (from, to) = (self.from, self.to);
        if from.0 == to.0 {
            return format!("{}:{}:{}-{}", self.file, from.0, from.1, to.1);
        }
        format!("{}:{}:{}-{}:{}", self.file, from.0, from.1, to.0, to.1)
    }
}

/// Where a term is, for messages only: all places count as equal.
#[derive(Clone, Debug, Default)]
pub struct Place(pub Option<Arc<Span>>);

impl PartialEq for Place {
    fn eq(&self, _other: &Place) -> bool {
        true
    }
}

impl Place {
    pub fn text(&self) -> String {
        self.0.as_ref().map_or("<unknown>".to_string(), |it| it.text())
    }

    /// The message that the rule here has these variables, and nothing gives them values.
    pub fn unsafe_text(&self, names: &[String]) -> String {
        let inside = self.0.as_ref().and_then(|it| it.inside.as_deref());
        let mut out = format!("{}: error: unsafe variables in:\n  {}\n", self.text(), inside.map_or("a rule", |it| it.text.as_str()));
        for name in names.iter() {
            let place = inside.and_then(|it| it.variables.iter().find(|it| it.0 == *name)).map_or(self, |it| &it.1);
            // Clingo has names of its own for each `_` of a rule.
            let unnamed = inside.map(|it| it.variables.iter().map(|it| &it.0).filter(|it| it.starts_with('_') && it[1..].parse::<usize>().is_ok()));
            let shown = match unnamed.and_then(|mut all| all.position(|it| it == name)) {
                Some(it) => format!("#Anon{it}"),
                None => name.clone(),
            };
            out.push_str(&format!("{}: note: '{shown}' is unsafe\n", place.text()));
        }
        out
    }

    /// Where the weight of this cost is.
    pub fn weight(&self) -> &Place {
        self.0.as_ref().and_then(|it| it.inside.as_ref()).and_then(|it| it.weight.as_ref()).unwrap_or(self)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    And,
    Or,
    Xor,
}

/// An atom is a term too: a `Sym` or a `Fun`.
#[derive(Clone, PartialEq, Debug)]
pub enum Term {
    Inf,
    Sup,
    Num(i64),
    Sym(String),
    Str(String),
    Var(String),
    /// A tuple has an empty name.
    Fun(String, Vec<Term>),
    Bin(Op, Box<Term>, Box<Term>, Place),
    Neg(Box<Term>, Place),
    Not(Box<Term>, Place),
    Abs(Box<Term>, Place),
    Range(Box<Term>, Box<Term>),
    /// `p(1;2)` is the pool of `p(1)` and `p(2)`.
    Pool(Vec<Term>),
    /// `@f(1)`, which stands for all terms that a script gives for it.
    Call(String, Vec<Term>, Place),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, PartialEq, Debug)]
pub enum Literal {
    /// `not` this many times, which is at most 2.
    Atom(u8, Term),
    Compare(Term, Rel, Term),
    /// Only in a body.
    Aggregate(Aggregate),
    /// `&name{..}` with `not` this many times, which is at most 2. Only in a body.
    Theory(u8, TheoryAtom),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fold {
    Count,
    Sum,
    /// Leaves out negative numbers.
    SumPlus,
    /// The least first term, or `#sup` if there is none.
    Min,
    /// The greatest first term, or `#inf` if there is none.
    Max,
    /// For `a : c` in a body. Its members are `1,X : c` and `0,X : c, a`, where `X` is all variables. Each tuple `1,X`
    /// that counts needs the same one with 0.
    All,
}

/// The tuples whose condition holds count once each. The total has to meet all guards.
#[derive(Clone, PartialEq, Debug)]
pub struct Aggregate {
    /// `not` this many times, which is at most 2.
    pub nots: u8,
    pub fold: Fold,
    pub members: Vec<Member>,
    /// The total is on the left.
    pub guards: Vec<(Rel, Term)>,
    /// For each guard, whether it is one of the two that a `!=` was split into. Without any such guard it is empty.
    pub split: Vec<bool>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Member {
    /// Where the first term of the tuple is.
    pub place: Place,
    pub tuple: Vec<Term>,
    /// It is from `{a; b}`, and the tuple's second term is an atom.
    pub is_atom: bool,
    /// It counts an atom that the rule itself may choose, which is the first one of the condition.
    pub is_chosen: bool,
    pub condition: Vec<Literal>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Element {
    pub atom: Term,
    pub condition: Vec<Literal>,
}

/// The predicate of atoms that stand for several together.
pub const ALL: &str = "#all";

/// The predicate of costs. `:~ body. [W@P,T]` becomes a rule for `#cost(W,P,T)`, and no program can write that name.
pub const COST: &str = "#cost";

#[derive(Clone, PartialEq, Debug)]
pub enum Head {
    Constraint,
    Atom(Term),
    Choice {
        lower: Option<Term>,
        elements: Vec<Element>,
        upper: Option<Term>,
        /// What has to hold in place of bounds, for a head like `#sum{..} > 5`. A constraint says so too. Here it is only
        /// for finding out whether there is anything to choose.
        limit: Option<Aggregate>,
    },
    /// `a : c ; b`, with at least two elements or a condition.
    Either(Vec<Element>),
    Theory(TheoryAtom),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Rule {
    pub line: usize,
    pub place: Place,
    /// The program part that it is in, by its place in `Program::parts`.
    pub part: usize,
    pub head: Head,
    pub body: Vec<Literal>,
}

/// `#program name(x, y).`
#[derive(Clone, PartialEq, Debug)]
pub struct Block {
    pub name: String,
    pub parameters: Vec<String>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Script {
    pub place: Place,
    pub language: String,
    pub code: String,
}

/// `#include "file".` or `#include <name>.`
#[derive(Clone, PartialEq, Debug)]
pub struct Include {
    pub place: Place,
    pub name: String,
    pub is_builtin: bool,
}

/// An atom that is read somewhere, whose predicate some rule should give.
#[derive(Clone, Debug)]
pub struct Mention {
    pub name: String,
    pub arity: usize,
    pub part: usize,
    pub place: Place,
    pub text: String,
    /// It is `#show p/n.`, so any atom will do.
    pub is_signature: bool,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub rules: Vec<Rule>,
    /// The first one is `base`, which has all that comes before any `#program`.
    pub parts: Vec<Block>,
    pub constants: Vec<Constant>,
    /// `None` shows every atom.
    pub shown: Option<Vec<(String, usize)>>,
    /// `#project p/n.` for each of these. `None` if there is no `#project` at all.
    pub projected: Option<Vec<(String, usize)>>,
    pub scripts: Vec<Script>,
    pub includes: Vec<Include>,
    pub theories: Vec<TheoryDef>,
    /// `#defined p/n.`
    pub defined: Vec<(String, usize)>,
    /// The file that is read now.
    pub file: String,
    /// Atoms outside of heads, each with its rule's part, where it is and how it is written, for warnings.
    pub mentions: Vec<Mention>,
}

impl Default for Program {
    fn default() -> Program {
        Program {
            rules: Vec::new(),
            parts: vec![Block { name: "base".to_string(), parameters: Vec::new() }],
            constants: Vec::new(),
            shown: None,
            projected: None,
            scripts: Vec::new(),
            includes: Vec::new(),
            theories: Vec::new(),
            defined: Vec::new(),
            file: "<string>".to_string(),
            mentions: Vec::new(),
        }
    }
}

/// `#const name = value.`
#[derive(Clone, Debug)]
pub struct Constant {
    pub name: String,
    pub value: Term,
    /// One with `[override]`, or from the command line, wins over one that is only a default.
    pub is_default: bool,
    pub place: Place,
}

impl Program {
    pub fn define(&mut self, it: Constant) -> Result<(), String> {
        let Some(old) = self.constants.iter_mut().find(|old| old.name == it.name) else {
            self.constants.push(it);
            return Ok(());
        };
        if old.is_default && !it.is_default {
            *old = it;
        } else if old.is_default == it.is_default {
            let what = format!("redefinition of constant:\n  #const {}={}.", it.name, it.value.text());
            return Err(format!("error: {what}\n{}: note: constant also defined here", old.place.text()));
        }
        Ok(())
    }
}

/// The predicates of directives, which no program can write. Each directive becomes a rule for one of them.
/// `#show t : body.` is about `#show(t)`.
pub const SHOW: &str = "#show";
/// `#external(a, value)`.
pub const EXTERNAL: &str = "#external";
/// `#edge(from, to)`.
pub const EDGE: &str = "#edge";
/// `#heuristic(a, bias, priority, modifier)`.
pub const HEURISTIC: &str = "#heuristic";
/// `#project(a)`.
pub const PROJECT: &str = "#project";
/// The names of predicates that say that an atom with any value for `_` is there start with this.
pub const ANY: &str = "#p_";

/// The terms of a pool, or the term itself.
pub fn pooled(term: &Term) -> Vec<Term> {
    match term {
        Term::Pool(all) => all.iter().flat_map(pooled).collect(),
        _ => vec![term.clone()],
    }
}
