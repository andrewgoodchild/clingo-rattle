//! Reads the text of a logic program into rules. Nothing here is trusted by the proof of `stable`.

mod lexer;
mod parser;

pub use parser::parse;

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
    Bin(Op, Box<Term>, Box<Term>),
    Neg(Box<Term>),
    Not(Box<Term>),
    Abs(Box<Term>),
    Range(Box<Term>, Box<Term>),
    /// `p(1;2)` is the pool of `p(1)` and `p(2)`.
    Pool(Vec<Term>),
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
    /// It is one of the two that an aggregate with `!=` was split into.
    pub is_split: bool,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Member {
    pub tuple: Vec<Term>,
    /// It is from `{a; b}`, and the tuple's second term is an atom.
    pub is_atom: bool,
    pub condition: Vec<Literal>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Element {
    pub atom: Term,
    pub condition: Vec<Literal>,
}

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
    },
    /// `a : c ; b`, with at least two elements or a condition.
    Either(Vec<Element>),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Rule {
    pub line: usize,
    pub head: Head,
    pub body: Vec<Literal>,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub rules: Vec<Rule>,
    pub constants: Vec<(String, Term)>,
    /// `None` shows every atom.
    pub shown: Option<Vec<(String, usize)>>,
    /// `#show t : body.` as a rule for `#show(t)`.
    pub shows: Vec<Rule>,
}

/// The predicate of terms that an answer shows, which no program can write.
pub const SHOW: &str = "#show";
