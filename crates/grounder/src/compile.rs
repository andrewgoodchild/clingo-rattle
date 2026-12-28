//! Simplifies rules until each is a head and a flat list of conditions, with numbered variables.
//!
//! Constants are replaced, pools become several rules, and arithmetic or an interval inside an atom
//! moves out: `p(X+1)` becomes `p(V)` with the condition `V = X+1`.

use crate::values::{Value, Values};
use std::collections::HashMap;
use std::sync::Arc;
use text::{
    Aggregate, EDGE, EXTERNAL, Element, Fold, HEURISTIC, Head, Kind, Literal, Member, Op, PROJECT, Place, Rel, Rule, SHOW, Span, Term, TheoryAtom, TheoryDef,
    TheoryElement, TheoryTerm,
};

/// Where a term is, and how it is written, for messages.
pub type Spot = Option<Arc<(Place, String)>>;

/// A term over the numbered variables of its rule.
#[derive(Clone)]
pub enum Expr {
    Const(u32),
    Var(usize),
    Fun(u32, Vec<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>, Spot),
    Neg(Box<Expr>, Spot),
    Not(Box<Expr>, Spot),
    Abs(Box<Expr>, Spot),
}

#[derive(Clone)]
pub struct Pattern {
    pub pred: usize,
    pub args: Vec<Expr>,
}

#[derive(Clone)]
pub enum Cond {
    Pos(Pattern),
    /// `not`, once or twice.
    Neg(u8, Pattern),
    Compare(Expr, Rel, Expr),
    Range(Expr, Expr, Expr),
    /// The first is any of the terms that a script's function gives.
    Call(Expr, String, Vec<Expr>, Place),
}

/// A theory's term over the numbered variables of its rule.
#[derive(Clone)]
pub enum TheoryExpr {
    Num(i64),
    Sym(String),
    Fun(String, Vec<TheoryExpr>),
    Tuple(Vec<TheoryExpr>),
    List(Vec<TheoryExpr>),
    Set(Vec<TheoryExpr>),
    Term(Expr),
}

pub struct TheoryMember {
    pub tuple: Vec<TheoryExpr>,
    pub conds: Vec<Cond>,
}

/// An atom such as `&sum{X : p(X)} <= 3`.
pub struct TheoryUse {
    /// `not` this many times, or `None` for the rule's head.
    pub nots: Option<u8>,
    pub is_directive: bool,
    pub name: String,
    pub args: Vec<Expr>,
    pub members: Vec<TheoryMember>,
    pub guard: Option<(String, TheoryExpr)>,
}

/// What a directive says about an atom, or on its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Topic {
    Show,
    Edge,
    Heuristic,
    Project,
}

pub struct Part {
    pub atom: Pattern,
    pub conds: Vec<Cond>,
}

pub enum Target {
    Constraint,
    Atom(Pattern),
    /// With no bounds, there is one atom and its condition is in the body.
    Free(Pattern),
    Bounded(Option<Expr>, Vec<Part>, Option<Expr>),
    Either(Vec<Part>),
    /// An atom that is there without a rule, and its value: `true`, `false` or `free`.
    External(Pattern, Expr),
    /// The atom, if there is one, is in the body too.
    Directive(Topic, Option<Pattern>, Vec<Expr>),
    /// The one of the rule's theory atoms that is its head.
    Theory,
}

/// Its total has to meet all guards.
pub struct Total {
    /// It has `not`, once or twice, so it is read in the answer. Without, it may give a value to a variable:
    /// `X = #count{..}`.
    pub is_negated: bool,
    /// For each guard, whether it is one of the two that a `!=` was split into. Without any such guard it is empty.
    pub split: Vec<bool>,
    pub fold: Fold,
    pub members: Vec<Counted>,
    pub guards: Vec<(Rel, Expr)>,
    /// The rule's shared variables that its members have.
    pub uses: Vec<usize>,
}

pub struct Counted {
    /// Where the first term of the tuple is.
    pub place: Place,
    pub tuple: Vec<Expr>,
    pub conds: Vec<Cond>,
}

pub struct Compiled {
    pub line: usize,
    pub place: Place,
    pub target: Target,
    pub body: Vec<Cond>,
    pub totals: Vec<Total>,
    pub theories: Vec<TheoryUse>,
    pub vars: Vec<String>,
}

/// The predicates, by name and arity.
pub struct Preds {
    pub names: Vec<(String, usize)>,
    ids: HashMap<(String, usize), usize>,
}

impl Preds {
    pub fn new() -> Preds {
        Preds {
            names: Vec::new(),
            ids: HashMap::new(),
        }
    }

    pub fn find(&self, name: &str, arity: usize) -> Option<usize> {
        self.ids.get(&(name.to_string(), arity)).copied()
    }

    pub fn id(&mut self, name: &str, arity: usize) -> usize {
        let key = (name.to_string(), arity);
        if let Some(id) = self.ids.get(&key) {
            return *id;
        }
        let id = self.names.len();
        self.names.push(key.clone());
        self.ids.insert(key, id);
        id
    }
}

/// Replaces the program's constants, but not a predicate's name.
pub struct Constants {
    pub values: HashMap<String, Term>,
}

impl Constants {
    pub fn new(given: &[text::Constant]) -> Result<Constants, String> {
        // `x=x` changes nothing.
        let given: Vec<text::Constant> = given.iter().filter(|it| it.value != Term::Sym(it.name.clone())).cloned().collect();
        let by_name: HashMap<&str, usize> = given.iter().enumerate().map(|(i, it)| (it.name.as_str(), i)).collect();
        // Detect cycles before expanding so cyclic definitions like `#const a = f(a, a).` never blow up memory.
        let mut state = vec![0u8; given.len()];
        fn check_cycle(
            at: usize,
            given: &[text::Constant],
            by_name: &HashMap<&str, usize>,
            state: &mut [u8],
        ) -> Result<(), usize> {
            fn walk(
                term: &Term,
                given: &[text::Constant],
                by_name: &HashMap<&str, usize>,
                state: &mut [u8],
            ) -> Result<(), usize> {
                match term {
                    Term::Sym(name) => {
                        if let Some(&next) = by_name.get(name.as_str()) {
                            if state[next] == 1 {
                                return Err(next);
                            }
                            if state[next] == 0 {
                                check_cycle(next, given, by_name, state)?;
                            }
                        }
                        Ok(())
                    }
                    Term::Fun(_, all) | Term::Pool(all) | Term::Call(_, all, _) => {
                        for it in all.iter() {
                            walk(it, given, by_name, state)?;
                        }
                        Ok(())
                    }
                    Term::Bin(_, a, b, _) | Term::Range(a, b) => {
                        walk(a, given, by_name, state)?;
                        walk(b, given, by_name, state)
                    }
                    Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => walk(a, given, by_name, state),
                    _ => Ok(()),
                }
            }
            state[at] = 1;
            walk(&given[at].value, given, by_name, state)?;
            state[at] = 2;
            Ok(())
        }
        for i in 0..given.len() {
            if state[i] == 0 {
                if let Err(cycle) = check_cycle(i, &given, &by_name, &mut state) {
                    let it = &given[cycle];
                    let what = format!("#const {}={}.", it.name, it.value.text());
                    return Err(format!("{}: error: cyclic constant definition:\n  {what}", it.place.text()));
                }
            }
        }
        // Expand in topological order with a node budget to prevent exponential DAG OOM.
        let mut out = Constants { values: HashMap::new() };
        fn resolve(
            at: usize,
            given: &[text::Constant],
            by_name: &HashMap<&str, usize>,
            out: &mut Constants,
            nodes: &mut usize,
        ) -> Result<(), String> {
            if out.values.contains_key(&given[at].name) {
                return Ok(());
            }
            fn expand(
                term: &Term,
                given: &[text::Constant],
                by_name: &HashMap<&str, usize>,
                out: &mut Constants,
                nodes: &mut usize,
            ) -> Result<Term, String> {
                *nodes += 1;
                if *nodes > 1_000_000 {
                    return Err("constant definitions expand too deeply".to_string());
                }
                Ok(match term {
                    Term::Sym(name) => {
                        if let Some(&next) = by_name.get(name.as_str()) {
                            resolve(next, given, by_name, out, nodes)?;
                            let val = out.values[name].clone();
                            val
                        } else {
                            term.clone()
                        }
                    }
                    Term::Fun(name, all) => {
                        let mut mapped = Vec::with_capacity(all.len());
                        for it in all.iter() {
                            mapped.push(expand(it, given, by_name, out, nodes)?);
                        }
                        Term::Fun(name.clone(), mapped)
                    }
                    Term::Pool(all) => {
                        let mut mapped = Vec::with_capacity(all.len());
                        for it in all.iter() {
                            mapped.push(expand(it, given, by_name, out, nodes)?);
                        }
                        Term::Pool(mapped)
                    }
                    Term::Call(name, all, at) => {
                        let mut mapped = Vec::with_capacity(all.len());
                        for it in all.iter() {
                            mapped.push(expand(it, given, by_name, out, nodes)?);
                        }
                        Term::Call(name.clone(), mapped, at.clone())
                    }
                    Term::Bin(op, a, b, at) => Term::Bin(
                        *op,
                        Box::new(expand(a, given, by_name, out, nodes)?),
                        Box::new(expand(b, given, by_name, out, nodes)?),
                        at.clone(),
                    ),
                    Term::Range(a, b) => Term::Range(
                        Box::new(expand(a, given, by_name, out, nodes)?),
                        Box::new(expand(b, given, by_name, out, nodes)?),
                    ),
                    Term::Neg(a, at) => Term::Neg(Box::new(expand(a, given, by_name, out, nodes)?), at.clone()),
                    Term::Not(a, at) => Term::Not(Box::new(expand(a, given, by_name, out, nodes)?), at.clone()),
                    Term::Abs(a, at) => Term::Abs(Box::new(expand(a, given, by_name, out, nodes)?), at.clone()),
                    _ => term.clone(),
                })
            }
            let value = expand(&given[at].value, given, by_name, out, nodes)?;
            out.values.insert(given[at].name.clone(), value);
            Ok(())
        }
        let mut nodes = 0;
        for i in 0..given.len() {
            resolve(i, &given, &by_name, &mut out, &mut nodes)?;
        }
        Ok(out)
    }

    fn replace(&self, term: &Term) -> Term {
        match term {
            Term::Sym(name) => match self.values.get(name) {
                Some(it) => it.clone(),
                None => term.clone(),
            },
            Term::Fun(name, all) => Term::Fun(name.clone(), all.iter().map(|it| self.replace(it)).collect()),
            Term::Pool(all) => Term::Pool(all.iter().map(|it| self.replace(it)).collect()),
            Term::Call(name, all, at) => Term::Call(name.clone(), all.iter().map(|it| self.replace(it)).collect(), at.clone()),
            Term::Bin(op, a, b, at) => Term::Bin(*op, Box::new(self.replace(a)), Box::new(self.replace(b)), at.clone()),
            Term::Range(a, b) => Term::Range(Box::new(self.replace(a)), Box::new(self.replace(b))),
            Term::Neg(a, at) => Term::Neg(Box::new(self.replace(a)), at.clone()),
            Term::Not(a, at) => Term::Not(Box::new(self.replace(a)), at.clone()),
            Term::Abs(a, at) => Term::Abs(Box::new(self.replace(a)), at.clone()),
            _ => term.clone(),
        }
    }

    fn in_atom(&self, atom: &Term) -> Term {
        match atom {
            Term::Sym(_) => atom.clone(),
            Term::Pool(all) => Term::Pool(all.iter().map(|it| self.in_atom(it)).collect()),
            _ => self.replace(atom),
        }
    }

    fn in_literals(&self, all: &[Literal]) -> Vec<Literal> {
        let mut out = Vec::new();
        for it in all.iter() {
            out.push(match it {
                Literal::Atom(nots, atom) => Literal::Atom(*nots, self.in_atom(atom)),
                Literal::Compare(a, rel, b) => Literal::Compare(self.replace(a), *rel, self.replace(b)),
                Literal::Aggregate(it) => Literal::Aggregate(self.in_aggregate(it)),
                Literal::Theory(nots, it) => Literal::Theory(*nots, self.in_theory(it)),
            });
        }
        out
    }

    fn in_theory(&self, it: &TheoryAtom) -> TheoryAtom {
        let mut elements = Vec::new();
        for it in it.elements.iter() {
            elements.push(TheoryElement {
                tuple: it.tuple.iter().map(|it| self.in_theory_term(it)).collect(),
                condition: self.in_literals(&it.condition),
            });
        }
        TheoryAtom {
            place: it.place.clone(),
            name: self.in_atom(&it.name),
            elements,
            guard: it.guard.as_ref().map(|it| (it.0.clone(), self.in_theory_term(&it.1))),
        }
    }

    fn in_theory_term(&self, term: &TheoryTerm) -> TheoryTerm {
        let all = |list: &[TheoryTerm]| list.iter().map(|it| self.in_theory_term(it)).collect::<Vec<TheoryTerm>>();
        match term {
            TheoryTerm::Sym(name) => match self.values.get(name).and_then(as_theory_term) {
                Some(it) => it,
                None => term.clone(),
            },
            TheoryTerm::Fun(name, list) => TheoryTerm::Fun(name.clone(), all(list)),
            TheoryTerm::Tuple(list) => TheoryTerm::Tuple(all(list)),
            TheoryTerm::List(list) => TheoryTerm::List(all(list)),
            TheoryTerm::Set(list) => TheoryTerm::Set(all(list)),
            TheoryTerm::Mixed(list) => TheoryTerm::Mixed(list.iter().map(|it| (it.0.clone(), self.in_theory_term(&it.1))).collect()),
            _ => term.clone(),
        }
    }

    fn in_aggregate(&self, it: &Aggregate) -> Aggregate {
        let mut members = Vec::new();
        for member in it.members.iter() {
            let mut tuple: Vec<Term> = member.tuple.iter().map(|it| self.replace(it)).collect();
            if member.is_atom {
                tuple[1] = self.in_atom(&member.tuple[1]);
            }
            members.push(Member {
                place: member.place.clone(),
                tuple,
                is_atom: member.is_atom,
                condition: self.in_literals(&member.condition),
            });
        }
        Aggregate {
            nots: it.nots,
            fold: it.fold,
            members,
            guards: it.guards.iter().map(|it| (it.0, self.replace(&it.1))).collect(),
            split: it.split.clone(),
        }
    }

    fn in_elements(&self, elements: &[Element]) -> Vec<Element> {
        let mut out = Vec::new();
        for it in elements.iter() {
            out.push(Element {
                atom: self.in_atom(&it.atom),
                condition: self.in_literals(&it.condition),
            });
        }
        out
    }

    fn in_rule(&self, rule: &Rule) -> Rule {
        let head = match &rule.head {
            Head::Constraint => Head::Constraint,
            Head::Atom(atom) => Head::Atom(self.in_atom(atom)),
            Head::Choice {
                lower,
                elements,
                upper,
            } => {
                Head::Choice {
                    lower: lower.as_ref().map(|it| self.replace(it)),
                    elements: self.in_elements(elements),
                    upper: upper.as_ref().map(|it| self.replace(it)),
                }
            }
            Head::Either(elements) => Head::Either(self.in_elements(elements)),
            Head::Theory(it) => Head::Theory(self.in_theory(it)),
        };
        Rule {
            line: rule.line,
            place: rule.place.clone(),
            part: rule.part,
            head,
            body: self.in_literals(&rule.body),
        }
    }
}

/// A constant's value as a theory's term, if it is simple enough.
fn as_theory_term(term: &Term) -> Option<TheoryTerm> {
    if let Some(it) = fixed(term) {
        let it = it as i32 as i64;
        return Some(if it >= 0 {
            TheoryTerm::Num(it)
        } else {
            TheoryTerm::Fun("-".to_string(), vec![TheoryTerm::Num(-it)])
        });
    }
    Some(match term {
        Term::Str(it) => TheoryTerm::Str(it.clone()),
        Term::Sym(it) => TheoryTerm::Sym(it.clone()),
        Term::Inf => TheoryTerm::Inf,
        Term::Sup => TheoryTerm::Sup,
        Term::Fun(name, all) => {
            let all = all.iter().map(as_theory_term).collect::<Option<Vec<TheoryTerm>>>()?;
            if name.is_empty() { TheoryTerm::Tuple(all) } else { TheoryTerm::Fun(name.clone(), all) }
        }
        _ => return None,
    })
}

fn spot(term: &Term, at: &Place) -> Spot {
    at.0.as_ref().map(|_| Arc::new((at.clone(), term.text())))
}

/// A term such as `3-2*X` as the factor of its variable and what is added, with the place of the variable.
fn linear(term: &Term) -> Option<(i64, &str, i64, Place)> {
    let (op, a, b, at) = match term {
        Term::Bin(op, a, b, at) => (*op, &**a, &**b, at),
        // `-X` alone may also be the classical negation of an atom.
        Term::Neg(a, _) => {
            let (factor, name, more, place) = linear(a)?;
            return Some((factor.checked_neg()?, name, more.checked_neg()?, place));
        }
        _ => return None,
    };
    let part = |it, is_first: bool| match it {
        &Term::Var(ref name) => {
            let span = at.0.as_ref()?;
            let mut own = Span { inside: None, ..(**span).clone() };
            let length = name.chars().count();
            if is_first {
                own.to = (own.from.0, own.from.1 + length);
            } else {
                own.from = (own.to.0, own.to.1.saturating_sub(length));
            }
            Some((1, name.as_str(), 0, Place(Some(Arc::new(own)))))
        }
        it => linear(it),
    };
    let (it, number, is_first) = match (fixed(a), fixed(b)) {
        (None, Some(it)) => (part(a, true)?, it, true),
        (Some(it), None) => (part(b, false)?, it, false),
        _ => return None,
    };
    let (factor, name, more, place) = it;
    let (factor, more) = match op {
        Op::Add => (factor, more.checked_add(number)?),
        Op::Sub if is_first => (factor, more.checked_sub(number)?),
        Op::Sub => (factor.checked_neg()?, number.checked_sub(more)?),
        Op::Mul if number != 0 => (factor.checked_mul(number)?, more.checked_mul(number)?),
        _ => return None,
    };
    Some((factor, name, more, place))
}

/// The number that this is, if it has no variable.
fn fixed(term: &Term) -> Option<i64> {
    match term {
        Term::Num(it) => Some(*it),
        Term::Neg(a, _) => fixed(a)?.checked_neg(),
        Term::Bin(op, a, b, _) => {
            let (a, b) = (fixed(a)?, fixed(b)?);
            match op {
                Op::Add => a.checked_add(b),
                Op::Sub => a.checked_sub(b),
                Op::Mul => a.checked_mul(b),
                _ => None,
            }
        }
        _ => None,
    }
}

fn mentions(term: &Term, name: &str) -> bool {
    match term {
        Term::Sym(it) => it == name,
        Term::Fun(_, all) | Term::Pool(all) | Term::Call(_, all, _) => all.iter().any(|it| mentions(it, name)),
        Term::Bin(_, a, b, _) | Term::Range(a, b) => mentions(a, name) || mentions(b, name),
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => mentions(a, name),
        _ => false,
    }
}

/// These elements without pools.
fn unpool_elements(elements: &[Element]) -> Vec<(Term, Vec<Literal>)> {
    let mut all = Vec::new();
    for element in elements.iter() {
        for condition in unpool_literals(&element.condition) {
            for atom in unpool(&element.atom) {
                all.push((atom, condition.clone()));
            }
        }
    }
    all
}

/// The terms with no pools that this one stands for.
fn unpool(term: &Term) -> Vec<Term> {
    match term {
        Term::Pool(all) => {
            let mut out = Vec::new();
            for it in all.iter() {
                out.append(&mut unpool(it));
            }
            out
        }
        Term::Fun(name, args) | Term::Call(name, args, _) => {
            let mut lists: Vec<Vec<Term>> = vec![Vec::new()];
            for arg in args.iter() {
                let options = unpool(arg);
                let mut next = Vec::new();
                for list in lists.iter() {
                    for option in options.iter() {
                        let mut longer = list.clone();
                        longer.push(option.clone());
                        next.push(longer);
                    }
                }
                lists = next;
            }
            let make = |it: Vec<Term>| match term {
                Term::Call(_, _, at) => Term::Call(name.clone(), it, at.clone()),
                _ => Term::Fun(name.clone(), it),
            };
            lists.into_iter().map(make).collect()
        }
        Term::Bin(op, a, b, at) => pairs(a, b)
            .into_iter()
            .map(|(a, b)| Term::Bin(*op, Box::new(a), Box::new(b), at.clone()))
            .collect(),
        Term::Range(a, b) => pairs(a, b)
            .into_iter()
            .map(|(a, b)| Term::Range(Box::new(a), Box::new(b)))
            .collect(),
        Term::Neg(a, at) => unpool(a).into_iter().map(|it| Term::Neg(Box::new(it), at.clone())).collect(),
        Term::Not(a, at) => unpool(a).into_iter().map(|it| Term::Not(Box::new(it), at.clone())).collect(),
        Term::Abs(a, at) => unpool(a).into_iter().map(|it| Term::Abs(Box::new(it), at.clone())).collect(),
        _ => vec![term.clone()],
    }
}

fn pairs(a: &Term, b: &Term) -> Vec<(Term, Term)> {
    let seconds = unpool(b);
    let mut out = Vec::new();
    for x in unpool(a) {
        for y in seconds.iter() {
            out.push((x.clone(), y.clone()));
        }
    }
    out
}

/// Literals without pools, of which one list has to hold. No aggregate in them is about `!=`, and `nots` is 0 or 2.
fn alternatives(it: &Aggregate) -> Vec<Vec<Literal>> {
    let mut members = Vec::new();
    for member in it.members.iter() {
        for condition in unpool_literals(&member.condition) {
            for tuple in unpool(&Term::Fun(String::new(), member.tuple.clone())) {
                if let Term::Fun(_, tuple) = tuple {
                    members.push(Member {
                        place: member.place.clone(),
                        tuple,
                        is_atom: member.is_atom,
                        condition: condition.clone(),
                    });
                }
            }
        }
    }
    let is_split: Vec<bool> = it.guards.iter().map(|it| it.0 == Rel::Ne).collect();
    let mut lists: Vec<Vec<(Rel, Term)>> = vec![Vec::new()];
    for (rel, term) in it.guards.iter() {
        let options = unpool(term);
        lists = extended(&lists, &options.into_iter().map(|it| (*rel, it)).collect::<Vec<(Rel, Term)>>());
    }
    let mut out = Vec::new();
    for list in lists.into_iter() {
        // `not` of all guards is `not` of one, but the other's term still needs a value.
        let choices: Vec<(Vec<(Rel, Term)>, Vec<Term>)> = if it.nots == 1 {
            (0..list.len())
                .map(|i| {
                    let rest = (0..list.len()).filter(|k| *k != i).map(|k| list[k].1.clone()).collect();
                    (vec![(negated(list[i].0), list[i].1.clone())], rest)
                })
                .collect()
        } else {
            vec![(list, Vec::new())]
        };
        for (guards, rest) in choices.into_iter() {
            let mut splits: Vec<Vec<(Rel, Term)>> = vec![Vec::new()];
            for (rel, term) in guards.into_iter() {
                let rels = if rel == Rel::Ne { vec![Rel::Lt, Rel::Gt] } else { vec![rel] };
                splits = extended(&splits, &rels.into_iter().map(|it| (it, term.clone())).collect::<Vec<(Rel, Term)>>());
            }
            for guards in splits {
                let mut all = vec![Literal::Aggregate(Aggregate {
                    nots: if it.nots == 0 { 0 } else { 2 },
                    fold: it.fold,
                    members: members.clone(),
                    guards,
                    split: if it.nots == 0 && is_split.contains(&true) { is_split.clone() } else { Vec::new() },
                })];
                all.extend(rest.iter().map(|it| Literal::Compare(it.clone(), Rel::Eq, it.clone())));
                out.push(all);
            }
        }
    }
    out
}

/// Each list with each option at its end.
fn extended<T: Clone>(lists: &[Vec<T>], options: &[T]) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    for list in lists.iter() {
        for option in options.iter() {
            let mut longer = list.clone();
            longer.push(option.clone());
            out.push(longer);
        }
    }
    out
}

fn negated(rel: Rel) -> Rel {
    match rel {
        Rel::Eq => Rel::Ne,
        Rel::Ne => Rel::Eq,
        Rel::Lt => Rel::Ge,
        Rel::Le => Rel::Gt,
        Rel::Gt => Rel::Le,
        Rel::Ge => Rel::Lt,
    }
}

fn unpool_literals(all: &[Literal]) -> Vec<Vec<Literal>> {
    let mut lists: Vec<Vec<Literal>> = vec![Vec::new()];
    for literal in all.iter() {
        let options: Vec<Vec<Literal>> = match literal {
            Literal::Atom(nots, atom) => unpool(atom).into_iter().map(|it| vec![Literal::Atom(*nots, it)]).collect(),
            Literal::Compare(a, rel, b) => pairs(a, b)
                .into_iter()
                .map(|(a, b)| vec![Literal::Compare(a, *rel, b)])
                .collect(),
            Literal::Aggregate(it) => alternatives(it),
            Literal::Theory(nots, it) => unpool_theory(it).into_iter().map(|it| vec![Literal::Theory(*nots, it)]).collect(),
        };
        let mut next = Vec::new();
        for list in lists.iter() {
            for option in options.iter() {
                let mut longer = list.clone();
                longer.extend(option.iter().cloned());
                next.push(longer);
            }
        }
        lists = next;
    }
    lists
}

fn unpool_theory(it: &TheoryAtom) -> Vec<TheoryAtom> {
    let mut elements = Vec::new();
    for it in it.elements.iter() {
        for condition in unpool_literals(&it.condition) {
            elements.push(TheoryElement { tuple: it.tuple.clone(), condition });
        }
    }
    let names = unpool(&it.name).into_iter();
    names.map(|name| TheoryAtom { place: it.place.clone(), name, elements: elements.clone(), guard: it.guard.clone() }).collect()
}

/// Compiles the rules of a program, in order.
pub struct Compiler<'a> {
    pub values: &'a mut Values,
    pub preds: &'a mut Preds,
    vars: Vec<String>,
    /// Aggregates of this rule whose members wait until all shared variables are known.
    waiting: Vec<(Aggregate, Vec<(Rel, Expr)>)>,
    /// The same for theory atoms, with `not` this many times, or `None` for the head.
    theory_atoms: Vec<(Option<u8>, TheoryAtom)>,
    theories: &'a [TheoryDef],
    line: usize,
    place: Place,
    /// The sum with one variable that is being read, and what messages about all of it say.
    sum: Spot,
}

impl<'a> Compiler<'a> {
    pub fn new(values: &'a mut Values, preds: &'a mut Preds, theories: &'a [TheoryDef]) -> Compiler<'a> {
        Compiler {
            values,
            preds,
            vars: Vec::new(),
            waiting: Vec::new(),
            theory_atoms: Vec::new(),
            theories,
            line: 0,
            place: Place::default(),
            sum: None,
        }
    }

    pub fn rule(&mut self, rule: &Rule, constants: &Constants, out: &mut Vec<Compiled>) -> Result<(), String> {
        let rule = constants.in_rule(rule);
        self.line = rule.line;
        self.place = rule.place.clone();
        for body in unpool_literals(&rule.body) {
            match &rule.head {
                Head::Constraint => self.push(Target::Constraint, Vec::new(), &body, out)?,
                Head::Atom(Term::Fun(name, all)) if name.starts_with('#') && name != text::COST && !name.starts_with(text::ANY) && name != text::ALL => {
                    for it in unpool(&Term::Fun(String::new(), all.clone())) {
                        if let Term::Fun(_, all) = it {
                            self.directive(name, &all, &body, out)?;
                        }
                    }
                }
                Head::Theory(atom) => {
                    for atom in unpool_theory(atom) {
                        self.vars.clear();
                        self.theory_atoms.push((None, atom));
                        self.push(Target::Theory, Vec::new(), &body, out)?;
                    }
                }
                Head::Atom(atom) => {
                    for atom in unpool(atom) {
                        self.vars.clear();
                        let mut conds = Vec::new();
                        let atom = self.pattern(&atom, &mut conds)?;
                        self.push(Target::Atom(atom), conds, &body, out)?;
                    }
                }
                Head::Choice {
                    lower,
                    elements,
                    upper,
                } => {
                    let all = unpool_elements(elements);
                    if lower.is_none() && upper.is_none() {
                        for (atom, condition) in all.iter() {
                            self.vars.clear();
                            let mut conds = Vec::new();
                            self.literals(&body, &mut conds)?;
                            let totals = self.totals()?;
                            // An aggregate in the body may have a local variable of the same name.
                            let mut parts = self.parts(&[(atom.clone(), condition.clone())])?;
                            if let Some(mut part) = parts.pop() {
                                conds.append(&mut part.conds);
                                self.add(Target::Free(part.atom), conds, totals, out)?;
                            }
                        }
                        continue;
                    }
                    self.bounded(lower, &all, upper, &body, out)?;
                }
                Head::Either(elements) => {
                    self.either(&unpool_elements(elements), &body, out)?;
                }
            }
        }
        Ok(())
    }

    fn bounded(
        &mut self,
        lower: &Option<Term>,
        all: &[(Term, Vec<Literal>)],
        upper: &Option<Term>,
        body: &[Literal],
        out: &mut Vec<Compiled>,
    ) -> Result<(), String> {
        self.vars.clear();
        let mut conds = Vec::new();
        let lower = match lower {
            Some(it) => Some(self.expr(it, &mut conds)?),
            None => None,
        };
        let upper = match upper {
            Some(it) => Some(self.expr(it, &mut conds)?),
            None => None,
        };
        self.literals(body, &mut conds)?;
        let totals = self.totals()?;
        let parts = self.parts(all)?;
        self.add(Target::Bounded(lower, parts, upper), conds, totals, out)
    }

    fn either(&mut self, all: &[(Term, Vec<Literal>)], body: &[Literal], out: &mut Vec<Compiled>) -> Result<(), String> {
        self.vars.clear();
        let mut conds = Vec::new();
        self.literals(body, &mut conds)?;
        let totals = self.totals()?;
        let parts = self.parts(all)?;
        self.add(Target::Either(parts), conds, totals, out)
    }

    /// What messages about this operation say. As in clingo, those about a part of `3-2*X` are about all of that. The first
    /// value has to be put back once the parts are read.
    fn enter(&mut self, term: &Term, at: &Place) -> (Spot, Spot) {
        let outer = self.sum.clone();
        if outer.is_some() {
            return (outer.clone(), outer);
        }
        if let Some((factor, name, more, place)) = linear(term) {
            let product = if factor == 1 { name.to_string() } else { format!("{factor}*{name}") };
            let text = if more == 0 && factor != 1 { product } else { format!("{product}+{more}") };
            self.sum = Some(Arc::new((place, format!("({text})"))));
            return (outer, self.sum.clone());
        }
        (outer, spot(term, at))
    }

    fn parts(&mut self, all: &[(Term, Vec<Literal>)]) -> Result<Vec<Part>, String> {
        let mut parts = Vec::new();
        for (atom, condition) in all.iter() {
            // A variable that only one element has is local to it.
            let globals = self.vars.clone();
            let mut own = Vec::new();
            let atom = self.pattern(atom, &mut own)?;
            self.literals(condition, &mut own)?;
            for i in globals.len()..self.vars.len() {
                self.vars[i] = format!("{} ", self.vars[i]);
            }
            parts.push(Part { atom, conds: own });
        }
        Ok(parts)
    }

    fn add(&mut self, target: Target, mut body: Vec<Cond>, totals: Vec<Total>, out: &mut Vec<Compiled>) -> Result<(), String> {
        let theories = self.uses(&mut body)?;
        out.push(Compiled { line: self.line, place: self.place.clone(), target, body, totals, theories, vars: self.vars.clone() });
        Ok(())
    }

    /// A rule whose head no program can write.
    fn directive(&mut self, name: &str, all: &[Term], body: &[Literal], out: &mut Vec<Compiled>) -> Result<(), String> {
        self.vars.clear();
        let mut conds = Vec::new();
        let topic = match name {
            _ if name == SHOW => Topic::Show,
            _ if name == EDGE => Topic::Edge,
            _ if name == HEURISTIC => Topic::Heuristic,
            _ if name == PROJECT => Topic::Project,
            _ if name == EXTERNAL => {
                let atom = self.pattern(&all[0], &mut conds)?;
                let value = self.expr(&all[1], &mut conds)?;
                return self.push(Target::External(atom, value), conds, body, out);
            }
            _ => return Err(format!("line {}: internal error: unknown directive `{name}`", self.line)),
        };
        let mut atom = None;
        let mut rest = all;
        if matches!(topic, Topic::Heuristic | Topic::Project) {
            let it = self.pattern(&all[0], &mut conds)?;
            conds.push(Cond::Pos(it.clone()));
            atom = Some(it);
            rest = &all[1..];
        }
        let mut more = Vec::new();
        for it in rest.iter() {
            more.push(self.expr(it, &mut conds)?);
        }
        self.push(Target::Directive(topic, atom, more), conds, body, out)
    }

    /// The theory atoms that wait.
    fn uses(&mut self, body: &mut Vec<Cond>) -> Result<Vec<TheoryUse>, String> {
        let mut out = Vec::new();
        for (nots, it) in std::mem::take(&mut self.theory_atoms) {
            let (name, terms) = match &it.name {
                Term::Fun(name, all) => (name.clone(), all.clone()),
                Term::Sym(name) => (name.clone(), Vec::new()),
                _ => return Err(format!("line {}: this isn't a theory atom", self.line)),
            };
            let line = self.line;
            let mut found = None;
            for theory in self.theories.iter() {
                for def in theory.atoms.iter() {
                    if def.name == name && def.arity == terms.len() {
                        found = Some((theory, def));
                    }
                }
            }
            let (theory, def) = match found {
                Some(it) => it,
                None => return Err(format!("{}: error: no definition found for theory atom:\n  {name}/{}", it.place.text(), terms.len())),
            };
            let is_right = match def.kind {
                Kind::Any => true,
                Kind::Head | Kind::Directive => nots.is_none(),
                Kind::Body => nots.is_some(),
            };
            if !is_right {
                return Err(format!("line {line}: the theory atom {name}/{} can't be used here", terms.len()));
            }
            let definition = |name: &str| match theory.terms.iter().find(|it| it.name == name) {
                Some(it) => Ok(it),
                None => Err(format!("line {line}: missing definition for the theory term `{name}`")),
            };
            let mut args = Vec::new();
            for it in terms.iter() {
                args.push(self.expr(it, body)?);
            }
            let guard = match (&it.guard, &def.guard) {
                (None, _) => None,
                (Some((operator, term)), Some((operators, name))) if operators.contains(operator) => {
                    let term = crate::theories::resolve(term, definition(name)?).map_err(|it| format!("line {line}: {it}"))?;
                    Some((operator.clone(), self.theory_term(&term)))
                }
                (Some((operator, _)), _) => return Err(format!("line {line}: unexpected guard `{operator}` of the theory atom {name}")),
            };
            let terms = definition(&def.elements)?;
            let mut members = Vec::new();
            for it in it.elements.iter() {
                let first = self.vars.len();
                let (mut tuple, mut conds) = (Vec::new(), Vec::new());
                for it in it.tuple.iter() {
                    let term = crate::theories::resolve(it, terms).map_err(|it| format!("line {line}: {it}"))?;
                    tuple.push(self.theory_term(&term));
                }
                self.literals(&it.condition, &mut conds)?;
                for i in first..self.vars.len() {
                    self.vars[i] = format!("{} ", self.vars[i]);
                }
                members.push(TheoryMember { tuple, conds });
            }
            out.push(TheoryUse { nots, is_directive: def.kind == Kind::Directive, name, args, members, guard });
        }
        Ok(out)
    }

    fn theory_term(&mut self, term: &TheoryTerm) -> TheoryExpr {
        let list = |it: &mut Compiler, all: &[TheoryTerm]| {
            let mut out = Vec::new();
            for term in all.iter() {
                out.push(it.theory_term(term));
            }
            out
        };
        match term {
            TheoryTerm::Num(it) => TheoryExpr::Num(*it),
            TheoryTerm::Sym(it) => TheoryExpr::Sym(it.clone()),
            TheoryTerm::Str(it) => {
                let name = self.values.name(it);
                TheoryExpr::Term(Expr::Const(self.values.add(Value::Str(name))))
            }
            TheoryTerm::Inf => TheoryExpr::Sym("#inf".to_string()),
            TheoryTerm::Sup => TheoryExpr::Sym("#sup".to_string()),
            TheoryTerm::Var(it) => TheoryExpr::Term(Expr::Var(self.var(it))),
            TheoryTerm::Fun(name, all) => TheoryExpr::Fun(name.clone(), list(self, all)),
            TheoryTerm::Tuple(all) => TheoryExpr::Tuple(list(self, all)),
            TheoryTerm::List(all) => TheoryExpr::List(list(self, all)),
            TheoryTerm::Set(all) => TheoryExpr::Set(list(self, all)),
            // `resolve` leaves none.
            TheoryTerm::Mixed(_) => TheoryExpr::Tuple(Vec::new()),
        }
    }

    fn push(
        &mut self,
        target: Target,
        mut conds: Vec<Cond>,
        body: &[Literal],
        out: &mut Vec<Compiled>,
    ) -> Result<(), String> {
        if let Target::Constraint = &target {
            self.vars.clear();
        }
        self.literals(body, &mut conds)?;
        let totals = self.totals()?;
        self.add(target, conds, totals, out)
    }

    /// The members of the aggregates that wait.
    fn totals(&mut self) -> Result<Vec<Total>, String> {
        let mut out = Vec::new();
        let shared = self.vars.len();
        for (it, guards) in std::mem::take(&mut self.waiting) {
            let mut members = Vec::new();
            let mut is_used = vec![false; shared];
            for member in it.members.iter() {
                let first = self.vars.len();
                let (mut tuple, mut conds) = (Vec::new(), Vec::new());
                for term in member.tuple.iter() {
                    tuple.push(self.expr(term, &mut conds)?);
                }
                self.literals(&member.condition, &mut conds)?;
                // Any other variable is local to this member.
                for i in first..self.vars.len() {
                    self.vars[i] = format!("{} ", self.vars[i]);
                }
                let mut own = vec![false; self.vars.len()];
                for it in tuple.iter() {
                    crate::join::mark_vars(it, &mut own);
                }
                for it in conds.iter() {
                    crate::join::mark_cond(it, &mut own);
                }
                for i in 0..shared {
                    is_used[i] = is_used[i] || own[i];
                }
                members.push(Counted { place: member.place.clone(), tuple, conds });
            }
            out.push(Total {
                is_negated: it.nots != 0,
                split: it.split,
                fold: it.fold,
                members,
                guards,
                uses: (0..shared).filter(|it| is_used[*it]).collect(),
            });
        }
        Ok(out)
    }

    fn var(&mut self, name: &str) -> usize {
        for i in 0..self.vars.len() {
            if self.vars[i] == name {
                return i;
            }
        }
        self.vars.push(name.to_string());
        self.vars.len() - 1
    }

    fn fresh(&mut self) -> usize {
        // No name in a program has a space.
        let name = format!("computed {}", self.vars.len());
        self.vars.push(name);
        self.vars.len() - 1
    }

    fn literals(&mut self, all: &[Literal], conds: &mut Vec<Cond>) -> Result<(), String> {
        for literal in all.iter() {
            match literal {
                Literal::Atom(nots, atom) => {
                    let atom = self.pattern(atom, conds)?;
                    conds.push(if *nots == 0 { Cond::Pos(atom) } else { Cond::Neg(*nots, atom) });
                }
                Literal::Compare(a, Rel::Eq, Term::Range(low, high))
                | Literal::Compare(Term::Range(low, high), Rel::Eq, a) => {
                    let a = self.expr(a, conds)?;
                    let low = self.expr(low, conds)?;
                    let high = self.expr(high, conds)?;
                    conds.push(Cond::Range(a, low, high));
                }
                Literal::Compare(a, rel, b) => {
                    let a = self.expr(a, conds)?;
                    let b = self.expr(b, conds)?;
                    conds.push(Cond::Compare(a, *rel, b));
                }
                Literal::Aggregate(it) => {
                    let mut guards = Vec::new();
                    for (rel, term) in it.guards.iter() {
                        let expr = self.expr(term, conds)?;
                        guards.push((*rel, self.flat(expr, conds)));
                    }
                    self.waiting.push((it.clone(), guards));
                }
                Literal::Theory(nots, it) => self.theory_atoms.push((Some(*nots), it.clone())),
            }
        }
        Ok(())
    }

    fn pattern(&mut self, atom: &Term, conds: &mut Vec<Cond>) -> Result<Pattern, String> {
        match atom {
            Term::Sym(name) => Ok(Pattern {
                pred: self.preds.id(name, 0),
                args: Vec::new(),
            }),
            Term::Fun(name, all) => {
                let pred = self.preds.id(name, all.len());
                let mut args = Vec::new();
                for it in all.iter() {
                    let arg = self.expr(it, conds)?;
                    args.push(self.flat(arg, conds));
                }
                Ok(Pattern { pred, args })
            }
            _ => Err(format!("line {}: this isn't an atom", self.line)),
        }
    }

    /// Moves arithmetic out of an argument.
    fn flat(&mut self, expr: Expr, conds: &mut Vec<Cond>) -> Expr {
        match expr {
            Expr::Const(_) | Expr::Var(_) => expr,
            Expr::Fun(name, all) => {
                let mut args = Vec::new();
                for it in all {
                    args.push(self.flat(it, conds));
                }
                Expr::Fun(name, args)
            }
            _ => {
                let var = self.fresh();
                conds.push(Cond::Compare(Expr::Var(var), Rel::Eq, expr));
                Expr::Var(var)
            }
        }
    }

    /// The value of a term that has neither variables nor several values.
    pub fn value(&mut self, term: &Term) -> Option<u32> {
        let mut conds = Vec::new();
        let expr = self.expr(term, &mut conds).ok()?;
        if !conds.is_empty() || !self.vars.is_empty() {
            return None;
        }
        crate::join::eval(&expr, &[], self.values)
    }

    fn expr(&mut self, term: &Term, conds: &mut Vec<Cond>) -> Result<Expr, String> {
        Ok(match term {
            Term::Inf => Expr::Const(self.values.add(Value::Inf)),
            Term::Sup => Expr::Const(self.values.add(Value::Sup)),
            Term::Num(it) => Expr::Const(self.values.add(Value::Num(*it))),
            Term::Sym(it) => {
                let name = self.values.name(it);
                Expr::Const(self.values.add(Value::Sym(name)))
            }
            Term::Str(it) => {
                let name = self.values.name(it);
                Expr::Const(self.values.add(Value::Str(name)))
            }
            Term::Var(it) => Expr::Var(self.var(it)),
            Term::Fun(name, all) => {
                let mut args = Vec::new();
                for it in all.iter() {
                    args.push(self.expr(it, conds)?);
                }
                let name = self.values.name(name);
                let mut known = Vec::new();
                for it in args.iter() {
                    if let Expr::Const(it) = it {
                        known.push(*it);
                    }
                }
                if args.is_empty() {
                    Expr::Const(self.values.add(Value::Sym(name)))
                } else if known.len() == args.len() {
                    Expr::Const(self.values.add(Value::Fun(name, &known)))
                } else {
                    Expr::Fun(name, args)
                }
            }
            Term::Bin(op, a, b, at) => {
                let (outer, spot) = self.enter(term, at);
                let a = self.expr(a, conds)?;
                let b = self.expr(b, conds)?;
                self.sum = outer;
                Expr::Bin(*op, Box::new(a), Box::new(b), spot)
            }
            Term::Neg(a, at) => {
                let (outer, spot) = self.enter(term, at);
                let a = self.expr(a, conds)?;
                self.sum = outer;
                Expr::Neg(Box::new(a), spot)
            }
            Term::Not(a, at) => Expr::Not(Box::new(self.expr(a, conds)?), spot(term, at)),
            Term::Abs(a, at) => Expr::Abs(Box::new(self.expr(a, conds)?), spot(term, at)),
            Term::Range(low, high) => {
                let low = self.expr(low, conds)?;
                let high = self.expr(high, conds)?;
                let var = self.fresh();
                conds.push(Cond::Range(Expr::Var(var), low, high));
                Expr::Var(var)
            }
            Term::Call(name, all, at) => {
                let mut args = Vec::new();
                for it in all.iter() {
                    args.push(self.expr(it, conds)?);
                }
                let var = self.fresh();
                conds.push(Cond::Call(Expr::Var(var), name.clone(), args, at.clone()));
                Expr::Var(var)
            }
            Term::Pool(_) => return Err(format!("line {}: a pool isn't allowed here", self.line)),
        })
    }
}
