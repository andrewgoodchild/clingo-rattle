//! Simplifies rules until each is a head and a flat list of conditions, with numbered variables.
//!
//! Constants are replaced, pools become several rules, and arithmetic or an interval inside an atom
//! moves out: `p(X+1)` becomes `p(V)` with the condition `V = X+1`.

use crate::values::{Value, Values};
use std::collections::HashMap;
use text::{Aggregate, Element, Fold, Head, Literal, Member, Op, Rel, Rule, Term};

/// A term over the numbered variables of its rule.
#[derive(Clone)]
pub enum Expr {
    Const(u32),
    Var(usize),
    Fun(u32, Vec<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Abs(Box<Expr>),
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
}

/// Its total has to meet all guards.
pub struct Total {
    /// It has `not`, once or twice, so it is read in the answer. Without, it may give a value to a variable:
    /// `X = #count{..}`.
    pub is_negated: bool,
    /// It is one of the two that an aggregate with `!=` was split into.
    pub is_split: bool,
    pub fold: Fold,
    pub members: Vec<Counted>,
    pub guards: Vec<(Rel, Expr)>,
    /// The rule's shared variables that its members have.
    pub uses: Vec<usize>,
}

pub struct Counted {
    pub tuple: Vec<Expr>,
    pub conds: Vec<Cond>,
}

pub struct Compiled {
    pub line: usize,
    pub target: Target,
    pub body: Vec<Cond>,
    pub totals: Vec<Total>,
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
    pub fn new(given: &[(String, Term)]) -> Result<Constants, String> {
        let mut out = Constants { values: HashMap::new() };
        // One may use another, whatever their order.
        for _ in 0..given.len() {
            let mut next = HashMap::new();
            for (name, term) in given.iter() {
                next.insert(name.clone(), out.replace(term));
            }
            out.values = next;
        }
        for (name, term) in given.iter() {
            if given.iter().any(|it| mentions(&out.replace(term), &it.0)) {
                return Err(format!("the constant `{name}` depends on itself"));
            }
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
            Term::Bin(op, a, b) => Term::Bin(*op, Box::new(self.replace(a)), Box::new(self.replace(b))),
            Term::Range(a, b) => Term::Range(Box::new(self.replace(a)), Box::new(self.replace(b))),
            Term::Neg(a) => Term::Neg(Box::new(self.replace(a))),
            Term::Not(a) => Term::Not(Box::new(self.replace(a))),
            Term::Abs(a) => Term::Abs(Box::new(self.replace(a))),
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
            });
        }
        out
    }

    fn in_aggregate(&self, it: &Aggregate) -> Aggregate {
        let mut members = Vec::new();
        for member in it.members.iter() {
            let mut tuple: Vec<Term> = member.tuple.iter().map(|it| self.replace(it)).collect();
            if member.is_atom {
                tuple[1] = self.in_atom(&member.tuple[1]);
            }
            members.push(Member {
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
            is_split: it.is_split,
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
        };
        Rule {
            line: rule.line,
            head,
            body: self.in_literals(&rule.body),
        }
    }
}

fn mentions(term: &Term, name: &str) -> bool {
    match term {
        Term::Sym(it) => it == name,
        Term::Fun(_, all) | Term::Pool(all) => all.iter().any(|it| mentions(it, name)),
        Term::Bin(_, a, b) | Term::Range(a, b) => mentions(a, name) || mentions(b, name),
        Term::Neg(a) | Term::Not(a) | Term::Abs(a) => mentions(a, name),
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
        Term::Fun(name, args) => {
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
            lists.into_iter().map(|it| Term::Fun(name.clone(), it)).collect()
        }
        Term::Bin(op, a, b) => pairs(a, b)
            .into_iter()
            .map(|(a, b)| Term::Bin(*op, Box::new(a), Box::new(b)))
            .collect(),
        Term::Range(a, b) => pairs(a, b)
            .into_iter()
            .map(|(a, b)| Term::Range(Box::new(a), Box::new(b)))
            .collect(),
        Term::Neg(a) => unpool(a).into_iter().map(|it| Term::Neg(Box::new(it))).collect(),
        Term::Not(a) => unpool(a).into_iter().map(|it| Term::Not(Box::new(it))).collect(),
        Term::Abs(a) => unpool(a).into_iter().map(|it| Term::Abs(Box::new(it))).collect(),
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
                        tuple,
                        is_atom: member.is_atom,
                        condition: condition.clone(),
                    });
                }
            }
        }
    }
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
                    is_split: it.nots == 0 && it.guards.iter().any(|it| it.0 == Rel::Ne),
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

/// Compiles the rules of a program, in order.
pub struct Compiler<'a> {
    pub values: &'a mut Values,
    pub preds: &'a mut Preds,
    vars: Vec<String>,
    /// Aggregates of this rule whose members wait until all shared variables are known.
    waiting: Vec<(Aggregate, Vec<(Rel, Expr)>)>,
    line: usize,
}

impl<'a> Compiler<'a> {
    pub fn new(values: &'a mut Values, preds: &'a mut Preds) -> Compiler<'a> {
        Compiler {
            values,
            preds,
            vars: Vec::new(),
            waiting: Vec::new(),
            line: 0,
        }
    }

    pub fn rule(&mut self, rule: &Rule, constants: &Constants, out: &mut Vec<Compiled>) -> Result<(), String> {
        let rule = constants.in_rule(rule);
        self.line = rule.line;
        for body in unpool_literals(&rule.body) {
            match &rule.head {
                Head::Constraint => self.push(Target::Constraint, Vec::new(), &body, out)?,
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
                                self.add(Target::Free(part.atom), conds, totals, out);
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
        self.add(Target::Bounded(lower, parts, upper), conds, totals, out);
        Ok(())
    }

    fn either(&mut self, all: &[(Term, Vec<Literal>)], body: &[Literal], out: &mut Vec<Compiled>) -> Result<(), String> {
        self.vars.clear();
        let mut conds = Vec::new();
        self.literals(body, &mut conds)?;
        let totals = self.totals()?;
        let parts = self.parts(all)?;
        self.add(Target::Either(parts), conds, totals, out);
        Ok(())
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

    fn add(&mut self, target: Target, body: Vec<Cond>, totals: Vec<Total>, out: &mut Vec<Compiled>) {
        out.push(Compiled { line: self.line, target, body, totals, vars: self.vars.clone() });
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
        self.add(target, conds, totals, out);
        Ok(())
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
                members.push(Counted { tuple, conds });
            }
            out.push(Total {
                is_negated: it.nots != 0,
                is_split: it.is_split,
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
                    Expr::Const(self.values.add(Value::Fun(name, known)))
                } else {
                    Expr::Fun(name, args)
                }
            }
            Term::Bin(op, a, b) => {
                let a = self.expr(a, conds)?;
                let b = self.expr(b, conds)?;
                Expr::Bin(*op, Box::new(a), Box::new(b))
            }
            Term::Neg(a) => Expr::Neg(Box::new(self.expr(a, conds)?)),
            Term::Not(a) => Expr::Not(Box::new(self.expr(a, conds)?)),
            Term::Abs(a) => Expr::Abs(Box::new(self.expr(a, conds)?)),
            Term::Range(low, high) => {
                let low = self.expr(low, conds)?;
                let high = self.expr(high, conds)?;
                let var = self.fresh();
                conds.push(Cond::Range(Expr::Var(var), low, high));
                Expr::Var(var)
            }
            Term::Pool(_) => return Err(format!("line {}: a pool isn't allowed here", self.line)),
        })
    }
}
