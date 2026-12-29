//! Puts the values of constants into rules.

use super::fixed;
use std::collections::HashMap;
use text::{Aggregate, Element, Head, Literal, Member, Rule, Term, TheoryAtom, TheoryElement, TheoryTerm};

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

    pub(super) fn replace(&self, term: &Term) -> Term {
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
                is_chosen: member.is_chosen,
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

    pub(super) fn in_rule(&self, rule: &Rule) -> Rule {
        let head = match &rule.head {
            Head::Constraint => Head::Constraint,
            Head::Atom(atom) => Head::Atom(self.in_atom(atom)),
            Head::Choice {
                lower,
                elements,
                upper,
                limit,
            } => {
                Head::Choice {
                    lower: lower.as_ref().map(|it| self.replace(it)),
                    elements: self.in_elements(elements),
                    upper: upper.as_ref().map(|it| self.replace(it)),
                    limit: limit.as_ref().map(|it| self.in_aggregate(it)),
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
