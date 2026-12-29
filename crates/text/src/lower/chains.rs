//! Bodies as rules need them: chains of comparisons apart, and what holds for all of a condition.

use crate::{Aggregate, Element, Fold, Literal, Member, Place, Rel, Term};
use super::{negated, unsupported};

/// Adds what holds if not all of these do.
pub(super) fn against(mut all: Vec<Literal>, out: &mut Vec<Literal>) -> Result<(), String> {
    if let [Literal::Aggregate(it)] = &all[..] {
        // It is `not` of a chain of comparisons.
        out.extend(it.members[0].condition.iter().cloned());
        return Ok(());
    }
    if all.iter().any(|it| matches!(it, Literal::Compare(a, _, b) if has_many(a) || has_many(b))) {
        return unsupported("an interval or a pool in a comparison in a head");
    }
    if all.len() > 1 {
        out.push(not_all(all));
        return Ok(());
    }
    match all.pop() {
        Some(Literal::Atom(nots, atom)) => out.push(Literal::Atom(3 - nots, atom)),
        Some(Literal::Compare(a, rel, b)) => out.push(Literal::Compare(a, negated(rel), b)),
        _ => {}
    }
    Ok(())
}

/// `not` of these comparisons together, as a count of one that holds if they do.
pub(super) fn not_all(all: Vec<Literal>) -> Literal {
    let members = vec![Member { place: Place::default(), tuple: vec![Term::Sym(CHAIN.to_string())], is_atom: false, is_chosen: false, condition: all }];
    Literal::Aggregate(Aggregate { nots: 1, fold: Fold::Count, members, guards: vec![(Rel::Ge, Term::Num(1))], split: Vec::new() })
}

/// The tuple by which `is_chain` knows what `not_all` gives. No program can write it.
const CHAIN: &str = "#chain";

fn is_chain(it: &Aggregate) -> bool {
    matches!(&it.members[..], [it] if matches!(&it.tuple[..], [Term::Sym(it)] if it == CHAIN))
}

/// The opposite of a comparison.
pub(super) fn opposite(it: Literal) -> Literal {
    match it {
        Literal::Compare(a, rel, b) => Literal::Compare(a, negated(rel), b),
        _ => it,
    }
}

/// Conditions of which one has to hold for this one to hold. They have no `not` of a chain, which holds if one of its
/// comparisons doesn't.
pub(super) fn apart(condition: Vec<Literal>) -> Vec<Vec<Literal>> {
    let mut out = vec![Vec::new()];
    for it in condition {
        let options = match it {
            Literal::Aggregate(it) if is_chain(&it) => it.members.into_iter().flat_map(|it| it.condition).map(opposite).collect(),
            _ => vec![it],
        };
        out = out.iter().flat_map(|old: &Vec<Literal>| options.iter().map(move |it| old.iter().chain([it]).cloned().collect())).collect();
    }
    out
}

/// The same for the condition of an element.
pub(super) fn ways(it: Element) -> Vec<Element> {
    let atom = it.atom;
    apart(it.condition).into_iter().map(|condition| Element { atom: atom.clone(), condition }).collect()
}

/// Whether this stands for several terms.
pub(super) fn has_pool(term: &Term) -> bool {
    match term {
        Term::Pool(_) => true,
        Term::Fun(_, all) | Term::Call(_, all, _) => all.iter().any(has_pool),
        Term::Bin(_, a, b, _) => has_pool(a) || has_pool(b),
        Term::Range(a, b) => has_pool(a) || has_pool(b),
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => has_pool(a),
        _ => false,
    }
}

pub(super) fn has_many(term: &Term) -> bool {
    match term {
        Term::Pool(_) | Term::Range(_, _) | Term::Call(_, _, _) => true,
        Term::Fun(_, all) => all.iter().any(has_many),
        Term::Bin(_, a, b, _) => has_many(a) || has_many(b),
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => has_many(a),
        _ => false,
    }
}

/// `literal : condition` in a body. A chain of comparisons is several literals.
pub(super) fn conditional(literal: Vec<Literal>, condition: Vec<Literal>) -> Literal {
    let mut names = Vec::new();
    for it in condition.iter().chain(&literal) {
        match it {
            Literal::Atom(_, atom) => variables(atom, &mut names),
            _ => comparison_variables(std::slice::from_ref(it)).into_iter().for_each(|it| variables(&Term::Var(it), &mut names)),
        }
    }
    let mut members = Vec::new();
    let both = condition.iter().cloned().chain(literal).collect();
    for (first, all) in [(1, condition), (0, both)] {
        let mut tuple = vec![Term::Num(first)];
        tuple.extend(names.iter().map(|it| Term::Var(it.clone())));
        members.extend(apart(all).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom: false, is_chosen: false, condition }));
    }
    Literal::Aggregate(Aggregate { nots: 0, fold: Fold::All, members, guards: Vec::new(), split: Vec::new() })
}

/// The variables that a whole rule with this body shares.
pub(super) fn shared_variables(body: &[Literal]) -> Vec<String> {
    let mut out = Vec::new();
    for it in body.iter() {
        match it {
            Literal::Atom(_, atom) => variables(atom, &mut out),
            Literal::Compare(a, _, b) => {
                variables(a, &mut out);
                variables(b, &mut out);
            }
            Literal::Aggregate(it) => it.guards.iter().for_each(|it| variables(&it.1, &mut out)),
            Literal::Theory(_, it) => variables(&it.name, &mut out),
        }
    }
    out
}

/// The variables of comparisons, also of those in `not` of a chain.
pub(super) fn comparison_variables(all: &[Literal]) -> Vec<String> {
    let mut out = Vec::new();
    for it in all.iter() {
        match it {
            Literal::Atom(_, _) | Literal::Theory(_, _) => {}
            Literal::Compare(_, _, _) => out.extend(shared_variables(std::slice::from_ref(it))),
            Literal::Aggregate(it) => it.members.iter().for_each(|it| out.extend(comparison_variables(&it.condition))),
        }
    }
    out
}

/// Adds the names of a term's variables, each once.
pub(super) fn variables(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(it) => {
            if !out.contains(it) {
                out.push(it.clone());
            }
        }
        Term::Fun(_, all) | Term::Pool(all) | Term::Call(_, all, _) => {
            for it in all.iter() {
                variables(it, out);
            }
        }
        Term::Bin(_, a, b, _) | Term::Range(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => variables(a, out),
        _ => {}
    }
}
