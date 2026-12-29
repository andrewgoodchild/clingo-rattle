//! Rules with pools as several without.

use text::{Aggregate, Element, Literal, Member, Rel, Term, TheoryAtom, TheoryElement};

/// These elements without pools.
pub(super) fn unpool_elements(elements: &[Element]) -> Vec<(Term, Vec<Literal>)> {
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
pub(super) fn unpool(term: &Term) -> Vec<Term> {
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

pub(super) fn pairs(a: &Term, b: &Term) -> Vec<(Term, Term)> {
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
                        is_chosen: member.is_chosen,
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

pub(super) fn negated(rel: Rel) -> Rel {
    match rel {
        Rel::Eq => Rel::Ne,
        Rel::Ne => Rel::Eq,
        Rel::Lt => Rel::Ge,
        Rel::Le => Rel::Gt,
        Rel::Gt => Rel::Le,
        Rel::Ge => Rel::Lt,
    }
}

pub(super) fn unpool_literals(all: &[Literal]) -> Vec<Vec<Literal>> {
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

pub(super) fn unpool_theory(it: &TheoryAtom) -> Vec<TheoryAtom> {
    let mut elements = Vec::new();
    for it in it.elements.iter() {
        for condition in unpool_literals(&it.condition) {
            elements.push(TheoryElement { tuple: it.tuple.clone(), condition });
        }
    }
    let names = unpool(&it.name).into_iter();
    names.map(|name| TheoryAtom { place: it.place.clone(), name, elements: elements.clone(), guard: it.guard.clone() }).collect()
}
