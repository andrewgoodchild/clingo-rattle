//! Heads: atoms with pools, disjunctions, choices and their bounds.

use crate::{ALL, Aggregate, Element, Fold, Head, Literal, Member, Op, Place, Rel, Term, tree};
use crate::tree::{Conditional, Expr, Members};
use super::{Lower, Reading, flipped, unsupported};
use super::chains::{against, apart, comparison_variables, conditional, has_many, has_pool, shared_variables, variables, ways};

impl Lower<'_, '_> {
    /// A disjunction with heads such as `p(1..2)`, of which all have to be true together, as several without.
    pub(super) fn spread(&mut self, elements: &[Element], body: &[Literal], line: usize) -> Vec<(Vec<Element>, Vec<Literal>)> {
        let is_plain = |it: &[Element]| it.len() == 1 && it[0].condition.is_empty();
        if is_plain(elements) || !elements.iter().any(|it| has_many(&it.atom)) {
            return vec![(elements.to_vec(), Vec::new())];
        }
        let shared = shared_variables(body);
        let mut out: Vec<(Vec<Element>, Vec<Literal>)> = vec![(Vec::new(), Vec::new())];
        for it in elements.iter() {
            let mut own = Vec::new();
            variables(&it.atom, &mut own);
            if has_many(&it.atom) && !it.condition.is_empty() && own.iter().any(|it| !shared.contains(it)) {
                let head = self.together(it, own, line);
                out.iter_mut().for_each(|one| one.0.push(head.clone()));
                continue;
            }
            let mut next = Vec::new();
            for (atom, more) in self.singles(&it.atom) {
                for (heads, body) in out.iter() {
                    let (mut heads, mut body) = (heads.clone(), body.clone());
                    heads.push(Element { atom: atom.clone(), condition: it.condition.clone() });
                    body.extend(more.iter().cloned());
                    next.push((heads, body));
                }
            }
            out = next;
        }
        out
    }

    /// A new atom that is true exactly if all atoms are that this head stands for, for one binding of its variables.
    fn together(&mut self, it: &Element, names: Vec<String>, line: usize) -> Element {
        self.made += 1;
        let mut arguments = vec![Term::Num(self.part as i64), Term::Num(line as i64), Term::Num(self.made as i64)];
        arguments.extend(names.into_iter().map(Term::Var));
        let whole = Term::Fun(ALL.to_string(), arguments);
        let mut needs = it.condition.clone();
        let singles = self.singles(&it.atom);
        for (atom, more) in singles {
            let mut body = vec![Literal::Atom(0, whole.clone())];
            body.extend(more.iter().cloned());
            self.push(line, Place::default(), Head::Atom(atom.clone()), body);
            needs.push(if more.is_empty() { Literal::Atom(0, atom) } else { conditional(vec![Literal::Atom(0, atom)], more) });
        }
        self.push(line, Place::default(), Head::Atom(whole.clone()), needs);
        Element { atom: whole, condition: it.condition.clone() }
    }

    /// The atoms that this one stands for, each with a variable for an interval or a pool in it, and what that is.
    fn singles(&mut self, atom: &Term) -> Vec<(Term, Vec<Literal>)> {
        if let Term::Pool(all) = atom {
            let mut out = Vec::new();
            for it in all.iter() {
                out.append(&mut self.singles(it));
            }
            return out;
        }
        let mut more = Vec::new();
        vec![(self.single(atom, &mut more), more)]
    }

    fn single(&mut self, term: &Term, more: &mut Vec<Literal>) -> Term {
        match term {
            Term::Pool(_) | Term::Range(_, _) | Term::Call(_, _, _) => {
                self.made += 1;
                // Unlike `_`, this has a value of its own.
                let var = Term::Var(format!("__I{}", self.made));
                more.push(Literal::Compare(var.clone(), Rel::Eq, term.clone()));
                var
            }
            Term::Fun(name, all) => Term::Fun(name.clone(), all.iter().map(|it| self.single(it, more)).collect()),
            Term::Bin(op, a, b, at) => {
                let a = self.single(a, more);
                Term::Bin(*op, Box::new(a), Box::new(self.single(b, more)), at.clone())
            }
            Term::Neg(a, at) => Term::Neg(Box::new(self.single(a, more)), at.clone()),
            Term::Not(a, at) => Term::Not(Box::new(self.single(a, more)), at.clone()),
            Term::Abs(a, at) => Term::Abs(Box::new(self.single(a, more)), at.clone()),
            _ => term.clone(),
        }
    }

    /// These comparisons, which are a chain, with a variable for each pool or interval. So that has one value at a time, on
    /// both of its sides. `needs` gets what these variables are.
    pub(super) fn shared(&mut self, chain: Vec<Literal>, needs: &mut Vec<Literal>) -> Vec<Literal> {
        let (mut out, mut last) = (Vec::new(), None);
        for it in chain {
            out.push(match it {
                Literal::Compare(a, rel, b) => {
                    let a = match last.take() {
                        Some(it) => it,
                        None => self.single(&a, needs),
                    };
                    let b = self.single(&b, needs);
                    last = Some(b.clone());
                    Literal::Compare(a, rel, b)
                }
                _ => it,
            });
        }
        out
    }

    // Heads

    pub(super) fn head(&mut self, it: tree::Head) -> Result<Reading, String> {
        let all = match it {
            tree::Head::Aggregate(it) => return self.choice(it),
            tree::Head::Literal(it) => vec![Conditional { at: it.at, literal: it, condition: Vec::new() }],
            tree::Head::Either(_, all) => all,
            tree::Head::Theory(_) => Vec::new(),
        };
        let mut out = Reading::default();
        for it in all {
            let mut all = Vec::new();
            self.literal(it.literal, true, &mut all);
            match all.pop() {
                Some(Literal::Atom(0, atom)) => {
                    let condition = self.literals(it.condition);
                    out.elements.extend(ways(Element { atom, condition }));
                }
                Some(last) => {
                    if !it.condition.is_empty() {
                        return unsupported("a condition on such a head");
                    }
                    all.push(last);
                    out.needs.extend(comparison_variables(&all));
                    against(all, &mut out.body)?;
                }
                None => {}
            }
        }
        Ok(out)
    }

    /// The tuple by which a literal counts in `{..}`, and its conditions, once for each part of a pool. `which` is a number
    /// that no other one there has.
    pub(super) fn counted(&mut self, all: Vec<Literal>, which: usize) -> Vec<(Vec<Term>, Vec<Literal>)> {
        if let [Literal::Atom(nots, atom)] = &all[..] {
            let nots = *nots;
            let mut out = Vec::new();
            // As clingo has it, so that an atom doesn't count again.
            for (atom, mut condition) in self.singles(atom) {
                condition.push(Literal::Atom(nots, atom.clone()));
                out.push((vec![Term::Num(nots as i64), atom], condition));
            }
            return out;
        }
        // Each comparison counts on its own, and once for each value of a pool or an interval.
        let mut needs = Vec::new();
        let own = if all.len() == 1 { self.shared(all, &mut needs) } else { all };
        let mut tuple = vec![Term::Num(3 + which as i64)];
        for it in own.iter().flat_map(|it| if let Literal::Aggregate(it) = it { &it.members[0].condition[..] } else { std::slice::from_ref(it) }) {
            if let Literal::Compare(a, _, b) = it {
                if !has_many(b) {
                    tuple.extend([a.clone(), b.clone()]);
                }
            }
        }
        needs.extend(own);
        vec![(tuple, needs)]
    }

    /// `{a : c; b} >= 1`, or `#sum{1 : a : c; 2 : b} >= 1`.
    pub(super) fn choice(&mut self, it: tree::Aggregate) -> Result<Reading, String> {
        let (fold, own) = (it.fold, it.own);
        let is_set = matches!(it.members, Members::Set(_));
        let elements: Vec<(Vec<Expr>, Conditional)> = match it.members {
            Members::Set(all) => all.into_iter().map(|it| (Vec::new(), it)).collect(),
            Members::Head(all) => all,
            Members::Body(_) => Vec::new(),
        };
        let left = it.left.map(|(rel, it)| (flipped(rel), self.term(it)));
        let (mut all, mut members, mut has_others) = (Vec::new(), Vec::new(), false);
        for (tuple, it) in elements {
            let place = tuple.first().map_or(Place::default(), |it| self.place(it.at));
            let tuple: Vec<Term> = tuple.into_iter().map(|it| self.term(it)).collect();
            let mut literals = Vec::new();
            self.literal(it.literal, true, &mut literals);
            let condition = self.literals(it.condition);
            if let [Literal::Atom(0, atom)] = &literals[..] {
                all.push((Element { atom: atom.clone(), condition }, tuple, place));
                continue;
            }
            // This can't be chosen, but it counts.
            has_others = true;
            for (own, mut all) in self.counted(literals, members.len()) {
                all.extend(condition.iter().cloned());
                let tuple = if is_set { own } else { tuple.clone() };
                members.extend(apart(all).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom: false, is_chosen: false, condition }));
            }
        }
        let mut guards = Vec::new();
        guards.extend(left);
        guards.extend(it.right.map(|(rel, it)| (rel, self.term(it))));

        // As in clingo, a weight matters less if there is no guard. Then an atom can be chosen without one if it is the only
        // one here, or if no element has a condition.
        let (is_free, is_single) = (guards.is_empty(), all.len() == 1 && !has_others);
        let is_plain = is_free && !has_others && all.iter().all(|it| it.0.condition.is_empty());
        let mut elements = Vec::new();
        for (mut element, tuple, place) in all {
            let is_ignored = !is_free && fold == Fold::SumPlus && matches!(tuple.first(), Some(Term::Num(it)) if *it < 0);
            let has_weight = is_set || fold == Fold::Count || is_plain || is_free && is_single || !tuple.is_empty();
            let counted = if is_set { self.singles(&element.atom) } else { vec![(element.atom.clone(), Vec::new())] };
            for (atom, mut condition) in counted {
                condition.push(Literal::Atom(0, atom.clone()));
                condition.extend(element.condition.iter().cloned());
                let tuple = if is_set { vec![Term::Num(0), atom] } else { tuple.clone() };
                members.extend(apart(condition).into_iter().map(|condition| Member { place: place.clone(), tuple: tuple.clone(), is_atom: is_set, is_chosen: true, condition }));
            }
            if let (Fold::Sum | Fold::SumPlus, Some(it), true) = (fold, tuple.first(), is_single || !is_plain) {
                if !matches!(it, Term::Num(_)) {
                    // Only a number is a weight. Clingo tells which one isn't, and so does the sum if there is one.
                    let place = if is_free { place } else { Place::default() };
                    let same = Term::Bin(Op::Add, Box::new(it.clone()), Box::new(Term::Num(0)), place);
                    element.condition.push(Literal::Compare(same, Rel::Eq, it.clone()));
                    if fold == Fold::SumPlus && !is_free {
                        element.condition.push(Literal::Compare(it.clone(), Rel::Ge, Term::Num(0)));
                    }
                }
            }
            if has_weight && !is_ignored {
                elements.extend(ways(element));
            }
        }
        self.place_empty(&mut members, own);

        let mut out = Reading { elements, ..Reading::default() };
        let bounds = match &guards[..] {
            _ if !is_set || has_others && !guards.is_empty() => None,
            _ if guards.iter().any(|it| has_pool(&it.1)) => None,
            [] => Some((None, None)),
            [(Rel::Ge, it)] => Some((Some(it.clone()), None)),
            [(Rel::Le, it)] => Some((None, Some(it.clone()))),
            [(Rel::Eq, it)] => Some((Some(it.clone()), Some(it.clone()))),
            [(Rel::Ge, lower), (Rel::Le, upper)] => Some((Some(lower.clone()), Some(upper.clone()))),
            _ => None,
        };
        if bounds.is_none() && !guards.is_empty() {
            // If a guard has no value, there is nothing to choose either.
            for (_, it) in guards.iter() {
                let is_simple = matches!(it, Term::Num(_) | Term::Str(_) | Term::Var(_)) || matches!(it, Term::Fun(_, all) if all.is_empty());
                if !is_simple {
                    out.body.push(Literal::Compare(it.clone(), Rel::Eq, it.clone()));
                }
            }
            out.against = Some(Literal::Aggregate(Aggregate { nots: 1, fold, members, guards, split: Vec::new() }));
        }
        out.choice = Some(bounds.unwrap_or((None, None)));
        Ok(out)
    }
}
