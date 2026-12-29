//! `not p(X, _)` says that there is no atom `p(X, ..)` at all. As in clingo, it becomes `not #p_p(X, #p)`, with the rule
//! `#p_p(V1, #p) :- p(V1, _).`

use crate::{ANY, Element, Head, Literal, Member, Rule, Term, TheoryAtom};

/// What stands in the place of `_`.
const HOLE: &str = "#p";

fn is_unnamed(it: &str) -> bool {
    it.strip_prefix('_').is_some_and(|it| it.parse::<usize>().is_ok())
}

/// Whether a `_` is in a place that can be matched.
fn has_hole(term: &Term) -> bool {
    match term {
        Term::Var(it) => is_unnamed(it),
        Term::Fun(_, all) | Term::Pool(all) => all.iter().any(has_hole),
        _ => false,
    }
}

/// The atoms that this one stands for, if there is a `_` in a pool of it. Other pools stay.
fn without_pools(term: &Term) -> Vec<Term> {
    match term {
        Term::Pool(all) if has_hole(term) => all.iter().flat_map(without_pools).collect(),
        Term::Fun(name, all) if has_hole(term) => {
            let mut lists: Vec<Vec<Term>> = vec![Vec::new()];
            for it in all.iter() {
                let options = without_pools(it);
                lists = lists.iter().flat_map(|old| options.iter().map(move |it| old.iter().chain([it]).cloned().collect())).collect();
            }
            lists.into_iter().map(|it| Term::Fun(name.clone(), it)).collect()
        }
        _ => vec![term.clone()],
    }
}

/// The arguments of the new atom, and with variables instead of all that has no `_`, those of the rule's head and body.
fn split(term: &Term, count: &mut usize, holes: &mut usize) -> (Term, Term, Term) {
    match term {
        Term::Var(it) if is_unnamed(it) => {
            *holes += 1;
            (Term::Sym(HOLE.to_string()), Term::Sym(HOLE.to_string()), Term::Var(format!("_{holes}")))
        }
        Term::Fun(name, all) if has_hole(term) => {
            let (mut used, mut head, mut body) = (Vec::new(), Vec::new(), Vec::new());
            for it in all.iter() {
                let (a, b, c) = split(it, count, holes);
                used.push(a);
                head.push(b);
                body.push(c);
            }
            (Term::Fun(name.clone(), used), Term::Fun(name.clone(), head), Term::Fun(name.clone(), body))
        }
        _ => {
            *count += 1;
            let it = Term::Var(format!("V{count}"));
            (term.clone(), it.clone(), it)
        }
    }
}

fn renamed(term: Term) -> Term {
    match term {
        Term::Fun(name, all) => Term::Fun(format!("{ANY}{name}"), all),
        _ => term,
    }
}

struct Work<'a> {
    rule: &'a Rule,
    more: Vec<Rule>,
}

impl<'a> Work<'a> {
    fn term(&mut self, term: &mut Term) {
        if let Term::Pool(all) = term {
            all.iter_mut().for_each(|it| self.term(it));
            return;
        }
        if !has_hole(term) || matches!(term, Term::Var(_)) {
            return;
        }
        let mut all = without_pools(term);
        if all.len() > 1 {
            all.iter_mut().for_each(|it| self.term(it));
            *term = Term::Pool(all);
            return;
        }
        let (used, head, body) = split(term, &mut 0, &mut 0);
        *term = renamed(used);
        let rule = Rule {
            line: self.rule.line,
            place: self.rule.place.clone(),
            part: self.rule.part,
            head: Head::Atom(renamed(head)),
            body: vec![Literal::Atom(0, body)],
        };
        self.more.push(rule);
    }

    fn literals(&mut self, all: &mut [Literal]) {
        for it in all.iter_mut() {
            match it {
                Literal::Atom(nots, term) if *nots > 0 => self.term(term),
                Literal::Atom(_, _) | Literal::Compare(_, _, _) => {}
                Literal::Aggregate(it) => it.members.iter_mut().for_each(|it| self.member(it)),
                Literal::Theory(_, it) => self.theory(it),
            }
        }
    }

    fn member(&mut self, it: &mut Member) {
        // In `{not p(X, _)}`, the tuple has the atom too.
        let own = it.condition.iter().position(|of| matches!(of, Literal::Atom(nots, term) if it.is_atom && *nots > 0 && it.tuple.get(1) == Some(term)));
        self.literals(&mut it.condition);
        if let Some(Literal::Atom(_, term)) = own.map(|at| &it.condition[at]) {
            it.tuple[1] = term.clone();
        }
    }

    fn theory(&mut self, it: &mut TheoryAtom) {
        it.elements.iter_mut().for_each(|it| self.literals(&mut it.condition));
    }

    fn elements(&mut self, all: &mut [Element]) {
        all.iter_mut().for_each(|it| self.literals(&mut it.condition));
    }
}

/// The rule without `_` in atoms after `not`, and the rules that this needs. `None` if it has none of these.
pub fn without_unnamed(rule: &Rule) -> Option<(Rule, Vec<Rule>)> {
    let mut out = rule.clone();
    let mut work = Work { rule, more: Vec::new() };
    work.literals(&mut out.body);
    match &mut out.head {
        Head::Constraint | Head::Atom(_) => {}
        Head::Choice { elements, limit, .. } => {
            work.elements(elements);
            limit.iter_mut().flat_map(|it| it.members.iter_mut()).for_each(|it| work.member(it));
        }
        Head::Either(elements) => {
            elements.iter_mut().for_each(|it| work.term(&mut it.atom));
            work.elements(elements);
        }
        Head::Theory(it) => work.theory(it),
    }
    if work.more.is_empty() { None } else { Some((out, work.more)) }
}
