//! Makes what a search needs from the ground program.

use crate::{Control, literals, modifier};
use crate::solving::{OptMode, Request, Solving};
use grounder::{External, Hidden, Topic};
use search::{Hint, Lit, Mode, Names, Parts};
use stable::{Choice, Head, Rule};
use std::collections::HashMap;
use std::rc::Rc;

/// A ground program in the form that the search takes.
pub struct Prepared {
    pub rules: Rc<Vec<Rule>>,
    pub eithers: Vec<minimal::Either>,
    /// How many atoms there are.
    pub count: usize,
    /// These and the texts of sums are only there if a proof is wanted.
    pub(crate) atoms: Vec<String>,
    pub is_named: Vec<bool>,
    pub(crate) hidden: search::Kinds,
    pub(crate) sums: Vec<String>,
    pub(crate) wishes: Vec<bool>,
    pub(crate) weights: Vec<Vec<(i64, usize, bool)>>,
    pub(crate) recursive: Vec<bool>,
    pub(crate) parts: Vec<Parts>,
    pub(crate) extra: usize,
    pub(crate) costs: Vec<(usize, i64, i64)>,
    /// Which atoms `#show` lets through.
    pub shown: Vec<bool>,
    pub(crate) edges: Vec<(usize, usize, Lit)>,
    pub(crate) hints: Vec<Hint>,
    pub(crate) projected: Option<Vec<usize>>,
    pub(crate) assumed: Vec<Lit>,
    /// The atoms that stand for what `#show t : body.` shows.
    pub(crate) terms: Vec<usize>,
}

impl Prepared {
    pub fn names(&self) -> Names<'_> {
        Names {
            atoms: &self.atoms,
            is_named: &self.is_named,
            hidden: &self.hidden,
            sums: &self.sums,
            wishes: &self.wishes,
            weights: &self.weights,
            recursive: &self.recursive,
            parts: &self.parts,
            extra: self.extra,
            costs: &self.costs,
        }
    }

    /// The literal that is always true.
    pub fn yes(&self) -> Lit {
        2 * self.count
    }

    /// The atoms that say what is shown of an answer.
    pub(crate) fn seen(&self) -> Vec<usize> {
        let mut out: Vec<usize> = (0..self.count).filter(|it| self.shown[*it]).collect();
        out.extend_from_slice(&self.terms);
        out
    }
}

impl Control {
    pub(crate) fn always(&mut self) -> usize {
        if let Some(it) = self.always {
            return it;
        }
        let atom = self.grounder.add_nameless();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos: Vec::new(), neg: Vec::new() });
        self.always = Some(atom);
        atom
    }

    /// One literal for all of these.
    pub(crate) fn conjunction(&mut self, lits: &[Lit]) -> Option<Lit> {
        if lits.len() <= 1 {
            return lits.first().copied();
        }
        let atom = self.grounder.add_nameless();
        let pos = lits.iter().filter(|it| **it % 2 == 0).map(|it| *it / 2).collect();
        let neg = lits.iter().filter(|it| **it % 2 == 1).map(|it| *it / 2).collect();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos, neg });
        Some(2 * atom)
    }

    /// Makes an atom for each term that is shown on some condition, so that the search can tell which are consequences, or
    /// tell answers apart by them.
    fn name_terms(&mut self) {
        for i in self.named_terms.0..self.grounder.directives.len() {
            let it = self.grounder.directives[i].clone();
            if it.topic == Topic::Show {
                self.name_term(self.text_of(it.terms[0]), &literals(&it.pos, &it.neg));
            }
        }
        for i in self.named_terms.1..self.outputs.len() {
            let (text, _, lits) = self.outputs[i].clone();
            self.name_term(text, &lits);
        }
        self.named_terms = (self.grounder.directives.len(), self.outputs.len());
        for it in self.grounder.rules().iter().filter(|it| it.pos.is_empty() && it.neg.is_empty()) {
            if let Head::Atom(atom) = it.rule().head {
                self.certain.insert(atom);
            }
        }
    }

    fn name_term(&mut self, text: String, lits: &[Lit]) {
        let atom = match self.term_atoms.get(&text) {
            Some(it) => *it,
            None => {
                let atom = self.grounder.add_nameless();
                self.term_atoms.insert(text, atom);
                atom
            }
        };
        let of = |sign: usize| lits.iter().filter(|it| **it % 2 == sign).map(|it| *it / 2).collect();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos: of(0), neg: of(1) });
    }

    /// Puts all that was grounded so far into the form that the search takes.
    /// What holds in every answer, whatever values external atoms get, as far as that shows without a search.
    pub fn settled(&mut self) -> Result<Vec<Option<bool>>, String> {
        self.is_open = true;
        let prepared = self.prepare();
        self.is_open = false;
        let prepared = prepared?;
        let names = prepared.names();
        let mut solving = Solving::new(&prepared, &names, &self.config, Request { is_settling: true, ..Request::default() })?;
        solving.search.simplify();
        Ok(solving.search.settled().cloned().unwrap_or_default())
    }

    pub fn prepare(&mut self) -> Result<Prepared, String> {
        // No atom has this number, so it is made one that is true once the number of atoms is known.
        const ALWAYS: Lit = usize::MAX - 1;
        if self.is_proving && self.grounder.is_beyond_proofs() {
            return Err("a proof isn't supported yet for an aggregate that depends on its own rule's head and has `!=`, negative numbers or a condition there, and for a pool with variables of its condition in a disjunction".to_string());
        }
        while self.seen < self.grounder.directives.len() {
            let it = self.grounder.directives[self.seen].clone();
            self.seen += 1;
            if it.topic == Topic::Edge {
                let lit = self.conjunction(&literals(&it.pos, &it.neg)).unwrap_or(ALWAYS);
                self.edges.push((it.terms[0], it.terms[1], lit));
            }
        }
        for (from, to, lits) in self.links[self.linked..].to_vec() {
            let lit = self.conjunction(&lits).unwrap_or(ALWAYS);
            let values = &mut self.grounder.values;
            let ends = (values.add(grounder::values::Value::Num(from)), values.add(grounder::values::Value::Num(to)));
            self.edges.push((ends.0, ends.1, lit));
        }
        self.linked = self.links.len();

        if self.config.mode()? != Mode::Answers || self.config.projects(false)?.is_some() {
            self.name_terms();
        }
        self.grounder.exclude_opposites();
        let grounder = &self.grounder;
        let count = grounder.len();
        let eithers = grounder.whole_eithers();
        let mut whole = grounder.whole_rules();
        let mut has_rule = vec![false; count];
        for it in grounder.rules().iter() {
            it.each_head(|it| has_rule[it] = true);
        }
        for it in whole.iter() {
            match &it.head {
                Head::Constraint => {}
                Head::Atom(it) => has_rule[*it] = true,
                Head::Among(it) => it.atoms.iter().for_each(|it| has_rule[*it] = true),
            }
        }
        eithers.iter().for_each(|it| it.heads.iter().for_each(|it| has_rule[*it] = true));
        let mut more = Vec::new();
        let free = |atom: usize| Head::Among(Choice { atoms: vec![atom], lower: 0, upper: usize::MAX });
        for (atom, value) in self.grounder.externals.iter() {
            if has_rule[*atom] {
                continue;
            }
            let head = match value {
                External::True | External::False if self.is_open => free(*atom),
                External::True => Head::Atom(*atom),
                External::Free => free(*atom),
                External::False | External::Released => continue,
            };
            more.push(Rule { head, pos: Vec::new(), neg: Vec::new() });
        }
        for (_, atom) in self.grounder.theory.atoms.iter() {
            if let Some(atom) = atom {
                if !has_rule[*atom] {
                    more.push(Rule { head: free(*atom), pos: Vec::new(), neg: Vec::new() });
                }
            }
        }
        // The last rules are of another kind.
        let extra = whole.len();
        more.append(&mut whole);

        let (choice, _) = self.config.opt_mode()?;
        let costs = if choice == OptMode::Ignore { Vec::new() } else { self.grounder.costs() };
        let mut nodes: HashMap<u32, usize> = HashMap::new();
        let mut edges = Vec::new();
        for (from, to, lit) in self.edges.iter() {
            let mut ends = [0, 0];
            for (i, it) in [*from, *to].iter().enumerate() {
                let next = nodes.len();
                ends[i] = *nodes.entry(*it).or_insert(next);
            }
            edges.push((ends[0], ends[1], if *lit == ALWAYS { 2 * count } else { *lit }));
        }
        let mut hints = self.hints.clone();
        let mut projected = self.projected.clone();
        if let Some(all) = &self.program.projected {
            // Without an atom, it is as if there were no `#project`.
            for atom in 0..count {
                if let Some((name, at)) = self.grounder.atom_of(atom) {
                    if all.iter().any(|it| it.0 == name && it.1 == at.len()) {
                        projected.get_or_insert_with(Vec::new).push(atom);
                    }
                }
            }
        }
        for (i, it) in self.grounder.directives.iter().enumerate() {
            match (it.topic, it.atom) {
                (Topic::Project, _) if i < self.seen_projections => {}
                (Topic::Project, Some(atom)) => projected.get_or_insert_with(Vec::new).push(atom),
                (Topic::Heuristic, Some(atom)) => hints.extend(self.hint(atom, &it.terms, literals(&it.pos, &it.neg))),
                _ => {}
            }
        }
        if let Some(all) = &mut projected {
            all.sort();
            all.dedup();
        }
        let grounder = &self.grounder;
        let hidden = grounder.kinds().map(|it| match it {
            Hidden::No | Hidden::Not(_) | Hidden::Differs(_, _) => search::Hidden::No,
            Hidden::Item(sum, at) => search::Hidden::Item(sum, at),
            Hidden::Sum(sum, count, least) => search::Hidden::Sum(sum, count, least),
        });
        let parts = grounder.disjunctions().iter().map(|it| Parts {
            atoms: it.heads.iter().map(|it| it.atom).collect(),
            needs: it.needs.clone(),
            some: it.some,
        });
        let atoms: Vec<String> = if self.is_proving { (0..count).map(|it| grounder.name_of(it)).collect() } else { Vec::new() };
        let (sums, wishes) = if self.is_proving { grounder.texts(&atoms) } else { (Vec::new(), Vec::new()) };
        Ok(Prepared {
            hidden: search::Kinds::new(hidden),
            parts: parts.collect(),
            wishes: wishes.iter().map(|it| it.is_some()).collect(),
            is_named: (0..count).map(|it| grounder.is_named(it)).collect(),
            weights: grounder.weights(),
            recursive: grounder.recursive(),
            shown: grounder.shown(&self.program),
            rules: self.grounder.lend_rules(more),
            eithers,
            count,
            atoms,
            sums,
            extra,
            costs,
            edges,
            hints,
            projected,
            assumed: self.assumed.clone(),
            terms: {
                let mut all: Vec<usize> = self.term_atoms.values().copied().collect();
                all.sort();
                all
            },
        })
    }

    /// `#heuristic` with these values: the bias, the priority and the modifier.
    pub fn hint(&self, atom: usize, terms: &[u32], when: Vec<Lit>) -> Option<Hint> {
        let values = &self.grounder.values;
        let number = |it: u32| if let grounder::values::Value::Num(it) = values.get(it) { Some(it) } else { None };
        let mut name = String::new();
        values.show(terms[2], &mut name);
        let modifier = modifier(&name)?;
        Some(Hint { atom, modifier, bias: number(terms[0])?, priority: number(terms[1])?, when })
    }
}
