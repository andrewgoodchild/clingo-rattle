//! Brings the rules into clauses, with variables for bodies and counts, and says what each of these means for a proof.

use crate::cards::Cards;
use crate::proof::{Hidden, Kinds, Meaning, Names, Why};
use crate::solver::{Lit, Solver, negate};
use minimal::Either;
use stable::{Head, Rule};
use tables::{Ids, Lists, components, hash};

/// A rule that an atom is a head of.
#[derive(Clone)]
pub(crate) struct Support {
    /// Those of `eithers` come after the others.
    pub(crate) rule: usize,
    /// What the rule needs for this head.
    pub(crate) body: Lit,
}

pub(crate) struct Builder<'a> {
    pub(crate) solver: Solver,
    /// A literal that is always true.
    pub(crate) yes: Lit,
    pub(crate) bodies: Bodies,
    /// What each atom without a name stands for, if it isn't about a sum. This and `is_wish` are only for proofs.
    pub(crate) hidden: Vec<Option<Meaning>>,
    /// Which atoms are about sums.
    pub(crate) kinds: &'a Kinds,
    /// Which of them the ground program's text has as `a : c`.
    pub(crate) is_wish: Vec<bool>,
    /// If a body has this sum, then it comes before the others in the meaning.
    pub(crate) leading: usize,
    /// What each variable means, if a proof is wanted.
    pub(crate) meanings: Vec<Meaning>,
    /// The atoms that are counted.
    pub(crate) lists: Vec<Vec<usize>>,
    /// The bounds of choices, if no proof is wanted.
    pub(crate) cards: Cards,
}

/// The different bodies of rules.
pub struct Bodies {
    pub(crate) lits: Vec<Lit>,
    /// The atoms of each, first the positive ones.
    pub(crate) atoms: Lists,
    /// How many of these are positive.
    pub(crate) counts: Vec<u32>,
    pub(crate) ids: Ids,
}

fn body_hash(count: usize, atoms: impl Iterator<Item = u32>) -> u64 {
    hash(count as u32, atoms)
}

impl Bodies {
    pub fn len(&self) -> usize {
        self.lits.len()
    }

    /// The literal that says whether it holds.
    pub fn lit(&self, body: usize) -> Lit {
        self.lits[body]
    }

    /// The literals that it consists of.
    pub(crate) fn all(&self, body: usize) -> Vec<Lit> {
        let count = self.counts[body] as usize;
        self.atoms.of(body).iter().enumerate().map(|(i, it)| 2 * *it as usize + (i >= count) as usize).collect()
    }

    pub fn pos(&self, body: usize) -> &[u32] {
        &self.atoms.of(body)[..self.counts[body] as usize]
    }

    pub(crate) fn find(&self, hash: u64, rule: &Rule) -> Option<usize> {
        let is_it = |it: u32| {
            let all = self.atoms.of(it as usize);
            self.counts[it as usize] as usize == rule.pos.len()
                && all.len() == rule.pos.len() + rule.neg.len()
                && all.iter().zip(rule.pos.iter().chain(rule.neg.iter())).all(|(a, b)| *a as usize == *b)
        };
        self.ids.find(hash, is_it).map(|it| it as usize)
    }

    pub(crate) fn add(&mut self, hash: u64, rule: &Rule, lit: Lit) -> usize {
        let id = self.lits.len();
        self.lits.push(lit);
        self.counts.push(rule.pos.len() as u32);
        self.atoms.push(rule.pos.iter().chain(rule.neg.iter()).copied());
        let (atoms, counts) = (&self.atoms, &self.counts);
        self.ids.add(hash, id as u32, |it| body_hash(counts[it as usize] as usize, atoms.of(it as usize).iter().copied()));
        id
    }
}

/// The bodies of each atom, each once and in order.
pub(crate) fn grouped(atoms: usize, mut pairs: Vec<(u32, u32)>) -> Lists {
    pairs.sort();
    pairs.dedup();
    Lists::from(atoms, |add| pairs.iter().for_each(|it| add(it.0 as usize, it.1 as usize)))
}

/// An atom without a name that isn't about a sum stands for `not` of another, or else a constant is left of that.
pub(crate) fn hidden(rules: &[Rule], names: &Names) -> Vec<Option<Meaning>> {
    let mut out = Vec::new();
    for (atom, is_named) in names.is_named.iter().enumerate() {
        out.push(if !is_named && names.hidden.of(atom) == Hidden::No { Some(Meaning::Never) } else { None });
    }
    for rule in rules.iter() {
        if let Head::Atom(atom) = &rule.head {
            if out[*atom].is_some() {
                out[*atom] = Some(Meaning::All(rule.neg.iter().map(|it| (*it, false)).collect()));
            }
        }
    }
    out
}

impl<'a> Builder<'a> {
    pub(crate) fn add_var(&mut self, meaning: Meaning) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(meaning);
        }
        self.solver.add_var()
    }

    /// What a body means, without atoms that have no names.
    pub(crate) fn meaning(&self, rule: &Rule) -> Meaning {
        let mut all: Vec<(usize, bool)> = Vec::new();
        if self.solver.log.is_none() {
            return Meaning::Never;
        }
        // Sums come last, and those of conditional literals after all others, as in the ground program's text.
        let is_plain = |it: &usize| self.kinds.of(*it) == Hidden::No;
        for atom in rule.pos.iter().filter(|it| is_plain(*it)) {
            match &self.hidden[*atom] {
                None => all.push((*atom, true)),
                Some(Meaning::All(of)) if of.is_empty() => {}
                Some(Meaning::All(of)) => all.push((of[0].0, false)),
                Some(_) => return Meaning::Never,
            }
        }
        let mut sums: Vec<(usize, bool)> = Vec::new();
        sums.extend(rule.pos.iter().filter(|it| !is_plain(*it) && !self.is_wish[**it]).map(|it| (*it, true)));
        for atom in rule.neg.iter() {
            if !is_plain(atom) {
                sums.insert(if *atom == self.leading { 0 } else { sums.len() }, (*atom, false));
                continue;
            }
            match &self.hidden[*atom] {
                None => all.push((*atom, false)),
                Some(Meaning::All(of)) if of.is_empty() => return Meaning::Never,
                Some(Meaning::All(of)) if is_plain(&of[0].0) => all.push((of[0].0, true)),
                Some(Meaning::All(of)) => sums.push((of[0].0, true)),
                Some(_) => {}
            }
        }
        all.append(&mut sums);
        all.extend(rule.pos.iter().filter(|it| self.is_wish[**it]).map(|it| (*it, true)));
        Meaning::All(all)
    }

    /// Whether the body has `not` of an atom without a name that is always true. The ground program's text omits that rule.
    pub(crate) fn is_omitted(&self, rule: &Rule) -> bool {
        match self.meaning(rule) {
            Meaning::Never => true,
            _ => false,
        }
    }

    pub(crate) fn body(&mut self, rule: &Rule) -> usize {
        let hash = body_hash(rule.pos.len(), rule.pos.iter().chain(rule.neg.iter()).map(|it| *it as u32));
        if let Some(it) = self.bodies.find(hash, rule) {
            return it;
        }
        let mut lits: Vec<Lit> = Vec::new();
        lits.extend(rule.pos.iter().map(|it| 2 * *it));
        lits.extend(rule.neg.iter().map(|it| 2 * *it + 1));
        let lit = if lits.is_empty() {
            self.yes
        } else if lits.len() == 1 {
            lits[0]
        } else {
            let meaning = self.meaning(rule);
            let lit = 2 * self.add_var(meaning);
            let mut all = vec![lit];
            for it in lits {
                self.solver.add(&[negate(lit), it], Why::Meaning);
                all.push(negate(it));
            }
            self.solver.add(&all, Why::Meaning);
            lit
        };
        self.bodies.add(hash, rule, lit)
    }

    /// Says that a body is false, without a variable for it unless it has one.
    pub(crate) fn forbid(&mut self, rule: &Rule, why: Why) {
        if self.solver.is_closed {
            // The log ends with this.
            return;
        }
        let hash = body_hash(rule.pos.len(), rule.pos.iter().chain(rule.neg.iter()).map(|it| *it as u32));
        if let Some(it) = self.bodies.find(hash, rule) {
            self.solver.add(&[negate(self.bodies.lit(it))], why);
            return;
        }
        let mut clause: Vec<Lit> = Vec::new();
        clause.extend(rule.pos.iter().map(|it| 2 * *it + 1));
        clause.extend(rule.neg.iter().map(|it| 2 * *it));
        if self.solver.log.is_none() {
            self.solver.add(&clause, why);
            return;
        }
        if clause.len() < 2 {
            let clause = if clause.is_empty() { vec![negate(self.yes)] } else { clause };
            self.solver.add(&clause, why);
            return;
        }
        // Only the proof has a variable for the body.
        let meaning = self.meaning(rule);
        let body = 2 * self.add_var(meaning);
        self.solver.fix(body / 2);
        let no = self.solver.note(&[negate(body)], why);
        let mut whole = vec![body];
        whole.extend_from_slice(&clause);
        let whole = self.solver.note(&whole, Why::Meaning);
        self.solver.add(&clause, Why::Follows(vec![no, whole]));
    }

    /// Literals that say whether at least 1, 2 and up to `most` of these are true. Each is fixed by them.
    pub(crate) fn count(&mut self, atoms: &[usize], most: usize) -> Vec<Lit> {
        let list = self.lists.len();
        self.lists.push(atoms.to_vec());
        let no = negate(self.yes);
        let mut row = vec![no; most + 1];
        row[0] = self.yes;
        for i in 0..atoms.len() {
            let lit = 2 * atoms[i];
            let mut next = row.clone();
            for j in 1..=most {
                let (same, less) = (row[j], row[j - 1]);
                if less == no {
                    break;
                }
                let it = 2 * self.add_var(Meaning::Count(list, i + 1, j));
                self.solver.add(&[negate(same), it], Why::Count);
                self.solver.add(&[negate(less), negate(lit), it], Why::Count);
                self.solver.add(&[negate(it), same, less], Why::Count);
                self.solver.add(&[negate(it), same, lit], Why::Count);
                next[j] = it;
            }
            row = next;
        }
        row
    }

    pub(crate) fn bounds(&mut self, body: Lit, atoms: &[usize], lower: usize, upper: usize, is_omitted: bool) {
        let why = || if is_omitted { Why::Meaning } else { Why::Bounds };
        let lits: Vec<Lit> = atoms.iter().map(|it| 2 * *it).collect();
        let not_body = negate(body);
        if lower > lits.len() || lower > upper {
            self.solver.add(&[not_body], why());
            return;
        }
        if lower == 1 {
            let mut all = vec![not_body];
            all.extend_from_slice(&lits);
            self.solver.add(&all, why());
        }
        let mut most = if lower > 1 { lower } else { 0 };
        if upper == 0 {
            for it in lits.iter() {
                self.solver.add(&[not_body, negate(*it)], why());
            }
        } else if upper == 1 && lits.len() <= 6 {
            for i in 0..lits.len() {
                for j in 0..i {
                    self.solver.add(&[not_body, negate(lits[i]), negate(lits[j])], why());
                }
            }
        } else if upper < lits.len() {
            most = most.max(upper + 1);
        }
        if most == 0 {
            return;
        }
        if self.solver.log.is_none() {
            if lower > 1 {
                self.cards.add(body, lits.iter().map(|it| negate(*it)), lits.len() - lower);
            }
            if upper < most {
                self.cards.add(body, lits.iter().copied(), upper);
            }
            return;
        }
        let row = self.count(atoms, most);
        if lower > 1 {
            self.solver.add(&[not_body, row[lower]], why());
        }
        if upper < most {
            self.solver.add(&[not_body, negate(row[upper + 1])], why());
        }
    }
}

/// Why the clauses hold that say what an atom about a sum means.
pub(crate) fn defined(kind: Hidden) -> Option<Why> {
    match kind {
        Hidden::No => None,
        Hidden::Item(sum, at) => Some(Why::Item(sum, at)),
        Hidden::Sum(sum, count, _) => Some(Why::Next(sum, count - 1)),
    }
}

/// If a sum has more atoms than this for each of its items, then `Sums` works it out in proofs too. With fewer, its rules
/// make for a shorter proof.
const MOST_TOTALS: usize = 10;

/// Whether `Sums` works out what this atom says.
pub(crate) fn is_native(kind: Hidden, natives: &[bool]) -> bool {
    match kind {
        Hidden::Sum(sum, _, _) => natives[sum],
        _ => false,
    }
}

pub(crate) fn natives(names: &Names, is_proving: bool) -> Vec<bool> {
    let mut counts = vec![0; names.weights.len()];
    for (_, it) in names.hidden.iter() {
        if let Hidden::Sum(sum, _, _) = it {
            counts[sum] += 1;
        }
    }
    // Only rules can tell what depends on itself.
    (0..counts.len()).map(|it| !names.recursive[it] && counts[it] > if is_proving { MOST_TOTALS * names.weights[it].len() } else { 0 }).collect()
}

/// The number of each atom's loop, where an atom leads to what its rules need. One that is in no loop has a number of its
/// own.
pub(crate) fn loops_of(rules: &[Rule], eithers: &[Either], atoms: usize) -> Vec<usize> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); atoms];
    for rule in rules.iter() {
        match &rule.head {
            Head::Constraint => {}
            Head::Atom(atom) => edges[*atom].extend_from_slice(&rule.pos),
            Head::Among(choice) => choice.atoms.iter().for_each(|it| edges[*it].extend_from_slice(&rule.pos)),
        }
    }
    for it in eithers.iter() {
        it.heads.iter().for_each(|atom| edges[*atom].extend_from_slice(&it.pos));
    }
    let mut out = vec![0; atoms];
    for (i, all) in components::find(&edges).iter().enumerate() {
        all.iter().for_each(|it| out[*it] = i);
    }
    out
}

/// The atoms that a rule needs. Those of `eithers` have numbers after the others.
pub(crate) fn pos_of<'a>(rules: &'a [Rule], eithers: &'a [Either], i: usize) -> &'a [usize] {
    match rules.get(i) {
        Some(it) => &it.pos,
        None => &eithers[i - rules.len()].pos,
    }
}
