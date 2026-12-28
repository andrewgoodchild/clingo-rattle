//! The ground rules, one after the other in the same memory. A fact takes 12 bytes, and as a `Rule` it would take about 100.
//! The search gets them as `Rule`s, since that is what the proof is about.

use stable::{Choice, Head, Rule};
use std::rc::Rc;

pub struct Rules {
    /// Where each rule starts, and where the last one ends.
    starts: Vec<u32>,
    /// For each rule its kind and how many atoms it needs, then its head, those atoms, and the ones after `not`. A choice has
    /// the number of its atoms and its bounds before these.
    words: Vec<u32>,
}

const CONSTRAINT: u32 = 0;
const ATOM: u32 = 1;
const AMONG: u32 = 2;

/// A rule's head, as it is stored.
#[derive(Clone, Copy)]
pub enum Top<'a> {
    Constraint,
    Atom(usize),
    /// Atoms, and how many of them are true at least and at most.
    Among(&'a [u32], usize, usize),
}

/// A stored rule.
#[derive(Clone, Copy)]
pub struct Line<'a> {
    pub head: Top<'a>,
    pub pos: &'a [u32],
    pub neg: &'a [u32],
}

/// What becomes of a rule.
pub enum Fate {
    Stays,
    /// It loses what the atoms of its body don't need.
    IsTrimmed,
    Goes,
}

fn wide(it: u32) -> usize {
    if it == u32::MAX { usize::MAX } else { it as usize }
}

fn owned(all: &[u32]) -> Vec<usize> {
    all.iter().map(|it| *it as usize).collect()
}

impl Line<'_> {
    pub fn rule(&self) -> Rule {
        let head = match self.head {
            Top::Constraint => Head::Constraint,
            Top::Atom(it) => Head::Atom(it),
            Top::Among(atoms, lower, upper) => Head::Among(Choice { atoms: owned(atoms), lower, upper }),
        };
        Rule { head, pos: owned(self.pos), neg: owned(self.neg) }
    }

    /// Gives each atom of the head to `f`.
    pub fn each_head(&self, mut f: impl FnMut(usize)) {
        match self.head {
            Top::Constraint => {}
            Top::Atom(it) => f(it),
            Top::Among(atoms, _, _) => atoms.iter().for_each(|it| f(*it as usize)),
        }
    }
}

impl Rules {
    pub fn new() -> Rules {
        Rules { starts: vec![0], words: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.starts.len() - 1
    }

    pub fn push(&mut self, rule: Rule) {
        assert!(rule.pos.len() < (1 << 30), "rule has too many positive literals");
        let count = rule.pos.len() as u32;
        match &rule.head {
            Head::Constraint => self.words.push(count << 2 | CONSTRAINT),
            Head::Atom(it) => self.words.extend_from_slice(&[count << 2 | ATOM, *it as u32]),
            Head::Among(it) => {
                let most = it.upper.min(u32::MAX as usize) as u32;
                self.words.extend_from_slice(&[count << 2 | AMONG, it.atoms.len() as u32, it.lower as u32, most]);
                self.words.extend(it.atoms.iter().map(|it| *it as u32));
            }
        }
        self.words.extend(rule.pos.iter().map(|it| *it as u32));
        self.words.extend(rule.neg.iter().map(|it| *it as u32));
        self.end();
    }

    /// The last rule has all of its words.
    fn end(&mut self) {
        assert!(self.words.len() <= u32::MAX as usize, "the ground program is too large");
        self.starts.push(self.words.len() as u32);
    }

    pub fn at(&self, at: usize) -> Line<'_> {
        self.between(self.starts[at] as usize, self.starts[at + 1] as usize)
    }

    /// The rule that has these words.
    fn between(&self, from: usize, to: usize) -> Line<'_> {
        let words = &self.words[from..to];
        let (head, body) = match words[0] & 3 {
            CONSTRAINT => (Top::Constraint, 1),
            ATOM => (Top::Atom(words[1] as usize), 2),
            _ => {
                let end = 4 + words[1] as usize;
                (Top::Among(&words[4..end], words[2] as usize, wide(words[3])), end)
            }
        };
        let (pos, neg) = words[body..].split_at((words[0] >> 2) as usize);
        Line { head, pos, neg }
    }

    /// The rules from this one on.
    pub fn from(&self, first: usize) -> impl Iterator<Item = Line<'_>> {
        (first..self.len()).map(|it| self.at(it))
    }

    pub fn iter(&self) -> impl Iterator<Item = Line<'_>> {
        self.from(0)
    }

    /// Decides about each rule from `first` on. A body that is trimmed keeps the atoms for which these functions hold, the
    /// second one for those after `not`.
    pub fn sift(&mut self, first: usize, fate: impl Fn(&Line) -> Fate, pos: impl Fn(usize) -> bool, neg: impl Fn(usize) -> bool) {
        let count = self.len();
        // Where the next rule goes. No rule grows, so that is never after the one that is read.
        let (mut rule, mut end) = (first, self.starts[first] as usize);
        let mut to = end;
        for i in first..count {
            // `starts` may already have the new place of this rule, but not yet that of the next one.
            let from = to;
            to = self.starts[i + 1] as usize;
            let line = self.between(from, to);
            let (body, middle) = (to - line.pos.len() - line.neg.len(), to - line.neg.len());
            let is_trimmed = match fate(&line) {
                Fate::Goes => continue,
                Fate::Stays => false,
                Fate::IsTrimmed => true,
            };
            let start = end;
            let mut kept = 0;
            for at in from..to {
                let it = self.words[at];
                if is_trimmed && at >= body && !(if at < middle { pos(it as usize) } else { neg(it as usize) }) {
                    continue;
                }
                kept += (at >= body && at < middle) as u32;
                self.words[end] = it;
                end += 1;
            }
            self.words[start] = kept << 2 | self.words[start] & 3;
            rule += 1;
            self.starts[rule] = end as u32;
        }
        self.words.truncate(end);
        self.starts.truncate(rule + 1);
    }

    /// All rules, and `more` after them.
    pub fn lend(&self, mut more: Vec<Rule>) -> Rc<Vec<Rule>> {
        let mut all = Vec::with_capacity(self.len() + more.len());
        all.extend(self.iter().map(|it| it.rule()));
        all.append(&mut more);
        Rc::new(all)
    }
}
