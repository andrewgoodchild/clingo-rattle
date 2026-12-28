//! Tells of what the search has learned, as clauses about atoms that hold in each answer of the program.
//!
//! Some of what it learns only holds because an answer was found before, or because a cheaper one is wanted. A search that
//! has a tag learns the tag's negation with these, so they are easy to leave out. One without a tag stops telling once it
//! has a bound or an answer.

use crate::solver::{Lit, negate};
use crate::{Bodies, Hidden, NONE, Way};
use std::collections::HashMap;

/// What wants to know what was learned.
pub trait Sink: Send + Sync {
    /// Not all of these are false. `rank` is how many decisions they depend on.
    fn lemma(&self, clause: &[Lit], rank: usize);
}

/// For each variable of a body, the literals that it stands for.
pub type Meanings = HashMap<usize, Vec<Lit>>;

pub fn meanings(bodies: &Bodies, atoms: usize) -> Meanings {
    let mut out = HashMap::new();
    for body in 0..bodies.len() {
        let var = bodies.lit(body) / 2;
        if var > atoms {
            out.insert(var, bodies.all(body));
        }
    }
    out
}

impl<'a> Way<'a> {
    /// Learns from a clause that is false, and tells of it.
    pub(crate) fn resolve(&mut self, conflict: usize) {
        self.solver.resolve(conflict, &self.counters);
        let Some(sink) = &self.setup.lemmas else { return };
        let is_bounded = self.tag == NONE && (self.answers > 0 || self.counters.costs.has_bound());
        if is_bounded || self.solver.is_closed {
            return;
        }
        let (learned, rank) = self.solver.learned();
        if let Some(clause) = self.about_atoms(learned) {
            sink.lemma(&clause, rank);
        }
    }

    /// The same clause without variables of bodies, or a weaker one. There is none if it is about something else, or if it
    /// says nothing.
    fn about_atoms(&self, clause: &[Lit]) -> Option<Vec<Lit>> {
        let is_atom = |it: usize| {
            it < self.atoms
                && match self.names.hidden.of(it) {
                    // What only some of a sum's items come to is up to the search.
                    Hidden::Sum(sum, count, _) => count == self.names.weights[sum].len(),
                    _ => true,
                }
        };
        let mut out: Vec<Lit> = Vec::new();
        for lit in clause.iter() {
            if *lit < 2 * self.atoms {
                out.push(*lit);
                continue;
            }
            let body = self.bodies.get(&(lit / 2))?;
            if lit % 2 == 1 {
                // Some part of the body is false.
                out.extend(body.iter().map(|it| negate(*it)));
            } else {
                // The body is true, and so is any part of it.
                out.push(*body.iter().find(|it| clause.contains(*it)).or(body.first())?);
            }
        }
        out.sort();
        out.dedup();
        let says_nothing = out.windows(2).any(|it| it[0] / 2 == it[1] / 2);
        if says_nothing || !out.iter().all(|it| is_atom(it / 2)) { None } else { Some(out) }
    }
}
