//! Finds atoms that nothing supports but each other.
//!
//! Each atom in a loop has a source: a body that isn't false, whose atoms in the same component have sources too, and
//! whose sources never lead back. When a body becomes false, only atoms that relied on it need another.

use crate::components;
use crate::solver::{Lit, NONE, Solver, Value, negate};

pub struct Loops {
    /// For an atom that may be in a loop, its component.
    component: Vec<usize>,
    /// Each atom's bodies.
    supports: Vec<Vec<usize>>,
    /// Each body's literal, and its positive atoms that are in a loop with one of its heads.
    bodies: Vec<(Lit, Vec<usize>)>,
    /// Each body's heads that are in a loop.
    heads: Vec<Vec<usize>>,
    /// The bodies that each atom is in, among those of its component's heads.
    users: Vec<Vec<usize>>,
    /// The bodies that each literal stands for.
    bodies_of: Vec<Vec<usize>>,
    source: Vec<usize>,
    unsourced: Vec<usize>,
    /// How much of the solver's trail was looked at.
    seen: usize,
    is_marked: Vec<bool>,
    has_loops: bool,
}

impl Loops {
    pub fn new(supports: Vec<Vec<usize>>, found: Vec<(Lit, Vec<usize>)>) -> Loops {
        let atoms = supports.len();
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); atoms];
        for atom in 0..atoms {
            for body in supports[atom].iter() {
                edges[atom].extend_from_slice(&found[*body].1);
            }
        }
        let mut component = vec![NONE; atoms];
        let all = components::find(&edges);
        let mut unsourced = Vec::new();
        for i in 0..all.len() {
            let first = all[i][0];
            if all[i].len() > 1 || edges[first].contains(&first) {
                for atom in all[i].iter() {
                    component[*atom] = i;
                    unsourced.push(*atom);
                }
            }
        }

        let mut heads: Vec<Vec<usize>> = vec![Vec::new(); found.len()];
        for &atom in unsourced.iter() {
            for body in supports[atom].iter() {
                heads[*body].push(atom);
            }
        }
        let mut users: Vec<Vec<usize>> = vec![Vec::new(); atoms];
        let mut bodies = Vec::new();
        let mut last = 0;
        for i in 0..found.len() {
            let (lit, pos) = &found[i];
            last = last.max(*lit);
            let mut inner = Vec::new();
            for atom in pos.iter() {
                if component[*atom] != NONE && heads[i].iter().any(|it| component[*it] == component[*atom]) {
                    inner.push(*atom);
                    users[*atom].push(i);
                }
            }
            bodies.push((*lit, inner));
        }
        let mut bodies_of: Vec<Vec<usize>> = vec![Vec::new(); last + 2];
        for i in 0..bodies.len() {
            if !heads[i].is_empty() {
                bodies_of[bodies[i].0].push(i);
            }
        }
        Loops {
            component,
            supports,
            bodies,
            heads,
            users,
            bodies_of,
            source: vec![NONE; atoms],
            has_loops: !unsourced.is_empty(),
            unsourced,
            seen: 0,
            is_marked: vec![false; atoms],
        }
    }

    /// The solver's trail has been cut to this length. Sources stay, since going back makes no body false.
    pub fn went_back(&mut self, length: usize) {
        self.seen = self.seen.min(length);
    }

    /// Whether this body, for this head, needs no atom of its component that has no source.
    fn is_grounded(&self, body: usize, head: usize) -> bool {
        self.bodies[body]
            .1
            .iter()
            .all(|it| self.component[*it] != self.component[head] || self.source[*it] != NONE)
    }

    /// A clause which says that an atom needs support from outside of its loop, if one lacks it, and that loop's atoms.
    /// All its literals are false, except that the first may be open.
    pub fn find(&mut self, solver: &Solver) -> Option<(Vec<Lit>, Vec<usize>)> {
        if !self.has_loops {
            return None;
        }
        let mut lost: Vec<usize> = Vec::new();
        while self.seen < solver.trail.len() {
            let lit = negate(solver.trail[self.seen]);
            self.seen += 1;
            if lit < self.bodies_of.len() {
                for &body in self.bodies_of[lit].iter() {
                    lost.extend(self.heads[body].iter().copied().filter(|it| self.source[*it] == body));
                }
            }
        }
        while let Some(atom) = lost.pop() {
            if self.source[atom] == NONE {
                continue;
            }
            self.source[atom] = NONE;
            self.unsourced.push(atom);
            for &body in self.users[atom].iter() {
                for &head in self.heads[body].iter() {
                    if self.source[head] == body && self.component[head] == self.component[atom] {
                        lost.push(head);
                    }
                }
            }
        }
        if self.unsourced.is_empty() {
            return None;
        }

        let mut work = self.unsourced.clone();
        while let Some(atom) = work.pop() {
            if self.source[atom] != NONE {
                continue;
            }
            for &body in self.supports[atom].iter() {
                if solver.value(self.bodies[body].0) != Value::False && self.is_grounded(body, atom) {
                    self.source[atom] = body;
                    break;
                }
            }
            if self.source[atom] == NONE {
                continue;
            }
            for &body in self.users[atom].iter() {
                for &head in self.heads[body].iter() {
                    if self.source[head] == NONE {
                        work.push(head);
                    }
                }
            }
        }
        let source = &self.source;
        self.unsourced.retain(|it| source[*it] == NONE);

        let mut chosen = NONE;
        for &atom in self.unsourced.iter() {
            match solver.value(2 * atom) {
                Value::True => {
                    chosen = atom;
                    break;
                }
                Value::Open => chosen = atom,
                Value::False => {}
            }
        }
        if chosen == NONE {
            return None;
        }
        let mut group = Vec::new();
        for &atom in self.unsourced.iter() {
            if self.component[atom] == self.component[chosen] && solver.value(2 * atom) != Value::False {
                group.push(atom);
                self.is_marked[atom] = true;
            }
        }
        let mut outside = Vec::new();
        for atom in group.iter() {
            for &body in self.supports[*atom].iter() {
                if !self.bodies[body].1.iter().any(|it| self.is_marked[*it]) {
                    outside.push(self.bodies[body].0);
                }
            }
        }
        for atom in group.iter() {
            self.is_marked[*atom] = false;
        }
        outside.sort();
        outside.dedup();
        let mut clause = vec![2 * chosen + 1];
        clause.append(&mut outside);
        Some((clause, group))
    }
}
