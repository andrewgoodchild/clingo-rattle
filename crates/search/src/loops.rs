//! Finds atoms that nothing supports but each other.
//!
//! Each atom in a loop has a source: a body that isn't false, whose atoms in the same component have sources too, and
//! whose sources never lead back. When a body becomes false, only atoms that relied on it need another.

use crate::Bodies;
use crate::solver::{Lit, NONE, Solver, Value, negate};
use tables::{Lists, components};

const NOTHING: u32 = u32::MAX;

/// All of this is empty if there are no loops.
#[derive(Clone)]
pub struct Loops {
    /// For an atom that is in a loop, its component.
    component: Vec<u32>,
    /// Each atom's bodies.
    supports: Lists,
    /// Each body's literal.
    lits: Vec<Lit>,
    /// Each body's positive atoms that are in a loop with one of its heads.
    inner: Lists,
    /// Each body's heads that are in a loop.
    heads: Lists,
    /// The bodies that each atom is in, among those of its component's heads.
    users: Lists,
    /// The bodies that each literal stands for.
    bodies_of: Lists,
    source: Vec<u32>,
    unsourced: Vec<usize>,
    /// Those of them that weren't false when this last looked.
    left: Vec<usize>,
    /// Whether the solver went back since then, so that some of them may be open again.
    is_open: bool,
    /// How much of the solver's trail was looked at.
    seen: usize,
    is_marked: Vec<bool>,
}

impl Loops {
    pub fn new(supports: Lists, bodies: &Bodies) -> Loops {
        let atoms = supports.len();
        let edges = Lists::from(atoms, |add| {
            for atom in 0..atoms {
                for body in supports.of(atom).iter() {
                    bodies.pos(*body as usize).iter().for_each(|it| add(atom, *it as usize));
                }
            }
        });
        let mut component = Vec::new();
        let mut unsourced = Vec::new();
        let mut count = 0;
        components::each(&edges, &mut |all| {
            if all.len() > 1 || edges.of(all[0] as usize).contains(&all[0]) {
                component.resize(atoms, NOTHING);
                for atom in all.iter() {
                    component[*atom as usize] = count;
                    unsourced.push(*atom as usize);
                }
            }
            count += 1;
        });
        let mut out = Loops {
            component,
            supports: Lists::new(),
            lits: Vec::new(),
            inner: Lists::new(),
            heads: Lists::new(),
            users: Lists::new(),
            bodies_of: Lists::new(),
            source: Vec::new(),
            unsourced,
            left: Vec::new(),
            is_open: true,
            seen: 0,
            is_marked: Vec::new(),
        };
        if out.unsourced.is_empty() {
            return out;
        }
        drop(edges);
        let count = bodies.len();
        let component = &out.component;
        out.heads = Lists::from(count, |add| {
            for atom in out.unsourced.iter() {
                supports.of(*atom).iter().for_each(|it| add(*it as usize, *atom));
            }
        });
        for i in 0..count {
            let heads = out.heads.of(i);
            let is_inner = |it: &u32| {
                let own = component[*it as usize];
                own != NOTHING && heads.iter().any(|it| component[*it as usize] == own)
            };
            out.inner.push(bodies.pos(i).iter().filter(|it| is_inner(it)).map(|it| *it as usize));
            out.lits.push(bodies.lit(i));
        }
        out.users = Lists::from(atoms, |add| {
            for i in 0..count {
                out.inner.of(i).iter().for_each(|it| add(*it as usize, i));
            }
        });
        let last = out.lits.iter().copied().max().unwrap_or(0);
        out.bodies_of = Lists::from(last + 2, |add| {
            for i in (0..count).filter(|it| !out.heads.of(*it).is_empty()) {
                add(out.lits[i], i);
            }
        });
        out.supports = supports;
        out.source = vec![NOTHING; atoms];
        out.is_marked = vec![false; atoms];
        out
    }

    /// The solver's trail has been cut to this length. Sources stay, since going back makes no body false.
    pub fn went_back(&mut self, length: usize) {
        if length < self.seen {
            self.seen = length;
            self.is_open = true;
        }
    }

    /// Whether this body, for this head, needs no atom of its component that has no source.
    fn is_grounded(&self, body: usize, head: usize) -> bool {
        let own = self.component[head];
        self.inner.of(body).iter().all(|it| self.component[*it as usize] != own || self.source[*it as usize] != NOTHING)
    }

    /// A clause which says that an atom needs support from outside of its loop, if one lacks it, and that loop's atoms.
    /// All its literals are false, except that the first may be open.
    pub fn find(&mut self, solver: &Solver) -> Option<(Vec<Lit>, Vec<usize>)> {
        if self.component.is_empty() {
            return None;
        }
        let mut lost: Vec<usize> = Vec::new();
        while self.seen < solver.trail.len() {
            let lit = negate(solver.trail[self.seen]);
            self.seen += 1;
            if lit < self.bodies_of.len() {
                for &body in self.bodies_of.of(lit).iter() {
                    lost.extend(self.heads.of(body as usize).iter().map(|it| *it as usize).filter(|it| self.source[*it] == body));
                }
            }
        }
        let mut fresh = Vec::new();
        while let Some(atom) = lost.pop() {
            if self.source[atom] == NOTHING {
                continue;
            }
            self.source[atom] = NOTHING;
            fresh.push(atom);
            for &body in self.users.of(atom).iter() {
                for &head in self.heads.of(body as usize).iter() {
                    let head = head as usize;
                    if self.source[head] == body && self.component[head] == self.component[atom] {
                        lost.push(head);
                    }
                }
            }
        }
        if self.is_open {
            // What is false for good never needs one.
            self.is_open = false;
            self.left.clear();
            self.unsourced.retain(|it| solver.value(2 * *it) != Value::False || solver.level_of(2 * *it) > 0);
            fresh.append(&mut self.unsourced);
        }
        // An atom that is false needs no source, and until the solver goes back, no others find one that had none.
        let mut work: Vec<usize> = fresh.iter().copied().filter(|it| solver.value(2 * *it) != Value::False).collect();
        if work.is_empty() && self.left.is_empty() {
            self.unsourced.append(&mut fresh);
            return None;
        }
        while let Some(atom) = work.pop() {
            if self.source[atom] != NOTHING {
                continue;
            }
            for &body in self.supports.of(atom).iter() {
                if solver.value(self.lits[body as usize]) != Value::False && self.is_grounded(body as usize, atom) {
                    self.source[atom] = body;
                    break;
                }
            }
            if self.source[atom] == NOTHING {
                continue;
            }
            for &body in self.users.of(atom).iter() {
                for &head in self.heads.of(body as usize).iter() {
                    if self.source[head as usize] == NOTHING && solver.value(2 * head as usize) != Value::False {
                        work.push(head as usize);
                    }
                }
            }
        }
        let source = &self.source;
        fresh.retain(|it| source[*it] == NOTHING);
        self.left.extend_from_slice(&fresh);
        self.left.retain(|it| solver.value(2 * *it) != Value::False);
        self.unsourced.append(&mut fresh);

        let mut chosen = NONE;
        for &atom in self.left.iter() {
            match solver.value(2 * atom) {
                Value::True => {
                    chosen = atom;
                    break;
                }
                _ => chosen = atom,
            }
        }
        if chosen == NONE {
            return None;
        }
        let mut group = Vec::new();
        for &atom in self.left.iter() {
            if self.component[atom] == self.component[chosen] {
                group.push(atom);
                self.is_marked[atom] = true;
            }
        }
        let mut outside = Vec::new();
        for atom in group.iter() {
            for &body in self.supports.of(*atom).iter() {
                if !self.inner.of(body as usize).iter().any(|it| self.is_marked[*it as usize]) {
                    outside.push(self.lits[body as usize]);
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
