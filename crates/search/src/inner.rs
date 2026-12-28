//! Looks for atoms of an answer that nothing supports but each other, where a disjunction has two heads in one loop.
//!
//! Some variables may still be open. A body that is open may give support, and a head that is open takes none away.
//!
//! For any other loop, `Loops` finds these. Here a head may count as support only if the other heads that are true are
//! left, so this takes a search of its own. One solver does that for all answers: what differs between these is only what
//! it assumes, so what it learns stays of use.

use crate::proof::Why;
use crate::solver::{Lit, Solver, Value, negate};
use crate::{Counters, NONE, Support};
use std::collections::HashMap;

/// The program, as this needs it.
pub struct Given<'a> {
    pub rules_of: &'a [Vec<Support>],
    /// The number of each atom's loop.
    pub loop_of: &'a [usize],
    /// For each disjunction, its heads with their conditions, and the heads themselves.
    pub heads: &'a dyn Fn(usize) -> (&'a [usize], &'a [usize]),
    /// The disjunction that a rule's number stands for, if any.
    pub either: &'a dyn Fn(usize) -> Option<usize>,
    pub pos: &'a dyn Fn(usize) -> &'a [usize],
}

pub enum Found {
    /// Each atom has support.
    Nothing,
    Lost(Vec<usize>),
    Stopped,
}

#[derive(Clone)]
pub struct Inner {
    solver: Solver,
    /// Atoms, and for each its variable, which says that it is one of those without support.
    atoms: Vec<usize>,
    /// Literals of the outer solver, each with the variable that has its value here.
    outer: Vec<(Lit, usize)>,
    /// These count nothing.
    counters: Counters,
    restarts: usize,
    until_restart: usize,
}

struct Builder {
    solver: Solver,
    of: HashMap<Lit, usize>,
    outer: Vec<(Lit, usize)>,
}

impl Builder {
    fn outer(&mut self, lit: Lit) -> Lit {
        let (solver, outer) = (&mut self.solver, &mut self.outer);
        2 * *self.of.entry(lit).or_insert_with(|| {
            let var = solver.add_fixed();
            outer.push((lit, var));
            var
        })
    }
}

/// The atoms in a loop with two heads of one disjunction.
pub fn needed(count: usize, loop_of: &[usize], heads: &mut dyn Iterator<Item = &[usize]>) -> Vec<usize> {
    let mut is_needed = Vec::new();
    for all in heads {
        for (i, a) in all.iter().enumerate() {
            if all[..i].iter().any(|b| a != b && loop_of[*a] == loop_of[*b]) {
                is_needed.resize(count + 1, false);
                is_needed[loop_of[*a]] = true;
            }
        }
    }
    if is_needed.is_empty() { Vec::new() } else { (0..count).filter(|it| is_needed[loop_of[*it]]).collect() }
}

impl Inner {
    /// `atoms` are those that `needed` gives. What is false in `main` for good is left out.
    pub fn new(atoms: &[usize], given: &Given, main: &Solver) -> Inner {
        let is_never = |lit: Lit| main.value(lit) == Value::False && main.level_of(lit) == 0;
        let atoms: Vec<usize> = atoms.iter().copied().filter(|it| !is_never(2 * *it)).collect();
        let mut it = Builder { solver: Solver::new(), of: HashMap::new(), outer: Vec::new() };
        let mut var_of = vec![NONE; given.loop_of.len()];
        for atom in atoms.iter() {
            var_of[*atom] = it.solver.add_var();
        }
        for atom in atoms.iter() {
            let own = 2 * var_of[*atom] + 1;
            let is_false = it.outer(2 * *atom + 1);
            it.solver.add(&[own, negate(is_false)], Why::Rule);
            for support in given.rules_of[*atom].iter().filter(|it| !is_never(it.body)) {
                let mut clause = vec![own, it.outer(negate(support.body))];
                let is_same = |it: &&usize| var_of[**it] != NONE && given.loop_of[**it] == given.loop_of[*atom];
                clause.extend((given.pos)(support.rule).iter().filter(is_same).map(|it| 2 * var_of[*it]));
                if let Some(i) = (given.either)(support.rule) {
                    let (whole, heads) = (given.heads)(i);
                    for (whole, head) in whole.iter().zip(heads.iter()).filter(|it| it.1 != atom && !is_never(2 * *it.0)) {
                        let is_there = it.outer(2 * *whole);
                        if var_of[*head] == NONE {
                            clause.push(is_there);
                            continue;
                        }
                        // It is there, and it isn't one of those without support.
                        let is_left = 2 * it.solver.add_fixed();
                        let is_lost = 2 * var_of[*head];
                        it.solver.add(&[negate(is_left), is_there], Why::Rule);
                        it.solver.add(&[negate(is_left), negate(is_lost)], Why::Rule);
                        it.solver.add(&[is_left, negate(is_there), is_lost], Why::Rule);
                        clause.push(is_left);
                    }
                }
                it.solver.add(&clause, Why::Rule);
            }
        }
        let any: Vec<Lit> = atoms.iter().map(|it| 2 * var_of[*it]).collect();
        it.solver.add(&any, Why::Rule);
        Inner {
            solver: it.solver,
            atoms,
            outer: it.outer,
            counters: Counters::none(),
            restarts: 0,
            until_restart: 100,
        }
    }

    /// Its clauses in the DIMACS format.
    pub fn text(&self) -> String {
        let all = self.solver.all();
        let mut out = format!("p cnf {} {}\n", self.solver.var_count(), all.len());
        for clause in all.iter() {
            for lit in clause.iter() {
                out.push_str(&format!("{}{} ", if lit % 2 == 1 { "-" } else { "" }, lit / 2 + 1));
            }
            out.push_str("0\n");
        }
        out
    }

    /// Takes the values of the outer solver, all at one level. It gives `false` if what was learned rules these out.
    fn take(&mut self, main: &Solver) -> bool {
        let lits: Vec<Lit> = self.outer.iter().map(|it| if main.value(it.0) == Value::True { 2 * it.1 } else { 2 * it.1 + 1 }).collect();
        self.solver.assume_all(&lits)
    }

    /// Atoms that aren't false in `main` and that nothing can support any more but each other. If all variables are set
    /// there, then an answer has none.
    pub fn find(&mut self, main: &Solver, is_stopped: &dyn Fn() -> bool) -> Found {
        self.solver.undo(0);
        loop {
            if self.solver.is_closed {
                return Found::Nothing;
            }
            if self.solver.is_at_root() {
                if self.solver.propagate().is_some() {
                    return Found::Nothing;
                }
                self.solver.forget();
                if !self.take(main) {
                    return Found::Nothing;
                }
            }
            if let Some(conflict) = self.solver.propagate() {
                if self.solver.depth() < 2 {
                    return Found::Nothing;
                }
                self.solver.resolve(conflict, &self.counters);
                self.until_restart -= 1;
                if self.until_restart == 0 {
                    self.restarts += 1;
                    self.until_restart = 100 * crate::luby(self.restarts);
                    self.solver.undo(0);
                    if is_stopped() {
                        return Found::Stopped;
                    }
                }
                continue;
            }
            match self.solver.pick() {
                Some(it) => self.solver.decide(it),
                None => break,
            }
        }
        let is_lost = |i: &usize| self.solver.value(2 * *i) == Value::True;
        Found::Lost((0..self.atoms.len()).filter(is_lost).map(|it| self.atoms[it]).collect())
    }
}
