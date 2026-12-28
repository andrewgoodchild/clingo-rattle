//! Allows only so many of some literals to be true at once.
//!
//! The bounds of choices are of this kind. A counter made of clauses would do as well, but it takes many more variables.
//! It is only used if a proof is wanted, which is made of clauses.

use crate::fast::{of, read};
use crate::solver::{Lit, Solver, Value, negate};
use tables::Lists;

#[derive(Clone)]
struct Card {
    /// It only counts while this is true.
    guard: Lit,
    /// Where its literals start.
    start: usize,
    end: usize,
    most: u32,
    /// How many of them are known to be true.
    count: u32,
}

#[derive(Clone)]
pub struct Cards {
    cards: Vec<Card>,
    lits: Vec<Lit>,
    /// The cards that each literal is in, and those that it guards.
    users: Lists,
    guarded: Lists,
    /// The literals that were counted, with their places in the trail.
    counted: Vec<(usize, Lit)>,
    seen: usize,
}

impl Cards {
    pub fn new() -> Cards {
        Cards { cards: Vec::new(), lits: Vec::new(), users: Lists::new(), guarded: Lists::new(), counted: Vec::new(), seen: 0 }
    }

    /// If `guard` is true, then at most so many of these are. No literal comes twice.
    pub fn add(&mut self, guard: Lit, lits: impl Iterator<Item = Lit>, most: usize) {
        let start = self.lits.len();
        self.lits.extend(lits);
        self.cards.push(Card { guard, start, end: self.lits.len(), most: most as u32, count: 0 });
    }

    /// Once all are added, before the first propagation.
    pub fn start(&mut self) {
        let last = self.lits.iter().copied().chain(self.cards.iter().map(|it| it.guard)).max();
        let Some(last) = last else { return };
        self.users = Lists::from(last + 1, |add| {
            for (i, it) in self.cards.iter().enumerate() {
                self.lits[it.start..it.end].iter().for_each(|it| add(*it, i));
            }
        });
        self.guarded = Lists::from(last + 1, |add| self.cards.iter().enumerate().for_each(|(i, it)| add(it.guard, i)));
    }

    /// The trail was as short as this.
    pub fn went_back(&mut self, length: usize) {
        self.seen = self.seen.min(length);
        while let Some((place, lit)) = self.counted.last().copied() {
            if place < length {
                return;
            }
            for it in self.users.of(lit).iter() {
                of(&mut self.cards, *it as usize).count -= 1;
            }
            self.counted.pop();
        }
    }

    /// Sets what follows from the counts, or gives a clause that is false.
    pub fn propagate(&mut self, solver: &mut Solver) -> Option<usize> {
        if self.cards.is_empty() {
            return None;
        }
        while self.seen < solver.trail.len() {
            let lit = read(&solver.trail, self.seen);
            if lit >= self.users.len() {
                self.seen += 1;
                continue;
            }
            let mut conflict = None;
            let users = self.users.of(lit);
            if !users.is_empty() {
                self.counted.push((self.seen, lit));
            }
            // All are counted, even if one of them is too many.
            for it in users.iter() {
                let which = *it as usize;
                let card = of(&mut self.cards, which);
                card.count += 1;
                if card.count >= card.most && conflict.is_none() {
                    conflict = Cards::check(card, which, &self.lits, solver);
                }
            }
            self.seen += 1;
            for it in self.guarded.of(lit).iter() {
                let which = *it as usize;
                let card = of(&mut self.cards, which);
                if card.count >= card.most && conflict.is_none() {
                    conflict = Cards::check(card, which, &self.lits, solver);
                }
            }
            if let Some(which) = conflict {
                let clause = self.explain(which, self.cards[which].guard, solver, usize::MAX);
                return Some(solver.store_passing(&clause));
            }
        }
        None
    }

    /// Gives the card if more of its literals are true than may be.
    fn check(card: &Card, which: usize, lits: &[Lit], solver: &mut Solver) -> Option<usize> {
        let value = solver.value(card.guard);
        if card.count > card.most {
            match value {
                Value::True => return Some(which),
                Value::Open => solver.set_for_card(negate(card.guard), which),
                Value::False => {}
            }
            return None;
        }
        if value != Value::True {
            return None;
        }
        solver.work += 1;
        for lit in lits[card.start..card.end].iter() {
            if solver.value(*lit) == Value::Open {
                solver.set_for_card(negate(*lit), which);
            }
        }
        None
    }

    /// Why this literal was set, once the trail was as long as this: a clause in which only this one isn't false. With the
    /// guard itself, it is why the card is broken.
    pub fn explain(&self, which: usize, lit: Lit, solver: &Solver, length: usize) -> Vec<Lit> {
        let card = &self.cards[which];
        let is_whole = lit / 2 == card.guard / 2;
        let mut left = card.most as usize + is_whole as usize;
        let mut clause = vec![if is_whole { negate(card.guard) } else { lit }];
        if !is_whole {
            clause.push(negate(card.guard));
        }
        for it in self.lits[card.start..card.end].iter() {
            if left == 0 {
                break;
            }
            if solver.value(*it) == Value::True && solver.place(*it) < length {
                let neg = negate(*it);
                if neg != negate(card.guard) {
                    clause.push(neg);
                }
                left -= 1;
            }
        }
        clause
    }
}
