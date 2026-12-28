//! Turns rules with variables into rules without. Nothing here is trusted by the proof of `stable`.
//!
//! Predicates that depend on each other form a component. Each component is grounded after all those that it
//! depends on, in rounds: a round looks only for bindings that use an atom which the last one found.

mod compile;
mod heads;
mod join;
mod rules;
mod theories;
mod totals;
pub mod values;
mod write;

pub use compile::Topic;
use compile::{Compiled, Compiler, Cond, Constants, Expr, Pattern, Preds, Target, Total};
use rules::Fate;
pub use rules::{Line, Rules, Top};
pub use write::after_colon;
use join::{Join, Part, Plan, Step, Table, UNBOUND, eval, plan, plan_left};
pub use heads::{Disjunction, Given};
use heads::whole_rules;
use minimal::Either;
use stable::{Choice, Head, Rule};
use std::cell::RefCell;
use tables::components;
use std::collections::{HashMap, HashSet};
use text::{Block, COST, Fold, Program, Rel, Term};
pub use theories::{GroundElement, GroundTheoryAtom, Theory, TheoryValue};
pub use totals::Hidden;
use totals::{Asked, Extreme, Mode, Phase, Seen, Sum, Wish, extend, next_total};
use values::{Value, Values};

pub struct Ground {
    pub rules: Vec<Rule>,
    /// The rules with several heads.
    pub eithers: Vec<Either>,
    /// The same, with the conditions of their heads.
    pub disjunctions: Vec<Disjunction>,
    /// How many of the last rules only say what the atoms stand for that `eithers` has for a head with a condition.
    pub extra: usize,
    /// Each atom's text, which is empty if it is hidden.
    pub names: Vec<String>,
    pub hidden: Vec<Hidden>,
    /// The text of each sum that hidden atoms are about, without a guard.
    pub sums: Vec<String>,
    /// How to write that a sum is at least 0, if it is from `a : c` in a body.
    pub wishes: Vec<Option<String>>,
    /// Each sum's items: a weight, an atom, and whether that has to be true for the item to count.
    pub weights: Vec<Vec<(i64, usize, bool)>>,
    /// Whether a sum's items may depend on an atom whose rule needs it.
    pub recursive: Vec<bool>,
    /// Whether an answer prints it.
    pub shown: Vec<bool>,
    pub is_fact: Vec<bool>,
    /// The weight and the priority of an atom that stands for a cost. Its name is `[W@P,T]`.
    pub costs: Vec<Option<(i64, i64)>>,
}

pub(crate) struct Atom {
    pred: u32,
    /// Where its arguments are in the table of its predicate, or the place of a theory's atom, or that of what a hidden
    /// atom stands for.
    row: u32,
    /// Some rule may derive it.
    pub(crate) is_possible: bool,
    pub(crate) is_fact: bool,
    /// It was there before the program parts that are grounded now.
    is_old: bool,
    /// It is there without a rule.
    is_external: bool,
}

/// The predicate of hidden atoms. No program can write its name.
const HIDDEN: usize = u32::MAX as usize;
/// That of theory atoms, whose only argument is their place.
const THEORY: usize = u32::MAX as usize - 1;

impl Atom {
    fn pred(&self) -> usize {
        self.pred as usize
    }
}

/// What `#show t : body.` and the like say, once for each binding.
#[derive(Clone)]
pub struct Directive {
    pub topic: Topic,
    /// What it is about, if that is an atom.
    pub atom: Option<usize>,
    pub terms: Vec<u32>,
    pub pos: Vec<usize>,
    pub neg: Vec<usize>,
}

/// The value of an atom that no rule gives.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum External {
    True,
    False,
    Free,
    /// It is false for good.
    Released,
}

pub struct Grounder {
    pub values: Values,
    preds: Preds,
    /// The predicates that some head has.
    headed: HashSet<usize>,
    /// Which predicates are for costs.
    is_cost: Vec<bool>,
    tables: Vec<Table>,
    atoms: Vec<Atom>,
    rules: Rules,
    eithers: Vec<Disjunction>,
    pub theory: Theory,
    pub directives: Vec<Directive>,
    /// Each external atom and its value, in order.
    pub externals: Vec<(usize, External)>,
    /// How many rules earlier steps gave.
    done: (usize, usize),
    /// This only looks what the rules may derive.
    is_trying: bool,
    /// For an atom, the hidden atom that is true if it is false.
    opposite: HashMap<usize, usize>,
    /// What hidden atoms stand for. The first is for those that stand for nothing.
    kinds: Vec<Hidden>,
    sums: Vec<Sum>,
    extremes: Vec<Extreme>,
    wishes: Vec<Wish>,
    asked: Vec<Asked>,
    /// The new rules for those, until the old ones are gone.
    written: Vec<(usize, totals::Body)>,
    /// Some aggregate needed atoms for `not` of its items, which no proof covers.
    has_false: bool,
    sum_ids: HashMap<u64, Vec<usize>>,
    /// While this looks which atoms are still possible, those that are.
    kept: Option<HashSet<usize>>,
    /// The atoms that were dropped at some time, and where each is in its table since it came back. It is there twice then.
    again: HashMap<usize, usize>,
    /// Where each external atom is in `externals`.
    external_at: HashMap<usize, usize>,
    /// The external atoms that this step had a statement about.
    stated: HashSet<usize>,
    /// For each predicate, the number of the last rule of this step that needs it, or 0.
    last_use: Vec<usize>,
    /// The number of the rule that is grounded now.
    current: usize,
    /// Atoms that were added by hand since the last solve call.
    by_hand: Vec<usize>,
    /// The heads of so many rules and disjunctions.
    defined: RefCell<(usize, usize, HashSet<usize>)>,
}

/// How a condition on an atom stands while a rule is written.
enum Status {
    True,
    False,
    Open(usize),
}

impl Grounder {
    fn atom(&mut self, pred: usize, at: &[u32]) -> usize {
        if let Some(id) = self.tables[pred].find(at) {
            return id;
        }
        let id = self.atoms.len();
        let row = self.tables[pred].add(at, id);
        self.atoms.push(Atom {
            pred: pred as u32,
            row,
            is_possible: false,
            is_fact: false,
            is_old: false,
            is_external: false,
        });
        id
    }

    /// The weight and the priority in the arguments of a cost.
    fn cost(&self, at: &[u32]) -> Option<(i64, i64)> {
        Some((self.values.number(at[0])?, self.values.number(at[1])?))
    }

    fn derive(&mut self, id: usize) {
        if let Some(kept) = &mut self.kept {
            kept.insert(id);
            return;
        }
        if self.atoms[id].is_possible {
            return;
        }
        self.atoms[id].is_possible = true;
        let pred = self.atoms[id].pred();
        if let Some(place) = self.again.get_mut(&id) {
            *place = self.tables[pred].len();
        }
        self.tables[pred].derive(self.atoms[id].row);
    }

    /// What an atom stands for if it is hidden.
    fn kind_of(&self, id: usize) -> Hidden {
        let it = &self.atoms[id];
        if it.pred() == HIDDEN { self.kinds[it.row as usize] } else { Hidden::No }
    }

    /// The arguments of an atom that isn't hidden or a theory's.
    fn args_of(&self, id: usize) -> &[u32] {
        let it = &self.atoms[id];
        self.tables[it.pred()].row(it.row)
    }

    /// The arguments, or `None` if one isn't defined.
    fn arguments(&mut self, atom: &Pattern, binding: &[u32]) -> Option<Vec<u32>> {
        let mut out = Vec::new();
        for it in atom.args.iter() {
            out.push(eval(it, binding, &mut self.values)?);
        }
        Some(out)
    }

    fn positive(&mut self, atom: &Pattern, binding: &[u32]) -> Status {
        let at = match self.arguments(atom, binding) {
            Some(it) => it,
            None => return Status::False,
        };
        match self.tables[atom.pred].find(&at) {
            Some(id) if self.atoms[id].is_fact => Status::True,
            Some(id) if self.atoms[id].is_possible => Status::Open(id),
            _ => Status::False,
        }
    }

    fn negative(&mut self, atom: &Pattern, binding: &[u32]) -> Status {
        let at = match self.arguments(atom, binding) {
            Some(it) => it,
            None => return Status::False,
        };
        if self.tables[atom.pred].settled {
            return match self.tables[atom.pred].find(&at) {
                Some(id) if self.atoms[id].is_fact => Status::False,
                Some(id) if self.atoms[id].is_possible => Status::Open(id),
                _ => Status::True,
            };
        }
        let id = self.atom(atom.pred, &at);
        if self.atoms[id].is_fact { Status::False } else { Status::Open(id) }
    }

    fn hidden(&mut self, of: usize) -> usize {
        if let Some(it) = self.opposite.get(&of) {
            return *it;
        }
        let id = self.add_hidden(Hidden::Not(of));
        self.opposite.insert(of, id);
        self.rules.push(Rule {
            head: Head::Atom(id),
            pos: Vec::new(),
            neg: vec![of],
        });
        id
    }

    /// The body that these conditions leave, or `None` if it is false.
    fn body(&mut self, conds: &[Cond], binding: &[u32]) -> Option<(Vec<usize>, Vec<usize>)> {
        let (mut pos, mut neg): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
        for cond in conds.iter() {
            match cond {
                Cond::Pos(atom) => match self.positive(atom, binding) {
                    Status::True => {}
                    Status::False => return None,
                    Status::Open(id) => pos.push(id),
                },
                Cond::Neg(1, atom) => match self.negative(atom, binding) {
                    Status::True => {}
                    Status::False => return None,
                    Status::Open(id) => neg.push(id),
                },
                Cond::Neg(_, atom) => {
                    let at = self.arguments(atom, binding)?;
                    match self.negative(atom, binding) {
                        Status::True => return None,
                        Status::False => {}
                        Status::Open(_) => {
                            let of = self.atom(atom.pred, &at);
                            let hidden = self.hidden(of);
                            neg.push(hidden);
                        }
                    }
                }
                _ => {}
            }
        }
        pos.sort();
        pos.dedup();
        neg.sort();
        neg.dedup();
        Some((pos, neg))
    }

    /// Whether the rule is written even if it never applies, since it is for a cost. As in clingo, the program has costs then.
    fn is_kept_cost(&self, rule: &Compiled) -> bool {
        // Of the numbers that are tried for a variable, only the possible ones count.
        let is_trial = |it: &Total| {
            !it.is_negated && matches!(it.fold, Fold::Sum | Fold::Count | Fold::SumPlus) && it.guards.iter().any(|(rel, it)| *rel == Rel::Eq && matches!(it, Expr::Var(_)))
        };
        matches!(&rule.target, Target::Atom(it) if self.is_cost[it.pred]) && !rule.totals.iter().any(is_trial)
    }

    fn write(&mut self, rule: &Compiled, plans: &[Plan], total_plans: &[Vec<Plan>], modes: &[Mode], binding: &[u32], seen: &mut Seen) -> Result<(), String> {
        let is_trying = self.is_trying;
        let mut body = match self.body(&rule.body, binding) {
            Some(it) => it,
            None => return Ok(()),
        };
        for (i, it) in rule.totals.iter().enumerate() {
            if modes[i] == Mode::Skipped {
                continue;
            }
            let total = self.total(i, it, &total_plans[i], binding, modes[i], rule.line, seen)?;
            if !self.guards(it, total, binding, modes[i], &mut body, rule.line)? {
                return Ok(());
            }
        }
        if !rule.totals.is_empty() {
            for it in [&mut body.0, &mut body.1] {
                it.sort();
                it.dedup();
            }
            // `X = #sum{..}` may try a number between two totals.
            if body.0.iter().any(|it| body.1.contains(it)) && !self.is_kept_cost(rule) {
                return Ok(());
            }
        }
        let first = plans.len() - rule.theories.iter().map(|it| it.members.len()).sum::<usize>();
        let mut at = first;
        let mut theory_head = None;
        // Whether a theory's atom holds is open until its elements are known.
        for it in rule.theories.iter().filter(|_| !is_trying) {
            let own = &plans[at..at + it.members.len()];
            at += it.members.len();
            let atom = match self.theory_atom(it, own, binding) {
                Some(it) => it,
                None => return Ok(()),
            };
            match (it.nots, atom) {
                (None, _) => theory_head = atom,
                (_, None) => {}
                (Some(0), Some(atom)) => body.0.push(atom),
                (Some(1), Some(atom)) => body.1.push(atom),
                (_, Some(atom)) => {
                    let hidden = self.hidden(atom);
                    body.1.push(hidden);
                }
            }
        }
        let (pos, neg) = body;
        let head = match &rule.target {
            Target::Constraint => Head::Constraint,
            Target::Theory => match theory_head {
                Some(it) => Head::Atom(it),
                None => return Ok(()),
            },
            Target::External(atom, value) => {
                let (at, value) = match (self.arguments(atom, binding), eval(value, binding, &mut self.values)) {
                    (Some(at), Some(value)) => (at, value),
                    _ => return Ok(()),
                };
                let mut text = String::new();
                self.values.show(value, &mut text);
                let value = match text.as_str() {
                    "true" => External::True,
                    "false" => External::False,
                    "free" => External::Free,
                    "release" => External::Released,
                    // Clingo leaves it out too.
                    _ => return Ok(()),
                };
                let id = self.atom(atom.pred, &at);
                if is_trying {
                    self.derive(id);
                } else {
                    self.add_external(id, value);
                }
                return Ok(());
            }
            Target::Directive(topic, atom, all) => {
                let mut terms = Vec::new();
                for it in all.iter() {
                    match eval(it, binding, &mut self.values) {
                        Some(it) => terms.push(it),
                        None => return Ok(()),
                    }
                }
                let (mut pos, atom) = (pos, atom.as_ref().and_then(|it| self.arguments(it, binding).map(|at| self.atom(it.pred, &at))));
                pos.retain(|it| Some(*it) != atom);
                self.directives.push(Directive { topic: *topic, atom, terms, pos, neg });
                return Ok(());
            }
            Target::Atom(atom) => {
                let at = match self.arguments(atom, binding) {
                    Some(it) => it,
                    None => return Ok(()),
                };
                // Clingo leaves out a cost that isn't a number, too.
                if self.is_cost[atom.pred] && self.cost(&at).is_none() {
                    let mut text = String::new();
                    self.values.show(at[0], &mut text);
                    text.push('@');
                    self.values.show(at[1], &mut text);
                    at[2..].iter().for_each(|it| {
                        text.push(',');
                        self.values.show(*it, &mut text);
                    });
                    self.values.note(values::UNDEFINED, format!("{}: info: tuple ignored:\n  {text}\n", rule.place.weight().text()));
                    return Ok(());
                }
                let id = self.atom(atom.pred, &at);
                if self.atoms[id].is_fact {
                    return Ok(());
                }
                self.derive(id);
                if pos.is_empty() && neg.is_empty() && !is_trying {
                    self.atoms[id].is_fact = true;
                }
                Head::Atom(id)
            }
            Target::Free(atom) => {
                let at = match self.arguments(atom, binding) {
                    Some(it) => it,
                    None => return Ok(()),
                };
                let id = self.atom(atom.pred, &at);
                self.derive(id);
                Head::Among(Choice {
                    atoms: vec![id],
                    lower: 0,
                    upper: usize::MAX,
                })
            }
            Target::Bounded(lower, parts, upper) => {
                return self.write_bounded(rule, (lower, parts, upper), plans, binding, (pos, neg), is_trying);
            }
            Target::Either(parts) => {
                self.write_either(rule.line, parts, plans, binding, (pos, neg), is_trying);
                return Ok(());
            }
        };
        if !is_trying {
            self.rules.push(Rule { head, pos, neg });
        }
        Ok(())
    }

    /// Finds what a rule may derive, as far as the atoms that are there now tell. It writes no rules.
    fn attempt(&mut self, rule: &Compiled, modes: &[Mode]) -> Result<(), String> {
        let (sums, extremes, wishes) = (self.sums.len(), self.extremes.len(), self.wishes.len());
        let mut trying = Vec::new();
        for it in modes.iter() {
            // What is read in the answer may hold because of the head itself, so it rules nothing out until all possible
            // atoms are there.
            trying.push(if *it == Mode::InAnswer && self.kept.is_none() { Mode::Skipped } else { Mode::Trying });
        }
        self.is_trying = true;
        self.run(rule, &[], &trying)?;
        self.is_trying = false;
        self.sums.truncate(sums);
        self.extremes.truncate(extremes);
        self.wishes.truncate(wishes);
        self.sum_ids.retain(|_, list| {
            list.retain(|it| *it < sums);
            !list.is_empty()
        });
        Ok(())
    }

    /// Leaves out the atoms of a component that turn out to be impossible, once all that may be possible are there. The
    /// component's rules are those from `start` on, first of `rules` and then of `eithers`, and `waiting`, which aren't written yet. It returns whether there were
    /// any.
    fn prune(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(&Compiled, &Vec<Mode>)]) -> Result<bool, String> {
        let mut had_more = false;
        loop {
            let mut kept: HashSet<usize> = self.externals.iter().map(|it| it.0).collect();
            let can_hold = |pos: &[usize], neg: &[usize]| {
                pos.iter().all(|it| self.atoms[*it].is_possible) && !neg.iter().any(|it| self.atoms[*it].is_fact)
            };
            for it in self.eithers[start.1..].iter() {
                // With a head that is a fact, it gives no other.
                if can_hold(&it.pos, &it.neg) && !it.heads.iter().any(|it| it.is_plain() && self.atoms[it.atom].is_fact) {
                    kept.extend(it.heads.iter().filter(|it| can_hold(&it.cond.0, &it.cond.1)).map(|it| it.atom));
                }
            }
            for rule in self.rules.from(start.0) {
                if self.may_hold(&rule) {
                    rule.each_head(|it| {
                        kept.insert(it);
                    });
                }
            }
            self.kept = Some(kept);
            for (rule, modes) in waiting.iter() {
                self.attempt(rule, modes)?;
            }
            let kept = self.kept.take().unwrap_or_default();
            let mut has_less = false;
            for pred in preds.iter() {
                for id in self.tables[*pred].atoms() {
                    let atom = &mut self.atoms[id];
                    if atom.is_possible && !atom.is_fact && !atom.is_old && !kept.contains(&id) {
                        atom.is_possible = false;
                        has_less = true;
                    }
                }
            }
            if !has_less {
                return Ok(had_more);
            }
            had_more = true;
        }
    }

    /// Writes a component's rules whose aggregates had to wait. If this shows that some atoms are true in every answer, and
    /// others impossible for that, then it starts again, so that no sum has a condition on one of those.
    fn write_waiting(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(usize, &Compiled, &Vec<Mode>)]) -> Result<(), String> {
        let try_list: Vec<(&Compiled, &Vec<Mode>)> = waiting.iter().map(|(_, r, m)| (*r, *m)).collect();
        self.prune(preds, start, &try_list)?;
        loop {
            let (rules, atoms, eithers, asked) = (self.rules.len(), self.atoms.len(), self.eithers.len(), self.asked.len());
            let (sums, extremes, wishes) = (self.sums.len(), self.extremes.len(), self.wishes.len());
            let (theory, kinds) = (self.theory.atoms.len(), self.kinds.len());
            let saved_externals = self.externals.clone();
            let saved_external_at = self.external_at.clone();
            let saved_stated = self.stated.clone();
            for (idx, rule, modes) in waiting.iter() {
                self.current = *idx;
                self.run(rule, &[], modes)?;
            }
            if !self.prune(preds, start, &[])? {
                return Ok(());
            }
            // Only hidden atoms are new.
            self.eithers.truncate(eithers);
            let is_fact = |it: &Line| it.pos.is_empty() && it.neg.is_empty() && matches!(it.head, Top::Atom(it) if it < atoms);
            self.rules.sift(rules, |it| if is_fact(it) { Fate::Stays } else { Fate::Goes }, |_| true, |_| true);
            self.atoms.truncate(atoms);
            self.theory.forget(theory);
            self.kinds.truncate(kinds);
            self.opposite.retain(|_, it| *it < atoms);
            self.sums.truncate(sums);
            for it in self.sums.iter_mut() {
                it.forget(atoms);
            }
            self.extremes.truncate(extremes);
            self.wishes.truncate(wishes);
            self.asked.truncate(asked);
            self.sum_ids.retain(|_, list| {
                list.retain(|it| *it < sums);
                !list.is_empty()
            });
            for &(id, _) in self.externals[saved_externals.len()..].iter() {
                if id < self.atoms.len() {
                    self.atoms[id].is_external = false;
                }
            }
            self.externals = saved_externals;
            self.external_at = saved_external_at;
            self.stated = saved_stated;
        }
    }

    /// Runs a rule once, with each positive atom from its part of the tables, and each aggregate in its mode.
    fn run(&mut self, rule: &Compiled, parts: &[Part], modes: &[Mode]) -> Result<(), String> {
        let count = rule.vars.len();
        let mut bound = vec![false; count];
        let phases = phases(rule, parts, &mut bound, &mut self.tables, &self.values);
        let mut total_plans = Vec::new();
        for it in rule.totals.iter() {
            let mut own = Vec::new();
            for member in it.members.iter() {
                own.push(plan(&member.conds, &[], &mut bound.clone(), &mut self.tables, &self.values));
            }
            total_plans.push(own);
        }
        let mut plans = Vec::new();
        if let Target::Bounded(_, all, _) | Target::Either(all) = &rule.target {
            for part in all.iter() {
                let mut local = bound.clone();
                plans.push(plan(&part.conds, &[], &mut local, &mut self.tables, &self.values));
            }
        }
        for it in rule.theories.iter() {
            for member in it.members.iter() {
                plans.push(plan(&member.conds, &[], &mut bound.clone(), &mut self.tables, &self.values));
            }
        }
        for table in self.tables.iter_mut() {
            table.update_indexes();
        }
        let is_empty = phases[0].plan.steps.iter().any(|it| match it {
            Step::Scan { pred, part, .. } => {
                let table = &self.tables[*pred];
                match part {
                    Part::Old => table.old == 0,
                    Part::New => table.now == table.old,
                    Part::All => table.now == 0,
                }
            }
            _ => false,
        });
        if is_empty {
            return Ok(());
        }
        // A rule with no variables has no width to tell its bindings apart, so it gets one that is unused.
        let mut binding = vec![UNBOUND; count.max(1)];
        let mut seen = Seen::new();
        let mut found = binding.clone();
        for phase in phases.iter() {
            let mut next = Vec::new();
            for it in found.chunks(count.max(1)) {
                let mut join = Join::new(&self.tables, &self.atoms, &mut self.values, it.to_vec());
                join.run(&phase.plan.steps);
                next.append(&mut join.found);
            }
            found = next;
            if let Some(it) = phase.total {
                found = extend(self, &rule.totals, &total_plans, it, &found, count.max(1), modes[it.0], rule.line, &mut seen)?;
            }
        }
        for it in found.chunks(count.max(1)) {
            binding.copy_from_slice(it);
            self.write(rule, &plans, &total_plans, modes, &binding, &mut seen)?;
        }
        match self.values.error.take() {
            Some(it) => Err(it),
            None => Ok(()),
        }
    }

    /// Makes room for what is known of each predicate.
    fn add_tables(&mut self) {
        while self.tables.len() < self.preds.names.len() {
            self.is_cost.push(self.preds.names[self.tables.len()].0 == COST);
            self.tables.push(Table::new(self.preds.names[self.tables.len()].1));
        }
    }

    /// Of several statements about the same atom, clingo takes the last one before the last rule that needs the atom, or
    /// the first one if there is no such rule. A later step may give another value. One that is released stays so.
    fn add_external(&mut self, id: usize, value: External) {
        if self.atoms[id].is_fact {
            return;
        }
        let is_first = self.stated.insert(id);
        if let Some(it) = self.external_at.get(&id) {
            let is_needed = self.last_use.get(self.atoms[id].pred()).is_some_and(|it| *it > self.current);
            let old = &mut self.externals[*it].1;
            if *old != External::Released && (is_first || is_needed || value == External::Released) {
                *old = value;
            }
            return;
        }
        self.atoms[id].is_external = true;
        // This isn't about what rules keep possible.
        let kept = self.kept.take();
        self.derive(id);
        self.kept = kept;
        self.external_at.insert(id, self.externals.len());
        self.externals.push((id, value));
    }
}

/// Steps to find a rule's bindings. An aggregate can give a value to a variable only after the variables that it uses
/// have theirs.
fn phases(rule: &Compiled, parts: &[Part], bound: &mut [bool], tables: &mut [Table], values: &Values) -> Vec<Phase> {
    let mut left: Vec<usize> = (0..rule.body.len()).collect();
    let mut out = Vec::new();
    loop {
        let plan = plan_left(&rule.body, &mut left, parts, bound, tables, values);
        let total = next_total(&rule.totals, bound);
        out.push(Phase { plan, total });
        match total {
            Some((_, var)) => bound[var] = true,
            None => return out,
        }
    }
}

fn check_safety(rule: &Compiled, grounder: &mut Grounder) -> Result<(), String> {
    let count = rule.vars.len();
    let mut bound = vec![false; count];
    phases(rule, &[], &mut bound, &mut grounder.tables, &grounder.values);
    let mut used = vec![false; count];
    for it in rule.body.iter() {
        join::mark_cond(it, &mut used);
    }
    let mut missing = Vec::new();
    for it in rule.totals.iter() {
        for (_, guard) in it.guards.iter() {
            join::mark_vars(guard, &mut used);
        }
        for member in it.members.iter() {
            let (mut own, mut local) = (vec![false; count], bound.clone());
            plan(&member.conds, &[], &mut local, &mut grounder.tables, &grounder.values);
            for it in member.tuple.iter() {
                join::mark_vars(it, &mut own);
            }
            for it in member.conds.iter() {
                join::mark_cond(it, &mut own);
            }
            missing.append(&mut join::unsafe_vars(&rule.vars, &own, &local));
        }
    }
    for it in rule.theories.iter() {
        theories::mark_outer(it, &mut used);
        for member in it.members.iter() {
            let (mut own, mut local) = (vec![false; count], bound.clone());
            plan(&member.conds, &[], &mut local, &mut grounder.tables, &grounder.values);
            for it in member.tuple.iter() {
                theories::mark(it, &mut own);
            }
            for it in member.conds.iter() {
                join::mark_cond(it, &mut own);
            }
            missing.append(&mut join::unsafe_vars(&rule.vars, &own, &local));
        }
    }
    match &rule.target {
        Target::Constraint | Target::Theory => {}
        Target::External(atom, value) => {
            join::mark_pattern(atom, &mut used);
            join::mark_vars(value, &mut used);
        }
        Target::Directive(_, _, all) => all.iter().for_each(|it: &Expr| join::mark_vars(it, &mut used)),
        Target::Atom(atom) | Target::Free(atom) => join::mark_pattern(atom, &mut used),
        Target::Bounded(lower, parts, upper) => {
            if let Some(it) = lower {
                join::mark_vars(it, &mut used);
            }
            if let Some(it) = upper {
                join::mark_vars(it, &mut used);
            }
        }
        Target::Either(_) => {}
    }
    if let Target::Bounded(_, parts, _) | Target::Either(parts) = &rule.target {
        for part in parts.iter() {
            let (mut own, mut local) = (vec![false; count], bound.clone());
            plan(&part.conds, &[], &mut local, &mut grounder.tables, &grounder.values);
            join::mark_pattern(&part.atom, &mut own);
            for it in part.conds.iter() {
                join::mark_cond(it, &mut own);
            }
            missing.append(&mut join::unsafe_vars(&rule.vars, &own, &local));
        }
    }
    missing.append(&mut join::unsafe_vars(&rule.vars, &used, &bound));
    if missing.is_empty() {
        return Ok(());
    }
    missing.sort();
    missing.dedup();
    Err(rule.place.unsafe_text(&missing))
}

/// How a rule uses its aggregates, if these predicates are those that its head may depend on.
fn modes(rule: &Compiled, is_here: &dyn Fn(usize) -> bool) -> Vec<Mode> {
    let mut out = Vec::new();
    for it in rule.totals.iter() {
        let is_recursive = it.members.iter().any(|member| {
            member.conds.iter().any(|cond| match cond {
                Cond::Pos(atom) => is_here(atom.pred),
                _ => false,
            })
        });
        out.push(match (is_recursive, it.is_negated) {
            (false, _) => Mode::Plain,
            (true, false) => Mode::Recursive,
            (true, true) => Mode::InAnswer,
        });
    }
    out
}

/// The predicates in a rule's aggregates.
fn total_preds(rule: &Compiled) -> Vec<usize> {
    let mut out = Vec::new();
    for it in rule.totals.iter() {
        for member in it.members.iter() {
            body_preds(&member.conds, &mut out);
        }
    }
    out
}

fn body_preds(conds: &[Cond], out: &mut Vec<usize>) {
    for it in conds.iter() {
        if let Cond::Pos(atom) | Cond::Neg(_, atom) = it {
            out.push(atom.pred);
        }
    }
}

/// The predicates that a rule's head gives.
fn heads_of(rule: &Compiled) -> Vec<usize> {
    match &rule.target {
        Target::Constraint | Target::Directive(_, _, _) | Target::Theory => Vec::new(),
        Target::Atom(atom) | Target::Free(atom) | Target::External(atom, _) => vec![atom.pred],
        Target::Bounded(_, parts, _) | Target::Either(parts) => parts.iter().map(|it| it.atom.pred).collect(),
    }
}

/// `:- p(X1), -p(X1).` for each predicate that heads give both with and without a sign, if one of these is new.
fn conflicts(new: &HashSet<usize>, all: &HashSet<usize>, preds: &Preds) -> Vec<text::Rule> {
    let names_of = |list: &HashSet<usize>| -> HashSet<(&str, usize)> { list.iter().map(|it| (preds.names[*it].0.as_str(), preds.names[*it].1)).collect() };
    let (new, all) = (names_of(new), names_of(all));
    let mut both: Vec<(&str, usize)> = Vec::new();
    for it in all.iter() {
        let sign = format!("-{}", it.0);
        let other = (sign.as_str(), it.1);
        if all.contains(&other) && (new.contains(it) || new.contains(&other)) {
            both.push(*it);
        }
    }
    both.sort();
    let mut out = Vec::new();
    for (name, arity) in both {
        let variables: Vec<Term> = (1..=arity).map(|i| Term::Var(format!("X{i}"))).collect();
        let mut body = Vec::new();
        for name in [name.to_string(), format!("-{name}")] {
            let atom = if arity == 0 { Term::Sym(name) } else { Term::Fun(name, variables.clone()) };
            body.push(text::Literal::Atom(0, atom));
        }
        out.push(text::Rule { line: 0, place: text::Place::default(), part: 0, head: text::Head::Constraint, body });
    }
    out
}

/// Grounds a program that has only its part `base` and no scripts.
pub fn ground(program: &Program) -> Result<Ground, String> {
    let mut grounder = Grounder::new();
    grounder.step(program, &[("base".to_string(), Vec::new())])?;
    Ok(grounder.ground(program))
}

/// The value of a term without variables.
pub fn value(term: &Term, values: &mut Values) -> Result<u32, String> {
    let mut preds = Preds::new();
    let found = Compiler::new(values, &mut preds, &[]).value(term);
    match found {
        Some(it) => Ok(it),
        None => Err("this isn't a term with one value".to_string()),
    }
}

/// What a constant of the program stands for.
pub fn constant(program: &Program, name: &str, values: &mut Values) -> Result<Option<u32>, String> {
    let given = Constants::new(&program.constants)?;
    match given.values.get(name) {
        Some(term) => value(term, values).map(Some),
        None => Ok(None),
    }
}

impl Grounder {
    pub fn new() -> Grounder {
        Grounder {
            values: Values::new(),
            preds: Preds::new(),
            headed: HashSet::new(),
            is_cost: Vec::new(),
            tables: Vec::new(),
            atoms: Vec::new(),
            rules: Rules::new(),
            eithers: Vec::new(),
            theory: Theory::default(),
            directives: Vec::new(),
            externals: Vec::new(),
            done: (0, 0),
            is_trying: false,
            opposite: HashMap::new(),
            kinds: vec![Hidden::Not(usize::MAX)],
            sums: Vec::new(),
            extremes: Vec::new(),
            wishes: Vec::new(),
            asked: Vec::new(),
            written: Vec::new(),
            has_false: false,
            sum_ids: HashMap::new(),
            kept: None,
            again: HashMap::new(),
            external_at: HashMap::new(),
            stated: HashSet::new(),
            last_use: Vec::new(),
            current: 0,
            by_hand: Vec::new(),
            defined: RefCell::default(),
        }
    }

    /// Grounds these parts of the program, each with values for its parameters, and adds to what is there from earlier steps.
    pub fn step(&mut self, program: &Program, parts: &[(String, Vec<u32>)]) -> Result<(), String> {
        self.add_parts(program, parts).map_err(|error| match error.strip_prefix("line ").and_then(|it| it.split_once(": ")) {
            Some((line, rest)) => {
                // The error came from a rule on this line.
                let place = program.rules.iter().find(|it| it.line.to_string() == line).map(|it| it.place.text());
                format!("{}: error: {rest}", place.unwrap_or_else(|| "<unknown>".to_string()))
            }
            None => error,
        })
    }

    /// Notes what the program reads and nothing gives.
    fn note_missing(&mut self, program: &Program, is_now: &[bool]) {
        for it in program.mentions.iter().filter(|it| is_now.get(it.part).copied().unwrap_or(false)) {
            let found = self.preds.find(&it.name, it.arity);
            let is_there = found.is_some_and(|it| self.headed.contains(&it) || self.tables.get(it).is_some_and(|it| it.len() > 0));
            if is_there || program.defined.iter().any(|a| a.0 == it.name && a.1 == it.arity) {
                continue;
            }
            let what = if it.is_signature { "no atoms over signature occur in program" } else { "atom does not occur in any rule head" };
            self.values.note(values::ATOM_UNDEFINED, format!("{}: info: {what}:\n  {}\n", it.place.text(), it.text));
        }
    }

    fn add_parts(&mut self, program: &Program, parts: &[(String, Vec<u32>)]) -> Result<(), String> {
        self.values.forget_notes();
        let mut is_now = vec![false; program.parts.len()];
        let mut compiled = Vec::new();
        let given = Constants::new(&program.constants)?;
        let mut is_done: Vec<&(String, Vec<u32>)> = Vec::new();
        for it in parts.iter() {
            if is_done.contains(&it) {
                continue;
            }
            is_done.push(it);
            let (name, arguments) = it;
            let is_it = |block: &Block| block.name == *name && block.parameters.len() == arguments.len();
            for (i, block) in program.parts.iter().enumerate() {
                if !is_it(block) {
                    continue;
                }
                is_now[i] = true;
                let mut constants = Constants { values: given.values.clone() };
                for (name, value) in block.parameters.iter().zip(arguments.iter()) {
                    constants.values.insert(name.clone(), self.values.term(*value));
                }
                let mut compiler = Compiler::new(&mut self.values, &mut self.preds, &program.theories);
                let mut helpers: Vec<text::Rule> = Vec::new();
                for rule in program.rules.iter().filter(|it| it.part == i) {
                    let Some((rule, more)) = text::without_unnamed(rule) else {
                        compiler.rule(rule, &constants, &mut compiled)?;
                        continue;
                    };
                    for it in more.iter() {
                        if !helpers.iter().any(|a| a.head == it.head && a.body == it.body) {
                            compiler.rule(it, &constants, &mut compiled)?;
                            helpers.push(it.clone());
                        }
                    }
                    compiler.rule(&rule, &constants, &mut compiled)?;
                }
            }
        }
        let new: HashSet<usize> = compiled.iter().flat_map(heads_of).collect();
        self.headed.extend(new.iter().copied());
        for rule in conflicts(&new, &self.headed, &self.preds).iter() {
            Compiler::new(&mut self.values, &mut self.preds, &[]).rule(rule, &given, &mut compiled)?;
        }
        self.add_tables();
        self.add_rules(&compiled)?;
        self.note_missing(program, &is_now);
        self.settle();
        Ok(())
    }

    fn add_rules(&mut self, compiled: &[Compiled]) -> Result<(), String> {
        let count = self.preds.names.len();
        // For each predicate, those that it depends on, and those of them that aren't only under `not`.
        let mut uses: Vec<Vec<usize>> = vec![Vec::new(); count];
        let mut needed: Vec<Vec<usize>> = vec![Vec::new(); count];
        // A predicate of the rule's head. The heads of one choice or disjunction are in one component.
        let mut home: Vec<Option<usize>> = Vec::new();
        self.stated.clear();
        self.last_use = vec![0; count];
        for (i, rule) in compiled.iter().enumerate() {
            let heads = heads_of(rule);
            let mut negative = Vec::new();
            let mut needs = Vec::new();
            for it in rule.body.iter() {
                match it {
                    Cond::Neg(1, atom) => negative.push(atom.pred),
                    _ => body_preds(std::slice::from_ref(it), &mut needs),
                }
            }
            needs.append(&mut total_preds(rule));
            for it in theories::conditions(&rule.theories) {
                body_preds(std::slice::from_ref(it), &mut needs);
            }
            if let Target::Bounded(_, parts, _) | Target::Either(parts) = &rule.target {
                for part in parts.iter() {
                    body_preds(&part.conds, &mut needs);
                }
            }
            for it in needs.iter().chain(negative.iter()) {
                self.last_use[*it] = i;
            }
            for i in 0..heads.len() {
                let next = heads[(i + 1) % heads.len()];
                needed[heads[i]].extend_from_slice(&needs);
                needed[heads[i]].push(next);
                uses[heads[i]].extend_from_slice(&needs);
                uses[heads[i]].extend_from_slice(&negative);
                uses[heads[i]].push(next);
            }
            home.push(heads.first().copied());
        }
        // This leaves indexes that no rule may need.
        let mut tables: Vec<Table> = Vec::new();
        tables.resize_with(count, || Table::new(0));
        std::mem::swap(&mut self.tables, &mut tables);
        // One rule of the text may be several here.
        let mut wrong: Vec<String> = Vec::new();
        for rule in compiled.iter() {
            wrong.extend(check_safety(rule, self).err().filter(|it| !wrong.contains(it)));
        }
        self.tables = tables;
        if !wrong.is_empty() {
            return Err(wrong.join("\n"));
        }

        // Within a loop through `not`, some predicates can still come before others.
        let mut components = Vec::new();
        let mut place = vec![usize::MAX; count];
        for all in components::find(&uses) {
            if all.len() == 1 {
                components.push(all);
                continue;
            }
            for (i, it) in all.iter().enumerate() {
                place[*it] = i;
            }
            let is_here = |it: usize| place[it] != usize::MAX;
            let inner: Vec<Vec<usize>> =
                all.iter().map(|it| needed[*it].iter().filter(|it| is_here(**it)).map(|it| place[*it]).collect()).collect();
            for part in components::find(&inner) {
                components.push(part.iter().map(|it| all[*it]).collect());
            }
            for it in all.iter() {
                place[*it] = usize::MAX;
            }
        }
        let mut component_of = vec![0; count];
        for i in 0..components.len() {
            for it in components[i].iter() {
                component_of[*it] = i;
            }
        }
        let mut rules_of: Vec<Vec<usize>> = vec![Vec::new(); components.len()];
        let mut last = Vec::new();
        for i in 0..compiled.len() {
            match home[i] {
                Some(it) => rules_of[component_of[it]].push(i),
                None => last.push(i),
            }
        }
        // What was complete in the step before gets more atoms now, and rules with `not` may come before these.
        for i in (0..components.len()).filter(|it| !rules_of[*it].is_empty()) {
            components[i].iter().for_each(|it| self.tables[*it].settled = false);
        }
        for i in 0..components.len() {
            if !rules_of[i].is_empty() {
                self.component(&components[i], &rules_of[i], compiled)?;
            }
            for pred in components[i].iter() {
                let table = &mut self.tables[*pred];
                table.settled = true;
                table.is_current = false;
                // Without rules, its atoms can come from elsewhere.
                table.now = table.len();
            }
        }
        for r in last {
            let rule = &compiled[r];
            self.run(rule, &[], &vec![Mode::Plain; rule.totals.len()])?;
        }
        self.check_asked()
    }

    /// Grounds the rules of predicates that depend on each other.
    fn component(&mut self, preds: &[usize], rules: &[usize], compiled: &[Compiled]) -> Result<(), String> {
        let is_here = |pred: usize| preds.contains(&pred);
        for pred in preds.iter() {
            let table = &mut self.tables[*pred];
            table.is_current = true;
            table.settled = false;
            // Atoms from earlier steps are new to these rules.
            table.old = 0;
            table.now = 0;
        }
        let mut again: Vec<(usize, Vec<bool>)> = Vec::new();
        // The rules with an aggregate or a head's condition about atoms of this component, since it isn't known yet which are possible.
        let mut waiting: Vec<(usize, Vec<Mode>)> = Vec::new();
        let start = (self.rules.len(), self.eithers.len());
        for r in rules.iter() {
            let rule = &compiled[*r];
            // Its heads have conditions on such atoms.
            let mut is_open = false;
            if let Target::Bounded(_, parts, _) | Target::Either(parts) = &rule.target {
                let mut needs = Vec::new();
                for part in parts.iter() {
                    body_preds(&part.conds, &mut needs);
                }
                is_open = needs.iter().any(|it| is_here(*it));
            }
            let mut read = Vec::new();
            for it in theories::conditions(&rule.theories) {
                body_preds(std::slice::from_ref(it), &mut read);
            }
            is_open = is_open || read.iter().any(|it| is_here(*it));
            let modes = modes(rule, &is_here);
            if is_open || total_preds(rule).iter().any(|it| is_here(*it)) {
                self.attempt(rule, &modes)?;
                waiting.push((*r, modes));
                continue;
            }
            let mut recursive = Vec::new();
            for it in rule.body.iter() {
                if let Cond::Pos(atom) = it {
                    recursive.push(is_here(atom.pred));
                }
            }
            if recursive.iter().any(|it| *it) {
                again.push((*r, recursive));
            } else {
                self.current = *r;
                self.run(rule, &[], &modes)?;
            }
        }
        // Each round's rules see what is there at its start.
        loop {
            let mut has_new = false;
            for pred in preds.iter() {
                let table = &mut self.tables[*pred];
                table.old = table.now;
                table.now = table.len();
                has_new = has_new || table.now > table.old;
            }
            if !has_new {
                break;
            }
            for (r, recursive) in again.iter() {
                for new in 0..recursive.len() {
                    if !recursive[new] {
                        continue;
                    }
                    let mut parts = Vec::new();
                    for k in 0..recursive.len() {
                        parts.push(if !recursive[k] || k > new {
                            Part::All
                        } else if k == new {
                            Part::New
                        } else {
                            Part::Old
                        });
                    }
                    let rule = &compiled[*r];
                    self.current = *r;
                    self.run(rule, &parts, &vec![Mode::Plain; rule.totals.len()])?;
                }
            }
            for (r, modes) in waiting.iter() {
                self.current = *r;
                self.attempt(&compiled[*r], modes)?;
            }
        }
        for pred in preds.iter() {
            self.tables[*pred].settled = true;
        }
        if !waiting.is_empty() {
            let mut rules = Vec::new();
            for (r, modes) in waiting.iter() {
                rules.push((*r, &compiled[*r], modes));
            }
            return self.write_waiting(preds, start, &rules);
        }
        if self.eithers[start.1..].iter().any(|it| it.heads.iter().any(|it| it.is_plain() && self.atoms[it.atom].is_fact)) {
            self.prune(preds, start, &[])?;
        }
        Ok(())
    }

    /// Drops what was settled only after a rule of this step was written.
    fn settle(&mut self) {
        let atoms = &self.atoms;
        let first = self.done.0;
        // The sums' texts still have such conditions, and a proof compares these rules with them.
        let fate = |rule: &Line| {
            if matches!(rule.head, Top::Atom(it) if atoms[it].pred() == HIDDEN) {
                Fate::Stays
            } else if rule.neg.iter().any(|it| atoms[*it as usize].is_fact) {
                Fate::Goes
            } else {
                Fate::IsTrimmed
            }
        };
        self.rules.sift(first, fate, |it| !atoms[it].is_fact, |it| atoms[it].is_possible);
        let mut at = 0;
        let first = self.done.1;
        self.eithers.retain_mut(|it| {
            at += 1;
            if at <= first {
                return true;
            }
            let can_hold = !it.heads.iter().any(|it| it.is_plain() && atoms[it.atom].is_fact) && !it.neg.iter().any(|it| atoms[*it].is_fact);
            it.pos.retain(|it| !atoms[*it].is_fact);
            it.neg.retain(|it| atoms[*it].is_possible);
            can_hold
        });
        self.done = (self.rules.len(), self.eithers.len());
        self.atoms.iter_mut().for_each(|it| it.is_old = it.is_possible);
    }

    /// The name of an atom's predicate and its arguments, unless it is hidden or a theory's.
    pub fn atom_of(&self, id: usize) -> Option<(&str, &[u32])> {
        let it = &self.atoms[id];
        if it.pred() >= THEORY { None } else { Some((self.preds.names[it.pred()].0.as_str(), self.args_of(id))) }
    }

    /// The atom that looks like this term, if there is one.
    pub fn find(&self, term: u32) -> Option<usize> {
        let (name, at) = match self.values.get(term) {
            Value::Sym(name) => (name, Vec::new()),
            Value::Fun(name, at) => (name, at.to_vec()),
            _ => return None,
        };
        let pred = self.preds.find(self.values.name_of(name), at.len())?;
        let id = self.tables.get(pred)?.find(&at)?;
        if self.atoms[id].is_possible { Some(id) } else { None }
    }

    /// The atom that looks like this term. If there is none yet, then it may come from a rule that is added by hand.
    pub fn add_atom(&mut self, term: u32) -> Option<usize> {
        let (name, at) = match self.values.get(term) {
            Value::Sym(name) => (name, Vec::new()),
            Value::Fun(name, at) => (name, at.to_vec()),
            _ => return None,
        };
        let name = self.values.name_of(name).to_string();
        let pred = self.preds.id(&name, at.len());
        self.add_tables();
        let id = self.atom(pred, &at);
        if !self.atoms[id].is_possible {
            self.headed.insert(pred);
            self.by_hand.push(id);
        }
        self.derive(id);
        self.atoms[id].is_old = true;
        Some(id)
    }

    /// Rules out that an atom that was added by hand holds together with the one that has the other sign.
    pub fn exclude_opposites(&mut self) {
        for id in std::mem::take(&mut self.by_hand) {
            let (name, arity) = self.preds.names[self.atoms[id].pred()].clone();
            let other = match name.strip_prefix('-') {
                Some(it) => it.to_string(),
                None => format!("-{name}"),
            };
            let Some(pred) = self.preds.find(&other, arity) else { continue };
            let found = self.tables.get(pred).and_then(|it| it.find(self.args_of(id)));
            let Some(found) = found.filter(|it| self.atoms[*it].is_possible) else { continue };
            self.rules.push(Rule { head: Head::Constraint, pos: vec![id.min(found), id.max(found)], neg: Vec::new() });
        }
    }

    /// An atom that has no name in the program, but which rules added by hand may use.
    pub fn add_nameless(&mut self) -> usize {
        self.add_hidden(Hidden::Not(usize::MAX))
    }

    /// The names and arities of the predicates that programs can name, by their numbers.
    pub fn signatures(&self) -> Vec<(usize, &str, usize)> {
        let all = self.preds.names.iter().enumerate().take(self.tables.len());
        all.filter(|it| !it.1.0.starts_with('#') && self.tables[it.0].len() > 0).map(|(i, it)| (i, it.0.as_str(), it.1)).collect()
    }

    /// The atoms of a predicate, in the order in which they came.
    pub fn atoms_in(&self, pred: usize) -> impl Iterator<Item = usize> {
        self.tables.get(pred).into_iter().flat_map(|it| it.atoms())
    }

    /// The atom at a place among those of its predicate.
    pub fn atom_in(&self, pred: usize, at: usize) -> Option<usize> {
        self.tables.get(pred).filter(|it| at < it.len()).map(|it| it.atom(at))
    }

    /// Whether this is the place of an atom that is possible, and not one that it had before it was dropped.
    pub fn is_place(&self, id: usize, at: usize) -> bool {
        self.atoms[id].is_possible && self.again.get(&id).is_none_or(|it| *it == at)
    }

    /// The place of an atom among those of its predicate.
    pub fn place_of(&self, id: usize) -> (usize, usize) {
        let pred = self.atoms[id].pred();
        if let Some(it) = self.again.get(&id) {
            return (pred, *it);
        }
        let table = &self.tables[pred];
        // They come in the order of their numbers, most of the time.
        let (mut low, mut high) = (0, table.len());
        while low < high {
            let middle = (low + high) / 2;
            if table.atom(middle) < id {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        if low < table.len() && table.atom(low) == id {
            return (pred, low);
        }
        (pred, table.atoms().position(|it| it == id).unwrap_or(0))
    }

    pub fn is_possible(&self, id: usize) -> bool {
        self.atoms[id].is_possible
    }

    /// The name of an atom and its arguments, unless it has no name.
    pub fn parts_of(&self, id: usize) -> Option<(&str, &[u32])> {
        let it = &self.atoms[id];
        if it.pred() >= THEORY { None } else { Some((&self.preds.names[it.pred()].0, self.tables[it.pred()].row(it.row))) }
    }

    /// An atom as a term, unless it has no name.
    pub fn value_of(&mut self, id: usize) -> Option<u32> {
        let it = &self.atoms[id];
        if it.pred() >= THEORY {
            return None;
        }
        let name = self.values.name(&self.preds.names[it.pred()].0);
        let at = self.tables[it.pred()].row(it.row);
        Some(self.values.add(if at.is_empty() { Value::Sym(name) } else { Value::Fun(name, at) }))
    }

    /// Adds a theory's atom by hand, and gives the atom that says whether it holds. A directive has none, and gives 0.
    pub fn add_theory_atom(&mut self, value: GroundTheoryAtom, is_directive: bool) -> usize {
        self.place_theory_atom(value, is_directive, None).unwrap_or(0)
    }

    /// Whether it has atoms that say more than what a proof covers.
    pub fn is_beyond_proofs(&self) -> bool {
        self.has_false || self.preds.names.iter().any(|it| it.0 == text::ALL)
    }

    /// Whether nothing that is settled makes this rule's body false.
    fn may_hold(&self, rule: &Line) -> bool {
        rule.pos.iter().all(|it| self.atoms[*it as usize].is_possible) && !rule.neg.iter().any(|it| self.atoms[*it as usize].is_fact)
    }

    pub fn rules(&self) -> &Rules {
        &self.rules
    }

    pub fn disjunctions(&self) -> &[Disjunction] {
        &self.eithers
    }

    /// The weight and the priority of an atom that stands for a cost.
    pub fn cost_of(&self, id: usize) -> Option<(i64, i64)> {
        let it = &self.atoms[id];
        if it.pred() < THEORY && self.is_cost[it.pred()] { self.cost(self.args_of(id)) } else { None }
    }

    /// Whether a theory's atom has this number, and which.
    pub fn theory_place(&self, id: usize) -> Option<usize> {
        if self.atoms[id].pred() == THEORY { Some(self.atoms[id].row as usize) } else { None }
    }

    pub fn is_fact(&self, id: usize) -> bool {
        self.atoms[id].is_fact
    }

    /// Where an atom is among the external ones.
    pub fn external_place(&self, id: usize) -> Option<usize> {
        self.external_at.get(&id).copied()
    }

    /// Whether it is external and no rule defines it.
    pub fn is_external(&self, id: usize) -> bool {
        self.external_at.get(&id).is_some_and(|it| self.externals[*it].1 != External::Released) && !self.is_defined(id)
    }

    /// Whether some rule or `#external` has it.
    pub fn is_known(&self, id: usize) -> bool {
        let it = &self.atoms[id];
        it.is_possible && !(it.pred() == HIDDEN && it.row == 0) || self.external_at.contains_key(&id) || self.is_defined(id)
    }

    fn is_defined(&self, id: usize) -> bool {
        let mut it = self.defined.borrow_mut();
        let (rules, eithers, found) = &mut *it;
        for it in self.rules.from((*rules).min(self.rules.len())) {
            it.each_head(|it| {
                found.insert(it);
            });
        }
        for it in self.eithers[(*eithers).min(self.eithers.len())..].iter() {
            found.extend(it.heads.iter().map(|it| it.atom));
        }
        (*rules, *eithers) = (self.rules.len(), self.eithers.len());
        found.contains(&id)
    }

    /// Whether some constraint has nothing left that could be false.
    pub fn is_conflicting(&self) -> bool {
        self.rules.iter().any(|it| matches!(it.head, Top::Constraint) && it.pos.is_empty() && it.neg.is_empty())
    }

    pub fn atom_count(&self) -> usize {
        self.atoms.len()
    }

    /// Sets the value of an external atom.
    pub fn assign(&mut self, id: usize, value: External) {
        if let Some(it) = self.external_at.get(&id) {
            if self.externals[*it].1 != External::Released {
                self.externals[*it].1 = value;
            }
        }
    }

    /// Whether there are external atoms that weren't released.
    pub fn has_open_externals(&self) -> bool {
        self.externals.iter().any(|it| it.1 != External::Released)
    }

    /// Settles an atom for good, as the search has found it. A later step may leave it out of rules then.
    pub fn fix(&mut self, id: usize, is_true: bool) {
        if self.atoms[id].pred() >= THEORY {
            return;
        }
        if let Some(at) = self.external_at.get(&id).copied() {
            if is_true || self.externals[at].1 != External::Released {
                return;
            }
            // Once it is released and false, it is like any other atom, and may be external again.
            self.external_at.remove(&id);
            self.externals.remove(at);
            self.external_at.values_mut().filter(|it| **it > at).for_each(|it| *it -= 1);
            self.atoms[id].is_external = false;
        }
        if is_true {
            self.atoms[id].is_fact = self.atoms[id].is_possible;
        } else {
            self.atoms[id].is_possible = false;
            self.atoms[id].is_old = false;
            self.again.insert(id, 0);
        }
    }

    /// Costs that are there so far don't count any more, and may come again.
    pub fn forget_costs(&mut self) {
        for pred in 0..self.tables.len() {
            if self.is_cost[pred] {
                let table = std::mem::replace(&mut self.tables[pred], Table::new(self.preds.names[pred].1));
                for id in table.known() {
                    self.atoms[id].pred = HIDDEN as u32;
                    self.atoms[id].row = 0;
                }
            }
        }
    }

    /// Adds an external atom by hand, or changes its value.
    pub fn declare(&mut self, id: usize, value: External) {
        self.atoms[id].is_possible = true;
        self.atoms[id].is_external = true;
        match self.external_at.get(&id) {
            Some(it) => self.externals[*it].1 = value,
            None => {
                self.external_at.insert(id, self.externals.len());
                self.externals.push((id, value));
            }
        }
    }

    pub fn add_rule(&mut self, rule: Rule) {
        self.rules.push(rule);
        self.done.0 = self.rules.len();
    }

    pub fn add_either(&mut self, heads: Vec<usize>, pos: Vec<usize>, neg: Vec<usize>) {
        let given: Vec<Given> = heads.iter().map(|it| Given { atom: *it, cond: (Vec::new(), Vec::new()) }).collect();
        let needs = vec![Vec::new(); heads.len()];
        self.eithers.push(Disjunction { heads: given, whole: heads, needs, some: None, pos, neg, line: 0, shown: None });
        self.done.1 = self.eithers.len();
    }

    /// An atom for a cost that a rule added by hand gives.
    pub fn add_cost(&mut self, weight: i64, priority: i64) -> usize {
        let pred = self.preds.id(COST, 3);
        self.add_tables();
        // Each needs a tuple of its own.
        let at = vec![self.values.add(Value::Num(weight)), self.values.add(Value::Num(priority)), self.values.add(Value::Num(self.atoms.len() as i64))];
        let id = self.atom(pred, &at);
        self.derive(id);
        self.atoms[id].is_old = true;
        id
    }

    /// The atom that is true if this one isn't.
    pub fn opposite(&mut self, id: usize) -> usize {
        let id = self.hidden(id);
        self.done.0 = self.rules.len();
        id
    }

    pub fn len(&self) -> usize {
        self.atoms.len()
    }

    /// An atom's text, which is empty if it is hidden.
    pub fn name_of(&self, id: usize) -> String {
        let atom = &self.atoms[id];
        let mut text = String::new();
        if atom.pred() == THEORY {
            text = self.theory_text(atom.row as usize);
        } else if atom.pred() == HIDDEN {
            // It has no text.
        } else if self.is_cost[atom.pred()] {
            if let Some((weight, priority)) = self.cost_of(id) {
                text = format!("[{weight}@{priority}");
            }
            for it in self.args_of(id)[2..].iter() {
                text.push(',');
                self.values.show(*it, &mut text);
            }
            text.push(']');
        } else {
            let (name, arity) = &self.preds.names[atom.pred()];
            text.push_str(name);
            if *arity > 0 {
                self.values.show_all(self.args_of(id), false, &mut text);
            }
        }
        text
    }

    pub fn is_named(&self, id: usize) -> bool {
        self.atoms[id].pred() != HIDDEN
    }

    /// Whether it looks like an atom of the program.
    pub fn has_plain_name(&self, id: usize) -> bool {
        let pred = self.atoms[id].pred();
        pred < THEORY && !self.is_cost[pred] && !self.preds.names[pred].0.starts_with('#')
    }

    /// Whether answers print it.
    fn is_shown(&self, program: &Program, id: usize) -> bool {
        let pred = self.atoms[id].pred();
        pred < THEORY && !self.is_cost[pred] && self.lets_through(program, pred)
    }

    fn lets_through(&self, program: &Program, pred: usize) -> bool {
        let (name, arity) = &self.preds.names[pred];
        !name.starts_with('#') && program.shown.as_ref().is_none_or(|all| all.iter().any(|it| it.0 == *name && it.1 == *arity))
    }

    /// For each atom, whether answers print it.
    pub fn shown(&self, program: &Program) -> Vec<bool> {
        let of: Vec<bool> = (0..self.preds.names.len()).map(|it| !self.is_cost.get(it).copied().unwrap_or(false) && self.lets_through(program, it)).collect();
        self.atoms.iter().map(|it| of.get(it.pred()).copied().unwrap_or(false)).collect()
    }

    /// The atoms that stand for costs, in order, each with its weight and its priority.
    pub fn costs(&self) -> Vec<(usize, i64, i64)> {
        let mut out = Vec::new();
        for pred in (0..self.tables.len()).filter(|it| self.is_cost[*it]) {
            out.extend(self.tables[pred].known().filter_map(|it| self.cost_of(it).map(|(weight, priority)| (it, weight, priority))));
        }
        out.sort();
        out
    }

    /// What each atom stands for if it is hidden.
    pub fn kinds(&self) -> impl Iterator<Item = Hidden> {
        (0..self.atoms.len()).map(|it| self.kind_of(it))
    }

    /// The text of each sum, and how to write that it is at least 0, given all atoms' names.
    pub fn texts(&self, names: &[String]) -> (Vec<String>, Vec<Option<String>>) {
        (self.sum_texts(names), self.wish_texts(names))
    }

    /// Each sum's items: a weight, an atom, and whether that has to be true for the item to count.
    pub fn weights(&self) -> Vec<Vec<(i64, usize, bool)>> {
        self.sums.iter().map(|it| it.weights()).collect()
    }

    /// Whether each sum's items may depend on an atom whose rule needs it.
    pub fn recursive(&self) -> Vec<bool> {
        self.sums.iter().map(|it| it.is_recursive).collect()
    }

    /// The rules that only say what the atoms stand for that disjunctions have for a head with a condition.
    pub fn whole_rules(&self) -> Vec<Rule> {
        whole_rules(&self.eithers, self.atoms.len())
    }

    /// The disjunctions as the check takes them.
    pub fn whole_eithers(&self) -> Vec<Either> {
        self.eithers.iter().map(|it| Either { heads: it.whole.clone(), pos: it.pos.clone(), neg: it.neg.clone() }).collect()
    }

    /// All rules, and `more` after them.
    pub fn lend_rules(&self, more: Vec<Rule>) -> std::rc::Rc<Vec<Rule>> {
        self.rules.lend(more)
    }

    /// All that was grounded so far.
    pub fn ground(&self, program: &Program) -> Ground {
        let mut out = self.ground_without_rules(program);
        out.rules = self.rules.iter().map(|it| it.rule()).collect();
        let mut more = whole_rules(&self.eithers, self.atoms.len());
        out.extra = more.len();
        out.rules.append(&mut more);
        out
    }

    /// The same without the rules with one head or none, which take the most memory.
    pub fn ground_without_rules(&self, program: &Program) -> Ground {
        let atoms = &self.atoms;
        let mut eithers = Vec::new();
        for it in self.eithers.iter() {
            eithers.push(Either { heads: it.whole.clone(), pos: it.pos.clone(), neg: it.neg.clone() });
        }
        let (mut names, mut shown, mut costs) = (Vec::new(), Vec::new(), Vec::new());
        for id in 0..atoms.len() {
            let text = self.name_of(id);
            let cost = self.cost_of(id);
            let is_shown = self.is_shown(program, id);
            names.push(text);
            shown.push(is_shown);
            costs.push(cost);
        }
        let (sums, wishes) = self.texts(&names);
        Ground {
            rules: Vec::new(),
            eithers,
            disjunctions: self.eithers.clone(),
            extra: 0,
            hidden: (0..atoms.len()).map(|it| self.kind_of(it)).collect(),
            sums,
            wishes,
            weights: self.weights(),
            recursive: self.recursive(),
            shown,
            is_fact: atoms.iter().map(|it| it.is_fact).collect(),
            costs,
            names,
        }
    }

    /// A theory atom without its elements' conditions, if there are none.
    fn theory_text(&self, place: usize) -> String {
        let (atom, _) = &self.theory.atoms[place];
        let mut text = "&".to_string();
        self.theory.show(atom.name, &mut text);
        text.push('{');
        for (i, it) in atom.elements.iter().enumerate() {
            if i > 0 {
                text.push(';');
            }
            self.theory.show_all(&self.theory.elements[*it as usize].tuple, &mut text);
        }
        text.push('}');
        if let Some((operator, term)) = &atom.guard {
            text.push_str(operator);
            self.theory.show(*term, &mut text);
        }
        text
    }
}
