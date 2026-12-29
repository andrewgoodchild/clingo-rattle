//! Finds the values of rules' variables, and writes the ground rules.

use crate::{Directive, External, Grounder, values};
use crate::compile::{Compiled, Cond, Expr, Pattern, Target, Total};
use crate::join::{Join, Part, Plan, Step, Table, UNBOUND, eval, plan, plan_left};
use crate::rules::{Fate, Line, Top};
use crate::totals::{Hidden, Mode, Phase, Seen, extend, next_total};
use crate::values::Values;
use stable::{Choice, Head, Rule};
use std::collections::HashSet;
use text::{COST, Fold, Rel};

/// How a condition on an atom stands while a rule is written.
enum Status {
    True,
    False,
    Open(usize),
}

impl Grounder {
    /// The arguments, or `None` if one isn't defined.
    pub(crate) fn arguments(&mut self, atom: &Pattern, binding: &[u32]) -> Option<Vec<u32>> {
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

    pub(crate) fn hidden(&mut self, of: usize) -> usize {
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
    pub(crate) fn body(&mut self, conds: &[Cond], binding: &[u32]) -> Option<(Vec<usize>, Vec<usize>)> {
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

    pub(crate) fn write(&mut self, rule: &Compiled, plans: &[Plan], total_plans: &[Vec<Plan>], modes: &[Mode], binding: &[u32], seen: &mut Seen) -> Result<(), String> {
        let is_trying = self.is_trying;
        let mut body = match self.body(&rule.body, binding) {
            Some(it) => it,
            None => return Ok(()),
        };
        for (i, it) in rule.totals.iter().enumerate() {
            if modes[i] == Mode::Skipped {
                continue;
            }
            let total = self.total(i, it, &total_plans[i], binding, seen)?;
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
                let (mut at, mut may_choose) = (0, rule.limits.is_empty() || self.is_gathering());
                for (i, it) in rule.limits.iter().enumerate() {
                    let own = &plans[at..at + it.total.members.len()];
                    at += it.total.members.len();
                    // All bindings with the same values of these variables share what was found.
                    let key = (usize::MAX - i, it.total.uses.iter().map(|it| binding[*it]).collect::<Vec<u32>>());
                    let known = seen.get(&key).map(|it| it.0 == 1);
                    let holds = match known {
                        Some(it) => it,
                        None => self.may_choose(it, own, binding),
                    };
                    seen.insert(key, (holds as i64, 0));
                    may_choose = may_choose || holds;
                }
                if !may_choose {
                    return Ok(());
                }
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
                return self.write_bounded((lower, parts, upper), plans, binding, (pos, neg), is_trying);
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
    pub(crate) fn attempt(&mut self, rule: &Compiled, modes: &[Mode]) -> Result<(), String> {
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
    pub(crate) fn prune(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(&Compiled, &Vec<Mode>)]) -> Result<bool, String> {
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
    pub(crate) fn write_waiting(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(usize, &Compiled, &Vec<Mode>)]) -> Result<(), String> {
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
    pub(crate) fn run(&mut self, rule: &Compiled, parts: &[Part], modes: &[Mode]) -> Result<(), String> {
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
        for member in rule.limits.iter().flat_map(|it| it.total.members.iter()) {
            plans.push(plan(&member.conds, &[], &mut bound.clone(), &mut self.tables, &self.values));
        }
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
                found = extend(self, &rule.totals, &total_plans, it, &found, count.max(1), rule.line, &mut seen)?;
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
    pub(crate) fn add_tables(&mut self) {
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
pub(crate) fn phases(rule: &Compiled, parts: &[Part], bound: &mut [bool], tables: &mut [Table], values: &Values) -> Vec<Phase> {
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

/// How a rule uses its aggregates, if these predicates are those that its head may depend on.
pub(crate) fn modes(rule: &Compiled, is_here: &dyn Fn(usize) -> bool) -> Vec<Mode> {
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

/// The predicates in a rule's aggregates, and in what limits its head.
pub(crate) fn total_preds(rule: &Compiled) -> Vec<usize> {
    let mut out = Vec::new();
    for it in rule.totals.iter().chain(rule.limits.iter().map(|it| &it.total)) {
        for member in it.members.iter() {
            body_preds(&member.conds, &mut out);
        }
    }
    out
}

pub(crate) fn body_preds(conds: &[Cond], out: &mut Vec<usize>) {
    for it in conds.iter() {
        if let Cond::Pos(atom) | Cond::Neg(_, atom) = it {
            out.push(atom.pred);
        }
    }
}

/// The predicates that a rule's head gives.
pub(crate) fn heads_of(rule: &Compiled) -> Vec<usize> {
    match &rule.target {
        Target::Constraint | Target::Directive(_, _, _) | Target::Theory => Vec::new(),
        Target::Atom(atom) | Target::Free(atom) | Target::External(atom, _) => vec![atom.pred],
        Target::Bounded(_, parts, _) | Target::Either(parts) => parts.iter().map(|it| it.atom.pred).collect(),
    }
}
