//! Turns rules with variables into rules without. Nothing here is trusted by the proof of `stable`.
//!
//! Predicates that depend on each other form a component. Each component is grounded after all those that it
//! depends on, in rounds: a round looks only for bindings that use an atom which the last one found.

mod compile;
mod components;
mod heads;
mod join;
mod totals;
mod values;
mod write;

use compile::{Compiled, Compiler, Cond, Constants, Pattern, Preds, Target};
use join::{Join, Part, Plan, Step, Table, UNBOUND, eval, plan, plan_left};
pub use heads::{Disjunction, Given};
use heads::whole_rules;
use minimal::Either;
use stable::{Choice, Head, Rule};
use std::collections::{HashMap, HashSet};
use text::{COST, Program, SHOW};
pub use totals::Hidden;
use totals::{Asked, Extreme, Mode, Phase, Seen, Sum, Wish, extend, next_total};
use values::Values;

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

struct Atom {
    pred: usize,
    at: Vec<u32>,
    /// Some rule may derive it.
    is_possible: bool,
    is_fact: bool,
    hidden: Hidden,
}

/// The predicate of hidden atoms. No program can write its name.
const HIDDEN: usize = usize::MAX;

struct Grounder {
    values: Values,
    /// Which predicates are for costs.
    is_cost: Vec<bool>,
    tables: Vec<Table>,
    atoms: Vec<Atom>,
    rules: Vec<Rule>,
    eithers: Vec<Disjunction>,
    /// The name of each predicate.
    terms: Vec<String>,
    /// This only looks what the rules may derive.
    is_trying: bool,
    /// For an atom, the hidden atom that is true if it is false.
    opposite: Vec<Option<usize>>,
    sums: Vec<Sum>,
    extremes: Vec<Extreme>,
    wishes: Vec<Wish>,
    asked: Vec<Asked>,
    sum_ids: HashMap<totals::Key, usize>,
    /// While this looks which atoms are still possible, those that are.
    kept: Option<HashSet<usize>>,
}

/// How a condition on an atom stands while a rule is written.
enum Status {
    True,
    False,
    Open(usize),
}

impl Grounder {
    fn atom(&mut self, pred: usize, at: Vec<u32>) -> usize {
        if let Some(id) = self.tables[pred].ids.get(&at) {
            return *id;
        }
        let id = self.atoms.len();
        self.tables[pred].ids.insert(at.clone(), id);
        self.atoms.push(Atom {
            pred,
            at,
            is_possible: false,
            is_fact: false,
            hidden: Hidden::No,
        });
        self.opposite.push(None);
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
        let pred = self.atoms[id].pred;
        let at = self.atoms[id].at.clone();
        self.tables[pred].list.push(id);
        self.tables[pred].args.push(at);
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
        match self.tables[atom.pred].ids.get(&at) {
            Some(id) if self.atoms[*id].is_fact => Status::True,
            Some(id) if self.atoms[*id].is_possible => Status::Open(*id),
            _ => Status::False,
        }
    }

    fn negative(&mut self, atom: &Pattern, binding: &[u32]) -> Status {
        let at = match self.arguments(atom, binding) {
            Some(it) => it,
            None => return Status::False,
        };
        if self.tables[atom.pred].settled {
            return match self.tables[atom.pred].ids.get(&at) {
                Some(id) if self.atoms[*id].is_fact => Status::False,
                Some(id) if self.atoms[*id].is_possible => Status::Open(*id),
                _ => Status::True,
            };
        }
        let id = self.atom(atom.pred, at);
        if self.atoms[id].is_fact { Status::False } else { Status::Open(id) }
    }

    fn hidden(&mut self, of: usize) -> usize {
        if let Some(it) = self.opposite[of] {
            return it;
        }
        let id = self.add_hidden(Hidden::Not(of));
        self.opposite[of] = Some(id);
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
                            let of = self.atom(atom.pred, at);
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
            if body.0.iter().any(|it| body.1.contains(it)) {
                return Ok(());
            }
        }
        let (pos, neg) = body;
        let head = match &rule.target {
            Target::Constraint => Head::Constraint,
            Target::Atom(atom) => {
                let at = match self.arguments(atom, binding) {
                    Some(it) => it,
                    None => return Ok(()),
                };
                // Clingo leaves out a cost that isn't a number, too.
                if self.is_cost[atom.pred] && self.cost(&at).is_none() {
                    return Ok(());
                }
                let id = self.atom(atom.pred, at);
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
                let id = self.atom(atom.pred, at);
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
        self.sum_ids.retain(|_, it| *it < sums);
        Ok(())
    }

    /// Leaves out the atoms of a component that turn out to be impossible, once all that may be possible are there. The
    /// component's rules are those from `start` on, first of `rules` and then of `eithers`, and `waiting`, which aren't written yet. It returns whether there were
    /// any.
    fn prune(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(&Compiled, &Vec<Mode>)]) -> Result<bool, String> {
        let mut had_more = false;
        loop {
            let mut kept = HashSet::new();
            let can_hold = |pos: &[usize], neg: &[usize]| {
                pos.iter().all(|it| self.atoms[*it].is_possible) && !neg.iter().any(|it| self.atoms[*it].is_fact)
            };
            for it in self.eithers[start.1..].iter() {
                // With a head that is a fact, it gives no other.
                if can_hold(&it.pos, &it.neg) && !it.heads.iter().any(|it| it.is_plain() && self.atoms[it.atom].is_fact) {
                    kept.extend(it.heads.iter().filter(|it| can_hold(&it.cond.0, &it.cond.1)).map(|it| it.atom));
                }
            }
            for rule in self.rules[start.0..].iter() {
                if can_hold(&rule.pos, &rule.neg) {
                    match &rule.head {
                        Head::Atom(it) => {
                            kept.insert(*it);
                        }
                        Head::Among(choice) => kept.extend(choice.atoms.iter().copied()),
                        Head::Constraint => {}
                    }
                }
            }
            self.kept = Some(kept);
            for (rule, modes) in waiting.iter() {
                self.attempt(rule, modes)?;
            }
            let kept = self.kept.take().unwrap_or_default();
            let mut has_less = false;
            for pred in preds.iter() {
                for id in self.tables[*pred].list.iter() {
                    let atom = &mut self.atoms[*id];
                    if atom.is_possible && !atom.is_fact && !kept.contains(id) {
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
    fn write_waiting(&mut self, preds: &[usize], start: (usize, usize), waiting: &[(&Compiled, &Vec<Mode>)]) -> Result<(), String> {
        self.prune(preds, start, waiting)?;
        loop {
            let (rules, atoms, eithers, asked) = (self.rules.len(), self.atoms.len(), self.eithers.len(), self.asked.len());
            let (sums, extremes, wishes) = (self.sums.len(), self.extremes.len(), self.wishes.len());
            for (rule, modes) in waiting.iter() {
                self.run(rule, &[], modes)?;
            }
            if !self.prune(preds, start, &[])? {
                return Ok(());
            }
            // Only hidden atoms are new.
            self.eithers.truncate(eithers);
            let own = self.rules.split_off(rules);
            for rule in own {
                if rule.pos.is_empty() && rule.neg.is_empty() && matches!(&rule.head, Head::Atom(it) if *it < atoms) {
                    self.rules.push(rule);
                }
            }
            self.atoms.truncate(atoms);
            self.opposite.truncate(atoms);
            for it in self.opposite.iter_mut() {
                if it.is_some_and(|it| it >= atoms) {
                    *it = None;
                }
            }
            self.sums.truncate(sums);
            for it in self.sums.iter_mut() {
                it.forget(atoms);
            }
            self.extremes.truncate(extremes);
            self.wishes.truncate(wishes);
            self.asked.truncate(asked);
            self.sum_ids.retain(|_, it| *it < sums);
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
                let mut join = Join::new(&self.tables, &mut self.values, it.to_vec());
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
        Ok(())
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
    match &rule.target {
        Target::Constraint => {}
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
    Err(format!("line {}: unsafe variables: {}", rule.line, missing.join(", ")))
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

/// `:- p(X1), -p(X1).` for each predicate that heads give both with and without a sign.
fn conflicts(compiled: &[Compiled], preds: &Preds) -> Vec<text::Rule> {
    let mut heads: Vec<usize> = Vec::new();
    for rule in compiled.iter() {
        match &rule.target {
            Target::Constraint => {}
            Target::Atom(atom) | Target::Free(atom) => heads.push(atom.pred),
            Target::Bounded(_, parts, _) | Target::Either(parts) => heads.extend(parts.iter().map(|it| it.atom.pred)),
        }
    }
    let names: HashSet<(&str, usize)> = heads.iter().map(|it| (preds.names[*it].0.as_str(), preds.names[*it].1)).collect();
    let mut both: Vec<(&str, usize)> =
        names.iter().filter(|it| names.contains(&(format!("-{}", it.0).as_str(), it.1))).copied().collect();
    both.sort();
    let mut out = Vec::new();
    for (name, arity) in both {
        let variables: Vec<text::Term> = (1..=arity).map(|i| text::Term::Var(format!("X{i}"))).collect();
        let mut body = Vec::new();
        for name in [name.to_string(), format!("-{name}")] {
            let atom = if arity == 0 { text::Term::Sym(name) } else { text::Term::Fun(name, variables.clone()) };
            body.push(text::Literal::Atom(0, atom));
        }
        out.push(text::Rule { line: 0, head: text::Head::Constraint, body });
    }
    out
}

/// The terms that `#show t : body.` shows for an answer with these atoms.
pub fn shown_terms(program: &Program, atoms: &[&str]) -> Result<Vec<String>, String> {
    let mut all = Program { shown: Some(Vec::new()), constants: program.constants.clone(), ..Program::default() };
    for it in atoms.iter() {
        text::parse(&format!("{it}."), &mut all)?;
    }
    all.rules.extend(program.shows.iter().cloned());
    let ground = ground(&all)?;
    // All atoms are facts, so each rule's body is true or false.
    Ok((0..ground.names.len()).filter(|it| ground.shown[*it] && ground.is_fact[*it]).map(|it| ground.names[it].clone()).collect())
}

pub fn ground(program: &Program) -> Result<Ground, String> {
    let constants = Constants::new(&program.constants)?;
    let (mut values, mut preds) = (Values::new(), Preds::new());
    let mut compiled = Vec::new();
    let mut compiler = Compiler::new(&mut values, &mut preds);
    for rule in program.rules.iter() {
        compiler.rule(rule, &constants, &mut compiled)?;
    }
    for rule in conflicts(&compiled, compiler.preds).iter() {
        compiler.rule(rule, &constants, &mut compiled)?;
    }

    let count = preds.names.len();
    // For each predicate, those that it depends on.
    let mut uses: Vec<Vec<usize>> = vec![Vec::new(); count];
    // A predicate of the rule's head. The heads of one choice or disjunction are in one component.
    let mut home: Vec<Option<usize>> = Vec::new();
    for rule in compiled.iter() {
        let mut heads = Vec::new();
        let mut needs = Vec::new();
        body_preds(&rule.body, &mut needs);
        needs.append(&mut total_preds(rule));
        match &rule.target {
            Target::Constraint => {}
            Target::Atom(atom) | Target::Free(atom) => heads.push(atom.pred),
            Target::Bounded(_, parts, _) | Target::Either(parts) => {
                for part in parts.iter() {
                    heads.push(part.atom.pred);
                    body_preds(&part.conds, &mut needs);
                }
            }
        }
        for i in 0..heads.len() {
            uses[heads[i]].extend_from_slice(&needs);
            uses[heads[i]].push(heads[(i + 1) % heads.len()]);
        }
        home.push(heads.first().copied());
    }

    let mut grounder = Grounder {
        values,
        is_cost: preds.names.iter().map(|it| it.0 == COST).collect(),
        tables: Vec::new(),
        atoms: Vec::new(),
        rules: Vec::new(),
        eithers: Vec::new(),
        terms: preds.names.iter().map(|it| it.0.clone()).collect(),
        is_trying: false,
        opposite: Vec::new(),
        sums: Vec::new(),
        extremes: Vec::new(),
        wishes: Vec::new(),
        asked: Vec::new(),
        sum_ids: HashMap::new(),
        kept: None,
    };
    for _ in 0..count {
        grounder.tables.push(Table::new());
    }
    for rule in compiled.iter() {
        check_safety(rule, &mut grounder)?;
    }
    // Those plans asked for indexes that no rule may need.
    for table in grounder.tables.iter_mut() {
        *table = Table::new();
    }

    let components = components::find(&uses);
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

    for i in 0..components.len() {
        let is_here = |pred: usize| component_of[pred] == i;
        for pred in components[i].iter() {
            grounder.tables[*pred].is_current = true;
        }
        let mut again: Vec<(usize, Vec<bool>)> = Vec::new();
        // The rules with an aggregate or a head's condition about atoms of this component, since it isn't known yet which are possible.
        let mut waiting: Vec<(usize, Vec<Mode>)> = Vec::new();
        let start = (grounder.rules.len(), grounder.eithers.len());
        for r in rules_of[i].iter() {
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
            let modes = modes(rule, &is_here);
            if is_open || total_preds(rule).iter().any(|it| is_here(*it)) {
                if modes.iter().zip(rule.totals.iter()).any(|(mode, it)| *mode == Mode::Recursive && it.is_split) {
                    return Err(format!(
                        "line {}: an aggregate that depends on its own rule's head can't have `!=` yet",
                        rule.line
                    ));
                }
                grounder.attempt(rule, &modes)?;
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
                grounder.run(rule, &[], &modes)?;
            }
        }
        // Each round's rules see what is there at its start.
        loop {
            let mut has_new = false;
            for pred in components[i].iter() {
                let table = &mut grounder.tables[*pred];
                table.old = table.now;
                table.now = table.list.len();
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
                    grounder.run(rule, &parts, &vec![Mode::Plain; rule.totals.len()])?;
                }
            }
            for (r, modes) in waiting.iter() {
                grounder.attempt(&compiled[*r], modes)?;
            }
        }
        for pred in components[i].iter() {
            grounder.tables[*pred].settled = true;
        }
        if !waiting.is_empty() {
            let mut rules = Vec::new();
            for (r, modes) in waiting.iter() {
                rules.push((&compiled[*r], modes));
            }
            grounder.write_waiting(&components[i], start, &rules)?;
        } else if grounder.eithers[start.1..].iter().any(|it| it.heads.iter().any(|it| it.is_plain() && grounder.atoms[it.atom].is_fact)) {
            grounder.prune(&components[i], start, &[])?;
        }
        for pred in components[i].iter() {
            grounder.tables[*pred].is_current = false;
        }
    }
    for r in last {
        let rule = &compiled[r];
        grounder.run(rule, &[], &vec![Mode::Plain; rule.totals.len()])?;
    }
    grounder.check_asked()?;
    Ok(finish(grounder, &preds, program))
}

/// Drops what was settled only after a rule was written, and names the atoms.
fn finish(mut grounder: Grounder, preds: &Preds, program: &Program) -> Ground {
    let mut rules = Vec::new();
    let given = std::mem::take(&mut grounder.rules);
    let atoms = &grounder.atoms;
    for rule in given {
        let Rule { head, mut pos, mut neg } = rule;
        // The sums' texts still have such conditions, and a proof compares these rules with them.
        if matches!(&head, Head::Atom(it) if atoms[*it].pred == HIDDEN) {
            rules.push(Rule { head, pos, neg });
            continue;
        }
        if neg.iter().any(|it| atoms[*it].is_fact) {
            continue;
        }
        pos.retain(|it| !atoms[*it].is_fact);
        neg.retain(|it| atoms[*it].is_possible);
        rules.push(Rule { head, pos, neg });
    }
    let mut disjunctions = std::mem::take(&mut grounder.eithers);
    let atoms = &grounder.atoms;
    disjunctions.retain(|it| {
        !it.heads.iter().any(|it| it.is_plain() && atoms[it.atom].is_fact) && !it.neg.iter().any(|it| atoms[*it].is_fact)
    });
    let mut eithers = Vec::new();
    for it in disjunctions.iter_mut() {
        it.pos.retain(|it| !atoms[*it].is_fact);
        it.neg.retain(|it| atoms[*it].is_possible);
        eithers.push(Either { heads: it.whole.clone(), pos: it.pos.clone(), neg: it.neg.clone() });
    }
    let mut more = whole_rules(&disjunctions, atoms.len());
    let extra = more.len();
    rules.append(&mut more);

    let (mut names, mut shown, mut costs) = (Vec::new(), Vec::new(), Vec::new());
    for atom in atoms.iter() {
        let mut text = String::new();
        if atom.pred == HIDDEN {
            names.push(text);
            shown.push(false);
            costs.push(None);
            continue;
        }
        if grounder.is_cost[atom.pred] {
            let cost = grounder.cost(&atom.at);
            if let Some((weight, priority)) = cost {
                text = format!("[{weight}@{priority}");
            }
            for it in atom.at[2..].iter() {
                text.push(',');
                grounder.values.show(*it, &mut text);
            }
            text.push(']');
            names.push(text);
            shown.push(false);
            costs.push(cost);
            continue;
        }
        costs.push(None);
        let (name, arity) = &preds.names[atom.pred];
        if name == SHOW {
            grounder.values.show(atom.at[0], &mut text);
            names.push(text);
            shown.push(true);
            continue;
        }
        text.push_str(name);
        if *arity > 0 {
            grounder.values.show_all(&atom.at, false, &mut text);
        }
        names.push(text);
        shown.push(match &program.shown {
            Some(all) => all.iter().any(|it| it.0 == *name && it.1 == *arity),
            None => true,
        });
    }
    let sums = grounder.sum_texts(&names);
    let wishes = grounder.wish_texts(&names);
    let weights = grounder.sums.iter().map(|it| it.weights()).collect();
    let recursive = grounder.sums.iter().map(|it| it.is_recursive).collect();
    let hidden = grounder.atoms.iter().map(|it| it.hidden).collect();
    Ground {
        rules,
        eithers,
        disjunctions,
        extra,
        names,
        hidden,
        sums,
        wishes,
        weights,
        recursive,
        shown,
        is_fact: grounder.atoms.iter().map(|it| it.is_fact).collect(),
        costs,
    }
}
