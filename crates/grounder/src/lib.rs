//! Turns rules with variables into rules without. Nothing here is trusted by the proof of `stable`.
//!
//! Predicates that depend on each other form a component. Each component is grounded after all those that it
//! depends on, in rounds: a round looks only for bindings that use an atom which the last one found.

mod compile;
mod derive;
mod facts;
mod heads;
mod join;
mod rules;
mod safety;
mod theories;
mod totals;
pub mod values;
mod write;

pub use compile::Topic;
use compile::{Compiled, Compiler, Cond, Constants, Preds, Target};
use rules::Fate;
pub use rules::{Line, Rules, Top};
pub use write::after_colon;
use join::{Part, Table};
pub use heads::{Disjunction, Given};
use minimal::Either;
use stable::Rule;
use std::cell::RefCell;
use tables::components;
use std::collections::{HashMap, HashSet};
use text::{Block, Program, Term};
pub use theories::{GroundElement, GroundTheoryAtom, Theory, TheoryValue};
pub use totals::Hidden;
use totals::{Asked, Extreme, Mode, Sum, Wish};
use values::Values;
use derive::{body_preds, heads_of, modes, total_preds};
use safety::check_safety;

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
    /// Whether one atom may stand for several numbers that a sum's first items come to at least, if these say the same. A
    /// proof goes by the numbers alone, so it needs all of them.
    pub is_merging: bool,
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
            is_merging: true,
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
}
