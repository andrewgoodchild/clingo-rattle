//! What others ask about atoms, and what they add without a rule in the program's text.

use crate::{External, Ground, Grounder, HIDDEN, THEORY};
use crate::heads::{Disjunction, Given, whole_rules};
use crate::join::Table;
use crate::rules::{Line, Rules, Top};
use crate::theories::GroundTheoryAtom;
use crate::totals::Hidden;
use crate::values::Value;
use minimal::Either;
use stable::{Head, Rule};
use text::{COST, Program};

impl Grounder {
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
    pub(crate) fn may_hold(&self, rule: &Line) -> bool {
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
