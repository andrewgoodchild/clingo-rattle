//! A ground program as a list of statements, such as clingo's intermediate format has them, and as text in this format
//! and as reified facts. Also reads this format.

use crate::backend::outer;
use crate::{Control, literals};
use grounder::{External, GroundTheoryAtom, TheoryValue, Top, Topic};
use search::{Lit, Modifier};

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

#[derive(Clone)]
pub enum Statement {
    Rule { is_choice: bool, heads: Vec<u32>, body: Vec<i32> },
    WeightRule { is_choice: bool, heads: Vec<u32>, bound: i32, body: Vec<(i32, i32)> },
    Minimize(i32, Vec<(i32, i32)>),
    Project(Vec<u32>),
    /// A value, and the atom that it is there with, or 0 if it always is.
    OutputAtom(u32, u32),
    OutputTerm(u32, Vec<i32>),
    External(u32, External),
    Assume(Vec<i32>),
    Heuristic { atom: u32, modifier: Modifier, bias: i32, priority: u32, when: Vec<i32> },
    Edge(i32, i32, Vec<i32>),
    TheoryNumber(u32, i32),
    TheoryString(u32, String),
    /// The name's number, or -1, -2 and -3 for tuples, sets and lists.
    TheoryCompound(u32, i32, Vec<u32>),
    TheoryElement(u32, Vec<u32>, Vec<i32>),
    /// The atom or 0, its name's term, the elements, and the numbers of the guard's operator and term.
    TheoryAtom(u32, u32, Vec<u32>, Option<(u32, u32)>),
}

/// About how many statements `each_batch` gives at a time.
const BATCH: usize = 4096;

/// How much was turned into statements so far.
#[derive(Default, Clone)]
pub struct Cursor {
    rules: usize,
    eithers: usize,
    directives: usize,
    outputs: usize,
    links: usize,
    hints: usize,
    projected: usize,
    signatures: usize,
    elements: usize,
    theory_atoms: usize,
    terms: Vec<bool>,
    externals: HashMap<usize, External>,
    shown: Vec<bool>,
    nodes: HashMap<u32, i32>,
    /// Costs that have the only literal of their only rule in their place, and whether they had more rules later.
    direct: HashMap<usize, (i32, bool)>,
}

pub fn modifier_number(it: Modifier) -> i32 {
    match it {
        Modifier::Level => 0,
        Modifier::Sign => 1,
        Modifier::Factor => 2,
        Modifier::Init => 3,
        Modifier::True => 4,
        Modifier::False => 5,
    }
}

pub fn external_number(it: External) -> i32 {
    match it {
        External::Free => 0,
        External::True => 1,
        External::False => 2,
        External::Released => 3,
    }
}

fn outers(lits: &[Lit]) -> Vec<i32> {
    lits.iter().map(|it| outer(*it)).collect()
}

fn number(atom: usize) -> u32 {
    atom as u32 + 1
}

impl Control {
    /// All that came since the cursor was here last.
    pub fn statements(&mut self, cursor: &mut Cursor) -> Vec<Statement> {
        let mut all = Vec::new();
        self.each_batch(cursor, &mut |_, batch| all.append(batch));
        all
    }

    /// The same, but it gives a part of them at a time to `take`, since all at once would take much memory.
    pub fn each_batch(&mut self, cursor: &mut Cursor, take: &mut dyn FnMut(&Control, &mut Vec<Statement>)) {
        let mut out = Vec::new();
        let mut bounds = Vec::new();
        // The number that the next atom without a name gets.
        let mut next = self.grounder.atom_count();
        // How many of the new rules each cost has.
        let mut paid: HashMap<usize, usize> = HashMap::new();
        for rule in self.grounder.rules().from(cursor.rules) {
            if let Top::Atom(it) = rule.head {
                if self.grounder.cost_of(it).is_some() {
                    *paid.entry(it).or_insert(0) += 1;
                }
            }
        }
        let mut again = Vec::new();
        for rule in self.grounder.rules().from(cursor.rules) {
            let mut body: Vec<i32> = rule.pos.iter().map(|it| number(*it as usize) as i32).collect();
            body.extend(rule.neg.iter().map(|it| -(number(*it as usize) as i32)));
            let (is_choice, heads) = match rule.head {
                Top::Constraint => (false, Vec::new()),
                Top::Atom(it) => {
                    if let Some(lit) = cursor.direct.get(&it) {
                        // It is paid already if that literal holds.
                        body.push(-lit.0);
                        if !again.contains(&it) {
                            again.push(it);
                        }
                    } else if body.len() == 1 && paid.get(&it) == Some(&1) && !cursor.shown.get(it).is_some_and(|it| *it) {
                        cursor.direct.insert(it, (body[0], false));
                        continue;
                    }
                    (false, vec![number(it)])
                }
                Top::Among(atoms, lower, upper) => {
                    if lower > 0 || upper < atoms.len() {
                        // As clingo has it: the body has an atom, and so has the condition that the number of atoms is right.
                        let whole = next;
                        next += 1 + (lower > 0) as usize + 2 * (upper < atoms.len()) as usize;
                        bounds.push((whole, std::mem::replace(&mut body, vec![number(whole) as i32]), atoms.to_vec(), lower, upper));
                    }
                    (true, atoms.iter().map(|it| number(*it as usize)).collect())
                }
            };
            out.push(Statement::Rule { is_choice, heads, body });
            if out.len() >= BATCH {
                take(self, &mut out);
                out.clear();
            }
        }
        let last = self.grounder.rules().len();
        let rule = |head: u32, body: Vec<i32>| Statement::Rule { is_choice: false, heads: if head == 0 { Vec::new() } else { vec![head] }, body };
        for (whole, body, atoms, lower, upper) in bounds {
            let atom = self.grounder.add_nameless();
            assert!(atom == whole, "an atom has another number than its rule");
            let whole = number(whole);
            out.push(rule(whole, body));
            let all: Vec<(i32, i32)> = atoms.iter().map(|it| (number(*it as usize) as i32, 1)).collect();
            let mut needs = Vec::new();
            for (bound, sign, is_wanted) in [(lower, 1, lower > 0), (upper.saturating_add(1), -1, upper < atoms.len())] {
                if is_wanted {
                    let atom = number(self.grounder.add_nameless());
                    out.push(Statement::WeightRule { is_choice: false, heads: vec![atom], bound: bound as i32, body: all.clone() });
                    needs.push(sign * atom as i32);
                }
            }
            let is_right = if needs.len() == 1 && needs[0] > 0 {
                needs[0]
            } else {
                let atom = number(self.grounder.add_nameless());
                out.push(rule(atom, needs));
                atom as i32
            };
            out.push(rule(0, vec![whole as i32, -is_right]));
            if out.len() >= BATCH {
                take(self, &mut out);
                out.clear();
            }
        }
        cursor.rules = last;
        for it in self.grounder.disjunctions()[cursor.eithers..].iter() {
            let heads = it.whole.iter().map(|it| number(*it)).collect();
            out.push(Statement::Rule { is_choice: false, heads, body: outers(&literals(&it.pos, &it.neg)) });
            for i in 0..it.whole.len() {
                // An atom that stands for a head with a condition.
                if it.whole[i] != it.heads[i].atom {
                    let mut body = vec![number(it.whole[i]) as i32];
                    out.push(Statement::Rule { is_choice: false, heads: vec![number(it.heads[i].atom)], body: body.clone() });
                    let needs = &it.needs[i];
                    for atom in needs.iter() {
                        out.push(Statement::Rule { is_choice: false, heads: Vec::new(), body: vec![body[0], number(*atom) as i32] });
                    }
                    body = vec![number(it.heads[i].atom) as i32];
                    body.extend(needs.iter().map(|it| -(number(*it) as i32)));
                    out.push(Statement::Rule { is_choice: false, heads: vec![number(it.whole[i])], body });
                }
            }
        }
        cursor.eithers = self.grounder.disjunctions().len();

        let count = self.grounder.atom_count();
        let mut costs: BTreeMap<i64, Vec<(i32, i32)>> = BTreeMap::new();
        cursor.shown.resize(count, false);
        for atom in 0..count {
            if cursor.shown[atom] || !self.grounder.is_possible(atom) {
                continue;
            }
            if let Some((weight, priority)) = self.grounder.cost_of(atom) {
                let lit = cursor.direct.get(&atom).map_or(number(atom) as i32, |it| it.0);
                costs.entry(priority).or_default().push((lit, weight as i32));
                cursor.shown[atom] = true;
                continue;
            }
            let is_shown = self.grounder.atom_of(atom).is_some_and(|(name, at)| self.is_shown(name, at.len()));
            if is_shown {
                if let Some(value) = self.grounder.value_of(atom) {
                    out.push(Statement::OutputAtom(value, if self.grounder.is_fact(atom) { 0 } else { number(atom) }));
                    cursor.shown[atom] = true;
                }
            }
            if out.len() >= BATCH {
                take(self, &mut out);
                out.clear();
            }
        }
        for atom in again {
            if cursor.direct.get_mut(&atom).is_none_or(|it| std::mem::replace(&mut it.1, true)) {
                continue;
            }
            if let Some((weight, priority)) = self.grounder.cost_of(atom) {
                costs.entry(priority).or_default().push((number(atom) as i32, weight as i32));
            }
        }
        for (priority, all) in costs {
            out.push(Statement::Minimize(priority as i32, all));
        }
        for i in cursor.outputs..self.outputs.len() {
            if let (_, Some(value), lits) = &self.outputs[i] {
                out.push(Statement::OutputTerm(*value, outers(lits)));
            }
        }
        cursor.outputs = self.outputs.len();
        for (atom, value) in self.grounder.externals.iter() {
            if cursor.externals.get(atom) != Some(value) {
                cursor.externals.insert(*atom, *value);
                out.push(Statement::External(number(*atom), *value));
            }
        }
        let mut node = |value: u32, values: &grounder::values::Values| -> i32 {
            if let Some(it) = values.number(value) {
                return it as i32;
            }
            let next = cursor.nodes.len() as i32;
            *cursor.nodes.entry(value).or_insert(next)
        };
        let mut terms = Vec::new();
        for (i, it) in self.grounder.directives[cursor.directives..].iter().enumerate() {
            let when = outers(&literals(&it.pos, &it.neg));
            match (it.topic, it.atom) {
                (Topic::Show, _) => terms.push((it.terms[0], when)),
                (Topic::Edge, _) => {
                    let ends = (node(it.terms[0], &self.grounder.values), node(it.terms[1], &self.grounder.values));
                    out.push(Statement::Edge(ends.0, ends.1, when));
                }
                (Topic::Project, Some(atom)) if cursor.directives + i >= self.seen_projections => {
                    out.push(Statement::Project(vec![number(atom)]));
                }
                (Topic::Heuristic, Some(atom)) => {
                    if let Some(it) = self.hint(atom, &it.terms, Vec::new()) {
                        out.push(Statement::Heuristic {
                            atom: number(atom),
                            modifier: it.modifier,
                            bias: it.bias as i32,
                            priority: it.priority as u32,
                            when,
                        });
                    }
                }
                _ => {}
            }
        }
        cursor.directives = self.grounder.directives.len();
        for (term, mut when) in terms {
            if when.len() > 1 {
                let atom = number(self.grounder.add_nameless());
                out.push(Statement::Rule { is_choice: false, heads: vec![atom], body: when });
                when = vec![atom as i32];
            }
            out.push(Statement::OutputTerm(term, when));
        }
        for it in self.hints[cursor.hints..].iter() {
            out.push(Statement::Heuristic {
                atom: number(it.atom),
                modifier: it.modifier,
                bias: it.bias as i32,
                priority: it.priority as u32,
                when: outers(&it.when),
            });
        }
        cursor.hints = self.hints.len();
        for (from, to, when) in self.links[cursor.links.min(self.links.len())..].iter() {
            out.push(Statement::Edge(*from as i32, *to as i32, outers(when)));
        }
        cursor.links = self.links.len();
        let projected = self.projected.clone().unwrap_or_default();
        if cursor.projected < projected.len() {
            out.push(Statement::Project(projected[cursor.projected..].iter().map(|it| number(*it)).collect()));
        }
        cursor.projected = projected.len();
        let signatures = self.program.projected.clone().unwrap_or_default();
        for (name, arity) in signatures[cursor.signatures.min(signatures.len())..].iter() {
            let mut atoms = Vec::new();
            for (pred, other, its) in self.grounder.signatures() {
                if other == name && its == *arity {
                    atoms.extend(self.grounder.atoms_in(pred).map(|it| number(it)));
                }
            }
            if !atoms.is_empty() {
                out.push(Statement::Project(atoms));
            }
        }
        cursor.signatures = signatures.len();
        self.theory_statements(cursor, &mut out);
        take(self, &mut out);
    }

    fn theory_statements(&mut self, cursor: &mut Cursor, out: &mut Vec<Statement>) {
        for i in cursor.theory_atoms..self.grounder.theory.atoms.len() {
            let (atom, holds) = self.grounder.theory.atoms[i].clone();
            let GroundTheoryAtom { name, elements, guard } = atom;
            self.theory_term(name, cursor, out);
            for id in elements.iter() {
                let it = self.grounder.theory.elements[*id as usize].clone();
                it.tuple.iter().for_each(|it| self.theory_term(*it, cursor, out));
                if *id as usize >= cursor.elements {
                    let condition = outers(&it.condition);
                    out.push(Statement::TheoryElement(*id, it.tuple, condition));
                }
            }
            let guard = guard.map(|(operator, term)| {
                let operator = self.grounder.theory.term(TheoryValue::Sym(operator));
                self.theory_term(operator, cursor, out);
                self.theory_term(term, cursor, out);
                (operator, term)
            });
            out.push(Statement::TheoryAtom(holds.map_or(0, number), name, elements, guard));
        }
        cursor.elements = self.grounder.theory.elements.len();
        cursor.theory_atoms = self.grounder.theory.atoms.len();
    }

    fn theory_term(&mut self, id: u32, cursor: &mut Cursor, out: &mut Vec<Statement>) {
        cursor.terms.resize(self.grounder.theory.terms.len().max(id as usize + 1), false);
        if cursor.terms[id as usize] {
            return;
        }
        cursor.terms[id as usize] = true;
        let (kind, all) = match self.grounder.theory.terms[id as usize].clone() {
            TheoryValue::Num(it) => {
                out.push(Statement::TheoryNumber(id, it as i32));
                return;
            }
            TheoryValue::Sym(it) => {
                out.push(Statement::TheoryString(id, it));
                return;
            }
            TheoryValue::Fun(name, all) => {
                let name = self.grounder.theory.term(TheoryValue::Sym(name));
                self.theory_term(name, cursor, out);
                (name as i32, all)
            }
            TheoryValue::Tuple(all) => (-1, all),
            TheoryValue::Set(all) => (-2, all),
            TheoryValue::List(all) => (-3, all),
        };
        all.iter().for_each(|it| self.theory_term(*it, cursor, out));
        out.push(Statement::TheoryCompound(id, kind, all));
    }

    pub fn text_of(&self, value: u32) -> String {
        let mut out = String::new();
        self.grounder.values.show(value, &mut out);
        out
    }

    /// One step in the intermediate format.
    pub fn aspif(&self, all: &[Statement]) -> String {
        let mut out = self.aspif_lines(all);
        out.push_str("0\n");
        out
    }

    /// The whole program in the intermediate format, a part at a time.
    pub fn write_aspif(&mut self, mut write: impl FnMut(&str) -> Result<(), String>) -> Result<(), String> {
        let mut done = write("asp 1 0 0\n");
        self.each_batch(&mut Cursor::default(), &mut |control, batch| {
            if done.is_ok() {
                done = write(&control.aspif_lines(batch));
            }
        });
        done?;
        write("0\n")
    }

    fn aspif_lines(&self, all: &[Statement]) -> String {
        fn list<T: std::fmt::Display>(all: &[T], out: &mut String) {
            let _ = write!(out, " {}", all.len());
            all.iter().for_each(|it| {
                let _ = write!(out, " {it}");
            });
        }
        fn pairs(all: &[(i32, i32)], out: &mut String) {
            let _ = write!(out, " {}", all.len());
            all.iter().for_each(|it| {
                let _ = write!(out, " {} {}", it.0, it.1);
            });
        }
        let mut out = String::new();
        for it in all.iter() {
            match it {
                Statement::Rule { is_choice, heads, body } => {
                    let _ = write!(out, "1 {}", *is_choice as u8);
                    list(heads, &mut out);
                    out.push_str(" 0");
                    list(body, &mut out);
                }
                Statement::WeightRule { is_choice, heads, bound, body } => {
                    let _ = write!(out, "1 {}", *is_choice as u8);
                    list(heads, &mut out);
                    let _ = write!(out, " 1 {bound}");
                    pairs(body, &mut out);
                }
                Statement::Minimize(priority, all) => {
                    let _ = write!(out, "2 {priority}");
                    pairs(all, &mut out);
                }
                Statement::Project(all) => {
                    out.push('3');
                    list(all, &mut out);
                }
                Statement::OutputAtom(value, atom) => {
                    let text = self.text_of(*value);
                    let _ = write!(out, "4 {} {text}", text.len());
                    list(if *atom == 0 { &[][..] } else { std::slice::from_ref(atom) }, &mut out);
                }
                Statement::OutputTerm(value, when) => {
                    let text = self.text_of(*value);
                    let _ = write!(out, "4 {} {text}", text.len());
                    list(when, &mut out);
                }
                Statement::External(atom, value) => {
                    let _ = write!(out, "5 {atom} {}", external_number(*value));
                }
                Statement::Assume(all) => {
                    out.push('6');
                    list(all, &mut out);
                }
                Statement::Heuristic { atom, modifier, bias, priority, when } => {
                    let _ = write!(out, "7 {} {atom} {bias} {priority}", modifier_number(*modifier));
                    list(when, &mut out);
                }
                Statement::Edge(from, to, when) => {
                    let _ = write!(out, "8 {from} {to}");
                    list(when, &mut out);
                }
                Statement::TheoryNumber(id, it) => {
                    let _ = write!(out, "9 0 {id} {it}");
                }
                Statement::TheoryString(id, it) => {
                    let _ = write!(out, "9 1 {id} {} {it}", it.len());
                }
                Statement::TheoryCompound(id, kind, all) => {
                    let _ = write!(out, "9 2 {id} {kind}");
                    list(all, &mut out);
                }
                Statement::TheoryElement(id, terms, when) => {
                    let _ = write!(out, "9 4 {id}");
                    list(terms, &mut out);
                    list(when, &mut out);
                }
                Statement::TheoryAtom(atom, term, elements, guard) => {
                    let _ = write!(out, "9 {} {atom} {term}", if guard.is_some() { 6 } else { 5 });
                    list(elements, &mut out);
                    if let Some((operator, term)) = guard {
                        let _ = write!(out, " {operator} {term}");
                    }
                }
            }
            out.push('\n');
        }
        out
    }

    /// One step as facts.
    pub fn reified(&self, all: &[Statement], facts: &mut Reifier) -> String {
        let mut out = String::new();
        for it in all.iter() {
            match it {
                Statement::Rule { is_choice, heads, body } => {
                    let (heads, body) = (facts.list("atom_tuple", heads, &mut out), facts.list("literal_tuple", body, &mut out));
                    let kind = if *is_choice { "choice" } else { "disjunction" };
                    facts.fact(&format!("rule({kind}({heads}),normal({body})"), &mut out);
                }
                Statement::WeightRule { is_choice, heads, bound, body } => {
                    let (heads, body) = (facts.list("atom_tuple", heads, &mut out), facts.pairs(body, &mut out));
                    let kind = if *is_choice { "choice" } else { "disjunction" };
                    facts.fact(&format!("rule({kind}({heads}),sum({body},{bound})"), &mut out);
                }
                Statement::Minimize(priority, all) => {
                    let all = facts.pairs(all, &mut out);
                    facts.fact(&format!("minimize({priority},{all}"), &mut out);
                }
                Statement::Project(all) => all.iter().for_each(|it| facts.fact(&format!("project({it}"), &mut out)),
                Statement::OutputAtom(value, atom) => {
                    let when = facts.list("literal_tuple", if *atom == 0 { &[][..] } else { std::slice::from_ref(atom) }, &mut out);
                    facts.fact(&format!("output({},{when}", self.text_of(*value)), &mut out);
                }
                Statement::OutputTerm(value, when) => {
                    let when = facts.list("literal_tuple", when, &mut out);
                    facts.fact(&format!("output({},{when}", self.text_of(*value)), &mut out);
                }
                Statement::External(atom, value) => {
                    let value = ["free", "true", "false", "release"][external_number(*value) as usize];
                    facts.fact(&format!("external({atom},{value}"), &mut out);
                }
                Statement::Assume(all) => all.iter().for_each(|it| facts.fact(&format!("assume({it}"), &mut out)),
                Statement::Heuristic { atom, modifier, bias, priority, when } => {
                    let when = facts.list("literal_tuple", when, &mut out);
                    let name = ["level", "sign", "factor", "init", "true", "false"][modifier_number(*modifier) as usize];
                    facts.fact(&format!("heuristic({atom},{name},{bias},{priority},{when}"), &mut out);
                }
                Statement::Edge(from, to, when) => {
                    let when = facts.list("literal_tuple", when, &mut out);
                    facts.fact(&format!("edge({from},{to},{when}"), &mut out);
                }
                Statement::TheoryNumber(id, it) => facts.fact(&format!("theory_number({id},{it}"), &mut out),
                Statement::TheoryString(id, it) => {
                    let it = it.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");
                    facts.fact(&format!("theory_string({id},\"{it}\""), &mut out);
                }
                Statement::TheoryCompound(id, kind, all) => {
                    let all = facts.ordered(all, &mut out);
                    match kind {
                        -1 => facts.fact(&format!("theory_sequence({id},tuple,{all}"), &mut out),
                        -2 => facts.fact(&format!("theory_sequence({id},set,{all}"), &mut out),
                        -3 => facts.fact(&format!("theory_sequence({id},list,{all}"), &mut out),
                        name => facts.fact(&format!("theory_function({id},{name},{all}"), &mut out),
                    }
                }
                Statement::TheoryElement(id, terms, when) => {
                    let (terms, when) = (facts.ordered(terms, &mut out), facts.list("literal_tuple", when, &mut out));
                    facts.fact(&format!("theory_element({id},{terms},{when}"), &mut out);
                }
                Statement::TheoryAtom(atom, term, elements, guard) => {
                    let elements = facts.list("theory_element_tuple", elements, &mut out);
                    match guard {
                        Some((operator, right)) => facts.fact(&format!("theory_atom({atom},{term},{elements},{operator},{right}"), &mut out),
                        None => facts.fact(&format!("theory_atom({atom},{term},{elements}"), &mut out),
                    }
                }
            }
        }
        facts.end(all, &mut out);
        out
    }
}

/// Names lists of numbers by numbers, each once in a step.
#[derive(Default)]
pub struct Reifier {
    known: HashMap<(String, Vec<(i64, i64)>), usize>,
    counts: HashMap<String, usize>,
    pub has_steps: bool,
    pub has_components: bool,
    step: usize,
    components: usize,
}

impl Reifier {
    pub fn new(has_steps: bool, has_components: bool) -> Reifier {
        Reifier { has_steps, has_components, ..Reifier::default() }
    }

    /// Writes a fact whose closing parenthesis is missing.
    fn fact(&self, text: &str, out: &mut String) {
        out.push_str(text);
        if self.has_steps {
            let _ = write!(out, ",{}", self.step);
        }
        out.push_str(").\n");
    }

    fn name(&mut self, kind: &str, key: Vec<(i64, i64)>) -> (usize, bool) {
        let key = (kind.to_string(), key);
        if let Some(it) = self.known.get(&key) {
            return (*it, false);
        }
        let count = self.counts.entry(kind.to_string()).or_insert(0);
        let id = *count;
        *count += 1;
        self.known.insert(key, id);
        (id, true)
    }

    fn list<T: Copy + Into<i64>>(&mut self, kind: &str, all: &[T], out: &mut String) -> usize {
        let mut key: Vec<(i64, i64)> = all.iter().map(|it| ((*it).into(), 0)).collect();
        key.sort();
        key.dedup();
        let (id, is_new) = self.name(kind, key.clone());
        if is_new {
            self.fact(&format!("{kind}({id}"), out);
            key.iter().for_each(|it| self.fact(&format!("{kind}({id},{}", it.0), out));
        }
        id
    }

    fn pairs(&mut self, all: &[(i32, i32)], out: &mut String) -> usize {
        let mut key: Vec<(i64, i64)> = all.iter().map(|it| (it.0 as i64, it.1 as i64)).collect();
        key.sort();
        let (id, is_new) = self.name("weighted_literal_tuple", key.clone());
        if is_new {
            self.fact(&format!("weighted_literal_tuple({id}"), out);
            key.iter().for_each(|it| self.fact(&format!("weighted_literal_tuple({id},{},{}", it.0, it.1), out));
        }
        id
    }

    fn ordered(&mut self, all: &[u32], out: &mut String) -> usize {
        let key: Vec<(i64, i64)> = all.iter().enumerate().map(|(i, it)| (i as i64, *it as i64)).collect();
        let (id, is_new) = self.name("theory_tuple", key.clone());
        if is_new {
            self.fact(&format!("theory_tuple({id}"), out);
            key.iter().for_each(|it| self.fact(&format!("theory_tuple({id},{},{}", it.0, it.1), out));
        }
        id
    }

    /// The step is over.
    pub fn next_step(&mut self) {
        if self.has_steps {
            self.known.clear();
            self.counts.clear();
            self.components = 0;
        }
        self.step += 1;
    }

    fn end(&mut self, all: &[Statement], out: &mut String) {
        if self.has_components {
            let mut edges: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
            for it in all.iter() {
                let (heads, body): (&Vec<u32>, Vec<i32>) = match it {
                    Statement::Rule { heads, body, .. } => (heads, body.clone()),
                    Statement::WeightRule { heads, body, .. } => (heads, body.iter().map(|it| it.0).collect()),
                    _ => continue,
                };
                for head in heads.iter() {
                    edges.entry(*head).or_default().extend(body.iter().filter(|it| **it > 0).map(|it| *it as u32));
                }
            }
            // Compact sparse atom IDs before building the SCC graph so large/sparse IDs never OOM.
            let mut id_to_node: HashMap<u32, usize> = HashMap::new();
            let mut node_to_id: Vec<u32> = Vec::new();
            let mut intern = |atom: u32| -> usize {
                if let Some(&idx) = id_to_node.get(&atom) {
                    idx
                } else {
                    let idx = node_to_id.len();
                    node_to_id.push(atom);
                    id_to_node.insert(atom, idx);
                    idx
                }
            };
            for (from, to) in edges.iter() {
                intern(*from);
                for &t in to.iter() {
                    intern(t);
                }
            }
            let mut graph = vec![Vec::new(); node_to_id.len()];
            for (from, to) in edges.iter() {
                let u = id_to_node[from];
                graph[u] = to.iter().map(|it| id_to_node[it]).collect();
            }
            for it in search::components(&graph) {
                if it.len() > 1 {
                    it.iter().for_each(|node| self.fact(&format!("scc({},{}", self.components, node_to_id[*node]), out));
                    self.components += 1;
                }
            }
        }
    }
}

impl Control {
    /// Reads a program in the intermediate format, of one step.
    pub fn read_aspif(&mut self, source: &str, name: &str) -> Result<(), String> {
        let fault = |line: usize, text: &str| Err(format!("{name}:{line}:1-2: error: {text}"));
        let mut lines = source.split('\n').enumerate();
        if !matches!(lines.next().map_or("", |it| it.1.trim_end()), "asp 1 0 0" | "asp 1 0 0 incremental") {
            return fault(1, "this isn't a header of a program in the intermediate format that can be read");
        }
        if self.has_aspif || self.grounder.atom_count() > 0 {
            return fault(1, "a program in the intermediate format has to come first");
        }
        self.has_aspif = true;
        let mut reader = Reader::default();
        if let Err(it) = reader.name_atoms(source, self) {
            return fault(1, &it);
        }
        let mut is_over = false;
        for (i, line) in lines {
            let line = line.strip_suffix('\r').unwrap_or(line);
            if line.is_empty() {
                continue;
            }
            if is_over {
                return fault(i + 1, "a program in the intermediate format may have only one step here");
            }
            match reader.line(line, self) {
                Ok(it) => is_over = it,
                Err(it) => return fault(i + 1, &it),
            }
        }
        self.reader = reader;
        if is_over { Ok(()) } else { fault(1, "the end of the step is missing") }
    }

    /// Passes by all that came since the cursor was here last.
    pub fn skip(&self, cursor: &mut Cursor) {
        cursor.rules = self.grounder.rules().len();
        cursor.eithers = self.grounder.disjunctions().len();
        cursor.directives = self.grounder.directives.len();
        cursor.outputs = self.outputs.len();
        cursor.links = self.links.len();
        cursor.hints = self.hints.len();
        cursor.projected = self.projected.as_ref().map_or(0, |it| it.len());
        cursor.elements = self.grounder.theory.elements.len();
        cursor.theory_atoms = self.grounder.theory.atoms.len();
        cursor.terms = vec![true; self.grounder.theory.terms.len()];
        cursor.shown = vec![true; self.grounder.atom_count()];
        cursor.externals = self.grounder.externals.iter().copied().collect();
    }
}

/// Reads the numbers and strings of one line.
struct Line<'a> {
    text: &'a str,
}

impl<'a> Line<'a> {
    fn number(&mut self) -> Result<i64, String> {
        self.text = self.text.trim_start_matches(' ');
        let end = self.text.find(' ').unwrap_or(self.text.len());
        let (word, rest) = self.text.split_at(end);
        self.text = rest;
        word.trim().parse().map_err(|_| format!("a number was expected in place of `{word}`"))
    }

    fn count(&mut self) -> Result<usize, String> {
        usize::try_from(self.number()?).map_err(|_| "a number is too small".to_string())
    }

    fn list(&mut self) -> Result<Vec<i64>, String> {
        let count = self.count()?;
        (0..count).map(|_| self.number()).collect()
    }

    fn pairs(&mut self) -> Result<Vec<(i64, i64)>, String> {
        let count = self.count()?;
        (0..count).map(|_| Ok((self.number()?, self.number()?))).collect()
    }

    fn string(&mut self) -> Result<String, String> {
        let count = self.count()?;
        let text = self.text.strip_prefix(' ').unwrap_or(self.text);
        if !text.is_char_boundary(count) || count > text.len() {
            return Err("a string ends too early".to_string());
        }
        self.text = &text[count..];
        Ok(text[..count].to_string())
    }
}

/// Reads programs in the intermediate format. Atoms get new numbers.
#[derive(Default)]
pub struct Reader {
    atoms: HashMap<i64, usize>,
    terms: HashMap<i64, u32>,
    elements: HashMap<i64, u32>,
}

impl Reader {
    /// For a program in the clingo language, where atoms keep the numbers that they have here.
    pub fn plain(count: usize) -> Reader {
        Reader { atoms: (0..count).map(|it| (it as i64 + 1, it)).collect(), ..Reader::default() }
    }

    /// Each atom's number in the text, and what it is here.
    pub fn numbers(&self) -> impl Iterator<Item = (i64, usize)> + '_ {
        self.atoms.iter().map(|it| (*it.0, *it.1))
    }

    fn atom(&mut self, it: i64, control: &mut Control) -> Result<usize, String> {
        if it <= 0 {
            return Err("an atom has to be above 0".to_string());
        }
        Ok(*self.atoms.entry(it).or_insert_with(|| control.grounder.add_nameless()))
    }

    fn lit(&mut self, it: i64, control: &mut Control) -> Result<Lit, String> {
        let abs = it.checked_abs().ok_or_else(|| "literal out of range".to_string())?;
        Ok(2 * self.atom(abs, control)? + (it < 0) as usize)
    }

    fn lits(&mut self, all: &[i64], control: &mut Control) -> Result<Vec<Lit>, String> {
        all.iter().map(|it| self.lit(*it, control)).collect()
    }

    fn weighted(&mut self, all: &[(i64, i64)], control: &mut Control) -> Result<Vec<(Lit, i64)>, String> {
        all.iter().map(|it| Ok((self.lit(it.0, control)?, it.1))).collect()
    }

    /// Notes which atoms the text gives names to, so that they get these.
    fn name_atoms(&mut self, source: &str, control: &mut Control) -> Result<(), String> {
        for text in source.lines().filter(|it| it.starts_with("4 ")) {
            let mut line = Line { text: &text[2..] };
            let (name, when) = (line.string()?, line.list()?);
            if when.len() != 1 || when[0] <= 0 || self.atoms.contains_key(&when[0]) {
                continue;
            }
            if let Ok(value) = control.term(&name) {
                if control.grounder.find(value).is_none() {
                    if let Some(atom) = control.grounder.add_atom(value) {
                        self.atoms.insert(when[0], atom);
                    }
                }
            }
        }
        Ok(())
    }

    /// Reads one line. It gives `true` at the end of a step.
    pub fn line(&mut self, text: &str, control: &mut Control) -> Result<bool, String> {
        let mut line = Line { text };
        match line.number()? {
            0 => return Ok(true),
            1 => {
                let is_choice = line.number()? == 1;
                let heads: Result<Vec<usize>, String> = line.list()?.iter().map(|it| self.atom(*it, control)).collect();
                if line.number()? == 0 {
                    let body = self.lits(&line.list()?, control)?;
                    control.add_rule(is_choice, &heads?, &body);
                } else {
                    let bound = line.number()?;
                    let body = self.weighted(&line.pairs()?, control)?;
                    control.add_weight_rule(is_choice, &heads?, bound, &body);
                }
            }
            2 => {
                let priority = line.number()?;
                let all = self.weighted(&line.pairs()?, control)?;
                control.add_minimize(priority, &all);
            }
            3 => {
                let atoms: Result<Vec<usize>, String> = line.list()?.iter().map(|it| self.atom(*it, control)).collect();
                control.add_projection(&atoms?);
            }
            4 => {
                let text = line.string()?;
                let when = self.lits(&line.list()?, control)?;
                let value = control.term(&text).ok();
                let is_name = |it: u32| when.len() == 1 && control.grounder.find(it).is_some_and(|it| 2 * it == when[0]);
                if !value.is_some_and(is_name) {
                    control.outputs.push((text, value, when));
                }
            }
            5 => {
                let atom = self.atom(line.number()?, control)?;
                let value = match line.number()? {
                    0 => External::Free,
                    1 => External::True,
                    2 => External::False,
                    _ => External::Released,
                };
                control.grounder.declare(atom, value);
            }
            6 => {
                let lits = self.lits(&line.list()?, control)?;
                control.assumed.extend(lits);
            }
            7 => {
                let modifier = match line.number()? {
                    0 => Modifier::Level,
                    1 => Modifier::Sign,
                    2 => Modifier::Factor,
                    3 => Modifier::Init,
                    4 => Modifier::True,
                    _ => Modifier::False,
                };
                let atom = self.atom(line.number()?, control)?;
                let (bias, priority) = (line.number()?, line.number()?);
                let when = self.lits(&line.list()?, control)?;
                control.add_hint(atom, modifier, bias, priority, when);
            }
            8 => {
                let (from, to) = (line.number()?, line.number()?);
                let when = self.lits(&line.list()?, control)?;
                control.add_edge(from, to, when);
            }
            9 => self.theory(&mut line, control)?,
            10 => {}
            it => return Err(format!("unknown statement {it}")),
        }
        Ok(false)
    }

    fn term(&self, it: i64) -> Result<u32, String> {
        self.terms.get(&it).copied().ok_or_else(|| format!("the theory term {it} isn't defined"))
    }

    fn theory(&mut self, line: &mut Line, control: &mut Control) -> Result<(), String> {
        let kind = line.number()?;
        let id = line.number()?;
        let value = match kind {
            0 => TheoryValue::Num(line.number()?),
            1 => TheoryValue::Sym(line.string()?),
            2 => {
                let name = line.number()?;
                let all: Vec<u32> = line.list()?.iter().map(|it| self.term(*it)).collect::<Result<Vec<u32>, String>>()?;
                match name {
                    -1 => TheoryValue::Tuple(all),
                    -2 => TheoryValue::Set(all),
                    -3 => TheoryValue::List(all),
                    it => match control.grounder.theory.terms[self.term(it)? as usize].clone() {
                        TheoryValue::Sym(name) => TheoryValue::Fun(name, all),
                        _ => return Err("a function's name has to be a string".to_string()),
                    },
                }
            }
            4 => {
                let tuple = line.list()?.iter().map(|it| self.term(*it)).collect::<Result<Vec<u32>, String>>()?;
                let condition = self.lits(&line.list()?, control)?;
                let element = control.grounder.theory.element(grounder::GroundElement { tuple, condition });
                self.elements.insert(id, element);
                return Ok(());
            }
            _ => {
                let name = self.term(line.number()?)?;
                let mut elements = Vec::new();
                for it in line.list()? {
                    elements.push(*self.elements.get(&it).ok_or_else(|| format!("the theory element {it} isn't defined"))?);
                }
                let mut guard = None;
                if kind == 6 {
                    let operator = match control.grounder.theory.terms[self.term(line.number()?)? as usize].clone() {
                        TheoryValue::Sym(name) => name,
                        _ => return Err("an operator has to be a string".to_string()),
                    };
                    guard = Some((operator, self.term(line.number()?)?));
                }
                let atom = control.grounder.add_theory_atom(GroundTheoryAtom { name, elements, guard }, id == 0);
                if id != 0 {
                    // Rules before this one may have used it already.
                    let given = self.atoms.insert(id, atom);
                    if let Some(given) = given.filter(|it| *it != atom) {
                        control.add_rule(false, &[given], &[2 * atom]);
                        control.add_rule(false, &[atom], &[2 * given]);
                    }
                }
                return Ok(());
            }
        };
        let term = control.grounder.theory.term(value);
        self.terms.insert(id, term);
        Ok(())
    }
}
