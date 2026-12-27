//! A ground program in the format of `smodels`, which other solvers read. As it only knows atoms with names, some things
//! need atoms of their own, and theories and projection have no place in it.

use crate::Control;
use crate::aspif::{Statement, external_number, modifier_number};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;

/// The atom that is never true.
const FALSE: u32 = 1;

struct Writer {
    rules: String,
    names: String,
    /// The last atom that is in use.
    last: u32,
    named: HashSet<u32>,
    has_false: bool,
}

/// This literal among those of the format, whose atoms start one later.
fn moved(lit: i32) -> i32 {
    lit + lit.signum()
}

/// Literals as the format has them: how many, how many are negative, those, and the others.
fn sorted(all: &[(i32, u32)]) -> (String, String) {
    let order = || all.iter().filter(|it| it.0 < 0).chain(all.iter().filter(|it| it.0 > 0));
    let atoms: String = order().map(|it| format!(" {}", it.0.unsigned_abs())).collect();
    let weights: String = order().map(|it| format!(" {}", it.1)).collect();
    (atoms, weights)
}

fn negative(all: &[(i32, u32)]) -> usize {
    all.iter().filter(|it| it.0 < 0).count()
}

/// The same sum without negative weights, and what has to be added to a bound for that.
fn turned(all: &[(i32, i32)]) -> (Vec<(i32, u32)>, i64) {
    let mut more = 0;
    let mut out = Vec::new();
    for (lit, weight) in all.iter().filter(|it| it.1 != 0) {
        more += (-*weight as i64).max(0);
        out.push((if *weight < 0 { -moved(*lit) } else { moved(*lit) }, weight.unsigned_abs()));
    }
    (out, more)
}

impl Writer {
    fn add(&mut self) -> u32 {
        self.last += 1;
        self.last
    }

    /// The heads and the literals are in the numbers of the format.
    fn rule(&mut self, is_choice: bool, heads: &[u32], body: &[i32]) {
        let body: Vec<(i32, u32)> = body.iter().map(|it| (*it, 1)).collect();
        let (atoms, _) = sorted(&body);
        let list: String = heads.iter().map(|it| format!(" {it}")).collect();
        let start = match (is_choice, heads) {
            (true, []) => return,
            (true, _) => format!("3 {}{list}", heads.len()),
            (false, []) => {
                self.has_false = true;
                format!("1 {FALSE}")
            }
            (false, [_]) => format!("1{list}"),
            (false, _) => format!("8 {}{list}", heads.len()),
        };
        let _ = writeln!(self.rules, "{start} {} {}{atoms}", body.len(), negative(&body));
    }

    fn name(&mut self, atom: u32, name: &str) {
        let _ = writeln!(self.names, "{atom} {name}");
        self.named.insert(atom);
    }

    /// Gives a name to all of these literals together.
    fn output(&mut self, name: &str, all: &[Vec<i32>]) {
        if let [when] = all {
            if let [lit] = when[..] {
                if lit > 0 && !self.named.contains(&(lit as u32)) {
                    return self.name(lit as u32, name);
                }
            }
        }
        let own = self.add();
        for it in all.iter() {
            self.rule(false, &[own], it);
        }
        self.name(own, name);
    }
}

impl Control {
    /// A whole program, with one step.
    pub fn smodels(&self, all: &[Statement]) -> Result<String, String> {
        let mut last = 0;
        let mut see = |lits: &[i32]| lits.iter().for_each(|it| last = last.max(it.unsigned_abs()));
        for it in all.iter() {
            match it {
                Statement::Rule { heads, body, .. } => {
                    see(body);
                    heads.iter().for_each(|it| see(&[*it as i32]));
                }
                Statement::WeightRule { heads, body, .. } => {
                    body.iter().for_each(|it| see(&[it.0]));
                    heads.iter().for_each(|it| see(&[*it as i32]));
                }
                Statement::Minimize(_, all) => all.iter().for_each(|it| see(&[it.0])),
                Statement::OutputAtom(_, atom) | Statement::External(atom, _) => see(&[*atom as i32]),
                Statement::OutputTerm(_, when) | Statement::Edge(_, _, when) | Statement::Assume(when) => see(when),
                Statement::Heuristic { atom, when, .. } => {
                    see(when);
                    see(&[*atom as i32]);
                }
                _ => {}
            }
        }
        let mut out = Writer { rules: String::new(), names: String::new(), last: last + 1, named: HashSet::new(), has_false: false };
        let mut costs: BTreeMap<i32, Vec<(i32, i32)>> = BTreeMap::new();
        // Each name once, with all that gives it.
        let mut shown: Vec<(u32, Vec<Vec<i32>>)> = Vec::new();
        let mut places: HashMap<u32, usize> = HashMap::new();
        let (mut hints, mut edges, mut externals, mut assumed) = (Vec::new(), Vec::new(), String::new(), Vec::new());
        let lits = |all: &[i32]| -> Vec<i32> { all.iter().map(|it| moved(*it)).collect() };
        let mut show = |value: u32, when: Vec<i32>| {
            let at = *places.entry(value).or_insert(shown.len());
            if at == shown.len() {
                shown.push((value, Vec::new()));
            }
            shown[at].1.push(when);
        };
        for it in all.iter() {
            match it {
                Statement::Rule { is_choice, heads, body } => {
                    let heads: Vec<u32> = heads.iter().map(|it| it + 1).collect();
                    out.rule(*is_choice, &heads, &lits(body));
                }
                Statement::WeightRule { is_choice, heads, bound, body } => {
                    let heads: Vec<u32> = heads.iter().map(|it| it + 1).collect();
                    let (body, more) = turned(body);
                    let bound = (*bound as i64 + more).max(0);
                    // Only one head can have a sum.
                    let head = match heads[..] {
                        [it] if !is_choice => it,
                        _ => out.add(),
                    };
                    let (atoms, weights) = sorted(&body);
                    let _ = writeln!(out.rules, "5 {head} {bound} {} {}{atoms}{weights}", body.len(), negative(&body));
                    if *is_choice || heads.len() != 1 {
                        out.rule(*is_choice, &heads, &[head as i32]);
                    }
                }
                Statement::Minimize(priority, all) => costs.entry(*priority).or_default().extend_from_slice(all),
                Statement::OutputAtom(value, 0) => show(*value, Vec::new()),
                Statement::OutputAtom(value, atom) => show(*value, vec![moved(*atom as i32)]),
                Statement::OutputTerm(value, when) => show(*value, lits(when)),
                Statement::External(atom, value) => {
                    let _ = match external_number(*value) {
                        3 => writeln!(externals, "92 {}", atom + 1),
                        it => writeln!(externals, "91 {} {}", atom + 1, (it ^ 3) - 1),
                    };
                }
                Statement::Assume(all) => assumed.extend(lits(all)),
                Statement::Heuristic { atom, modifier, bias, priority, when } => {
                    let kind = ["level", "sign", "factor", "init", "true", "false"][modifier_number(*modifier) as usize];
                    hints.push((*atom, format!("{kind},{bias},{priority}"), lits(when)));
                }
                Statement::Edge(from, to, when) => edges.push((format!("_edge({from},{to})"), lits(when))),
                Statement::Project(_) => return Err("projection isn't supported in the smodels format".to_string()),
                _ => return Err("theory atoms aren't supported in the smodels format".to_string()),
            }
        }
        // The last one matters most.
        for all in costs.into_values() {
            let (all, _) = turned(&all);
            let (atoms, weights) = sorted(&all);
            let _ = writeln!(out.rules, "6 0 {} {}{atoms}{weights}", all.len(), negative(&all));
        }
        out.rules.push_str(&externals);
        let mut name_of: HashMap<u32, String> = HashMap::new();
        for (value, all) in shown.iter() {
            let name = self.text_of(*value);
            if let [when] = &all[..] {
                if let [lit] = when[..] {
                    name_of.entry(lit.unsigned_abs()).or_insert_with(|| name.clone());
                }
            }
            out.output(&name, all);
        }
        for (name, when) in edges.iter() {
            out.output(name, std::slice::from_ref(when));
        }
        for (atom, rest, when) in hints.iter() {
            // One for an atom without a name can't be told.
            if let Some(name) = name_of.get(&(atom + 1)) {
                out.output(&format!("_heuristic({name},{rest})"), std::slice::from_ref(when));
            }
        }
        let mut text = format!("{}0\n{}0\nB+\n", out.rules, out.names);
        assumed.iter().filter(|it| **it > 0).for_each(|it| text.push_str(&format!("{it}\n")));
        text.push_str("0\nB-\n");
        assumed.iter().filter(|it| **it < 0).for_each(|it| text.push_str(&format!("{}\n", -it)));
        if out.has_false {
            text.push_str(&format!("{FALSE}\n"));
        }
        text.push_str("0\n1\n");
        Ok(text)
    }
}
