//! `clingo_statistics_t`: a tree of numbers, whose keys are places in a list.

use crate::control::{Ctl, ctl};
use crate::glue::*;
use crate::kept;
use crate::symbols::put;

const VALUE: i32 = 1;
const ARRAY: i32 = 2;
const MAP: i32 = 3;

enum Node {
    Empty,
    Value(f64),
    Array(Vec<usize>),
    Map(Vec<(String, usize)>),
}

pub struct Tree {
    nodes: Vec<Node>,
}

/// What the interface points to: a part of a tree.
#[derive(Clone, Copy)]
pub struct Stats {
    tree: *mut Tree,
    root: usize,
}

impl Tree {
    pub fn new() -> Tree {
        Tree { nodes: vec![Node::Map(Vec::new())] }
    }

    fn add(&mut self, node: Node) -> usize {
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    fn of_kind(&mut self, kind: i32) -> usize {
        self.add(match kind {
            VALUE => Node::Value(0.0),
            ARRAY => Node::Array(Vec::new()),
            MAP => Node::Map(Vec::new()),
            _ => Node::Empty,
        })
    }

    fn find(&self, at: usize, name: &str) -> Option<usize> {
        match &self.nodes[at] {
            Node::Map(all) => all.iter().find(|it| it.0 == name).map(|it| it.1),
            _ => None,
        }
    }

    /// The part of a map with this name, which is a map too.
    pub fn map(&mut self, at: usize, name: &str) -> usize {
        self.part(at, name, MAP)
    }

    fn part(&mut self, at: usize, name: &str, kind: i32) -> usize {
        if let Some(it) = self.find(at, name) {
            return it;
        }
        let new = self.of_kind(kind);
        if let Node::Map(all) = &mut self.nodes[at] {
            all.push((name.to_string(), new));
        }
        new
    }

    pub fn set(&mut self, at: usize, name: &str, value: f64) {
        let it = self.part(at, name, VALUE);
        self.nodes[it] = Node::Value(value);
    }

    fn get(&self, at: usize, name: &str) -> f64 {
        match self.find(at, name).map(|it| &self.nodes[it]) {
            Some(Node::Value(it)) => *it,
            _ => 0.0,
        }
    }

    pub fn list(&mut self, at: usize, name: &str, values: &[f64]) {
        let all = values.iter().map(|it| self.add(Node::Value(*it))).collect();
        let it = self.part(at, name, ARRAY);
        self.nodes[it] = Node::Array(all);
    }

    /// Copies a part of another tree.
    fn copy(&mut self, from: &Tree, at: usize) -> usize {
        let node = match &from.nodes[at] {
            Node::Empty => Node::Empty,
            Node::Value(it) => Node::Value(*it),
            Node::Array(all) => Node::Array(all.iter().map(|it| self.copy(from, *it)).collect()),
            Node::Map(all) => Node::Map(all.iter().map(|it| (it.0.clone(), self.copy(from, it.1))).collect()),
        };
        self.add(node)
    }

    fn effort(&mut self, at: usize, it: &Numbers) {
        self.set(at, "choices", it.choices);
        self.set(at, "conflicts", it.conflicts);
        self.set(at, "conflicts_analyzed", it.conflicts);
        self.set(at, "restarts", it.restarts);
        self.set(at, "restarts_last", 0.0);
        self.set(at, "restarts_blocked", 0.0);
        if it.detail == 0 {
            return;
        }
        let extra = self.map(at, "extra");
        for name in [
            "domain_choices", "models", "models_level", "hcc_tests", "hcc_partial", "lemmas_deleted", "distributed",
            "distributed_sum_lbd", "integrated", "lemmas", "lits_learnt", "lemmas_binary", "lemmas_ternary", "cpu_time",
            "integrated_imps", "integrated_jumps", "guiding_paths_lits", "guiding_paths", "splits", "lemmas_conflict",
            "lemmas_loop", "lemmas_other", "lits_conflict", "lits_loop", "lits_other",
        ] {
            self.set(extra, name, 0.0);
        }
        self.set(extra, "models", it.models);
        self.set(extra, "lemmas", it.conflicts);
        self.set(extra, "lemmas_conflict", it.conflicts);
        self.set(extra, "cpu_time", it.solving);
        let jumps = self.map(extra, "jumps");
        for name in ["jumps", "jumps_bounded", "levels", "levels_bounded", "max", "max_executed", "max_bounded"] {
            self.set(jumps, name, 0.0);
        }
    }

    fn solving(&mut self, at: usize, it: &Numbers) {
        let solving = self.map(at, "solving");
        let all = self.map(solving, "solvers");
        self.effort(all, it);
        if it.detail > 1 {
            let one = self.of_kind(MAP);
            self.effort(one, it);
            let list = self.part(solving, "solver", ARRAY);
            self.nodes[list] = Node::Array(vec![one]);
        }
    }

    fn work(&mut self, at: usize, it: &Numbers) {
        let times = self.map(at, "times");
        for (name, value) in [("total", it.total), ("cpu", it.cpu), ("solve", it.solving), ("unsat", 0.0), ("sat", it.first)] {
            self.set(times, name, value);
        }
        let models = self.map(at, "models");
        self.set(models, "enumerated", it.models);
        self.set(models, "optimal", it.optimal);
    }

    /// What a solve call was like, together with what users add. That of all calls stays.
    pub fn next(&self, it: &Numbers) -> Tree {
        let mut out = Tree::new();
        let problem = out.map(0, "problem");
        let program = out.map(problem, "lp");
        for name in [
            "atoms", "atoms_aux", "disjunctions", "disjunctions_non_hcf", "bodies", "bodies_tr", "sum_bodies", "sum_bodies_tr",
            "count_bodies", "count_bodies_tr", "sccs", "sccs_non_hcf", "gammas", "ufs_nodes", "rules", "rules_normal", "rules_choice",
            "rules_minimize", "rules_acyc", "rules_heuristic", "rules_tr", "rules_tr_normal", "rules_tr_choice",
            "rules_tr_minimize", "rules_tr_acyc", "rules_tr_heuristic", "eqs", "eqs_atom", "eqs_body", "eqs_other",
        ] {
            out.set(program, name, 0.0);
        }
        for (name, value) in [
            ("atoms", it.atoms),
            ("disjunctions", it.disjunctions),
            ("rules", it.rules),
            ("rules_normal", it.rules - it.choice_rules),
            ("rules_choice", it.choice_rules),
            ("rules_tr", it.rules),
            ("rules_tr_normal", it.rules - it.choice_rules),
            ("rules_tr_choice", it.choice_rules),
            ("bodies", it.rules),
            ("bodies_tr", it.rules),
        ] {
            out.set(program, name, value);
        }
        let step = Tree { nodes: Vec::new() }.with_copy(&out, program);
        let copy = out.copy(&step, step.nodes.len() - 1);
        if let Node::Map(all) = &mut out.nodes[problem] {
            all.push(("lpStep".to_string(), copy));
        }
        let generator = out.map(problem, "generator");
        for name in [
            "vars", "vars_eliminated", "vars_frozen", "constraints", "constraints_binary", "constraints_ternary", "acyc_edges",
            "complexity",
        ] {
            out.set(generator, name, 0.0);
        }
        out.set(generator, "vars", it.variables);

        out.solving(0, it);
        let summary = out.map(0, "summary");
        out.set(summary, "call", it.call);
        out.set(summary, "result", it.result);
        out.set(summary, "signal", 0.0);
        out.set(summary, "exhausted", it.is_exhausted as u8 as f64);
        out.list(summary, "costs", &it.costs);
        out.list(summary, "lower", &it.lower);
        out.set(summary, "concurrency", it.threads);
        out.set(summary, "winner", it.winner);
        out.work(summary, it);

        let old = self.find(0, "accu");
        let accu = out.map(0, "accu");
        let sum = self.sum(old, it);
        out.work(accu, &sum);
        out.solving(accu, &sum);

        if let Some(it) = self.find(0, "user_accu") {
            let user = out.copy(self, it);
            if let Node::Map(all) = &mut out.nodes[0] {
                all.push(("user_accu".to_string(), user));
            }
        }
        out
    }

    fn with_copy(mut self, from: &Tree, at: usize) -> Tree {
        self.copy(from, at);
        self
    }

    fn sum(&self, accu: Option<usize>, now: &Numbers) -> Numbers {
        let mut out = now.clone();
        let accu = match accu {
            Some(it) => it,
            None => return out,
        };
        let part = |at: usize, name: &str| self.find(at, name).unwrap_or(0);
        let times = part(accu, "times");
        out.total += self.get(times, "total");
        out.cpu += self.get(times, "cpu");
        out.solving += self.get(times, "solve");
        out.first += self.get(times, "sat");
        let models = part(accu, "models");
        out.models += self.get(models, "enumerated");
        out.optimal += self.get(models, "optimal");
        let solvers = part(part(accu, "solving"), "solvers");
        out.choices += self.get(solvers, "choices");
        out.conflicts += self.get(solvers, "conflicts");
        out.restarts += self.get(solvers, "restarts");
        out
    }

    /// What users may change: the step's part, and that of all steps.
    pub fn users(&mut self) -> [Stats; 2] {
        let (step, accu) = (self.map(0, "user_step"), self.map(0, "user_accu"));
        [Stats { tree: self, root: step }, Stats { tree: self, root: accu }]
    }

    pub fn whole(&mut self) -> Stats {
        Stats { tree: self, root: 0 }
    }
}

/// What a solve call was like.
#[derive(Clone, Default)]
pub struct Numbers {
    /// How much `--stats` asks for.
    pub detail: usize,
    pub atoms: f64,
    pub disjunctions: f64,
    pub rules: f64,
    pub choice_rules: f64,
    pub variables: f64,
    pub choices: f64,
    pub conflicts: f64,
    pub restarts: f64,
    pub threads: f64,
    pub winner: f64,
    pub models: f64,
    pub optimal: f64,
    pub call: f64,
    pub result: f64,
    pub is_exhausted: bool,
    pub costs: Vec<f64>,
    pub lower: Vec<f64>,
    pub total: f64,
    pub cpu: f64,
    pub solving: f64,
    pub first: f64,
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_control_statistics(it: *const Ctl, out: *mut *const Stats) -> bool {
    let it = unsafe { ctl(it) };
    if it.calls == 0 || it.is_solving() {
        return done(fail("statistics not (yet) available"));
    }
    let whole = it.stats.whole();
    match &mut it.whole_stats {
        Some(old) => **old = whole,
        None => it.whole_stats = Some(Box::new(whole)),
    }
    if let Some(it) = &it.whole_stats {
        unsafe { *out = &**it };
    }
    true
}

unsafe fn node<'a>(it: *const Stats, key: u64) -> Done<&'a mut Node> {
    unsafe {
        let tree = &mut *(*it).tree;
        match tree.nodes.get_mut(key as usize) {
            Some(it) => Ok(it),
            None => wrong("invalid key"),
        }
    }
}

unsafe fn array<'a>(it: *const Stats, key: u64) -> Done<&'a mut Vec<usize>> {
    match unsafe { node(it, key) }? {
        Node::Array(all) => Ok(all),
        _ => wrong("the statistics entry is not an array"),
    }
}

unsafe fn map<'a>(it: *const Stats, key: u64) -> Done<&'a mut Vec<(String, usize)>> {
    match unsafe { node(it, key) }? {
        Node::Map(all) => Ok(all),
        _ => wrong("the statistics entry is not a map"),
    }
}

fn at<T: Clone>(all: &[T], i: usize) -> Done<T> {
    match all.get(i) {
        Some(it) => Ok(it.clone()),
        None => wrong("index out of range"),
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_root(it: *const Stats, out: *mut u64) -> bool {
    unsafe { *out = (*it).root as u64 };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_type(it: *const Stats, key: u64, out: *mut i32) -> bool {
    unsafe {
        put(out, node(it, key).map(|it| match it {
            Node::Empty => 0,
            Node::Value(_) => VALUE,
            Node::Array(_) => ARRAY,
            Node::Map(_) => MAP,
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_array_size(it: *const Stats, key: u64, out: *mut usize) -> bool {
    unsafe { put(out, array(it, key).map(|it| it.len())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_array_at(it: *const Stats, key: u64, i: usize, out: *mut u64) -> bool {
    unsafe { put(out, array(it, key).and_then(|it| at(it, i)).map(|it| it as u64)) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_array_push(it: *mut Stats, key: u64, kind: i32, out: *mut u64) -> bool {
    unsafe {
        if let Err(it) = array(it, key) {
            return done(Err(it));
        }
        let new = (*(*it).tree).of_kind(kind);
        put(out, array(it, key).map(|it| {
            it.push(new);
            new as u64
        }))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_map_size(it: *const Stats, key: u64, out: *mut usize) -> bool {
    unsafe { put(out, map(it, key).map(|it| it.len())) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_map_has_subkey(it: *const Stats, key: u64, name: *const u8, out: *mut bool) -> bool {
    unsafe {
        let name = string(name);
        put(out, map(it, key).map(|it| it.iter().any(|it| it.0 == name)))
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_map_subkey_name(it: *const Stats, key: u64, i: usize, out: *mut *const u8) -> bool {
    unsafe { put(out, map(it, key).and_then(|it| at(it, i)).map(|it| kept(&it.0))) }
}

/// The key of a part, which may be some levels down, as in `summary.times`.
unsafe fn lookup(it: *const Stats, key: u64, path: &str) -> Done<u64> {
    let mut key = key;
    for name in path.split('.') {
        let next = match unsafe { node(it, key) }? {
            Node::Map(all) => all.iter().find(|it| it.0 == name).map(|it| it.1),
            Node::Array(all) => name.parse::<usize>().ok().and_then(|it| all.get(it).copied()),
            _ => None,
        };
        key = match next {
            Some(it) => it as u64,
            None => return wrong(&format!("unknown key: {path}")),
        };
    }
    Ok(key)
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_map_at(it: *const Stats, key: u64, name: *const u8, out: *mut u64) -> bool {
    unsafe { put(out, lookup(it, key, &string(name))) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_map_add_subkey(it: *mut Stats, key: u64, name: *const u8, kind: i32, out: *mut u64) -> bool {
    unsafe {
        let name = string(name);
        if let Err(it) = map(it, key) {
            return done(Err(it));
        }
        *out = (*(*it).tree).part(key as usize, &name, kind) as u64;
    }
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_value_get(it: *const Stats, key: u64, out: *mut f64) -> bool {
    unsafe {
        put(out, match node(it, key) {
            Ok(Node::Value(it)) => Ok(*it),
            Ok(_) => wrong("the statistics entry is not a value"),
            Err(it) => Err(it),
        })
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_statistics_value_set(it: *mut Stats, key: u64, value: f64) -> bool {
    unsafe {
        done(node(it, key).map(|it| *it = Node::Value(value)))
    }
}
