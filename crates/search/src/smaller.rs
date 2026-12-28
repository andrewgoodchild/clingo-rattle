//! Looks for a smaller set in place of an answer to a program with disjunctions.
//!
//! An answer has no proper subset that is closed under the rules, where `not` is read in the answer. This asks a solver for
//! one, and if there is none, turns what that has learned into the steps that `minimal` checks.

use crate::Counters;
use crate::proof::{Log, Why};
use crate::solver::{Lit, NONE, Solver, Value, negate};
use minimal::{Clause, Either, Inference, Source, Step};
use stable::{Head, Rule};

/// What a rule says about a subset: if it has all of the body, then it has one of the heads.
struct Demand<'a> {
    source: (Kind, usize, usize),
    body: &'a [usize],
    heads: Vec<usize>,
}

#[derive(Clone, Copy)]
enum Kind {
    Rule,
    Choice,
    Either,
    Goal,
    Step,
}

fn source(from: (Kind, usize, usize)) -> Source {
    match from {
        (Kind::Rule, at, _) => Source::ByRule(at),
        (Kind::Choice, at, place) => Source::ByChoice(at, place),
        (Kind::Either, at, _) => Source::ByEither(at),
        (Kind::Goal, _, _) => Source::ByGoal,
        (Kind::Step, at, _) => Source::ByStep(at),
    }
}

/// Whether a body holds in this model.
pub fn holds(pos: &[usize], neg: &[usize], model: &[bool]) -> bool {
    pos.iter().all(|it| model[*it]) && !neg.iter().any(|it| model[*it])
}

fn demands<'a>(rules: &'a [Rule], eithers: &'a [Either], model: &[bool]) -> Vec<Demand<'a>> {
    let mut out = Vec::new();
    for (i, rule) in rules.iter().enumerate() {
        if !holds(&rule.pos, &rule.neg, model) {
            continue;
        }
        match &rule.head {
            Head::Constraint => {}
            Head::Atom(atom) => out.push(Demand { source: (Kind::Rule, i, 0), body: &rule.pos, heads: vec![*atom] }),
            Head::Among(choice) => {
                for (k, atom) in choice.atoms.iter().enumerate() {
                    if model[*atom] {
                        out.push(Demand { source: (Kind::Choice, i, k), body: &rule.pos, heads: vec![*atom] });
                    }
                }
            }
        }
    }
    for (i, it) in eithers.iter().enumerate() {
        if holds(&it.pos, &it.neg, model) {
            let heads = it.heads.iter().copied().filter(|it| model[*it]).collect();
            out.push(Demand { source: (Kind::Either, i, 0), body: &it.pos, heads });
        }
    }
    out
}

/// The demands with one head that give each atom that every closed subset has, each from those before, and these atoms.
fn sure(demands: &[Demand], atoms: usize) -> (Vec<usize>, Vec<bool>) {
    let mut order = Vec::new();
    let mut is_sure = vec![false; atoms];
    let mut missing = vec![NONE; demands.len()];
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); atoms];
    let mut ready = Vec::new();
    for (i, it) in demands.iter().enumerate() {
        if it.heads.len() != 1 {
            continue;
        }
        missing[i] = it.body.len();
        for atom in it.body.iter() {
            users[*atom].push(i);
        }
        if it.body.is_empty() {
            ready.push(i);
        }
    }
    while let Some(i) = ready.pop() {
        let atom = demands[i].heads[0];
        if is_sure[atom] {
            continue;
        }
        is_sure[atom] = true;
        order.push(i);
        for user in users[atom].iter() {
            missing[*user] -= 1;
            if missing[*user] == 0 {
                ready.push(*user);
            }
        }
    }
    (order, is_sure)
}

/// Steps which show that no closed proper subset of the model exists, or else one, or `None` if interrupted.
pub fn find(rules: &[Rule], eithers: &[Either], model: &[bool], stop: &dyn Fn() -> bool) -> Option<Result<Vec<Step>, Vec<bool>>> {
    let demands = demands(rules, eithers, model);
    let named: Vec<usize> = (0..model.len()).filter(|it| model[*it]).collect();
    let (order, is_sure) = sure(&demands, model.len());
    if order.len() == named.len() {
        let mut inferences = Vec::new();
        let mut last = 0;
        for i in order {
            last = demands[i].heads[0];
            inferences.push(Inference { from: source(demands[i].source), atom: last, is_head: true });
        }
        inferences.push(Inference { from: Source::ByGoal, atom: last, is_head: false });
        let clause = Clause { body: Vec::new(), heads: Vec::new() };
        return Some(Ok(vec![Step { clause, inferences, clash: last }]));
    }

    let mut var_of = vec![NONE; model.len()];
    let mut solver = Solver::new();
    solver.log = Some(Log::new());
    for atom in named.iter() {
        var_of[*atom] = solver.add_var();
    }
    // Where in the log the demands are.
    let mut sources: Vec<(usize, (Kind, usize, usize))> = Vec::new();
    let mut add = |solver: &mut Solver, source: (Kind, usize, usize), body: &[usize], heads: &[usize]| {
        let mut lits: Vec<Lit> = heads.iter().map(|it| 2 * var_of[*it]).collect();
        lits.extend(body.iter().map(|it| 2 * var_of[*it] + 1));
        if let Some(log) = &solver.log {
            sources.push((log.steps.len(), source));
        }
        solver.add(&lits, Why::Rule);
    };
    for i in order.iter() {
        add(&mut solver, demands[*i].source, demands[*i].body, &demands[*i].heads);
    }
    for it in demands.iter() {
        // (the solver leaves out those that hold anyway)
        if !it.heads.iter().any(|it| is_sure[*it]) {
            add(&mut solver, it.source, it.body, &it.heads);
        }
    }
    add(&mut solver, (Kind::Goal, 0, 0), &named, &[]);

    let counters = Counters::none();
    let (mut restarts, mut until_restart) = (0, 100);
    let mut checks = 0usize;
    while !solver.is_closed {
        checks += 1;
        if checks & 255 == 0 && stop() {
            return None;
        }
        if let Some(conflict) = solver.propagate() {
            solver.resolve(conflict, &counters);
            until_restart -= 1;
            if until_restart == 0 && !solver.is_closed {
                restarts += 1;
                until_restart = 100 * crate::luby(restarts);
                solver.undo(0);
                solver.forget();
            }
        } else if let Some(lit) = solver.pick() {
            solver.decide(lit);
        } else {
            let mut inside = vec![false; model.len()];
            for atom in named.iter() {
                inside[*atom] = solver.value(2 * var_of[*atom]) == Value::True;
            }
            return Some(Err(inside));
        }
    }
    Some(match &solver.log {
        Some(log) => Ok(steps(log, &sources, &named)),
        None => Ok(Vec::new()),
    })
}

/// What the log's last clause, which is empty, needs.
fn steps(log: &Log, sources: &[(usize, (Kind, usize, usize))], named: &[usize]) -> Vec<Step> {
    // The last clause is the one that this wants to know about.
    let is_used = log.used(log.end().unwrap_or(log.steps.len() - 1));
    let mut from: Vec<Option<(Kind, usize, usize)>> = vec![None; log.steps.len()];
    for (at, source) in sources.iter() {
        // (a demand that holds anyway left no trace, so the next one has its place)
        if *at < from.len() {
            from[*at] = Some(*source);
        }
    }
    let mut out = Vec::new();
    let mut values = vec![Value::Open; 2 * named.len()];
    for (i, step) in log.steps.iter().enumerate() {
        let Why::Follows(clauses) = &step.why else {
            continue;
        };
        if !is_used[i] {
            continue;
        }
        let mut set: Vec<Lit> = Vec::new();
        let mut put = |values: &mut Vec<Value>, lit: Lit| {
            values[lit] = Value::True;
            values[negate(lit)] = Value::False;
            set.push(lit);
        };
        for lit in step.lits.iter() {
            put(&mut values, negate(*lit));
        }
        let mut inferences = Vec::new();
        let mut clash = 0;
        for clause in clauses.iter() {
            let lits = &log.steps[*clause].lits;
            if lits.iter().any(|it| values[*it] == Value::True) {
                continue;
            }
            // If none is open, then any of them would have to be both.
            let open = lits.iter().copied().find(|it| values[*it] == Value::Open);
            let (Some(source_of), Some(lit)) = (from[*clause], open.or(lits.first().copied())) else {
                continue;
            };
            let atom = named[lit / 2];
            inferences.push(Inference { from: source(source_of), atom, is_head: lit % 2 == 0 });
            if open.is_none() {
                clash = atom;
                break;
            }
            put(&mut values, lit);
        }
        for lit in set {
            values[lit] = Value::Open;
            values[negate(lit)] = Value::Open;
        }
        let (mut body, mut heads) = (Vec::new(), Vec::new());
        for lit in step.lits.iter() {
            if lit % 2 == 1 { &mut body } else { &mut heads }.push(named[*lit / 2]);
        }
        from[i] = Some((Kind::Step, out.len(), 0));
        out.push(Step { clause: Clause { body, heads }, inferences, clash });
    }
    out
}
