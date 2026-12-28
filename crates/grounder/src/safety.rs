//! Whether the body of a rule gives each of its variables a value.

use crate::{Grounder, join, theories};
use crate::compile::{Compiled, Expr, Target};
use crate::derive::phases;
use crate::join::plan;

pub(crate) fn check_safety(rule: &Compiled, grounder: &mut Grounder) -> Result<(), String> {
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
        Target::Bounded(lower, _, upper) => {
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
