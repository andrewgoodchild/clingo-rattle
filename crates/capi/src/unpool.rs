//! Trees without pools: one for each choice of a term from each pool. This does as clingo does, in its order.

use crate::ast::{Ast, Val};
use crate::attributes::*;
use crate::kinds;

const CONDITION_ONLY: i32 = 1;
const OTHER_ONLY: i32 = 2;
const ALL: i32 = 3;

/// All combinations of what these nodes stand for.
fn unpool_list(all: &[Ast], which: i32) -> Option<Vec<Vec<Ast>>> {
    let pools: Vec<Option<Vec<Ast>>> = all.iter().map(|it| unpool(it, which)).collect();
    if pools.iter().all(|it| it.is_none()) {
        return None;
    }
    let mut out: Vec<Vec<Ast>> = vec![Vec::new()];
    for (it, pool) in all.iter().zip(pools) {
        let pool = pool.unwrap_or_else(|| vec![it.clone()]);
        if pool.is_empty() {
            return Some(Vec::new());
        }
        let size = out.len();
        for i in 0..size {
            for other in pool[1..].iter() {
                let mut next = out[i].clone();
                next.push(other.clone());
                out.push(next);
            }
            out[i].push(pool[0].clone());
        }
    }
    Some(out)
}

fn unpool_value(it: &Val, which: i32) -> Option<Vec<Val>> {
    match it {
        Val::Node(it) => unpool(it, which).map(|all| all.into_iter().map(Val::Node).collect()),
        Val::Maybe(Some(it)) => unpool(it, which).map(|all| all.into_iter().map(|it| Val::Maybe(Some(it))).collect()),
        Val::Nodes(all) => unpool_list(all, which).map(|all| all.into_iter().map(Val::Nodes).collect()),
        _ => None,
    }
}

/// Copies of this node with all combinations of what these attributes stand for.
fn cross(it: &Ast, which: i32, attributes: &[i32], chosen: &mut Vec<(i32, Val)>, out: &mut Option<Vec<Ast>>) {
    let Some((first, rest)) = attributes.split_first() else {
        if let Some(out) = out {
            out.push(it.with(chosen));
        }
        return;
    };
    let Some(value) = it.find(*first) else { return };
    match unpool_value(value, which) {
        None => {
            chosen.push((*first, value.clone()));
            cross(it, which, rest, chosen, out);
            chosen.pop();
        }
        Some(all) => {
            out.get_or_insert_with(Vec::new);
            for value in all {
                chosen.push((*first, value));
                cross(it, which, rest, chosen, out);
                chosen.pop();
            }
        }
    }
}

fn crossed(it: &Ast, attributes: &[i32]) -> Option<Vec<Ast>> {
    let mut out = None;
    cross(it, ALL, attributes, &mut Vec::new(), &mut out);
    out
}

/// First puts what an element of `list` stands for next to each other, there.
fn chained(it: &Ast, list: i32, is_condition: bool, attributes: &[i32]) -> Option<Vec<Ast>> {
    let mut chain = Vec::new();
    let mut has_pool = false;
    for it in it.nodes(list).iter() {
        match unpool(it, if is_condition { CONDITION_ONLY } else { ALL }) {
            Some(mut all) => {
                has_pool = true;
                chain.append(&mut all);
            }
            None => chain.push(it.clone()),
        }
    }
    let which = if is_condition { OTHER_ONLY } else { ALL };
    if !has_pool {
        let mut out = None;
        cross(it, which, attributes, &mut Vec::new(), &mut out);
        return out;
    }
    let mut out = Some(Vec::new());
    cross(&it.with(&[(list, Val::Nodes(chain))]), which, attributes, &mut Vec::new(), &mut out);
    out
}

/// Nothing if there is no pool here. With `CONDITION_ONLY` or `OTHER_ONLY`, only a part of a conditional literal counts.
pub fn unpool(it: &Ast, which: i32) -> Option<Vec<Ast>> {
    if which & OTHER_ONLY == 0 && it.kind() != kinds::CONDITIONAL_LITERAL {
        return None;
    }
    match it.kind() {
        kinds::UNARY_OPERATION => crossed(it, &[ARGUMENT]),
        kinds::COMPARISON => crossed(it, &[TERM, GUARDS]),
        kinds::INTERVAL | kinds::BINARY_OPERATION => crossed(it, &[LEFT, RIGHT]),
        kinds::FUNCTION => crossed(it, &[ARGUMENTS]),
        kinds::POOL => {
            let mut out = Vec::new();
            for it in it.nodes(ARGUMENTS).iter() {
                match unpool(it, ALL) {
                    Some(mut all) => out.append(&mut all),
                    None => out.push(it.clone()),
                }
            }
            Some(out)
        }
        kinds::SYMBOLIC_ATOM => crossed(it, &[SYMBOL]),
        kinds::GUARD => crossed(it, &[TERM]),
        kinds::CONDITIONAL_LITERAL => match which & ALL {
            ALL => crossed(it, &[LITERAL, CONDITION]),
            OTHER_ONLY => crossed(it, &[LITERAL]),
            CONDITION_ONLY => crossed(it, &[CONDITION]),
            _ => None,
        },
        kinds::BODY_AGGREGATE_ELEMENT | kinds::HEAD_AGGREGATE_ELEMENT => crossed(it, &[TERMS, CONDITION]),
        kinds::BODY_AGGREGATE | kinds::HEAD_AGGREGATE | kinds::AGGREGATE => {
            chained(it, ELEMENTS, false, &[LEFT_GUARD, RIGHT_GUARD])
        }
        kinds::DISJUNCTION => chained(it, ELEMENTS, true, &[ELEMENTS]),
        kinds::THEORY_ATOM_ELEMENT => crossed(it, &[CONDITION]),
        kinds::THEORY_ATOM => chained(it, ELEMENTS, false, &[TERM]),
        kinds::LITERAL => crossed(it, &[ATOM]),
        kinds::RULE => chained(it, BODY, true, &[BODY, HEAD]),
        kinds::SHOW_TERM => chained(it, BODY, true, &[BODY, TERM]),
        kinds::MINIMIZE => chained(it, BODY, true, &[BODY, WEIGHT, PRIORITY, TERMS]),
        kinds::EXTERNAL => chained(it, BODY, true, &[BODY, ATOM, EXTERNAL_TYPE]),
        kinds::EDGE => chained(it, BODY, true, &[BODY, NODE_U, NODE_V]),
        kinds::HEURISTIC => chained(it, BODY, true, &[BODY, ATOM, BIAS, PRIORITY, MODIFIER]),
        kinds::PROJECT_ATOM => chained(it, BODY, true, &[BODY, ATOM]),
        _ => None,
    }
}
