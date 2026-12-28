//! What the values of clingo's options look like.
//!
//! A shape is a list of fields, which commas separate in a value. A `?` before one says that it may be left out:
//!
//! - `u`, `d` and `i` are numbers: one that isn't negative, one that may have a fraction, and any whole one. A range may
//!   follow, such as `u1:64` or `u1:`.
//! - `b` is a switch, such as `yes`.
//! - `{a|b}` is one of these words, and `[a|b]` some of them, or a number that says which.
//! - `i*` is one or more numbers.
//! - `sched`, `restarts`, `optimize` and `limits` have rules of their own.
//!
//! A `!` before all of them says that the value may also be `no`, and `/` stands between shapes of which one has to fit.

/// A shape for each option whose value isn't free.
const SHAPES: &[(&str, &str)] = &[
    ("share", "{no|all|auto|problem|learnt}"),
    ("learn_explicit", "b"),
    ("sat_prepro", "!limits"),
    ("stats", "!u1:3 ?u0:3"),
    ("parse_ext", "b"),
    ("parse_maxsat", "b"),
    ("solve_limit", "!u ?u"),
    ("parallel_mode", "u1:64 ?{compete|split}"),
    ("global_restarts", "!u1: ?sched"),
    ("distribute", "!{all|short|conflict|loop} {global|local} ?u0:127 ?u/{all|short|conflict|loop} ?u0:127 ?u"),
    ("integrate", "{all|gp|unsat|active} ?u ?{all|ring|cube|cubex}"),
    ("enum_mode", "{bt|record|domRec|brave|cautious|query|auto|user}"),
    ("project", "!{auto|show|project} ?u0:3/u0:7"),
    ("models", "i"),
    ("opt_mode", "{opt|enum|optN|ignore} ?i*"),
    ("opt_stop", "!i*"),
    ("trans_ext", "{no|all|choice|card|weight|scc|integ|dynamic}"),
    ("eq", "u"),
    ("backprop", "b"),
    ("supp_models", "b"),
    ("no_ufs_check", "b"),
    ("no_gamma", "b"),
    ("eq_dfs", "b"),
    ("opt_strategy", "optimize"),
    ("opt_usc_shrink", "!{lin|rgs|min|exp|inv|bin} ?u0:31"),
    ("opt_heuristic", "![sign|model]"),
    ("restart_on_model", "b"),
    ("lookahead", "!{atom|body|hybrid} ?u"),
    ("heuristic", "{berkmin|vmtf|vsids|domain} ?u/{unit|auto|none} ?u0:0"),
    ("init_moms", "b"),
    ("score_res", "{auto|min|set|multiset}"),
    ("score_other", "{auto|no|loop|all}"),
    ("sign_def", "{asp|pos|neg|rnd}"),
    ("sign_fix", "b"),
    ("berk_huang", "b"),
    ("vsids_acids", "b"),
    ("vsids_progress", "!u0:1023 ?u0:100 ?u0:32767"),
    ("nant", "b"),
    ("dom_mod", "!{level|pos|true|neg|false|init|factor} ?[all|scc|hcc|disj|opt|show]/u1:7 ?[all|scc|hcc|disj|opt|show]"),
    ("save_progress", "u"),
    ("init_watches", "{rnd|first|least}"),
    ("update_mode", "{propagate|conflict}"),
    ("acyc_prop", "u0:1"),
    ("seed", "u"),
    ("partial_check", "!u1:100 ?u"),
    ("sign_def_disj", "{asp|pos|neg|rnd}"),
    ("rand_freq", "!d0:1"),
    ("rand_prob", "!u1: ?u"),
    ("no_lookback", "b"),
    ("forget_on_step", "![varScores|signs|lemmaScores|lemmas]"),
    ("strengthen", "!{local|recursive} ?{all|short|binary} ?b"),
    ("otfs", "u0:2"),
    ("update_lbd", "!{less|glucose|pseudo} ?u0:127"),
    ("update_act", "b"),
    ("reverse_arcs", "u0:3"),
    ("contraction", "!u1: ?{no|decisionSeq|allUIP|dynamic}"),
    ("loops", "{common|shared|distinct|no}"),
    ("restarts", "!restarts"),
    ("reset_restarts", "{no|repeat|disable}"),
    ("local_restarts", "b"),
    ("counter_restarts", "!u1: ?u"),
    ("block_restarts", "!u1:8388607 ?d1:5 ?u0:536870911 ?{d|e|l|es|ls}"),
    ("shuffle", "!u1: ?u"),
    ("deletion", "!{basic|sort|ipSort|ipHeap} ?u1:100 ?{activity|lbd|mixed}"),
    ("del_grow", "!d1: ?d0: ?sched"),
    ("del_cfl", "!sched"),
    ("del_init", "d+ ?u ?u"),
    ("del_estimate", "u0:3"),
    ("del_max", "!u1: ?u"),
    ("del_glue", "u0:15 ?u0:1"),
    ("del_on_restart", "u0:100"),
];

/// Those that turn off with `--no-` before their names.
const NEGATABLE: &[&str] = &[
    "parse_ext", "parse_maxsat", "share", "sat_prepro", "trans_ext", "backprop", "distribute", "project", "restart_on_model", "lookahead", "init_moms",
    "sign_fix", "berk_huang", "vsids_acids", "nant", "rand_freq", "strengthen", "update_lbd", "contraction", "restarts", "local_restarts", "shuffle",
    "deletion", "del_grow", "del_cfl", "del_max",
];

fn shape_of(name: &str) -> Option<&'static str> {
    SHAPES.iter().find(|it| it.0 == name).map(|it| it.1)
}

/// Whether the option is a switch, which takes no value on the command line.
pub fn is_flag(name: &str) -> bool {
    shape_of(name) == Some("b")
}

pub fn is_negatable(name: &str) -> bool {
    NEGATABLE.contains(&name)
}

pub fn is_off(text: &str) -> bool {
    matches!(text, "0" | "no" | "off" | "false")
}

fn is_switch(text: &str) -> bool {
    is_off(text) || matches!(text, "1" | "yes" | "on" | "true")
}

/// A number that isn't negative. Those with a name are the greatest ones, and so is -1.
pub fn natural(text: &str) -> Option<u64> {
    match text {
        "umax" | "-1" => Some(u32::MAX as u64),
        "imax" => Some(i32::MAX as u64),
        _ => text.strip_prefix('+').unwrap_or(text).parse::<u32>().ok().map(|it| it as u64),
    }
}

/// Any whole number.
pub fn whole(text: &str) -> Option<i64> {
    match text {
        // This leaves room to add to them.
        "imax" => Some(1 << 60),
        "imin" => Some(-1 << 60),
        _ => text.parse().ok(),
    }
}

fn fraction(text: &str) -> Option<f64> {
    text.parse::<f64>().ok().filter(|it| it.is_finite())
}

fn is_among(words: &str, text: &str) -> bool {
    words.split('|').any(|it| it.eq_ignore_ascii_case(text))
}

/// Whether the number is in this range, which may lack its end.
fn is_within(range: &str, it: f64) -> bool {
    let (least, most) = range.split_once(':').unwrap_or((range, ""));
    let edge = |text: &str, usual: f64| text.parse().unwrap_or(usual);
    it >= edge(least, f64::MIN) && it <= edge(most, f64::MAX)
}

/// How many of these parts belong to this field, or `None` if they don't fit.
fn take(field: &str, parts: &[&str]) -> Option<usize> {
    let first = *parts.first()?;
    let some = |is_fine: bool| if is_fine { Some(1) } else { None };
    match field {
        "b" => return some(is_switch(first)),
        "i" => return some(whole(first).is_some()),
        "i*" => return Some(parts.iter().take_while(|it| whole(it).is_some()).count()).filter(|it| *it > 0),
        "d+" => return some(fraction(first).is_some_and(|it| it > 0.0)),
        "sched" => return schedule(parts),
        "restarts" => return restarts(parts),
        "optimize" => return optimize(parts),
        "limits" => return limits(parts),
        _ => {}
    }
    if let Some(words) = field.strip_prefix('{').and_then(|it| it.strip_suffix('}')) {
        return some(is_among(words, first));
    }
    if let Some(words) = field.strip_prefix('[').and_then(|it| it.strip_suffix(']')) {
        return some_of(words, parts);
    }
    match field.strip_prefix('d') {
        Some(range) => some(fraction(first).is_some_and(|it| is_within(range, it))),
        None => some(natural(first).is_some_and(|it| is_within(&field[1..], it as f64))),
    }
}

fn some_of(words: &str, parts: &[&str]) -> Option<usize> {
    if let Some(it) = natural(parts[0]) {
        let count = words.split('|').filter(|it| *it != "all").count();
        return if it > 0 && it < 1 << count || it == 0 && count < words.split('|').count() { Some(1) } else { None };
    }
    Some(parts.iter().take_while(|it| is_among(words, it)).count()).filter(|it| *it > 0)
}

/// How often something happens: a fixed number, or one that grows.
fn schedule(parts: &[&str]) -> Option<usize> {
    let number = |at: usize| parts.get(at).and_then(|it| natural(it));
    number(1).filter(|it| *it > 0)?;
    let kind = parts[0].to_lowercase();
    match kind.as_str() {
        "f" | "fixed" => Some(2),
        "l" | "luby" => match parts.get(2) {
            Some(_) => number(2).map(|_| 3),
            None => Some(2),
        },
        "+" | "add" | "x" | "*" => {
            if matches!(kind.as_str(), "+" | "add") {
                number(2)?;
            } else {
                parts.get(2).and_then(|it| fraction(it)).filter(|it| *it >= 1.0)?;
            }
            Some(if number(3).is_some() { 4 } else { 3 })
        }
        _ => None,
    }
}

fn restarts(parts: &[&str]) -> Option<usize> {
    if !parts[0].eq_ignore_ascii_case("d") {
        return schedule(parts);
    }
    let average = |at: usize| parts.get(at).map(|it| is_among("d|e|l|es|ls", it));
    parts.get(1).and_then(|it| natural(it)).filter(|it| *it > 0)?;
    parts.get(2).and_then(|it| fraction(it)).filter(|it| *it > 0.0)?;
    let mut at = 3;
    if let Some(it) = parts.get(at) {
        natural(it)?;
        at += 1;
    }
    let is_plain = |at: usize| parts[at].eq_ignore_ascii_case("d");
    match average(at) {
        None => return Some(at),
        Some(false) => return None,
        Some(true) => {}
    }
    let has_keep = !is_plain(at);
    at += 1;
    if has_keep && parts.get(at).is_some_and(|it| is_among("n|r|b|br|rb", it)) {
        at += 1;
    }
    match average(at) {
        None => return Some(at),
        Some(false) => return None,
        Some(true) => {}
    }
    let has_window = !is_plain(at);
    at += 1;
    if has_window && at < parts.len() {
        natural(parts[at])?;
        at += 1;
    }
    Some(at)
}

fn optimize(parts: &[&str]) -> Option<usize> {
    // Older versions had a number for each way.
    let is_old = |it: &str, most: u64| natural(it).is_some_and(|it| it <= most);
    if is_old(parts[0], 19) {
        return Some(1);
    }
    let kind = parts[0].to_lowercase();
    if kind != "bb" && kind != "usc" {
        return None;
    }
    let Some(next) = parts.get(1) else { return Some(1) };
    if is_old(next, if kind == "bb" { 19 } else { 15 }) {
        return Some(2);
    }
    if kind == "bb" {
        return Some(if is_among("lin|hier|inc|dec", next) { 2 } else { 1 });
    }
    let mut at = 1;
    if is_among("oll|one|k|pmres", next) {
        at += 1;
        if next.eq_ignore_ascii_case("k") && parts.get(at).is_some_and(|it| natural(it).is_some()) {
            at += 1;
        }
    }
    match parts.get(at) {
        Some(it) if is_off(it) => at += 1,
        Some(_) => at += some_of("disjoint|succinct|stratify", &parts[at..]).unwrap_or(0),
        None => {}
    }
    Some(at)
}

/// A level, and limits that may have names.
fn limits(parts: &[&str]) -> Option<usize> {
    natural(parts[0]).filter(|it| (1..=3).contains(it))?;
    let mut place = 0;
    let mut at = 1;
    while let Some(it) = parts.get(at) {
        let (name, value) = match it.split_once(['=', ':']) {
            Some((name, value)) => (Some(name), value),
            None => (None, *it),
        };
        if let Some(name) = name {
            place = ["iter", "occ", "time", "frozen", "size"].iter().position(|it| it.eq_ignore_ascii_case(name))?;
        }
        if place > 4 {
            return None;
        }
        whole(value)?;
        place += 1;
        at += 1;
    }
    Some(at)
}

/// Whether the option with this name may have this value. What isn't known here may have any.
pub fn fits(name: &str, value: &str) -> bool {
    let Some(shape) = shape_of(name) else { return true };
    let shape = match shape.strip_prefix('!') {
        Some(_) if is_off(value) => return true,
        Some(rest) => rest,
        None => shape,
    };
    let parts: Vec<&str> = value.split(',').collect();
    shape.split('/').any(|it| fits_one(it, &parts))
}

fn fits_one(shape: &str, parts: &[&str]) -> bool {
    let mut at = 0;
    let mut is_list = false;
    for field in shape.split(' ') {
        if at == parts.len() {
            return field.starts_with('?');
        }
        let field = field.trim_start_matches('?');
        match take(field, &parts[at..]) {
            Some(count) => at += count,
            None => return false,
        }
        is_list = field == "i*" || field.starts_with('[');
    }
    // Clingo lets a list end with this.
    at == parts.len() || is_list && at + 1 == parts.len() && is_off(parts[at])
}
