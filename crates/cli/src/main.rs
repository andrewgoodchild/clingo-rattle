//! `clingo-rattle [NUMBER] [-c NAME=TERM].. [FILE]..` prints a program's stable models, as clingo does.
//! With `--text`, it prints the ground program instead. With `--proof FILE`, it writes why there are no more
//! answers. If answers have costs, it looks for a cheapest one, or for all of these with `--opt-mode=optN`.

use grounder::{Ground, Hidden};
use search::{Names, Parts, Search};
use std::io::{Read, Write};
use text::{Program, Term};

/// Clingo's exit codes.
const SATISFIABLE: i32 = 10;
const EXHAUSTED: i32 = 20;
const FAILED: i32 = 65;

struct Options {
    /// How many answers to print, or 0 for all. Without it, that is 1, or as many as it takes to find a cheapest one.
    limit: Option<usize>,
    /// Whether to find all answers that are the cheapest.
    is_all_optima: bool,
    is_quiet: bool,
    is_text: bool,
    /// Where to write a proof that there are no more answers.
    proof: Option<String>,
    files: Vec<String>,
    constants: Vec<(String, Term)>,
}

fn options() -> Result<Options, String> {
    let mut out = Options {
        limit: None,
        is_all_optima: false,
        is_quiet: false,
        is_text: false,
        proof: None,
        files: Vec::new(),
        constants: Vec::new(),
    };
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut at = 0;
    while at < args.len() {
        let arg = args[at].as_str();
        at += 1;
        if arg == "-q" {
            out.is_quiet = true;
        } else if arg == "--opt-mode=optN" {
            out.is_all_optima = true;
        } else if arg == "--opt-mode=opt" {
            out.is_all_optima = false;
        } else if arg == "--text" {
            out.is_text = true;
        } else if arg == "--proof" {
            if at == args.len() {
                return Err("--proof needs a file".to_string());
            }
            out.proof = Some(args[at].clone());
            at += 1;
        } else if arg == "-c" {
            if at == args.len() {
                return Err("-c needs NAME=TERM".to_string());
            }
            let mut program = Program::default();
            text::parse(&format!("#const {}.", args[at]), &mut program)?;
            out.constants.append(&mut program.constants);
            at += 1;
        } else if let Ok(it) = arg.parse::<usize>() {
            out.limit = Some(it);
        } else if arg.starts_with("-") && arg != "-" {
            return Err(format!("unknown option {arg}"));
        } else {
            out.files.push(arg.to_string());
        }
    }
    if out.files.is_empty() {
        out.files.push("-".to_string());
    }
    Ok(out)
}

fn read(file: &str) -> Result<String, String> {
    let mut source = String::new();
    let result = if file == "-" {
        std::io::stdin().read_to_string(&mut source).map(|_| source)
    } else {
        std::fs::read_to_string(file)
    };
    result.map_err(|error| format!("{file}: {error}"))
}

fn run() -> Result<i32, String> {
    let options = options()?;
    let mut program = Program { constants: options.constants, ..Program::default() };
    for file in options.files.iter() {
        text::parse(&read(file)?, &mut program).map_err(|error| format!("{file}: {error}"))?;
    }
    let ground = grounder::ground(&program)?;
    // This finds any error in them before the search starts.
    grounder::shown_terms(&program, &[])?;
    if options.is_text {
        write(&ground.text())?;
        return Ok(0);
    }

    let hidden: Vec<search::Hidden> = ground
        .hidden
        .iter()
        .map(|it| match it {
            Hidden::No | Hidden::Not(_) => search::Hidden::No,
            Hidden::Item(sum, at) => search::Hidden::Item(*sum, *at),
            Hidden::Sum(sum, count, least) => search::Hidden::Sum(*sum, *count, *least),
        })
        .collect();
    let wishes: Vec<bool> = ground.wishes.iter().map(|it| it.is_some()).collect();
    let parts: Vec<Parts> = ground
        .disjunctions
        .iter()
        .map(|it| Parts {
            atoms: it.heads.iter().map(|it| it.atom).collect(),
            needs: it.needs.clone(),
            some: it.some,
        })
        .collect();
    let names = Names {
        atoms: &ground.names,
        hidden: &hidden,
        sums: &ground.sums,
        wishes: &wishes,
        weights: &ground.weights,
        recursive: &ground.recursive,
        parts: &parts,
        extra: ground.extra,
        costs: &ground.costs,
    };
    let is_proving = options.proof.is_some();
    let mut search = Search::new(&ground.rules, &ground.eithers, &names, is_proving);
    let has_costs = !search.priorities().is_empty();
    let limit = options.limit.unwrap_or(if has_costs { 0 } else { 1 });
    let is_two_step = has_costs && options.is_all_optima;
    let mut found = print_answers(&mut search, &program, &ground, if is_two_step { 0 } else { limit }, options.is_quiet)?;
    let mut optima = None;
    if let (true, Some(costs)) = (is_two_step, &found.costs) {
        // The first search has found the least cost, and this one looks for all that cost that.
        search.find_optima(costs);
        let more = print_answers(&mut search, &program, &ground, limit, options.is_quiet)?;
        found.count += more.count;
        found.is_done = more.is_done;
        optima = Some(more.count);
    }
    if let Some(file) = &options.proof {
        match search.proof() {
            Some(proof) => std::fs::write(file, &proof).map_err(|error| format!("{file}: {error}"))?,
            None => eprintln!("no proof is written, since there may be more answers; with 0, this finds all"),
        }
    }

    // The optimum is known once there is no cheaper answer, even if not all that cost the same were wanted.
    let is_optimum = found.costs.is_some() && (found.is_done || optima.is_some());
    let mut out = String::new();
    out.push_str(match (found.count > 0, is_optimum) {
        (true, true) => "OPTIMUM FOUND\n",
        (true, false) => "SATISFIABLE\n",
        _ => "UNSATISFIABLE\n",
    });
    out.push_str(&format!("\nModels       : {}{}\n", found.count, if found.is_done { "" } else { "+" }));
    if let Some(costs) = &found.costs {
        out.push_str(&format!("  Optimum    : {}\n", if is_optimum { "yes" } else { "unknown" }));
        if let Some(count) = optima {
            out.push_str(&format!("  Optimal    : {count}\n"));
        }
        out.push_str(&format!("Optimization : {}\n", joined(costs)));
    }
    write(&out)?;
    Ok((if found.count > 0 { SATISFIABLE } else { 0 }) + (if found.is_done { EXHAUSTED } else { 0 }))
}

struct Found {
    count: usize,
    /// There are no more.
    is_done: bool,
    /// What the last one costs, if answers have costs.
    costs: Option<Vec<i64>>,
}

fn joined(costs: &[i64]) -> String {
    costs.iter().map(|it| it.to_string()).collect::<Vec<String>>().join(" ")
}

/// Prints answers until there are no more, or as many as the limit, unless that is 0.
fn print_answers(search: &mut Search, program: &Program, ground: &Ground, limit: usize, is_quiet: bool) -> Result<Found, String> {
    let mut found = Found {
        count: 0,
        is_done: false,
        costs: None,
    };
    let mut out = String::new();
    while limit == 0 || found.count < limit {
        let answer = match search.next() {
            Some(it) => it,
            None => {
                found.is_done = true;
                break;
            }
        };
        // Only these checks are proved, so nothing is printed without one.
        let is_answer = if ground.eithers.is_empty() {
            stable::check(&ground.rules, &answer.model, &answer.order)
        } else {
            minimal::check(&ground.rules, &ground.eithers, &answer.model, &answer.steps)
        };
        if !is_answer {
            return Err("internal error: the search proposed a model that isn't stable".to_string());
        }
        found.count += 1;
        if !is_quiet {
            out.push_str(&format!("Answer: {}\n", found.count));
            let names = |is_all: bool| -> Vec<&str> {
                (0..answer.model.len())
                    .filter(|it| answer.model[*it] && !ground.names[*it].is_empty() && (ground.shown[*it] || is_all && ground.costs[*it].is_none()))
                    .map(|it| ground.names[it].as_str())
                    .collect()
            };
            out.push_str(&names(false).join(" "));
            if !program.shows.is_empty() {
                for it in grounder::shown_terms(program, &names(true))? {
                    if !out.ends_with('\n') {
                        out.push(' ');
                    }
                    out.push_str(&it);
                }
            }
            out.push('\n');
            if !answer.costs.is_empty() {
                out.push_str(&format!("Optimization: {}\n", joined(&answer.costs)));
            }
        }
        if !answer.costs.is_empty() {
            found.costs = Some(answer.costs);
        }
        // An answer that is only the best so far is worth seeing at once.
        if found.costs.is_some() || out.len() > 1 << 16 {
            write(&out)?;
            out.clear();
        }
    }
    write(&out)?;
    Ok(found)
}

fn write(text: &str) -> Result<(), String> {
    std::io::stdout().write_all(text.as_bytes()).map_err(|error| format!("can't write: {error}"))
}

fn main() {
    let code = match run() {
        Ok(it) => it,
        Err(error) => {
            eprintln!("error: {error}");
            FAILED
        }
    };
    std::process::exit(code);
}
