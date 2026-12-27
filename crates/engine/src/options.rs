//! Reads clingo's command line.

use crate::config::{Config, ENTRIES};
use crate::printer::Printer;
use text::Constant;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Output {
    Solve,
    Text,
    Intermediate,
    Reify,
    Smodels,
}

/// An option of an application that uses the library.
pub struct Extra {
    pub group: String,
    /// The long name, and a short one after a comma if there is one.
    pub option: String,
    pub short: Option<char>,
    pub about: String,
    pub argument: Option<String>,
    pub is_flag: bool,
    pub is_multi: bool,
}

/// What an option of an application was given, by its place in the list.
pub type Given = Vec<(usize, String)>;

pub struct Options {
    pub config: Config,
    pub printer: Printer,
    pub output: Output,
    pub files: Vec<String>,
    pub constants: Vec<Constant>,
    /// Where to write a proof that there are no more answers.
    pub proof: Option<String>,
    pub time_limit: u64,
    pub is_help: bool,
    pub is_version: bool,
    pub is_quiet_about_warnings: bool,
    /// The codes of messages that aren't wanted.
    pub silent: Vec<i32>,
    pub is_single_shot: bool,
    /// Programs have to be in the intermediate format.
    pub is_ground: bool,
    pub has_steps: bool,
    pub has_components: bool,
    pub given: Given,
}

/// Options that aren't in the configuration: the long name, the short one, and what they have if no value is given.
const OTHERS: &[(&str, &str, Option<&str>)] = &[
    ("help", "h", Some("1")),
    ("version", "v", Some("")),
    ("verbose", "V", Some("2")),
    ("time-limit", "", None),
    ("fast-exit", "", Some("1")),
    ("quiet", "q", Some("2,2,2")),
    ("pre", "", Some("aspif")),
    ("outf", "", None),
    ("out-atomf", "", None),
    ("out-ifs", "", None),
    ("out-hide-aux", "", Some("1")),
    ("lemma-in", "", None),
    ("lemma-out", "", None),
    ("hcc-out", "", None),
    ("file", "f", None),
    ("compute", "", None),
    ("text", "", Some("1")),
    ("const", "c", None),
    ("output", "o", None),
    ("output-debug", "", None),
    ("warn", "W", None),
    ("rewrite-minimize", "", Some("1")),
    ("keep-facts", "", Some("1")),
    ("preserve-facts", "", None),
    ("reify-sccs", "", Some("1")),
    ("reify-steps", "", Some("1")),
    ("show-preds", "", None),
    ("single-shot", "", Some("1")),
    ("mode", "", None),
    ("proof", "", None),
];

#[derive(Clone, Copy)]
enum Place {
    Config(usize),
    Other(usize),
    Extra(usize),
}

fn name_of(path: &str) -> String {
    path.rsplit('.').next().unwrap_or("").replace('_', "-")
}

fn long(place: Place, extras: &[Extra]) -> String {
    match place {
        Place::Config(it) => name_of(ENTRIES[it].path),
        Place::Other(it) => OTHERS[it].0.to_string(),
        Place::Extra(it) => extras[it].option.clone(),
    }
}

fn places(extras: &[Extra]) -> Vec<Place> {
    let mut out: Vec<Place> = Vec::new();
    out.extend((0..extras.len()).map(Place::Extra));
    out.extend((0..OTHERS.len()).map(Place::Other));
    // `configuration` has the same name for each solver.
    out.extend((0..ENTRIES.len()).filter(|it| !matches!(ENTRIES[*it].path, "tester.configuration" | "solver.configuration")).map(Place::Config));
    out
}

/// The option with this name, or the only one that starts with it.
fn find(name: &str, extras: &[Extra]) -> Result<Place, String> {
    let all = places(extras);
    let mut found = Vec::new();
    for it in all {
        let long = long(it, extras);
        if long == name {
            return Ok(it);
        }
        if long.starts_with(name) {
            found.push(it);
        }
    }
    match found.len() {
        1 => Ok(found[0]),
        0 => Err(format!("unknown option: '{name}'")),
        _ => {
            let names: Vec<String> = found.iter().map(|it| format!("  {}", long(*it, extras))).collect();
            Err(format!("ambiguous option: '{name}' could be:\n{}", names.join("\n")))
        }
    }
}

fn find_short(name: char, extras: &[Extra]) -> Option<Place> {
    places(extras).into_iter().find(|it| match it {
        Place::Config(at) => ENTRIES[*at].short.chars().next() == Some(name),
        Place::Other(at) => OTHERS[*at].1.chars().next() == Some(name),
        Place::Extra(at) => extras[*at].short == Some(name),
    })
}

fn implicit(place: Place, extras: &[Extra]) -> Option<String> {
    match place {
        Place::Config(it) => ENTRIES[it].implicit.map(|it| it.to_string()),
        Place::Other(it) => OTHERS[it].2.map(|it| it.to_string()),
        Place::Extra(it) => if extras[it].is_flag { Some("yes".to_string()) } else { None },
    }
}

impl Options {
    pub fn new() -> Options {
        Options {
            config: Config::new(),
            printer: Printer::new(),
            output: Output::Solve,
            files: Vec::new(),
            constants: Vec::new(),
            proof: None,
            time_limit: 0,
            is_help: false,
            is_version: false,
            is_quiet_about_warnings: false,
            silent: Vec::new(),
            is_single_shot: false,
            is_ground: false,
            has_steps: false,
            has_components: false,
            given: Vec::new(),
        }
    }

    pub fn read(&mut self, args: &[String], extras: &[Extra]) -> Result<(), String> {
        let mut seen: Vec<String> = Vec::new();
        let mut at = 0;
        while at < args.len() {
            let arg = args[at].as_str();
            at += 1;
            if arg == "--" {
                self.files.extend_from_slice(&args[at..]);
                break;
            }
            if arg == "-" || !arg.starts_with('-') {
                if arg.parse::<i64>().is_ok() {
                    self.config.put("solve.models", arg)?;
                } else {
                    self.files.push(arg.to_string());
                }
                continue;
            }
            let (place, value) = if let Some(rest) = arg.strip_prefix("--") {
                let (name, value) = match rest.split_once('=') {
                    Some((name, value)) => (name, Some(value.to_string())),
                    None => (rest, None),
                };
                match find(name, extras) {
                    Ok(it) => (it, value),
                    // `--no-project` is `--project=no`.
                    Err(error) => match name.strip_prefix("no-").and_then(|it| find(it, extras).ok()) {
                        Some(it) if value.is_none() => (it, Some("no".to_string())),
                        _ => return Err(error),
                    },
                }
            } else {
                let mut chars = arg[1..].chars();
                let name = chars.next().unwrap_or(' ');
                let place = find_short(name, extras).ok_or_else(|| format!("unknown option: '{name}'"))?;
                let rest = chars.as_str();
                let rest = rest.strip_prefix('=').unwrap_or(rest);
                (place, if rest.is_empty() { None } else { Some(rest.to_string()) })
            };
            let long = long(place, extras);
            let value = match value.or_else(|| implicit(place, extras)) {
                Some(it) => it,
                None if at < args.len() => {
                    at += 1;
                    args[at - 1].clone()
                }
                None => return Err(format!("'{long}': required value missing")),
            };
            let is_multi = matches!(place, Place::Extra(it) if extras[it].is_multi) || ["const", "file", "warn", "show-preds", "verbose"].contains(&long.as_str());
            if !is_multi && seen.contains(&long) {
                return Err(format!("'{long}': multiple occurrences"));
            }
            seen.push(long.clone());
            match place {
                Place::Config(it) => self.config.set(it, &value)?,
                Place::Extra(it) => self.given.push((it, value)),
                Place::Other(_) => self.other(&long, &value)?,
            }
        }
        Ok(())
    }

    fn other(&mut self, name: &str, value: &str) -> Result<(), String> {
        let invalid = || format!("'{value}': invalid value for: '{name}'");
        match name {
            "help" => self.is_help = true,
            "version" => self.is_version = true,
            "verbose" => self.printer.verbosity = value.parse().map_err(|_| invalid())?,
            "time-limit" => {
                self.time_limit = value.parse().map_err(|_| invalid())?;
                self.printer.has_limit = self.time_limit > 0;
            }
            "quiet" => self.printer.quiet(value)?,
            "file" => self.files.push(value.to_string()),
            "text" => self.output = Output::Text,
            "const" => self.constants.push(crate::definition(value).map_err(|_| invalid())?),
            "output" | "mode" | "pre" => {
                self.output = match value {
                    "text" => Output::Text,
                    "intermediate" | "gringo" | "aspif" => Output::Intermediate,
                    "reify" => Output::Reify,
                    "smodels" => Output::Smodels,
                    "clasp" => {
                        self.is_ground = true;
                        self.output
                    }
                    "clingo" => self.output,
                    _ => return Err(format!("{} (it is not supported)", invalid())),
                }
            }
            "warn" => {
                let names = ["operation-undefined", "", "atom-undefined", "file-included", "variable-unbounded", "global-variable", "other"];
                for it in value.split(',') {
                    let (name, is_off) = match it.strip_prefix("no-") {
                        Some(name) => (name, true),
                        None => (it, false),
                    };
                    match (it, names.iter().position(|it| *it == name && !name.is_empty())) {
                        ("none", _) => self.silent = vec![0, 2, 3, 4, 5, 6],
                        ("all", _) => self.silent.clear(),
                        (_, Some(code)) if is_off => self.silent.push(code as i32),
                        (_, Some(code)) => self.silent.retain(|it| *it != code as i32),
                        _ => return Err(invalid()),
                    }
                }
                self.is_quiet_about_warnings = self.silent.len() >= 6;
            }
            "outf" => {
                if !self.printer.set_format(value) {
                    return Err(invalid());
                }
            }
            "out-ifs" => self.printer.between = value.replace("\\n", "\n").replace("\\t", "\t"),
            "out-atomf" => {
                if !self.printer.set_atoms(value) {
                    return Err(invalid());
                }
            }
            "single-shot" => self.is_single_shot = true,
            "proof" => self.proof = Some(value.to_string()),
            "rewrite-minimize" | "keep-facts" | "preserve-facts" | "output-debug" | "fast-exit" | "out-hide-aux" => {}
            "reify-sccs" => self.has_components = true,
            "reify-steps" => self.has_steps = true,
            _ => return Err(format!("the option '{name}' is not supported")),
        }
        Ok(())
    }
}

/// The list of options, with those of an application.
pub fn help(program: &str, extras: &[Extra]) -> String {
    let mut out = format!("usage: {program} [number] [options] [files]\n");
    let mut last = String::new();
    for it in extras.iter() {
        if it.group != last {
            out.push_str(&format!("\n{}:\n\n", it.group));
            last = it.group.clone();
        }
        let short = it.short.map(|it| format!(",-{it}")).unwrap_or_default();
        let argument = if it.is_flag { String::new() } else { format!("={}", it.argument.as_deref().unwrap_or("<arg>")) };
        out.push_str(&format!("  {:<22}: {}\n", format!("--{}{short}{argument}", it.option), it.about));
    }
    out.push_str("\nSearch and output:\n\n");
    for (name, short, about) in [
        ("models=<n>", "n", "Compute at most <n> models (0 for all)"),
        ("opt-mode=<arg>", "", "{opt|enum|optN|ignore}[,<bound>...]"),
        ("enum-mode=<arg>", "e", "{auto|brave|cautious}"),
        ("project[=<arg>]", "", "Project answers to {show|project|auto} atoms"),
        ("heuristic=Domain", "", "Use #heuristic"),
        ("time-limit=<n>", "", "Set time limit to <n> seconds (0=no limit)"),
        ("quiet[=<levels>]", "q", "Print {0=all|1=last|2=no} models, costs and calls"),
        ("const=<id>=<term>", "c", "Replace occurrences of <id> with <term>"),
        ("text", "", "Print the ground program as text"),
        ("output=<arg>", "o", "{text|intermediate|reify|smodels}"),
        ("proof=<file>", "", "Write a proof that there are no more answers"),
        ("stats", "s", "Print statistics"),
        ("warn=none", "W", "Print no warnings"),
        ("version", "v", "Print version information and exit"),
        ("help", "h", "Print this and exit"),
    ] {
        let short = if short.is_empty() { String::new() } else { format!(",-{short}") };
        out.push_str(&format!("  {:<22}: {about}\n", format!("--{name}{short}")));
    }
    out.push_str("\nClingo's other options are accepted too. They have no effect, since they are about how it searches.\n");
    out
}
