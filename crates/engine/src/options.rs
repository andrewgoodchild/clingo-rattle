//! Reads clingo's command line.

use crate::config::{Config, ENTRIES};
use crate::lemmas::Asked;
use crate::printer::Printer;
use crate::shapes::{self, natural};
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
    /// Whether only the grounder was asked for by name.
    pub is_grounder: bool,
    pub has_steps: bool,
    pub has_components: bool,
    pub asked: Asked,
    pub is_portfolio: bool,
    pub given: Given,
    /// The name of the program whose options these are, if they are one's. Clingo is stricter with those than with the
    /// options of its library, and words what is wrong with them differently.
    pub program: Option<String>,
    /// What the program ends with if `read` finds something wrong.
    pub code: i32,
    /// Whether to say then how to get help.
    pub is_helpful: bool,
    /// Signatures to show, as if `#show` had each.
    pub shows: Vec<String>,
}

/// An option as it was written.
struct Written {
    place: Place,
    long: String,
    value: Option<String>,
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
    ("lemma-out-lbd", "", None),
    ("lemma-out-max", "", None),
    ("lemma-out-dom", "", None),
    ("lemma-out-txt", "", Some("yes")),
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
    ("print-portfolio", "", Some("yes")),
    ("tester", "", None),
    ("proof", "", None),
];

/// What clingo ends with if it hasn't begun.
const NO_RUN: i32 = 128;

/// Options that take no value.
const FLAGS: &[&str] = &[
    "version", "fast-exit", "out-hide-aux", "lemma-out-txt", "text", "rewrite-minimize", "keep-facts", "reify-sccs", "reify-steps", "single-shot", "print-portfolio",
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

fn file_option() -> usize {
    OTHERS.iter().position(|it| it.0 == "file").unwrap_or(0)
}

/// Whether the option takes no value.
fn is_flag(place: Place, extras: &[Extra]) -> bool {
    match place {
        Place::Config(it) => shapes::is_flag(Config::name(it)),
        Place::Other(it) => FLAGS.contains(&OTHERS[it].0),
        Place::Extra(it) => extras[it].is_flag,
    }
}

/// Whether the option may have `no-` before its name.
fn is_negatable(place: Place, extras: &[Extra]) -> bool {
    match place {
        Place::Config(it) => shapes::is_negatable(Config::name(it)),
        Place::Other(_) => false,
        Place::Extra(it) => extras[it].is_flag,
    }
}

/// The option with this name, or the only one that starts with it.
fn find(name: &str, extras: &[Extra], is_sorted: bool) -> Result<Place, String> {
    let all = places(extras);
    let mut found = Vec::new();
    for it in all {
        let long = long(it, extras);
        // The old name of an option is still known.
        if long == name || name == "opt-sat" && long == "parse-maxsat" {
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
            if is_sorted {
                found.sort_by_key(|it| long(*it, extras));
            }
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
            is_grounder: false,
            has_steps: false,
            has_components: false,
            asked: Asked::default(),
            is_portfolio: false,
            given: Vec::new(),
            program: None,
            code: 1,
            is_helpful: true,
            shows: Vec::new(),
        }
    }

    pub fn of(program: &str) -> Options {
        Options { program: Some(program.to_string()), ..Options::new() }
    }

    fn wrong(&self, text: String) -> String {
        match &self.program {
            Some(it) => format!("In context '<{it}>': {text}"),
            None => text,
        }
    }

    pub fn invalid(&self, value: &str, name: &str) -> String {
        match &self.program {
            Some(_) if name == "configuration" => format!("Could not open config file '{value}'"),
            Some(_) => self.wrong(format!("'{value}' invalid value for: '{name}'")),
            None => format!("'{value}': invalid value for: '{name}'"),
        }
    }

    /// Finds out which options these are, without a look at the values.
    fn parse(&self, args: &[String], extras: &[Extra]) -> Result<Vec<Written>, String> {
        let is_strict = self.program.is_some();
        let models = (0..ENTRIES.len()).find(|it| ENTRIES[*it].path == "solve.models").map(Place::Config);
        let mut out = Vec::new();
        let mut at = 0;
        while at < args.len() {
            let arg = args[at].as_str();
            at += 1;
            let file = |it: &String| Written { place: Place::Other(file_option()), long: "file".to_string(), value: Some(it.clone()) };
            if arg == "--" {
                out.extend(args[at..].iter().map(file));
                break;
            }
            if arg == "-" || !arg.starts_with('-') {
                out.push(match (models, arg.parse::<i32>()) {
                    (Some(place), Ok(_)) => Written { place, long: "models".to_string(), value: Some(arg.to_string()) },
                    _ => file(&args[at - 1]),
                });
                continue;
            }
            let (place, value, name) = if let Some(rest) = arg.strip_prefix("--") {
                let (name, value) = match rest.split_once('=') {
                    Some((name, value)) => (name, Some(value.to_string())),
                    None => (rest, None),
                };
                match find(name, extras, is_strict) {
                    Ok(it) => (it, value, name.to_string()),
                    // `--no-project` is `--project=no`.
                    Err(error) => match name.strip_prefix("no-").and_then(|it| find(it, extras, is_strict).ok()) {
                        Some(it) if value.is_none() && (!is_strict || is_negatable(it, extras)) => {
                            let long = long(it, extras);
                            out.push(Written { place: it, long, value: Some("no".to_string()) });
                            continue;
                        }
                        _ => return Err(self.wrong(error)),
                    },
                }
            } else {
                let mut chars = arg[1..].chars();
                let name = chars.next().unwrap_or(' ');
                let dash = if is_strict { "-" } else { "" };
                let place = find_short(name, extras).ok_or_else(|| self.wrong(format!("unknown option: '{dash}{name}'")))?;
                let rest = chars.as_str();
                let rest = rest.strip_prefix('=').unwrap_or(rest);
                (place, if rest.is_empty() { None } else { Some(rest.to_string()) }, name.to_string())
            };
            let long = long(place, extras);
            if is_strict && value.is_some() && is_flag(place, extras) {
                return Err(format!("SyntaxError: '{name}' does not take a value!"));
            }
            let value = match value.or_else(|| implicit(place, extras)) {
                Some(it) => it,
                None if at < args.len() => {
                    at += 1;
                    args[at - 1].clone()
                }
                None if is_strict => return Err(format!("SyntaxError: '{name}' requires a value!")),
                None => return Err(format!("'{long}': required value missing")),
            };
            out.push(Written { place, long, value: Some(value) });
        }
        Ok(out)
    }

    pub fn read(&mut self, args: &[String], extras: &[Extra]) -> Result<(), String> {
        let written = self.parse(args, extras)?;
        let mut seen: Vec<String> = Vec::new();
        for it in written {
            let (long, value) = (it.long, it.value.unwrap_or_default());
            let is_multi = matches!(it.place, Place::Extra(it) if extras[it].is_multi) || ["const", "file", "warn", "show-preds", "verbose"].contains(&long.as_str());
            if !is_multi && seen.contains(&long) {
                return Err(match self.program {
                    Some(_) => self.wrong(format!("multiple occurrences: '{long}'")),
                    None => format!("'{long}': multiple occurrences"),
                });
            }
            match it.place {
                Place::Config(at) if !Config::is_valid(at, &value) => return Err(self.invalid(&value, &long)),
                Place::Config(at) => self.config.set(at, &value)?,
                Place::Extra(at) => self.given.push((at, value)),
                Place::Other(_) => self.other(&long, &value).map_err(|it| it.unwrap_or_else(|| self.invalid(&value, &long)))?,
            }
            seen.push(long);
        }
        if self.program.is_some() && seen.iter().any(|it| it == "mode") && !self.is_grounder {
            if let Some(it) = ["text", "output"].iter().find(|it| seen.iter().any(|seen| seen == **it)) {
                self.code = NO_RUN;
                self.is_helpful = false;
                return Err(format!("'--{it}' can only be used with '--mode=gringo'!"));
            }
        }
        self.code = NO_RUN;
        if self.program.is_some() {
            // Clingo only looks for the first one once it reads it.
            for it in self.files.iter().skip(1).filter(|it| *it != "-") {
                if !std::path::Path::new(it).exists() {
                    return Err(format!("'{it}': could not open input file!"));
                }
            }
        }
        self.asked.check(&self.files)
    }

    /// Reads the options for the solver that tests answers of programs with disjunctions. It has none here, so they only
    /// have to be right.
    fn tester(&mut self, text: &str) -> Result<(), String> {
        let args: Vec<String> = text.split_whitespace().map(|it| it.to_string()).collect();
        let inner = Options::of("tester");
        for it in inner.parse(&args, &[])? {
            let (long, value) = (it.long, it.value.unwrap_or_default());
            match it.place {
                Place::Config(at) if ENTRIES[at].path.starts_with("solver.") || long == "configuration" || long == "sat-prepro" => {
                    if !Config::is_valid(at, &value) {
                        return Err(inner.invalid(&value, &long));
                    }
                    if long == "configuration" {
                        self.config.put("tester.configuration", &value)?;
                    }
                }
                Place::Other(_) if long == "file" => return Err(inner.wrong(format!("unknown option: '{value}'"))),
                _ => return Err(inner.wrong(format!("unknown option: '{long}'"))),
            }
        }
        Ok(())
    }

    /// An error without a text says that the value is invalid.
    fn other(&mut self, name: &str, value: &str) -> Result<(), Option<String>> {
        let natural = |it: &str| natural(it).ok_or(None);
        match name {
            "help" => {
                self.is_help = true;
                if !(1..=3).contains(&natural(value)?) {
                    return Err(None);
                }
            }
            "version" => self.is_version = true,
            "verbose" => self.printer.verbosity = natural(value)? as _,
            "time-limit" => {
                self.time_limit = natural(value)?;
                self.printer.has_limit = self.time_limit > 0;
            }
            "quiet" => {
                if !self.printer.quiet(value) {
                    return Err(None);
                }
            }
            "tester" => self.tester(value).map_err(Some)?,
            "file" => self.files.push(value.to_string()),
            "text" => self.output = Output::Text,
            "const" => self.constants.push(crate::definition(value).map_err(|_| None)?),
            "output" | "mode" | "pre" => {
                let value = value.to_lowercase();
                self.is_grounder = self.is_grounder || name == "mode" && value == "gringo";
                self.output = match (name, value.as_str()) {
                    ("output", "text") => Output::Text,
                    ("output", "reify") => Output::Reify,
                    ("output", "intermediate") | ("mode", "gringo") | ("pre", "aspif") => match self.output {
                        // The mode doesn't change what was asked for.
                        Output::Solve => Output::Intermediate,
                        it => it,
                    },
                    ("output" | "pre", "smodels") => Output::Smodels,
                    ("mode", "clasp") => {
                        self.is_ground = true;
                        self.output
                    }
                    ("mode", "clingo") => self.output,
                    _ => return Err(None),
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
                        (_, Some(code)) if is_off => {
                            let code = code as i32;
                            if !self.silent.contains(&code) {
                                self.silent.push(code);
                            }
                        }
                        (_, Some(code)) => self.silent.retain(|it| *it != code as i32),
                        _ => return Err(None),
                    }
                }
                self.is_quiet_about_warnings = self.silent.len() >= 6;
            }
            "outf" => {
                if !self.printer.set_format(value) {
                    return Err(None);
                }
            }
            "out-ifs" => {
                self.printer.between = match value {
                    "\\t" => "\t".to_string(),
                    "\\n" => "\n".to_string(),
                    "\\v" => "\u{b}".to_string(),
                    "\\\\" => "\\".to_string(),
                    it if it.chars().count() == 1 => it.to_string(),
                    _ => return Err(None),
                }
            }
            "out-atomf" => self.printer.set_atoms(value).map_err(Some)?,
            "preserve-facts" if !["none", "body", "symtab", "all"].contains(&value) => return Err(None),
            "output-debug" if !["none", "text", "translate", "all"].contains(&value.to_lowercase().as_str()) => return Err(None),
            "lemma-in" => self.asked.input = Some(value.to_string()),
            "lemma-out" => self.asked.output = Some(value.to_string()),
            "lemma-out-lbd" => self.asked.most_rank = Some(natural(value)? as _),
            "lemma-out-max" => self.asked.most = Some(natural(value)? as _),
            "lemma-out-dom" => {
                self.asked.is_shown = value.eq_ignore_ascii_case("output");
                if !self.asked.is_shown && !value.eq_ignore_ascii_case("input") {
                    return Err(None);
                }
            }
            "lemma-out-txt" => self.asked.is_text = true,
            "hcc-out" => self.asked.inner = Some(value.to_string()),
            "compute" => self.asked.compute = value.parse().map_err(|_| None)?,
            "print-portfolio" => self.is_portfolio = true,
            "show-preds" => {
                for it in value.split(',') {
                    let (name, arity) = it.rsplit_once('/').ok_or(None)?;
                    let letters = name.strip_prefix('-').unwrap_or(name).trim_start_matches('_');
                    let is_name = letters.starts_with(|it: char| it.is_ascii_lowercase()) && letters.chars().all(|it| it.is_ascii_alphanumeric() || it == '_' || it == '\'');
                    if !is_name || arity.parse::<u32>().is_err() {
                        return Err(None);
                    }
                    self.shows.push(format!("#show {name}/{arity}."));
                }
            }
            "single-shot" => self.is_single_shot = true,
            "proof" => self.proof = Some(value.to_string()),
            "rewrite-minimize" | "keep-facts" | "preserve-facts" | "output-debug" | "fast-exit" | "out-hide-aux" => {}
            "reify-sccs" => self.has_components = true,
            "reify-steps" => self.has_steps = true,
            _ => return Err(Some(format!("the option '{name}' is not supported"))),
        }
        Ok(())
    }
}

/// How each thread goes about its search.
pub fn portfolio(threads: usize) -> String {
    let mut out = "# How the threads of clingo-rattle search. These aren't clingo's configurations, and can't be read by it.\n".to_string();
    for has_costs in [false, true] {
        out.push_str(if has_costs { "# If answers have costs:\n" } else { "# If they have none:\n" });
        for it in 0..threads.max(8) {
            out.push_str(&format!("[thread.{it}]: {}\n", search::manner(it, has_costs)));
        }
    }
    out
}

/// What tells how to get help.
pub fn hint(program: &str) -> String {
    format!("*** Info : ({program}): Try '--help' for usage information\n")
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
        ("parallel-mode=<n>", "t", "Search with <n> threads"),
        ("print-portfolio", "", "Print how each thread searches and exit"),
        ("lemma-out=<file>", "", "Write what the search learns to <file>"),
        ("lemma-in=<file>", "", "Read what an earlier search has learned"),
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
