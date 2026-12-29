//! Writes answers and what became of a search, as clingo does.

use crate::formats::{Style, Variables};
use crate::{Model, OptMode, Outcome};
use search::{Effort, Mode};

/// What `--quiet` says of one kind of thing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Amount {
    All,
    Last,
    None,
}

pub fn amount(text: &str) -> Option<Amount> {
    crate::shapes::natural(text).map(|it| match it {
        0 => Amount::All,
        1 => Amount::Last,
        _ => Amount::None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    Plain,
    /// What the answer set programming competitions ask for.
    Competition,
    Json,
    Silent,
}

const ROW: &str = "------------------------------------------------------------------------------------------|";
const LAST_ROW: &str = "====================================== Accumulation ======================================|";

#[derive(Clone)]
pub struct Printer {
    pub format: Format,
    /// If the problem has variables and no atoms, what they are. Then `Plain` and `Competition` are both as the format of
    /// such problems has it.
    pub variables: Option<Variables>,
    /// With 0, there is only what says something about answers.
    pub verbosity: usize,
    pub models: Amount,
    pub costs: Amount,
    pub calls: Amount,
    is_quiet_set: bool,
    /// What comes between a model's atoms.
    pub between: String,
    /// What an atom looks like, before and after its text.
    pub around: (String, String),
    /// Whether an interruption means that the time is up.
    pub has_limit: bool,
    /// How many seconds have passed. Whoever calls these functions sets it.
    pub now: f64,
    json: Json,
    /// The last model, if it waits for whether there is another.
    waiting: Option<String>,
    pub call_count: usize,
    pub model_count: usize,
    /// Those of this call.
    models_here: usize,
    started: f64,
    pub optimal: usize,
    is_optimizing: bool,
    is_two_step: bool,
    last_costs: Option<Vec<i64>>,
    /// How many are true, and how many are open.
    consequences: Option<(Mode, usize, usize)>,
    pub outcome: Outcome,
    effort: Effort,
    /// How many seconds other threads were at work.
    helped: f64,
    /// In seconds.
    pub solving: f64,
    pub first: Option<f64>,
}

/// Writes JSON as clingo does, with one key on each line.
#[derive(Clone)]
struct Json {
    comma: &'static str,
    open: Vec<char>,
}

impl Json {
    fn key(&mut self, name: &str) -> String {
        let name = if name.is_empty() { String::new() } else { format!("\"{name}\": ") };
        format!("{}{}{name}", std::mem::replace(&mut self.comma, ",\n"), "  ".repeat(self.open.len()))
    }

    fn value(&mut self, name: &str, value: &str) -> String {
        format!("{}{value}", self.key(name))
    }

    fn time(&mut self, name: &str, value: f64) -> String {
        self.value(name, &format!("{value:.3}"))
    }

    fn start(&mut self, name: &str, bracket: char) -> String {
        let out = format!("{}{bracket}\n", self.key(name));
        self.open.push(bracket);
        self.comma = "";
        out
    }

    fn end(&mut self) -> String {
        let it = if self.open.pop() == Some('[') { ']' } else { '}' };
        self.comma = ",\n";
        format!("\n{}{it}", "  ".repeat(self.open.len()))
    }

    fn end_until(&mut self, depth: usize) -> String {
        let mut out = String::new();
        while self.open.len() > depth {
            out.push_str(&self.end());
        }
        out
    }

    /// A list on one line.
    fn list(&mut self, name: &str, all: &[String], between: &str) -> String {
        let mut out = self.start(name, '[');
        out.push_str(&"  ".repeat(self.open.len()));
        out.push_str(&all.join(between));
        out.push_str(&self.end());
        out
    }
}

fn quoted(text: &str) -> String {
    let mut out = "\"".to_string();
    for it in text.chars() {
        match it {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '"' | '\\' => {
                out.push('\\');
                out.push(it);
            }
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            _ => out.push(it),
        }
    }
    out.push('"');
    out
}

fn texts(costs: &[i64]) -> Vec<String> {
    costs.iter().map(|it| it.to_string()).collect()
}

pub fn joined(costs: &[i64]) -> String {
    texts(costs).join(" ")
}

/// The end of a long file name.
fn short(name: &str) -> String {
    let all: Vec<char> = name.chars().collect();
    if all.len() < 40 { name.to_string() } else { format!("...{}", all[all.len() - 38..].iter().collect::<String>()) }
}

impl Printer {
    pub fn new() -> Printer {
        Printer {
            format: Format::Plain,
            variables: None,
            verbosity: 1,
            models: Amount::All,
            costs: Amount::All,
            calls: Amount::None,
            is_quiet_set: false,
            between: " ".to_string(),
            around: (String::new(), String::new()),
            has_limit: false,
            now: 0.0,
            json: Json { comma: "", open: Vec::new() },
            waiting: None,
            call_count: 0,
            model_count: 0,
            models_here: 0,
            started: 0.0,
            optimal: 0,
            is_optimizing: false,
            is_two_step: false,
            last_costs: None,
            consequences: None,
            outcome: Outcome::default(),
            effort: Effort::default(),
            helped: 0.0,
            solving: 0.0,
            first: None,
        }
    }

    /// Takes note of how much work the last search was.
    pub fn worked(&mut self, effort: Effort) {
        self.helped += effort.helped;
        self.effort = effort;
    }

    /// `-q`, which may have up to three numbers. It gives `false` if these aren't.
    pub fn quiet(&mut self, text: &str) -> bool {
        let all: Option<Vec<Amount>> = text.split(',').map(amount).collect();
        let Some(all) = all.filter(|it| it.len() <= 3) else { return false };
        self.models = all[0];
        self.costs = *all.get(1).unwrap_or(&all[0]);
        self.calls = *all.get(2).unwrap_or(&Amount::None);
        self.is_quiet_set = true;
        true
    }

    /// `--outf`.
    pub fn set_format(&mut self, text: &str) -> bool {
        let Some(number) = crate::shapes::natural(text) else { return false };
        self.format = match number {
            1 => Format::Competition,
            2 => Format::Json,
            3 => Format::Silent,
            _ => Format::Plain,
        };
        true
    }

    /// `--out-atomf`, with `%s` or `%0` for the atom. `%d` is for variables, which have no names, so that it changes
    /// nothing for atoms.
    pub fn set_atoms(&mut self, text: &str) -> Result<(), String> {
        let wrong = |why: &str| Err(format!("cat_atom: Invalid format string - {why}"));
        let mut parts = vec![String::new()];
        let mut kind = None;
        let mut chars = text.chars();
        while let Some(it) = chars.next() {
            if it == '\n' {
                return wrong("new line not allowed");
            }
            let next = if it == '%' { chars.next() } else { Some('%') };
            match next {
                None => return wrong("missing format specifier"),
                Some('%') => parts.last_mut().unwrap().push(it),
                Some(_) if kind.is_some() => return wrong("too many arguments"),
                Some(next @ ('s' | 'd' | '0')) => {
                    kind = Some(next);
                    parts.push(String::new());
                }
                Some(_) => return wrong("invalid format specifier"),
            }
        }
        if matches!(kind, None | Some('d')) {
            return if text.starts_with('-') { Ok(()) } else { wrong("must start with '-'") };
        }
        self.around = (parts[0].clone(), parts[1].clone());
        Ok(())
    }

    fn is_json(&self) -> bool {
        self.format == Format::Json
    }

    /// What comes before lines that say nothing about answers.
    fn aside(&self) -> &'static str {
        if self.style().is_some() {
            "c "
        } else if self.is_competition() {
            "% "
        } else {
            ""
        }
    }

    fn is_competition(&self) -> bool {
        self.format == Format::Competition && self.variables.is_none()
    }

    /// How variables are written, unless this is JSON.
    fn style(&self) -> Option<Style> {
        if self.is_json() { None } else { self.variables.map(|it| it.style) }
    }

    /// Each variable with its number, and `-` before it if it is false. Of consequences, only those that are true.
    fn values(&self, atoms: &[String], variables: Variables, before: &str, is_found: bool) -> Vec<String> {
        let mut is_true = vec![false; variables.count + 1];
        for it in atoms.iter().filter_map(|it| it.strip_prefix('x').and_then(|it| it.parse::<usize>().ok())) {
            if let Some(it) = is_true.get_mut(it) {
                *it = true;
            }
        }
        let all = (1..=variables.count).filter(|it| !is_found || is_true[*it]);
        all.map(|it| format!("{}{before}{it}", if is_true[it] { "" } else { "-" })).collect()
    }

    /// The values on lines that aren't much longer than 70 characters.
    fn plain_values(&self, all: &[String], style: Style) -> String {
        // Each on a line of its own starts as the first one does.
        let more = if self.between == "\n" { "v " } else { "" };
        let mut out = "v ".to_string();
        let mut length = 0;
        for (i, it) in all.iter().enumerate() {
            if i > 0 && (length < 70 || self.between != " ") {
                out.push_str(&self.between);
                out.push_str(more);
                length += 1;
            } else if i > 0 {
                out.push_str("\nv ");
                length = 0;
            }
            out.push_str(it);
            length += it.len();
        }
        if style == Style::Clauses {
            out.push_str(&format!("{}{more}0", self.between));
        }
        out + "\n"
    }

    fn comment(&self, text: &str) -> String {
        if self.verbosity == 0 { String::new() } else { format!("{}{text}\n", self.aside()) }
    }

    fn row(&self) -> String {
        if self.calls == Amount::None { String::new() } else { self.comment(ROW) }
    }

    /// What comes before all else.
    pub fn head(&mut self, solver: &str, files: &[String]) -> String {
        if !self.is_quiet_set {
            if self.is_competition() || self.style() == Some(Style::Sums) {
                self.models = Amount::Last;
            }
            if self.is_competition() {
                self.costs = Amount::Last;
            }
        }
        let files: Vec<String> = if files.is_empty() { vec!["stdin".to_string()] } else { files.to_vec() };
        if self.is_json() {
            let mut out = self.json.start("", '{');
            out.push_str(&self.json.value("Solver", &quoted(solver)));
            let files: Vec<String> = files.iter().map(|it| quoted(it)).collect();
            out.push_str(&self.json.list("Input", &files, ","));
            out.push_str(&self.json.start("Call", '['));
            return out;
        }
        let more = if files.len() > 1 { " ..." } else { "" };
        self.comment(solver) + &self.comment(&format!("Reading from {}{more}", short(&files[0])))
    }

    pub fn begin(&mut self, mode: OptMode) -> String {
        self.call_count += 1;
        self.waiting = None;
        self.is_optimizing = false;
        self.is_two_step = mode == OptMode::OptN;
        self.last_costs = None;
        self.consequences = None;
        self.optimal = 0;
        self.models_here = 0;
        self.started = self.now;
        if self.is_json() {
            let mut out = self.json.end_until(2);
            out.push_str(&self.json.start("", '{'));
            out.push_str(&self.json.time("Start", self.now));
            return out;
        }
        self.row() + &self.comment("Solving...")
    }

    /// Whether any model will be written, and not just how many there are.
    pub fn has_models(&self) -> bool {
        self.models != Amount::None
    }

    /// `atoms` has all that is shown of the model, unless models aren't written.
    pub fn model(&mut self, model: &Model, atoms: &[String]) -> String {
        self.model_count += 1;
        self.models_here += 1;
        self.optimal += model.is_proven as usize;
        self.is_optimizing = self.is_optimizing || !model.costs.is_empty();
        let mut found = None;
        if let Some(all) = &model.known {
            let count = all.iter().filter(|it| it.1).count();
            let open = if model.mode == Mode::Brave { all.len() - count } else { 0 };
            found = Some((count, open));
            self.consequences = Some((model.mode, count, open));
        }
        if !model.costs.is_empty() {
            self.last_costs = Some(model.costs.clone());
        }
        let all = self.written(model, atoms, found, self.models == Amount::All, self.costs == Amount::All);
        let now = self.opened(all);
        if self.models != Amount::Last && self.costs != Amount::Last {
            return now;
        }
        let last = self.written(model, atoms, found, self.models != Amount::None, self.costs != Amount::None);
        // Of several optimal models, only the last one that was found is `the` last.
        if self.is_two_step && model.is_proven {
            self.waiting = None;
            return now + &self.opened(last);
        }
        self.waiting = Some(last);
        now
    }

    fn written(&mut self, model: &Model, atoms: &[String], found: Option<(usize, usize)>, has_model: bool, has_costs: bool) -> String {
        if !has_model && !(has_costs && (found.is_some() || !model.costs.is_empty())) {
            String::new()
        } else if self.is_json() {
            self.json_model(model, atoms, found, has_model, has_costs)
        } else {
            self.plain_model(model, atoms, found, has_model, has_costs)
        }
    }

    /// The text of a model, in the list of models if this is JSON.
    fn opened(&mut self, model: String) -> String {
        if !self.is_json() || model.is_empty() {
            return model;
        }
        let mut out = String::new();
        if self.json.open.len() == 3 {
            out.push_str(&self.json.start("Witnesses", '['));
        }
        out.push_str(std::mem::replace(&mut self.json.comma, ",\n"));
        out + &model
    }

    fn json_model(&mut self, model: &Model, atoms: &[String], found: Option<(usize, usize)>, has_model: bool, has_costs: bool) -> String {
        let mut it = Json { comma: "", open: vec!['{', '[', '{', '['] };
        let mut out = it.start("", '{');
        out.push_str(&it.time("Time", self.now));
        if has_model {
            let all: Vec<String> = match self.variables {
                Some(variables) => self.values(atoms, variables, "", found.is_some()),
                None => atoms.iter().map(|it| quoted(it)).collect(),
            };
            out.push_str(&it.list("Value", &all, ", "));
        }
        if let (Some(found), true) = (found, has_costs) {
            out.push_str(&known(&mut it, found));
        }
        if has_costs && !model.costs.is_empty() {
            out.push_str(&it.list("Costs", &texts(&model.costs), ", "));
        }
        out + &it.end()
    }

    fn plain_model(&mut self, model: &Model, atoms: &[String], found: Option<(usize, usize)>, has_model: bool, has_costs: bool) -> String {
        let is_competition = self.is_competition();
        let number = if model.is_proven { self.optimal } else { model.number };
        let mut out = self.comment(&format!("Answer: {number} (Time: {:.3}s)", self.now));
        if let (true, Some(variables)) = (has_model, self.variables) {
            let before = if variables.style == Style::Sums { "x" } else { "" };
            out.push_str(&self.plain_values(&self.values(atoms, variables, before, found.is_some()), variables.style));
        } else if has_model {
            if is_competition {
                out.push_str("ANSWER\n");
            }
            let (before, after) = &self.around;
            let after = if is_competition && after.is_empty() { "." } else { after.as_str() };
            for (i, it) in atoms.iter().enumerate() {
                if i > 0 {
                    out.push_str(&self.between);
                }
                out.push_str(before);
                out.push_str(it);
                if it != HOLE {
                    out.push_str(after);
                }
            }
            out.push('\n');
        }
        if let (Some((count, open)), true) = (found, has_costs) {
            out.push_str(&format!("{}Consequences: [{count};{}]\n", self.aside(), count + open));
        }
        if has_costs && !model.costs.is_empty() {
            out.push_str(&format!("{}{}\n", match self.style() {
                Some(_) => "o ",
                None if is_competition => "COST ",
                None => "Optimization: ",
            }, texts(&model.costs).join(&self.between)));
        }
        out
    }

    pub fn end(&mut self, outcome: Outcome) -> String {
        self.outcome = outcome;
        let waiting = self.waiting.take().unwrap_or_default();
        let model = self.opened(waiting);
        if self.is_json() {
            let mut out = model + &self.json.end_until(3);
            if self.calls == Amount::All {
                out.push_str(&self.json_summary(false, self.now - self.started));
            }
            out.push_str(&self.json.time("Stop", self.now));
            return out;
        }
        let mut out = self.row() + &model;
        if self.calls == Amount::All {
            out.push_str(&self.plain_summary(false, self.now - self.started));
        }
        out
    }

    /// What comes after all solve calls. Without any, `is_solved` is false.
    pub fn summary(&mut self, is_solved: bool, total: f64, has_stats: bool) -> String {
        if !is_solved {
            // An interruption may come before the first call.
            self.outcome = Outcome { is_interrupted: self.outcome.is_interrupted, ..Outcome::default() };
        }
        self.now = total;
        let it = &self.effort;
        let effort = [("Choices", it.choices), ("Conflicts", it.conflicts), ("Restarts", it.restarts), ("Variables", it.variables)];
        if self.is_json() {
            let mut out = String::new();
            if !is_solved {
                out.push_str(&self.json.start("", '{'));
                out.push_str(&self.json.time("Start", 0.0));
                out.push_str(&self.json.time("Stop", total));
            }
            if self.calls == Amount::Last && is_solved {
                out.push_str(&self.json_summary(false, total - self.started));
            }
            out.push_str(&self.json.end_until(1));
            out.push_str(&self.json_summary(true, total));
            if has_stats {
                out.push_str(&self.json.start("Stats", '{'));
                out.push_str(&self.json.start("Core", '{'));
                for (name, it) in effort {
                    out.push_str(&self.json.value(name, &it.to_string()));
                }
                out.push_str(&self.json.end_until(1));
            }
            return out + &self.json.end_until(0) + "\n";
        }
        let mut out = String::new();
        if self.calls == Amount::Last && is_solved {
            out.push_str(&self.plain_summary(false, total - self.started));
        }
        if self.calls != Amount::None {
            out.push_str(&self.comment(LAST_ROW));
        }
        out.push_str(&self.plain_summary(true, total));
        if has_stats {
            out.push_str(&format!("{}\n", self.aside()));
            for (name, it) in effort {
                out.push_str(&self.line(name, &it.to_string()));
            }
        }
        out
    }

    fn line(&self, name: &str, text: &str) -> String {
        let aside = self.aside();
        if aside.is_empty() { format!("{name:<13}: {text}\n") } else { format!("{aside}{name:<15}: {text}\n") }
    }

    fn is_optimum(&self) -> bool {
        self.outcome.is_sat && self.has_least() && self.is_optimizing
    }

    /// Whether what this last found costs is known to be the least.
    fn has_least(&self) -> bool {
        self.outcome.is_exhausted || self.is_two_step && self.optimal > 0
    }

    fn plain_summary(&self, is_final: bool, total: f64) -> String {
        let it = &self.outcome;
        let is_competition = self.is_competition();
        let mut out = if self.style().is_some() { "s ".to_string() } else { String::new() };
        out.push_str(match (it.is_sat, it.is_exhausted) {
            (true, _) if self.is_optimum() => if is_competition { "OPTIMUM\n" } else { "OPTIMUM FOUND\n" },
            (true, _) => if is_competition { "" } else { "SATISFIABLE\n" },
            (false, true) => if is_competition { "INCONSISTENT\n" } else { "UNSATISFIABLE\n" },
            _ => "UNKNOWN\n",
        });
        if self.verbosity == 0 {
            return out;
        }
        let more = if it.is_exhausted { "" } else { "+" };
        out.push_str(&format!("{}\n", self.aside()));
        if it.is_interrupted {
            out.push_str(&self.line(if self.has_limit { "TIME LIMIT" } else { "INTERRUPTED" }, "1"));
        }
        out.push_str(&self.line("Models", &format!("{}{more}", if is_final { self.model_count } else { self.models_here })));
        let word = if it.is_exhausted { "yes" } else { "unknown" };
        if let Some((mode, _, _)) = &self.consequences {
            out.push_str(&self.line(if *mode == Mode::Brave { "  Brave" } else { "  Cautious" }, word));
        }
        if let Some(costs) = &self.last_costs {
            out.push_str(&self.line("  Optimum", if self.has_least() { "yes" } else { "unknown" }));
            if self.optimal > 1 {
                out.push_str(&self.line("  Optimal", &self.optimal.to_string()));
            }
            out.push_str(&self.line("Optimization", &joined(costs)));
        }
        if let Some((_, count, _)) = &self.consequences {
            out.push_str(&self.line("Consequences", &format!("{count}{more}")));
        }
        if is_final {
            out.push_str(&self.line("Calls", &self.call_count.max(1).to_string()));
        }
        out.push_str(&self.line("Time", &format!("{total:.3}s (Solving: {:.2}s 1st Model: {:.2}s Unsat: 0.00s)", self.solving, self.first.unwrap_or(0.0))));
        out.push_str(&self.line("CPU Time", &format!("{:.3}s", total + self.helped)));
        if self.effort.threads > 1 {
            out.push_str(&self.line("Threads", &format!("{:<8} (Winner: {})", self.effort.threads, self.effort.winner)));
        }
        out
    }

    fn json_summary(&mut self, is_final: bool, total: f64) -> String {
        let it = self.outcome;
        let result = match (it.is_sat, it.is_exhausted) {
            (true, _) if self.is_optimum() => "OPTIMUM FOUND",
            (true, _) => "SATISFIABLE",
            (false, true) => "UNSATISFIABLE",
            _ => "UNKNOWN",
        };
        let has_least = self.has_least();
        let json = &mut self.json;
        let mut out = json.value("Result", &quoted(result));
        if self.verbosity == 0 {
            return out;
        }
        if it.is_interrupted {
            out.push_str(&json.value(if self.has_limit { "TIME LIMIT" } else { "INTERRUPTED" }, "1"));
        }
        out.push_str(&json.start("Models", '{'));
        out.push_str(&json.value("Number", &if is_final { self.model_count } else { self.models_here }.to_string()));
        out.push_str(&json.value("More", if it.is_exhausted { "\"no\"" } else { "\"yes\"" }));
        if let Some((mode, count, open)) = &self.consequences {
            let word = if it.is_exhausted { "\"yes\"" } else { "\"unknown\"" };
            out.push_str(&json.value(if *mode == Mode::Brave { "Brave" } else { "Cautious" }, word));
            out.push_str(&known(json, (*count, *open)));
        }
        if let Some(costs) = &self.last_costs {
            out.push_str(&json.value("Optimum", if has_least { "\"yes\"" } else { "\"unknown\"" }));
            out.push_str(&json.value("Optimal", &self.optimal.max(has_least as usize).to_string()));
            out.push_str(&json.list("Costs", &texts(costs), ", "));
        }
        out.push_str(&json.end());
        if is_final {
            out.push_str(&json.value("Calls", &self.call_count.max(1).to_string()));
        }
        out.push_str(&json.start("Time", '{'));
        for (name, it) in [("Total", total), ("Solve", self.solving), ("Model", self.first.unwrap_or(0.0)), ("Unsat", 0.0), ("CPU", total + self.helped)] {
            out.push_str(&json.time(name, it));
        }
        out.push_str(&json.end());
        if self.effort.threads > 1 {
            out.push_str(&json.value("Threads", &self.effort.threads.to_string()));
            out.push_str(&json.value("Winner", &self.effort.winner.to_string()));
        }
        out
    }

    /// Clingo's exit code.
    pub fn code(&self) -> i32 {
        let it = &self.outcome;
        (it.is_interrupted as i32) + if it.is_sat { 10 } else { 0 } + if it.is_exhausted { 20 } else { 0 }
    }
}

/// Stands for a model's atoms where an application prints them itself.
pub const HOLE: &str = "\u{0}";

fn known(json: &mut Json, (count, open): (usize, usize)) -> String {
    let mut out = json.start("Consequences", '{');
    out.push_str(&json.value("True", &count.to_string()));
    out.push_str(&json.value("Open", &open.to_string()));
    out + &json.end()
}
