//! A program that is read, grounded in steps and solved as often as wanted, for `clingo` and for the library with
//! clingo's interface. Every answer passes the proved check before anyone sees it.

pub mod aspif;
pub mod backend;
pub mod config;
pub mod formats;
pub mod lemmas;
pub mod loader;
pub mod options;
mod prepare;
pub mod printer;
mod shapes;
mod smodels;
mod solving;
mod written;

pub use config::Config;
use grounder::{External, Grounder, Topic};
pub use loader::Loader;
use lemmas::Asked;
use search::{Hint, Lit, Modifier};
use std::collections::HashMap;
use text::Program;

pub use search::{Crew, Job, Mode};
pub use solving::{Model, OptMode, Outcome, Request, Solving};
pub use prepare::Prepared;

/// What a directive's body comes to, as one literal.
type Edge = (u32, u32, Lit);

pub struct Control {
    pub program: Program,
    pub grounder: Grounder,
    pub loader: Loader,
    pub config: Config,
    edges: Vec<Edge>,
    /// How many of the grounder's directives were looked at for `edges`.
    seen: usize,
    /// Atoms that rules added by hand mark as shown, and terms with their conditions, given as literals.
    pub outputs: Vec<(String, Option<u32>, Vec<Lit>)>,
    pub projected: Option<Vec<usize>>,
    /// How many directives and outputs `name_terms` has looked at, and the atoms that it has made.
    named_terms: (usize, usize),
    term_atoms: HashMap<String, usize>,
    /// Atoms that a rule without a body gives, as far as `name_terms` has looked.
    certain: std::collections::HashSet<usize>,
    pub hints: Vec<Hint>,
    pub assumed: Vec<Lit>,
    /// Edges that are added by hand, between numbers.
    pub links: Vec<(i64, i64, Vec<Lit>)>,
    linked: usize,
    /// Whether the program was read whole, so that its special `main` may run.
    pub is_incremental: bool,
    /// A program in the intermediate format was read.
    has_aspif: bool,
    /// Directives before this one don't project any more.
    seen_projections: usize,
    /// For each theory element, a literal for its condition, once someone has asked.
    element_lits: HashMap<u32, Lit>,
    /// An atom that is always true.
    always: Option<usize>,
    /// Whether to prepare for a proof.
    pub is_proving: bool,
    /// Whether external atoms are prepared as if each could have either value.
    is_open: bool,
    /// What the options say about lemmas.
    pub asked: Asked,
    progress: lemmas::Progress,
    /// Which atoms the numbers of a program in the intermediate format are.
    reader: aspif::Reader,
}

/// What clingo says when `ignores_costs`.
pub const IGNORED: &str = "opt-mode=enum: No bound given, optimize statement ignored.";

impl Control {
    pub fn new() -> Control {
        Control {
            program: Program::default(),
            grounder: Grounder::new(),
            loader: Loader::new(),
            config: Config::new(),
            edges: Vec::new(),
            seen: 0,
            outputs: Vec::new(),
            projected: None,
            hints: Vec::new(),
            assumed: Vec::new(),
            links: Vec::new(),
            linked: 0,
            is_incremental: false,
            has_aspif: false,
            seen_projections: 0,
            named_terms: (0, 0),
            term_atoms: HashMap::new(),
            certain: Default::default(),
            element_lits: HashMap::new(),
            always: None,
            is_proving: false,
            is_open: false,
            asked: Asked::default(),
            progress: Default::default(),
            reader: Default::default(),
        }
    }

    /// Reads a file and all that it includes. `-` is the standard input.
    pub fn load(&mut self, file: &str) -> Result<(), String> {
        self.loader.load(file, None, 0, 0, &mut self.program)?;
        self.include()
    }

    /// Takes up what the files that were just read left: programs in the intermediate format, and what is built in.
    fn include(&mut self) -> Result<(), String> {
        for (name, source) in std::mem::take(&mut self.loader.ground) {
            self.read_aspif(&source, &name)?;
        }
        for it in std::mem::take(&mut self.program.includes) {
            if it.name != "incmode" {
                return Err(format!("{}: error: file could not be opened:\n  <{}>", it.place.text(), it.name));
            }
            if self.is_incremental {
                self.loader.again.push(format!("{}: warning: already included file:\n  <incmode>\n", it.place.text()));
            }
            self.start_incremental()?;
        }
        Ok(())
    }

    /// Reads a part of a program from this text.
    pub fn add(&mut self, name: &str, parameters: &[String], source: &str) -> Result<(), String> {
        let part = text::Block { name: name.to_string(), parameters: parameters.to_vec() };
        if is_aspif_header(source) {
            return self.read_aspif(source, "<block>");
        }
        self.program.file = "<block>".to_string();
        let part = text::place_of(part, &mut self.program);
        self.loader.parse(source, part, part, &mut self.program)?;
        self.include()
    }

    /// Reads a statement that was made for something at this place.
    pub fn add_placed(&mut self, name: &str, parameters: &[String], source: &str, place: text::Place) -> Result<(), String> {
        let part = text::Block { name: name.to_string(), parameters: parameters.to_vec() };
        text::parse_placed(source, part, place, &mut self.program)
    }

    fn start_incremental(&mut self) -> Result<(), String> {
        if self.is_incremental {
            return Ok(());
        }
        self.is_incremental = true;
        self.add("check", &["t".to_string()], "#external query(t).")
    }

    /// Whether answers cost something, but the way to look for them ignores that.
    pub fn ignores_costs(&self) -> bool {
        matches!(self.config.opt_mode(), Ok((OptMode::Enum, bound)) if bound.is_empty()) && !self.grounder.costs().is_empty()
    }

    /// Messages for the user that came up since the last call, each with clingo's code for its kind.
    pub fn notes(&mut self) -> Vec<(i32, String)> {
        let again = std::mem::take(&mut self.loader.again);
        let mut out: Vec<(i32, String)> = again.into_iter().map(|it| (grounder::values::FILE_INCLUDED, it)).collect();
        out.append(&mut self.grounder.values.notes);
        out
    }

    /// The value of a constant of the program, if it has one.
    pub fn constant(&mut self, name: &str) -> Result<Option<u32>, String> {
        grounder::constant(&self.program, name, &mut self.grounder.values)
    }

    pub fn ground(&mut self, parts: &[(String, Vec<u32>)]) -> Result<(), String> {
        self.grounder.step(&self.program, parts)
    }

    /// The value of a term that is written as text.
    pub fn term(&mut self, text: &str) -> Result<u32, String> {
        let term = text::parse_term(text)?;
        grounder::value(&term, &mut self.grounder.values)
    }

    /// Whether a program in the intermediate format was read.
    pub fn has_aspif(&self) -> bool {
        self.has_aspif
    }

    /// Earlier costs don't count any more.
    pub fn remove_minimize(&mut self) {
        self.grounder.forget_costs();
    }

    /// Nothing is projected to any more.
    pub fn clear_projection(&mut self) {
        self.projected = Some(Vec::new());
        self.program.projected = None;
        self.seen_projections = self.grounder.directives.len();
    }

    /// A literal for the condition of a theory's element. Its number is that of an atom, as others see it.
    pub fn element_literal(&mut self, id: u32) -> i32 {
        if let Some(it) = self.element_lits.get(&id) {
            return backend::outer(*it);
        }
        let when = self.grounder.theory.elements[id as usize].condition.clone();
        let lit = match self.conjunction(&when) {
            Some(it) => it,
            None => 2 * self.always(),
        };
        self.element_lits.insert(id, lit);
        backend::outer(lit)
    }

    /// Whether `#show` lets this atom through.
    pub fn is_shown(&self, name: &str, arity: usize) -> bool {
        !name.starts_with('#')
            && match &self.program.shown {
                Some(all) => all.iter().any(|it| it.0 == name && it.1 == arity),
                None => true,
            }
    }

    /// Whether what is shown as this text on these conditions belongs to what is shown of the model.
    pub fn has_term(&self, model: &Model, text: &str, lits: &[Lit]) -> bool {
        match (&model.known, self.term_atoms.get(text), lits) {
            (Some(all), Some(atom), _) if all.iter().any(|it| it.0 == *atom) => model.has(*atom),
            // With `#project`, only what stands for one of its atoms can be a consequence.
            (Some(_), _, [lit]) => *lit % 2 == 0 && (model.has(*lit / 2) || self.certain.contains(&(*lit / 2))),
            (Some(_), _, [_, ..]) => false,
            _ => lits.iter().all(|it| model.holds(*it)),
        }
    }

    /// The terms that `#show t : body.` and the like add to this model.
    pub fn shown_terms(&self, model: &Model) -> Vec<u32> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for it in self.grounder.directives.iter() {
            if it.topic != Topic::Show || seen.contains(&it.terms[0]) {
                continue;
            }
            if self.has_term(model, &self.text_of(it.terms[0]), &literals(&it.pos, &it.neg)) {
                seen.insert(it.terms[0]);
                out.push(it.terms[0]);
            }
        }
        out
    }

    /// All that is shown of a model, each as text.
    pub fn shown(&self, prepared: &Prepared, model: &Model) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for atom in 0..prepared.count {
            if prepared.shown[atom] && model.has(atom) {
                out.push(self.grounder.name_of(atom));
            }
        }
        for it in self.shown_terms(model) {
            let mut text = String::new();
            self.grounder.values.show(it, &mut text);
            out.push(text);
        }
        let mut seen = std::collections::HashSet::new();
        for (text, _, lits) in self.outputs.iter() {
            // One text may stand for several conditions, and is a consequence only once.
            if self.has_term(model, text, lits) && (model.known.is_none() || seen.insert(text)) {
                out.push(text.clone());
            }
        }
        out
    }
}

/// Whether this text can be read.
pub fn check(source: &str) -> Result<(), String> {
    text::parse(source, &mut text::Program { file: "<block>".to_string(), ..Default::default() })
}

/// Whether `source` starts with an ASPIF header (`asp <digits> ...`) rather than an ASP predicate named `asp`.
pub fn is_aspif_header(source: &str) -> bool {
    source
        .strip_prefix("asp ")
        .is_some_and(|rest| rest.trim_start_matches(' ').starts_with(|c: char| c.is_ascii_digit()))
}

/// Runs a program that includes `<incmode>`: `base` and `check(0)`, then `step(t)` and `check(t)` for each `t` from 1.
/// The constants `imin`, `imax` and `istop` say when it ends. `query(t)` holds only in the last step.
pub fn incremental<T>(it: &mut T, control: impl Fn(&mut T) -> &mut Control, mut solve: impl FnMut(&mut T) -> Result<Outcome, String>) -> Result<(), String> {
    use grounder::values::Value;
    let number = |it: &mut T, name: &str| -> Result<Option<i64>, String> {
        let control = control(it);
        let value = control.constant(name)?;
        Ok(value.and_then(|value| if let Value::Num(it) = control.grounder.values.get(value) { Some(it) } else { None }))
    };
    let (least, most) = (number(it, "imin")?.unwrap_or(0), number(it, "imax")?);
    let mut goal = "SAT".to_string();
    if let Some(value) = control(it).constant("istop")? {
        goal.clear();
        control(it).grounder.values.show(value, &mut goal);
    }
    let mut step = 0;
    let mut last = Outcome::default();
    loop {
        if step > 0 && last.is_interrupted {
            return Ok(());
        }
        let is_reached = match goal.trim_matches('"') {
            "SAT" => last.is_sat,
            "UNSAT" => !last.is_sat && last.is_exhausted,
            "UNKNOWN" => !last.is_sat && !last.is_exhausted,
            _ => false,
        };
        if most.is_some_and(|it| step >= it) || step > 0 && step >= least && is_reached {
            return Ok(());
        }
        let control = control(it);
        let now = control.grounder.values.add(Value::Num(step));
        let first = if step == 0 { ("base".to_string(), Vec::new()) } else { ("step".to_string(), vec![now]) };
        if step > 0 {
            let query = control.term(&format!("query({})", step - 1))?;
            if let Some(atom) = control.grounder.find(query) {
                control.grounder.assign(atom, External::Released);
            }
        }
        control.ground(&[first, ("check".to_string(), vec![now])])?;
        let query = control.term(&format!("query({step})"))?;
        if let Some(atom) = control.grounder.find(query) {
            control.grounder.assign(atom, External::True);
        }
        last = solve(it)?;
        step += 1;
    }
}

pub fn literals(pos: &[usize], neg: &[usize]) -> Vec<Lit> {
    pos.iter().map(|it| 2 * *it).chain(neg.iter().map(|it| 2 * *it + 1)).collect()
}

pub fn modifier(name: &str) -> Option<Modifier> {
    Some(match name {
        "level" => Modifier::Level,
        "sign" => Modifier::Sign,
        "factor" => Modifier::Factor,
        "init" => Modifier::Init,
        "true" => Modifier::True,
        "false" => Modifier::False,
        _ => return None,
    })
}

/// `name=term` of the option `-c`. Without a term, it is 1.
pub fn definition(text: &str) -> Result<text::Constant, String> {
    let mut program = Program::default();
    program.file = format!("<{text}>");
    let whole = if text.contains('=') { format!("#const {text}.") } else { format!("#const {text}=1.") };
    text::parse(&whole, &mut program)?;
    if program.constants.len() != 1
        || !program.rules.is_empty()
        || !program.includes.is_empty()
        || !program.theories.is_empty()
        || !program.scripts.is_empty()
        || !program.defined.is_empty()
        || program.shown.is_some()
        || program.projected.is_some()
    {
        return Err(format!("`{text}` isn't a definition"));
    }
    let it = program.constants.pop().ok_or_else(|| format!("`{text}` isn't a definition"))?;
    Ok(text::Constant { is_default: false, ..it })
}
