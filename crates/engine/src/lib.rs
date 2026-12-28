//! A program that is read, grounded in steps and solved as often as wanted, for `clingo` and for the library with
//! clingo's interface. Every answer passes the proved check before anyone sees it.

pub mod aspif;
pub mod backend;
pub mod config;
pub mod formats;
pub mod lemmas;
pub mod loader;
pub mod options;
pub mod printer;
mod shapes;
mod smodels;
mod written;

pub use config::Config;
use grounder::{External, Grounder, Hidden, Topic};
pub use loader::Loader;
use lemmas::Asked;
use search::{Hint, Lit, Modifier, Names, Parts, Search, Setup};
use stable::{Choice, Head, Rule};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use text::{Program, Term};

pub use search::{Crew, Job, Mode};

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

/// A ground program in the form that the search takes.
pub struct Prepared {
    pub rules: Rc<Vec<Rule>>,
    pub eithers: Vec<minimal::Either>,
    /// How many atoms there are.
    pub count: usize,
    /// These and the texts of sums are only there if a proof is wanted.
    atoms: Vec<String>,
    pub is_named: Vec<bool>,
    hidden: search::Kinds,
    sums: Vec<String>,
    wishes: Vec<bool>,
    weights: Vec<Vec<(i64, usize, bool)>>,
    recursive: Vec<bool>,
    parts: Vec<Parts>,
    extra: usize,
    costs: Vec<(usize, i64, i64)>,
    /// Which atoms `#show` lets through.
    pub shown: Vec<bool>,
    edges: Vec<(usize, usize, Lit)>,
    hints: Vec<Hint>,
    projected: Option<Vec<usize>>,
    assumed: Vec<Lit>,
    /// The atoms that stand for what `#show t : body.` shows.
    terms: Vec<usize>,
}

impl Prepared {
    pub fn names(&self) -> Names<'_> {
        Names {
            atoms: &self.atoms,
            is_named: &self.is_named,
            hidden: &self.hidden,
            sums: &self.sums,
            wishes: &self.wishes,
            weights: &self.weights,
            recursive: &self.recursive,
            parts: &self.parts,
            extra: self.extra,
            costs: &self.costs,
        }
    }

    /// The literal that is always true.
    pub fn yes(&self) -> Lit {
        2 * self.count
    }

    /// The atoms that say what is shown of an answer.
    fn seen(&self) -> Vec<usize> {
        let mut out: Vec<usize> = (0..self.count).filter(|it| self.shown[*it]).collect();
        out.extend_from_slice(&self.terms);
        out
    }
}

/// What clingo says when `ignores_costs`.
pub const IGNORED: &str = "opt-mode=enum: No bound given, optimize statement ignored.";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OptMode {
    Opt,
    Enum,
    OptN,
    Ignore,
}

/// An answer that was checked.
pub struct Model {
    /// It is the first, the second and so on.
    pub number: usize,
    pub truth: Vec<bool>,
    /// By priority, with the highest one first.
    pub costs: Vec<i64>,
    pub priorities: Vec<i64>,
    pub is_proven: bool,
    pub mode: Mode,
    /// For `Mode::Brave` and `Mode::Cautious`, each atom that may be a consequence, and whether it is one so far.
    pub known: Option<Vec<(usize, bool)>>,
}

impl Model {
    /// Whether an atom is in what is shown: the answer, or the consequences so far.
    pub fn has(&self, atom: usize) -> bool {
        match &self.known {
            Some(all) => all.iter().any(|it| it.0 == atom && it.1),
            None => self.truth.get(atom).copied().unwrap_or(false),
        }
    }

    pub fn holds(&self, lit: Lit) -> bool {
        match self.truth.get(lit / 2) {
            Some(it) => *it == (lit % 2 == 0),
            // The variable after all atoms is always true, and what doesn't exist never is.
            None => (lit / 2 == self.truth.len()) == (lit % 2 == 0),
        }
    }
}

/// How a solve call ended.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub is_sat: bool,
    pub is_exhausted: bool,
    pub is_interrupted: bool,
}

pub struct Solving<'a> {
    prepared: &'a Prepared,
    pub search: Search<'a>,
    limit: usize,
    is_alone: bool,
    is_two_step: bool,
    is_second: bool,
    mode: Mode,
    project: Option<Vec<usize>>,
    /// All models that were found.
    pub count: usize,
    /// Those of the second step.
    pub optimal: usize,
    pub best: Option<Vec<i64>>,
    /// This looks for nothing better than an answer that costs at most this.
    enough: Option<Vec<i64>>,
    pub outcome: Outcome,
    pub has_costs: bool,
    /// What clingo warns of here, since answers may not be what one expects of them.
    pub doubts: Vec<&'static str>,
}

/// What a solve call needs besides the program.
#[derive(Default)]
pub struct Request {
    pub assumptions: Vec<Lit>,
    pub helpers: Vec<Box<dyn search::Helper>>,
    pub stop: Option<Arc<AtomicBool>>,
    /// Where the search may get threads from.
    pub crew: Option<Arc<dyn search::Crew>>,
    pub is_proving: bool,
    /// Clauses that aren't in the program, and weight constraints.
    pub clauses: Vec<Vec<Lit>>,
    pub linear: Vec<search::Linear>,
    /// So many variables come after the atoms and the one that is always true, for these.
    pub extra: usize,
    /// Whether to find out what holds in all answers.
    pub is_settling: bool,
    /// Where to tell what was learned.
    pub lemmas: Option<Arc<dyn search::Sink>>,
    /// Whether no other call comes after this one. Only then does clingo look whether the last answer that was asked for
    /// was the last one there is.
    pub is_alone: bool,
}

impl<'a> Solving<'a> {
    pub fn new(prepared: &'a Prepared, names: &'a Names<'a>, config: &Config, request: Request) -> Result<Solving<'a>, String> {
        let choice = config.opt_mode()?;
        let mut has_costs = !names.costs.is_empty();
        let mut mode = config.mode()?;
        let mut project = config.projects(prepared.projected.is_some())?.map(|by_directive| {
            if by_directive {
                prepared.projected.clone().unwrap_or_default()
            } else {
                prepared.seen()
            }
        });
        if mode != Mode::Answers && project.is_none() {
            project = Some(prepared.projected.clone().unwrap_or_else(|| prepared.seen()));
        }
        let bound = config.bound()?;
        let mut is_two_step = has_costs && (choice.0 == OptMode::OptN || choice.0 == OptMode::Opt && mode != Mode::Answers);
        let mut assumptions = prepared.assumed.clone();
        assumptions.extend_from_slice(&request.assumptions);
        // In the first step, only the least cost matters.
        let late = (mode, project.clone());
        if is_two_step || has_costs && choice.0 == OptMode::Opt {
            mode = Mode::Answers;
            project = None;
        }
        let is_listing = (has_costs || !request.helpers.is_empty()) && choice.0 == OptMode::Enum;
        let setup = Setup {
            assumptions,
            edges: prepared.edges.clone(),
            hints: if config.is_domain() { prepared.hints.clone() } else { Vec::new() },
            helpers: request.helpers,
            project,
            mode,
            is_listing,
            bound,
            clauses: request.clauses,
            linear: request.linear,
            extra: request.extra,
            threads: config.threads(),
            crew: request.crew,
            stop: request.stop,
            is_settling: request.is_settling,
            is_two_step,
            lemmas: request.lemmas,
        };
        let mut limit = match config.models()? {
            Some(it) => it,
            None if has_costs && choice.0 != OptMode::Enum || late.0 != Mode::Answers => 0,
            None => 1,
        };
        let mut doubts = Vec::new();
        let is_optimizing = has_costs && choice.0 == OptMode::Opt;
        if is_optimizing && late.0 != Mode::Answers {
            doubts.push("Optimization: Consequences may depend on enumeration order.");
        }
        if let (true, Mode::Answers, Some(project)) = (is_optimizing, late.0, &late.1) {
            let mut is_projected = vec![false; prepared.count];
            project.iter().for_each(|it| is_projected[*it] = true);
            // An atom that only stands for another literal is as good as that one.
            let mut count = vec![0; prepared.count];
            for rule in prepared.rules.iter() {
                match &rule.head {
                    stable::Head::Atom(it) => count[*it] += 1,
                    stable::Head::Among(it) => it.atoms.iter().for_each(|it| count[*it] += 1),
                    _ => {}
                }
            }
            for rule in prepared.rules.iter() {
                if let (stable::Head::Atom(atom), [], []) = (&rule.head, &rule.pos[..], &rule.neg[..]) {
                    // It costs the same in every answer.
                    is_projected[*atom] = true;
                }
                if let (stable::Head::Atom(atom), [other], []) | (stable::Head::Atom(atom), [], [other]) = (&rule.head, &rule.pos[..], &rule.neg[..]) {
                    if count[*atom] == 1 && is_projected[*other] {
                        is_projected[*atom] = true;
                    }
                }
            }
            if prepared.costs.iter().any(|it| it.0 < prepared.count && !is_projected[it.0]) {
                doubts.push("Projection: Optimization may depend on enumeration order.");
            }
        }
        if config.models()?.is_some_and(|it| it > 0) {
            if is_optimizing {
                doubts.push("#models not 0: optimality of last model not guaranteed.");
            }
            if late.0 != Mode::Answers {
                doubts.push("#models not 0: last model may not cover consequences.");
            }
        }
        let mut search = Search::with(&prepared.rules, &prepared.eithers, names, request.is_proving, setup);
        if !has_costs && !search.priorities().is_empty() && choice.0 != OptMode::Ignore {
            // Only propagators have asked for costs.
            has_costs = true;
            is_two_step = choice.0 == OptMode::OptN || choice.0 == OptMode::Opt && mode != Mode::Answers;
            if is_two_step || choice.0 == OptMode::Opt {
                search.look_for(Mode::Answers, None);
            }
            if config.models()?.is_none() && choice.0 != OptMode::Enum {
                limit = 0;
            }
        }
        Ok(Solving {
            prepared,
            search,
            limit,
            is_alone: request.is_alone,
            is_two_step,
            is_second: !is_two_step,
            mode: late.0,
            project: late.1,
            count: 0,
            optimal: 0,
            best: None,
            enough: if choice.0 == OptMode::Enum { None } else { config.enough() },
            outcome: Outcome::default(),
            has_costs,
            doubts,
        })
    }

    /// Whether an answer costs so little that nobody asked for a better one.
    fn is_enough(&self) -> bool {
        match (&self.best, &self.enough) {
            (Some(best), Some(enough)) if !self.is_second || !self.is_two_step => best[..enough.len().min(best.len())] <= enough[..enough.len().min(best.len())],
            _ => false,
        }
    }

    /// The next answer, or `None` if there are no more, enough were found, or something stopped it. `outcome` tells which.
    pub fn next(&mut self) -> Result<Option<Model>, String> {
        if self.outcome.is_exhausted || self.outcome.is_interrupted || self.is_enough() {
            return Ok(None);
        }
        let counted = if self.is_two_step { self.optimal } else { self.count };
        if self.is_second && self.limit > 0 && counted >= self.limit {
            self.outcome.is_exhausted = self.is_alone && self.search.is_spent();
            return Ok(None);
        }
        loop {
            let answer = match self.search.next() {
                Some(it) => it,
                None if self.search.is_stopped => {
                    self.outcome.is_interrupted = true;
                    return Ok(None);
                }
                None => {
                    if let (false, Some(best)) = (self.is_second, &self.best) {
                        // Now the least cost is known, so this looks for all that cost that.
                        self.is_second = true;
                        self.search.find_optima(best, self.mode, self.project.clone());
                        continue;
                    }
                    self.outcome.is_exhausted = true;
                    return Ok(None);
                }
            };
            // Only these checks are proved, so nothing gets out without one.
            let (rules, eithers) = (&self.prepared.rules, &self.prepared.eithers);
            let is_answer = if eithers.is_empty() {
                stable::check(rules, &answer.model, &answer.order)
            } else {
                minimal::check(rules, eithers, &answer.model, &answer.steps)
            };
            if !is_answer {
                return Err("internal error: the search proposed a model that isn't stable".to_string());
            }
            self.count += 1;
            self.outcome.is_sat = true;
            let is_proven = self.is_two_step && self.is_second;
            self.optimal += is_proven as usize;
            // The numbers start again with the answers that cost least.
            let number = if is_proven { self.optimal } else { self.count };
            let priorities = self.search.priorities().to_vec();
            if !answer.costs.is_empty() {
                self.best = Some(answer.costs.clone());
            }
            let known = match (answer.known, &self.project) {
                (Some(all), Some(atoms)) => Some(atoms.iter().copied().zip(all).collect()),
                _ => None,
            };
            let mode = if known.is_some() { self.mode } else { Mode::Answers };
            return Ok(Some(Model { number, truth: answer.model, costs: answer.costs, priorities, is_proven, mode, known }));
        }
    }
}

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

    fn always(&mut self) -> usize {
        if let Some(it) = self.always {
            return it;
        }
        let atom = self.grounder.add_nameless();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos: Vec::new(), neg: Vec::new() });
        self.always = Some(atom);
        atom
    }

    /// Whether `#show` lets this atom through.
    pub fn is_shown(&self, name: &str, arity: usize) -> bool {
        !name.starts_with('#')
            && match &self.program.shown {
                Some(all) => all.iter().any(|it| it.0 == name && it.1 == arity),
                None => true,
            }
    }

    /// One literal for all of these.
    fn conjunction(&mut self, lits: &[Lit]) -> Option<Lit> {
        if lits.len() <= 1 {
            return lits.first().copied();
        }
        let atom = self.grounder.add_nameless();
        let pos = lits.iter().filter(|it| **it % 2 == 0).map(|it| *it / 2).collect();
        let neg = lits.iter().filter(|it| **it % 2 == 1).map(|it| *it / 2).collect();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos, neg });
        Some(2 * atom)
    }

    /// Makes an atom for each term that is shown on some condition, so that the search can tell which are consequences, or
    /// tell answers apart by them.
    fn name_terms(&mut self) {
        for i in self.named_terms.0..self.grounder.directives.len() {
            let it = self.grounder.directives[i].clone();
            if it.topic == Topic::Show {
                self.name_term(self.text_of(it.terms[0]), &literals(&it.pos, &it.neg));
            }
        }
        for i in self.named_terms.1..self.outputs.len() {
            let (text, _, lits) = self.outputs[i].clone();
            self.name_term(text, &lits);
        }
        self.named_terms = (self.grounder.directives.len(), self.outputs.len());
        for it in self.grounder.rules().iter().filter(|it| it.pos.is_empty() && it.neg.is_empty()) {
            if let Head::Atom(atom) = it.rule().head {
                self.certain.insert(atom);
            }
        }
    }

    fn name_term(&mut self, text: String, lits: &[Lit]) {
        let atom = match self.term_atoms.get(&text) {
            Some(it) => *it,
            None => {
                let atom = self.grounder.add_nameless();
                self.term_atoms.insert(text, atom);
                atom
            }
        };
        let of = |sign: usize| lits.iter().filter(|it| **it % 2 == sign).map(|it| *it / 2).collect();
        self.grounder.add_rule(Rule { head: Head::Atom(atom), pos: of(0), neg: of(1) });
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

    /// Puts all that was grounded so far into the form that the search takes.
    /// What holds in every answer, whatever values external atoms get, as far as that shows without a search.
    pub fn settled(&mut self) -> Result<Vec<Option<bool>>, String> {
        self.is_open = true;
        let prepared = self.prepare();
        self.is_open = false;
        let prepared = prepared?;
        let names = prepared.names();
        let mut solving = Solving::new(&prepared, &names, &self.config, Request { is_settling: true, ..Request::default() })?;
        solving.search.simplify();
        Ok(solving.search.settled().cloned().unwrap_or_default())
    }

    pub fn prepare(&mut self) -> Result<Prepared, String> {
        // No atom has this number, so it is made one that is true once the number of atoms is known.
        const ALWAYS: Lit = usize::MAX - 1;
        if self.is_proving && self.grounder.is_beyond_proofs() {
            return Err("a proof isn't supported yet for an aggregate that depends on its own rule's head and has `!=`, negative numbers or a condition there, and for a pool with variables of its condition in a disjunction".to_string());
        }
        while self.seen < self.grounder.directives.len() {
            let it = self.grounder.directives[self.seen].clone();
            self.seen += 1;
            if it.topic == Topic::Edge {
                let lit = self.conjunction(&literals(&it.pos, &it.neg)).unwrap_or(ALWAYS);
                self.edges.push((it.terms[0], it.terms[1], lit));
            }
        }
        for (from, to, lits) in self.links[self.linked..].to_vec() {
            let lit = self.conjunction(&lits).unwrap_or(ALWAYS);
            let values = &mut self.grounder.values;
            let ends = (values.add(grounder::values::Value::Num(from)), values.add(grounder::values::Value::Num(to)));
            self.edges.push((ends.0, ends.1, lit));
        }
        self.linked = self.links.len();

        if self.config.mode()? != Mode::Answers || self.config.projects(false)?.is_some() {
            self.name_terms();
        }
        self.grounder.exclude_opposites();
        let grounder = &self.grounder;
        let count = grounder.len();
        let eithers = grounder.whole_eithers();
        let mut whole = grounder.whole_rules();
        let mut has_rule = vec![false; count];
        for it in grounder.rules().iter() {
            it.each_head(|it| has_rule[it] = true);
        }
        for it in whole.iter() {
            match &it.head {
                Head::Constraint => {}
                Head::Atom(it) => has_rule[*it] = true,
                Head::Among(it) => it.atoms.iter().for_each(|it| has_rule[*it] = true),
            }
        }
        eithers.iter().for_each(|it| it.heads.iter().for_each(|it| has_rule[*it] = true));
        let mut more = Vec::new();
        let free = |atom: usize| Head::Among(Choice { atoms: vec![atom], lower: 0, upper: usize::MAX });
        for (atom, value) in self.grounder.externals.iter() {
            if has_rule[*atom] {
                continue;
            }
            let head = match value {
                External::True | External::False if self.is_open => free(*atom),
                External::True => Head::Atom(*atom),
                External::Free => free(*atom),
                External::False | External::Released => continue,
            };
            more.push(Rule { head, pos: Vec::new(), neg: Vec::new() });
        }
        for (_, atom) in self.grounder.theory.atoms.iter() {
            if let Some(atom) = atom {
                if !has_rule[*atom] {
                    more.push(Rule { head: free(*atom), pos: Vec::new(), neg: Vec::new() });
                }
            }
        }
        // The last rules are of another kind.
        let extra = whole.len();
        more.append(&mut whole);

        let (choice, _) = self.config.opt_mode()?;
        let costs = if choice == OptMode::Ignore { Vec::new() } else { self.grounder.costs() };
        let mut nodes: HashMap<u32, usize> = HashMap::new();
        let mut edges = Vec::new();
        for (from, to, lit) in self.edges.iter() {
            let mut ends = [0, 0];
            for (i, it) in [*from, *to].iter().enumerate() {
                let next = nodes.len();
                ends[i] = *nodes.entry(*it).or_insert(next);
            }
            edges.push((ends[0], ends[1], if *lit == ALWAYS { 2 * count } else { *lit }));
        }
        let mut hints = self.hints.clone();
        let mut projected = self.projected.clone();
        if let Some(all) = &self.program.projected {
            // Without an atom, it is as if there were no `#project`.
            for atom in 0..count {
                if let Some((name, at)) = self.grounder.atom_of(atom) {
                    if all.iter().any(|it| it.0 == name && it.1 == at.len()) {
                        projected.get_or_insert_with(Vec::new).push(atom);
                    }
                }
            }
        }
        for (i, it) in self.grounder.directives.iter().enumerate() {
            match (it.topic, it.atom) {
                (Topic::Project, _) if i < self.seen_projections => {}
                (Topic::Project, Some(atom)) => projected.get_or_insert_with(Vec::new).push(atom),
                (Topic::Heuristic, Some(atom)) => hints.extend(self.hint(atom, &it.terms, literals(&it.pos, &it.neg))),
                _ => {}
            }
        }
        if let Some(all) = &mut projected {
            all.sort();
            all.dedup();
        }
        let grounder = &self.grounder;
        let hidden = grounder.kinds().map(|it| match it {
            Hidden::No | Hidden::Not(_) | Hidden::Differs(_, _) => search::Hidden::No,
            Hidden::Item(sum, at) => search::Hidden::Item(sum, at),
            Hidden::Sum(sum, count, least) => search::Hidden::Sum(sum, count, least),
        });
        let parts = grounder.disjunctions().iter().map(|it| Parts {
            atoms: it.heads.iter().map(|it| it.atom).collect(),
            needs: it.needs.clone(),
            some: it.some,
        });
        let atoms: Vec<String> = if self.is_proving { (0..count).map(|it| grounder.name_of(it)).collect() } else { Vec::new() };
        let (sums, wishes) = if self.is_proving { grounder.texts(&atoms) } else { (Vec::new(), Vec::new()) };
        Ok(Prepared {
            hidden: search::Kinds::new(hidden),
            parts: parts.collect(),
            wishes: wishes.iter().map(|it| it.is_some()).collect(),
            is_named: (0..count).map(|it| grounder.is_named(it)).collect(),
            weights: grounder.weights(),
            recursive: grounder.recursive(),
            shown: grounder.shown(&self.program),
            rules: self.grounder.lend_rules(more),
            eithers,
            count,
            atoms,
            sums,
            extra,
            costs,
            edges,
            hints,
            projected,
            assumed: self.assumed.clone(),
            terms: {
                let mut all: Vec<usize> = self.term_atoms.values().copied().collect();
                all.sort();
                all
            },
        })
    }

    /// `#heuristic` with these values: the bias, the priority and the modifier.
    pub fn hint(&self, atom: usize, terms: &[u32], when: Vec<Lit>) -> Option<Hint> {
        let values = &self.grounder.values;
        let number = |it: u32| if let grounder::values::Value::Num(it) = values.get(it) { Some(it) } else { None };
        let mut name = String::new();
        values.show(terms[2], &mut name);
        let modifier = modifier(&name)?;
        Some(Hint { atom, modifier, bias: number(terms[0])?, priority: number(terms[1])?, when })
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
    let mut number = |it: &mut T, name: &str| -> Result<Option<i64>, String> {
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
