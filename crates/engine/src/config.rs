//! Clingo's options, as a tree of named values. Many of them only say how clingo's own search goes about it. They are
//! accepted, since they don't change what the answers are, and this search has its own way.

use crate::OptMode;
use search::Mode;

/// Where an option is in the tree, its short name if it has one, its first value, whether it has to have one, what it
/// has without one, and what it says.
pub struct Entry {
    pub path: &'static str,
    pub short: &'static str,
    pub initial: &'static str,
    pub implicit: Option<&'static str>,
    pub about: &'static str,
}

const fn entry(path: &'static str, initial: &'static str, about: &'static str) -> Entry {
    Entry { path, short: "", initial, implicit: None, about }
}

const fn maybe(path: &'static str, initial: &'static str, implicit: &'static str, about: &'static str) -> Entry {
    Entry { path, short: "", initial, implicit: Some(implicit), about }
}

const fn short(path: &'static str, short: &'static str, initial: &'static str, about: &'static str) -> Entry {
    Entry { path, short, initial, implicit: None, about }
}

pub const ENTRIES: &[Entry] = &[
    entry("configuration", "auto", "Set default configuration"),
    entry("share", "auto", "Configure physical sharing of constraints"),
    maybe("learn_explicit", "0", "1", "Do not use Short Implication Graph for learning"),
    maybe("sat_prepro", "no", "2", "Run SatELite-like preprocessing"),
    Entry { path: "stats", short: "s", initial: "0", implicit: Some("1"), about: "Enable {1=basic|2=full} statistics" },
    maybe("parse_ext", "false", "true", "Enable extensions in non-aspif input"),
    maybe("parse_maxsat", "false", "true", "Treat dimacs input as MaxSAT problem"),
    entry("tester.configuration", "auto", "Set the tester's configuration"),
    entry("solve.solve_limit", "umax,umax", "Stop search after <n> conflicts or <m> restarts"),
    short("solve.parallel_mode", "t", "1,compete", "Run parallel search with given number of threads"),
    entry("solve.global_restarts", "no", "Configure global restart policy"),
    entry("solve.distribute", "conflict,global,4,4194303", "Configure nogood distribution"),
    entry("solve.integrate", "gp,1024,all", "Configure nogood integration"),
    short("solve.enum_mode", "e", "auto", "Configure enumeration algorithm {bt|record|brave|cautious|auto}"),
    maybe("solve.project", "no", "auto,3", "Enable projective solution enumeration {show|project|auto}"),
    short("solve.models", "n", "-1", "Compute at most <n> models (0 for all)"),
    entry("solve.opt_mode", "opt", "Configure optimization algorithm {opt|enum|optN|ignore}[,<bound>...]"),
    entry("solve.opt_stop", "no", "Stop optimization on model with cost <= <bound>"),
    entry("asp.trans_ext", "dynamic", "Configure handling of extended rules"),
    entry("asp.eq", "3", "Configure equivalence preprocessing"),
    maybe("asp.backprop", "0", "1", "Use backpropagation in ASP-preprocessing"),
    maybe("asp.supp_models", "0", "1", "Compute supported models"),
    maybe("asp.no_ufs_check", "0", "1", "Disable unfounded set check"),
    maybe("asp.no_gamma", "0", "1", "Do not add gamma rules for non-hcf disjunctions"),
    maybe("asp.eq_dfs", "0", "1", "Enable df-order in eq-preprocessing"),
    entry("solver.configuration", "auto", "Set this solver's configuration"),
    entry("solver.opt_strategy", "bb,lin", "Configure optimization strategy"),
    entry("solver.opt_usc_shrink", "no", "Enable core-shrinking in core-guided optimization"),
    entry("solver.opt_heuristic", "no", "Enable optimization heuristic"),
    maybe("solver.restart_on_model", "0", "1", "Restart after each model"),
    maybe("solver.lookahead", "no", "atom", "Configure failed-literal detection"),
    entry("solver.heuristic", "auto,0", "Configure decision heuristic; Domain uses #heuristic"),
    maybe("solver.init_moms", "1", "1", "Initialize heuristic with MOMS-score"),
    entry("solver.score_res", "auto", "Resolution score"),
    entry("solver.score_other", "auto", "Score other learnt nogoods"),
    entry("solver.sign_def", "asp", "Default sign"),
    maybe("solver.sign_fix", "0", "1", "Disable sign heuristics and use default signs only"),
    maybe("solver.berk_huang", "0", "1", "Enable Huang-scoring in Berkmin"),
    maybe("solver.vsids_acids", "0", "1", "Enable acids-scheme in Vsids/Domain"),
    entry("solver.vsids_progress", "no", "Enable dynamic decaying scheme in Vsids/Domain"),
    maybe("solver.nant", "0", "1", "Prefer negative antecedents of P in heuristic"),
    entry("solver.dom_mod", "no", "Default modification for domain heuristic"),
    maybe("solver.save_progress", "0", "1", "Use RSat-like progress saving on backjumps > <n>"),
    entry("solver.init_watches", "rnd", "Watched literal initialization"),
    entry("solver.update_mode", "propagate", "Process messages on {propagate|conflict}"),
    maybe("solver.acyc_prop", "0", "1", "Use backward inference in acyc propagation"),
    entry("solver.seed", "1", "Set random number generator's seed to <n>"),
    maybe("solver.partial_check", "0,0", "50", "Configure partial stability tests"),
    entry("solver.sign_def_disj", "asp", "Default sign for atoms in disjunctions"),
    entry("solver.rand_freq", "0.0", "Make random decisions with probability <p>"),
    entry("solver.rand_prob", "no", "Do <n> random searches with [<m>=100] conflicts"),
    maybe("solver.no_lookback", "0", "1", "Disable all lookback strategies"),
    entry("solver.forget_on_step", "no", "Configure forgetting on (incremental) step"),
    entry("solver.strengthen", "local", "Use MiniSAT-like conflict nogood strengthening"),
    maybe("solver.otfs", "0", "1", "Enable {1=partial|2=full} on-the-fly subsumption"),
    entry("solver.update_lbd", "no", "Configure LBD updates during conflict resolution"),
    maybe("solver.update_act", "0", "1", "Enable LBD-based activity bumping"),
    maybe("solver.reverse_arcs", "0", "1", "Enable ManySAT-like inverse-arc learning"),
    entry("solver.contraction", "no", "Configure handling of long learnt nogoods"),
    entry("solver.loops", "common", "Configure learning of loop nogoods"),
    short("solver.restarts", "r", "x,100,1.5,0", "Configure restart policy"),
    entry("solver.reset_restarts", "no", "Update restart seq. on model {no|repeat|disable}"),
    maybe("solver.local_restarts", "0", "1", "Use Ryvchin et al.'s local restarts"),
    entry("solver.counter_restarts", "no", "Use counter implication restarts"),
    entry("solver.block_restarts", "no", "Use glucose-style blocking restarts"),
    entry("solver.shuffle", "no", "Shuffle problem after <n1>+(<n2>*i) restarts"),
    short("solver.deletion", "d", "basic,75,activity", "Configure deletion algorithm"),
    entry("solver.del_grow", "1.1,20.0,x,100,1.5", "Configure size-based deletion policy"),
    entry("solver.del_cfl", "no", "Configure conflict-based deletion policy"),
    entry("solver.del_init", "3.0,1000,9000", "Configure initial deletion limit"),
    maybe("solver.del_estimate", "0", "1", "Use estimated problem complexity in limits"),
    entry("solver.del_max", "2000000,0", "Keep at most <n> learnt nogoods taking up to <X> MB"),
    entry("solver.del_glue", "2,0", "Configure glue clause handling"),
    entry("solver.del_on_restart", "0", "Delete <n>% of learnt nogoods on each restart"),
];

const PRESETS: [&str; 7] = ["auto", "frumpy", "jumpy", "tweety", "handy", "crafty", "trendy"];

#[derive(Clone)]
pub struct Config {
    /// For each entry, its value if one was set.
    values: Vec<Option<String>>,
}

fn is_number(text: &str) -> bool {
    !text.is_empty() && text.parse::<i64>().is_ok() || text == "umax"
}

fn is_switch(text: &str) -> bool {
    matches!(text, "0" | "1" | "no" | "yes" | "true" | "false" | "on" | "off")
}

impl Config {
    pub fn new() -> Config {
        Config { values: vec![None; ENTRIES.len()] }
    }

    pub fn find(path: &str) -> Option<usize> {
        ENTRIES.iter().position(|it| it.path == path)
    }

    pub fn get(&self, at: usize) -> &str {
        self.values[at].as_deref().unwrap_or(ENTRIES[at].initial)
    }

    pub fn is_set(&self, at: usize) -> bool {
        self.values[at].is_some()
    }

    fn of(&self, path: &str) -> &str {
        Config::find(path).map_or("", |it| self.get(it))
    }

    /// Whether the value is one that this option may have.
    fn is_valid(at: usize, value: &str) -> bool {
        let entry = &ENTRIES[at];
        let first = value.split(',').next().unwrap_or("").to_lowercase();
        match entry.path {
            "configuration" | "tester.configuration" | "solver.configuration" => PRESETS.contains(&value) || value == "many" || std::path::Path::new(value).exists(),
            "solve.models" | "solver.seed" | "asp.eq" => is_number(value),
            "solve.parallel_mode" => first.parse::<usize>().is_ok_and(|it| (1..=64).contains(&it)) && matches!(value.split(',').nth(1), None | Some("compete" | "split")),
            "solve.enum_mode" => ["bt", "record", "domrec", "brave", "cautious", "query", "auto", "user"].contains(&first.as_str()),
            "solve.project" => ["show", "project", "auto", "no", "0", "1", "2", "3", "yes"].contains(&first.as_str()),
            "solve.opt_mode" => ["opt", "enum", "optn", "ignore"].contains(&first.as_str()) && value.split(',').skip(1).all(is_number),
            "solver.heuristic" => ["berkmin", "vmtf", "vsids", "domain", "unit", "none", "auto"].contains(&first.as_str()),
            "solver.opt_strategy" => ["bb", "usc"].contains(&first.as_str()),
            "stats" => value.split(',').all(|it| is_number(it) || is_switch(it)),
            "parse_ext" | "parse_maxsat" => is_switch(value),
            "solver.no_lookback" | "solver.nant" | "solver.sign_fix" | "solver.berk_huang" | "solver.local_restarts" | "solver.init_moms" => is_switch(value),
            _ => !value.is_empty(),
        }
    }

    pub fn set(&mut self, at: usize, value: &str) -> Result<(), String> {
        if !Config::is_valid(at, value) {
            return Err(format!("'{value}': invalid value for: '{}'", ENTRIES[at].path.rsplit('.').next().unwrap_or("").replace('_', "-")));
        }
        self.values[at] = Some(value.to_string());
        Ok(())
    }

    /// Sets what is at this path.
    pub fn put(&mut self, path: &str, value: &str) -> Result<(), String> {
        match Config::find(path) {
            Some(it) => self.set(it, value),
            None => Err(format!("unknown option `{path}`")),
        }
    }

    /// `None` leaves it to what the program is like.
    pub fn models(&self) -> Result<Option<usize>, String> {
        let text = self.of("solve.models");
        Ok(match text.parse::<i64>() {
            Ok(it) if it >= 0 => Some(it as usize),
            _ => None,
        })
    }

    pub fn mode(&self) -> Result<Mode, String> {
        Ok(match self.of("solve.enum_mode").to_lowercase().as_str() {
            "brave" => Mode::Brave,
            "cautious" => Mode::Cautious,
            _ => Mode::Answers,
        })
    }

    pub fn opt_mode(&self) -> Result<(OptMode, Vec<i64>), String> {
        let mut parts = self.of("solve.opt_mode").split(',');
        let mode = match parts.next().unwrap_or("").to_lowercase().as_str() {
            "enum" => OptMode::Enum,
            "optn" => OptMode::OptN,
            "ignore" => OptMode::Ignore,
            _ => OptMode::Opt,
        };
        Ok((mode, parts.filter_map(|it| it.parse::<i64>().ok()).collect()))
    }

    /// The cost of `opt_stop`, if there is one.
    pub fn enough(&self) -> Option<Vec<i64>> {
        self.of("solve.opt_stop").split(',').map(|it| it.trim().parse().ok()).collect()
    }

    pub fn bound(&self) -> Result<Option<Vec<i64>>, String> {
        let (_, bound) = self.opt_mode()?;
        Ok(if bound.is_empty() { None } else { Some(bound) })
    }

    /// Whether answers count as one if they differ only in what isn't projected to, and if so, whether `#project` says
    /// what that is, rather than `#show`.
    pub fn projects(&self, has_directive: bool) -> Result<Option<bool>, String> {
        Ok(match self.of("solve.project").split(',').next().unwrap_or("") {
            "no" | "0" | "false" => None,
            "show" => Some(false),
            "project" => Some(true),
            _ => Some(has_directive),
        })
    }

    pub fn is_domain(&self) -> bool {
        self.of("solver.heuristic").to_lowercase().starts_with("domain")
    }

    /// 0, 1 or 2.
    pub fn stats(&self) -> usize {
        match self.of("stats").split(',').next().unwrap_or("") {
            "yes" | "true" | "on" => 1,
            it => it.parse().unwrap_or(0),
        }
    }

    pub fn threads(&self) -> usize {
        self.of("solve.parallel_mode").split(',').next().and_then(|it| it.parse().ok()).unwrap_or(1)
    }
}
