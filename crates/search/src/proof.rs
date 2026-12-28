//! Keeps why each clause holds, and writes a proof that a program has no answers but those found. `groundcheck` in
//! `lean` checks it.
//!
//! The proof has the answers, says what each variable means, and gives clauses that hold in every other answer, each with
//! a reason. If answers have costs, then these clauses hold in every answer that is cheap enough. The rest is an LRAT proof that these clauses contradict each other. It has only the clauses that this needs.

use crate::solver::{Lit, NONE};
use std::fmt::Write as _;

#[derive(Clone)]
pub enum Why {
    /// What its variables mean is enough.
    Meaning,
    /// It is a rule with one head, or a disjunction.
    Rule,
    Constraint,
    /// The bounds of a choice.
    Bounds,
    /// How a count goes on with one more atom.
    Count,
    /// When an item of a sum counts.
    Item(usize, usize),
    /// How the total of a sum's first items goes on with one more.
    Next(usize, usize),
    /// What a sum comes to, given which of its items count.
    Total,
    /// These atoms can't all rely on each other.
    Loop(Vec<usize>),
    /// If it were false, then the answer would cost too much, by this version of what it costs.
    Cost(usize),
    /// An output of a group isn't false if enough of its literals are true.
    Tally,
    /// It has a literal for each atom, and is false in just this answer.
    Answer(usize),
    /// If it were false, then all but one literal of each of these clauses would be, in this order, and all of the last.
    Follows(Vec<usize>),
}

#[derive(Clone)]
pub enum Meaning {
    Atom(usize),
    /// Each of these atoms is true, or is false where it says so.
    All(Vec<(usize, bool)>),
    Never,
    /// At least `least` of the first `first` atoms in this list are true.
    Count(usize, usize, usize),
    /// At least this many literals of a group are true.
    Tally(usize, usize),
}

/// A group whose literals cost something at this level, each at least the weight. So the weight times how many of its
/// outputs are true can be counted in place of that.
#[derive(Clone)]
pub struct Split {
    /// Its number in the log, if there is one.
    pub group: usize,
    pub level: usize,
    pub weight: i64,
    /// The first says that at least one literal is true, the second two, and so on.
    pub outputs: Vec<usize>,
}

/// What an atom that has no name stands for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Hidden {
    /// It has a name, or its rule tells: it is `not` of another.
    No,
    /// Some condition of a sum's item holds.
    Item(usize, usize),
    /// The first items of a sum come to at least this.
    Sum(usize, usize, i64),
}

/// What a proof shows about its answers.
#[derive(Clone)]
pub enum Goal {
    /// There are no others.
    All,
    /// None is cheaper than this one, which is given by its atoms. Without any, the program has no answer.
    Optimum(Option<Vec<usize>>),
    /// All others cost more.
    Optima,
}

impl Goal {
    pub fn is_optimum(&self) -> bool {
        match self {
            Goal::Optimum(_) => true,
            _ => false,
        }
    }
}

/// The heads of a disjunction without what is hidden.
pub struct Parts {
    pub atoms: Vec<usize>,
    /// For each head, the atoms that have to be false for its condition to hold.
    pub needs: Vec<Vec<usize>>,
    /// If all have conditions, the atom that says that one of these holds.
    pub some: Option<usize>,
}

/// What the atoms without a name stand for.
pub struct Kinds {
    /// For each atom its place in `all`, or 0.
    places: Vec<u32>,
    all: Vec<(usize, Hidden)>,
}

impl Kinds {
    pub fn new(kinds: impl Iterator<Item = Hidden>) -> Kinds {
        let (mut places, mut all) = (Vec::new(), vec![(0, Hidden::No)]);
        for (atom, kind) in kinds.enumerate() {
            places.push(if kind == Hidden::No { 0 } else { all.len() as u32 });
            if kind != Hidden::No {
                all.push((atom, kind));
            }
        }
        Kinds { places, all }
    }

    /// How many atoms there are.
    pub fn len(&self) -> usize {
        self.places.len()
    }

    pub fn of(&self, atom: usize) -> Hidden {
        self.all[self.places[atom] as usize].1
    }

    /// The atoms that are about sums.
    pub fn iter(&self) -> impl Iterator<Item = (usize, Hidden)> {
        self.all[1..].iter().copied()
    }
}

/// The names of all that a proof is about.
pub struct Names<'a> {
    /// These may be left out if no proof is wanted.
    pub atoms: &'a [String],
    pub is_named: &'a [bool],
    pub hidden: &'a Kinds,
    pub sums: &'a [String],
    /// Whether the program's text has `a : c` for it where it says that the sum is at least 0.
    pub wishes: &'a [bool],
    /// Each sum's items: a weight, an atom, and whether that has to be true for the item to count.
    pub weights: &'a [Vec<(i64, usize, bool)>],
    /// Whether a sum's items may depend on an atom whose rule needs it.
    pub recursive: &'a [bool],
    /// For each disjunction, its heads.
    pub parts: &'a [Parts],
    /// How many of the last rules only say what the atoms stand for that disjunctions have for a head with a condition.
    pub extra: usize,
    /// The atoms that stand for costs, in order, each with its weight and its priority.
    pub costs: &'a [(usize, i64, i64)],
}

#[derive(Clone)]
pub struct Step {
    pub lits: Vec<Lit>,
    pub why: Why,
}

#[derive(Clone)]
pub struct Log {
    pub steps: Vec<Step>,
    /// For each variable that is set for good, the clause that has just its literal.
    pub units: Vec<usize>,
    /// Each group's literals, which are of variables that came before its outputs.
    pub groups: Vec<Vec<Lit>>,
    /// The groups that costs were split by, each time that they changed.
    pub versions: Vec<Vec<Split>>,
}

impl Log {
    pub fn new() -> Log {
        Log { steps: Vec::new(), units: Vec::new(), groups: Vec::new(), versions: vec![Vec::new()] }
    }

    pub fn push(&mut self, lits: &[Lit], why: Why) -> usize {
        self.steps.push(Step { lits: lits.to_vec(), why });
        self.steps.len() - 1
    }

    /// The first empty clause that follows from others, if there is one. Some clauses may come after it, which are of no use.
    pub fn end(&self) -> Option<usize> {
        self.steps.iter().position(|it| it.lits.is_empty() && matches!(it.why, Why::Follows(_)))
    }

    /// Which steps this one needs.
    pub fn used(&self, end: usize) -> Vec<bool> {
        let mut is_used = vec![false; self.steps.len()];
        is_used[end] = true;
        for i in (0..self.steps.len()).rev() {
            if let (true, Why::Follows(from)) = (is_used[i], &self.steps[i].why) {
                for it in from.iter() {
                    is_used[*it] = true;
                }
            }
        }
        is_used
    }

    /// The proof as text, if there is one.
    pub fn text(&self, meanings: &[Meaning], lists: &[Vec<usize>], names: &Names, goal: &Goal) -> Option<String> {
        let is_used = self.used(self.end()?);

        // The clauses with other reasons come first, so that the rest is as LRAT has it.
        let mut place = vec![NONE; self.steps.len()];
        let (mut first, mut rest) = (Vec::new(), Vec::new());
        for i in 0..self.steps.len() {
            if is_used[i] {
                match &self.steps[i].why {
                    Why::Follows(_) => rest.push(i),
                    _ => first.push(i),
                }
            }
        }
        for (i, step) in first.iter().chain(rest.iter()).enumerate() {
            place[*step] = i + 1;
        }

        let mut vars = Numbers::new(meanings.len());
        self.number(&is_used, meanings, &mut vars);
        let mut groups = Numbers::new(self.groups.len());
        let mut versions = Numbers::new(self.versions.len());
        let mut atoms = Numbers::new(names.atoms.len());
        let mut sums = Numbers::new(names.sums.len());
        let mut used_lists = Numbers::new(lists.len());
        let mut clauses = String::new();
        for i in first.iter() {
            let step = &self.steps[*i];
            clauses.push(match &step.why {
                Why::Meaning => 'm',
                Why::Rule => 'r',
                Why::Constraint => 'f',
                Why::Bounds => 'b',
                Why::Count => 'c',
                Why::Item(_, _) => 'i',
                Why::Next(_, _) => 'd',
                Why::Total => 'w',
                Why::Answer(_) => 'x',
                Why::Cost(_) => 'o',
                Why::Tally => 'u',
                _ => 'l',
            });
            vars.lits(&step.lits, &mut clauses);
            if let Why::Loop(group) = &step.why {
                clauses.push_str(" 0");
                for atom in group.iter() {
                    let _ = write!(clauses, " {}", atoms.of(*atom));
                }
            }
            if let Why::Item(sum, at) | Why::Next(sum, at) = &step.why {
                let _ = write!(clauses, " 0 {} {at}", sums.of(*sum));
            }
            if let Why::Cost(version) = &step.why {
                let _ = write!(clauses, " 0 {}", versions.of(*version));
            }
            if let Why::Answer(which) = &step.why {
                let _ = write!(clauses, " 0 {}", *which + 1);
            }
            clauses.push('\n');
        }
        let mut lrat = String::with_capacity(rest.len() * 24);
        for i in rest.iter() {
            let step = &self.steps[*i];
            let _ = write!(lrat, "{}", place[*i]);
            vars.lits(&step.lits, &mut lrat);
            lrat.push_str(" 0");
            if let Why::Follows(from) = &step.why {
                for it in from.iter() {
                    let _ = write!(lrat, " {}", place[*it]);
                }
            }
            lrat.push_str(" 0\n");
        }

        let mut costs = String::new();
        for version in versions.all.iter() {
            costs.push('v');
            for step in self.versions[*version].iter() {
                let _ = write!(costs, " {} {} {}", step.level + 1, groups.of(step.group), step.weight);
                for var in step.outputs.iter() {
                    let _ = write!(costs, " {}", vars.of(*var));
                }
                costs.push_str(" 0");
            }
            costs.push('\n');
        }
        let mut variables = String::new();
        for var in vars.all.iter() {
            match &meanings[*var] {
                Meaning::Atom(atom) => {
                    let _ = writeln!(variables, "a {}", atoms.of(*atom));
                }
                Meaning::All(all) => {
                    variables.push('b');
                    for (atom, is_true) in all.iter() {
                        let _ = write!(variables, " {}{}", if *is_true { "" } else { "-" }, atoms.of(*atom));
                    }
                    variables.push('\n');
                }
                Meaning::Never => variables.push_str("n\n"),
                Meaning::Count(list, of, least) => {
                    let _ = writeln!(variables, "c {} {of} {least}", used_lists.of(*list));
                }
                Meaning::Tally(group, least) => {
                    let _ = writeln!(variables, "u {} {least}", groups.of(*group));
                }
            }
        }
        let mut grouped = String::new();
        for group in groups.all.iter() {
            grouped.push('g');
            vars.lits(&self.groups[*group], &mut grouped);
            grouped.push('\n');
        }
        let mut counted = String::new();
        for list in used_lists.all.iter() {
            counted.push('s');
            for atom in lists[*list].iter() {
                let _ = write!(counted, " {}", atoms.of(*atom));
            }
            counted.push('\n');
        }

        let (mut answers, mut count) = (String::new(), 0);
        for step in self.steps.iter() {
            if let Why::Answer(_) = &step.why {
                count += 1;
                answers.push('t');
                for lit in step.lits.iter() {
                    if *lit % 2 == 1 {
                        let _ = write!(answers, " {}", atoms.of(*lit / 2));
                    }
                }
                answers.push('\n');
            }
        }

        if let Goal::Optimum(Some(best)) = goal {
            count = 1;
            answers.push('t');
            for atom in best.iter() {
                let _ = write!(answers, " {}", atoms.of(*atom));
            }
            answers.push('\n');
        }

        let mut table = String::new();
        for atom in atoms.all.iter() {
            match names.hidden.of(*atom) {
                Hidden::No if names.costs.binary_search_by_key(atom, |it| it.0).is_ok() => {
                    let _ = writeln!(table, ":~.{}", names.atoms[*atom]);
                }
                Hidden::No => {
                    let _ = writeln!(table, "{}.", names.atoms[*atom]);
                }
                Hidden::Item(sum, at) => {
                    let _ = writeln!(table, "#item {} {at}", sums.of(sum));
                }
                Hidden::Sum(sum, count, least) => {
                    let _ = writeln!(table, "#sum {} {count} {least}", sums.of(sum));
                }
            }
        }
        let mut out = String::with_capacity(
            table.len() + answers.len() + counted.len() + grouped.len() + variables.len() + costs.len() + clauses.len() + lrat.len() + 256,
        );
        out.push_str(match goal {
            Goal::All | Goal::Optimum(None) => "goal all\n",
            Goal::Optimum(Some(_)) => "goal optimum\n",
            Goal::Optima => "goal optima\n",
        });
        let _ = writeln!(out, "sums {}", sums.all.len());
        for sum in sums.all.iter() {
            let _ = writeln!(out, ":- 0<={}.", names.sums[*sum]);
        }
        let _ = writeln!(out, "atoms {}", atoms.all.len());
        out.push_str(&table);
        for (name, count, text) in [
            ("answers", count, &answers),
            ("lists", used_lists.all.len(), &counted),
            ("groups", groups.all.len(), &grouped),
            ("variables", vars.all.len(), &variables),
            ("costs", versions.all.len(), &costs),
            ("clauses", first.len(), &clauses),
        ] {
            let _ = writeln!(out, "{name} {count}");
            out.push_str(text);
        }
        out.push_str("proof\n");
        out.push_str(&lrat);
        Some(out)
    }

    /// Numbers all variables that the proof needs, the older ones first, so that groups are about earlier variables.
    fn number(&self, is_used: &[bool], meanings: &[Meaning], vars: &mut Numbers) {
        let mut is_needed = vec![false; meanings.len()];
        let mut is_named = vec![false; self.versions.len()];
        for (step, _) in self.steps.iter().zip(is_used.iter()).filter(|it| *it.1) {
            for lit in step.lits.iter() {
                is_needed[*lit / 2] = true;
            }
            if let Why::Cost(version) = &step.why {
                is_named[*version] = true;
            }
        }
        for (version, _) in self.versions.iter().zip(is_named.iter()).filter(|it| *it.1) {
            for step in version.iter() {
                for var in step.outputs.iter() {
                    is_needed[*var] = true;
                }
            }
        }
        for var in (0..meanings.len()).rev() {
            if let (true, Meaning::Tally(group, _)) = (is_needed[var], &meanings[var]) {
                for lit in self.groups[*group].iter() {
                    is_needed[*lit / 2] = true;
                }
            }
        }
        for var in 0..meanings.len() {
            if is_needed[var] {
                vars.of(var);
            }
        }
    }
}

/// Numbers things from 1 on, in the order that they are first used.
struct Numbers {
    of: Vec<usize>,
    all: Vec<usize>,
}

impl Numbers {
    fn new(count: usize) -> Numbers {
        Numbers { of: vec![0; count], all: Vec::new() }
    }

    fn of(&mut self, it: usize) -> usize {
        if self.of[it] == 0 {
            self.all.push(it);
            self.of[it] = self.all.len();
        }
        self.of[it]
    }

    fn lits(&mut self, lits: &[Lit], out: &mut String) {
        for lit in lits.iter() {
            let _ = write!(out, "{}{}", if *lit % 2 == 0 { " " } else { " -" }, self.of(*lit / 2));
        }
    }
}
