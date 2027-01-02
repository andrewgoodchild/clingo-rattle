//! Keeps why each clause holds, and writes a proof that a program has no answers but those found. `groundcheck` in
//! `lean` checks it.
//!
//! The proof has the answers, says what each variable means, and gives clauses that hold in every other answer, each with
//! a reason. If answers have costs, then these clauses hold in every answer that is cheap enough. The rest is an LRAT proof that these clauses contradict each other. It has only the clauses that this needs.

use crate::solver::{Lit, NONE};
use std::io::{Result, Write};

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

/// What was learned and why, each step packed into bytes, since long searches have many.
///
/// A step has a letter for its reason, how many literals it has, these, and what else its reason has. Numbers have seven
/// bits in each byte, the lowest first, and all bytes but the last have the highest bit set.
#[derive(Clone)]
pub struct Log {
    /// The steps are in blocks, none of which moves once it is there. No step is in two.
    blocks: Vec<Vec<u8>>,
    /// Where each step starts: its block, and in the lower half the place there.
    starts: Vec<u64>,
    /// The first empty clause that follows from others, or `NONE`. Some clauses may come after it, which are of no use.
    end: usize,
    /// For each variable that is set for good, the clause that has just its literal.
    pub units: Vec<usize>,
    /// Each group's literals, which are of variables that came before its outputs.
    pub groups: Vec<Vec<Lit>>,
    /// The groups that costs were split by, each time that they changed.
    pub versions: Vec<Vec<Split>>,
}

const BLOCK: usize = 1 << 20;

/// The letters that proofs have for reasons. `FOLLOWS` is the only one that they don't have.
const FOLLOWS: u8 = b'p';
const LOOP: u8 = b'l';
const ITEM: u8 = b'i';
const NEXT: u8 = b'd';
const COST: u8 = b'o';
const ANSWER: u8 = b'x';

fn pack(out: &mut Vec<u8>, mut it: usize) {
    while it >= 128 {
        out.push((it & 127) as u8 | 128);
        it >>= 7;
    }
    out.push(it as u8);
}

/// Numbers of a step that are still to be read.
#[derive(Clone, Copy)]
struct Packed<'a> {
    bytes: &'a [u8],
    at: usize,
    /// How many `next` gives.
    left: usize,
}

impl Packed<'_> {
    fn read(&mut self) -> usize {
        let (mut out, mut shift) = (0, 0);
        while let Some(it) = self.bytes.get(self.at) {
            self.at += 1;
            out |= ((*it & 127) as usize) << shift;
            if *it < 128 {
                break;
            }
            shift += 7;
        }
        out
    }
}

impl Iterator for Packed<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        Some(self.read())
    }
}

impl Log {
    pub fn new() -> Log {
        Log { blocks: Vec::new(), starts: Vec::new(), end: NONE, units: Vec::new(), groups: Vec::new(), versions: vec![Vec::new()] }
    }

    /// How many steps there are.
    pub fn len(&self) -> usize {
        self.starts.len()
    }

    pub fn push(&mut self, lits: &[Lit], why: Why) -> usize {
        let id = self.starts.len();
        // (a step's numbers are below 2^35, and take at most five bytes)
        let more = match &why {
            Why::Loop(all) | Why::Follows(all) => all.len(),
            _ => 0,
        };
        let most = 5 * (lits.len() + more) + 32;
        if self.blocks.last().is_none_or(|it| it.capacity() - it.len() < most) {
            self.blocks.push(Vec::with_capacity(most.max(BLOCK)));
        }
        let block = self.blocks.len() - 1;
        let out = &mut self.blocks[block];
        self.starts.push((block as u64) << 32 | out.len() as u64);
        out.push(match &why {
            Why::Meaning => b'm',
            Why::Rule => b'r',
            Why::Constraint => b'f',
            Why::Bounds => b'b',
            Why::Count => b'c',
            Why::Item(_, _) => ITEM,
            Why::Next(_, _) => NEXT,
            Why::Total => b'w',
            Why::Answer(_) => ANSWER,
            Why::Cost(_) => COST,
            Why::Tally => b'u',
            Why::Loop(_) => LOOP,
            Why::Follows(_) => FOLLOWS,
        });
        pack(out, lits.len());
        for lit in lits.iter() {
            pack(out, *lit);
        }
        match &why {
            Why::Item(a, b) | Why::Next(a, b) => {
                pack(out, *a);
                pack(out, *b);
            }
            Why::Answer(it) | Why::Cost(it) => pack(out, *it),
            Why::Loop(all) => {
                pack(out, all.len());
                for it in all.iter() {
                    pack(out, *it);
                }
            }
            Why::Follows(all) => {
                // How far back each is, since that is mostly less than its number.
                pack(out, all.len());
                for it in all.iter() {
                    pack(out, id - *it);
                }
                if lits.is_empty() && self.end == NONE {
                    self.end = id;
                }
            }
            _ => {}
        }
        id
    }

    /// The first empty clause that follows from others, if there is one.
    pub fn end(&self) -> Option<usize> {
        if self.end == NONE { None } else { Some(self.end) }
    }

    /// The letter for a step's reason, and its literals.
    fn step(&self, id: usize) -> (u8, Packed<'_>) {
        let start = self.starts[id];
        let bytes: &[u8] = &self.blocks[(start >> 32) as usize];
        let at = start as u32 as usize;
        let mut out = Packed { bytes, at: at + 1, left: 0 };
        out.left = out.read();
        (bytes[at], out)
    }

    /// What a step's reason has besides its letter, once its literals are read or left out.
    fn rest<'a>(&self, mut lits: Packed<'a>, kind: u8) -> Packed<'a> {
        while lits.next().is_some() {}
        lits.left = match kind {
            FOLLOWS | LOOP => lits.read(),
            ITEM | NEXT => 2,
            COST | ANSWER => 1,
            _ => 0,
        };
        lits
    }

    pub fn lits(&self, id: usize) -> Vec<Lit> {
        self.step(id).1.collect()
    }

    /// The clauses that this one follows from, if that is its reason.
    pub fn from(&self, id: usize) -> Option<Vec<usize>> {
        let (kind, lits) = self.step(id);
        if kind == FOLLOWS { Some(self.rest(lits, kind).map(|it| id - it).collect()) } else { None }
    }

    /// Which steps this one needs.
    pub fn used(&self, end: usize) -> Vec<bool> {
        let mut is_used = vec![false; self.len()];
        is_used[end] = true;
        for i in (0..end + 1).rev() {
            if !is_used[i] {
                continue;
            }
            let (kind, lits) = self.step(i);
            if kind == FOLLOWS {
                for it in self.rest(lits, kind) {
                    is_used[i - it] = true;
                }
            }
        }
        is_used
    }

    /// Whether it has an answer that a proof could list.
    pub fn has_answers(&self, goal: &Goal) -> bool {
        match goal {
            Goal::Optimum(best) => best.is_some(),
            _ => (0..self.len()).any(|it| self.step(it).0 == ANSWER),
        }
    }

    /// Writes the proof. If the search hasn't come to its end, then it only says that the answers found so far are answers.
    pub fn write(&self, meanings: &[Meaning], lists: &[Vec<usize>], names: &Names, goal: &Goal, file: &mut dyn Write) -> Result<()> {
        let end = self.end();
        let is_used = match end {
            Some(end) => self.used(end),
            None => vec![false; self.len()],
        };

        // The clauses with other reasons come first, so that the rest is as LRAT has it.
        let mut place = vec![0u32; self.len()];
        let mut count = 0;
        for is_first in [true, false] {
            for i in 0..self.len() {
                if is_used[i] && (self.step(i).0 != FOLLOWS) == is_first {
                    count += 1;
                    place[i] = count;
                }
            }
        }

        let mut it = Writer {
            log: self,
            meanings,
            lists,
            names,
            goal,
            is_used,
            place,
            vars: Numbers::new(meanings.len()),
            groups: Numbers::new(self.groups.len()),
            versions: Numbers::new(self.versions.len()),
            atoms: Numbers::new(names.atoms.len()),
            sums: Numbers::new(names.sums.len()),
            used_lists: Numbers::new(lists.len()),
        };
        it.number();

        // Things get their numbers as they are first used, and what comes first in the file is about what comes later. So
        // all but the last part is gone through twice.
        let mut none = Text { file: None, text: Vec::new() };
        let clauses = it.clauses(&mut none)?;
        it.costs(&mut none)?;
        it.variables(&mut none)?;
        it.grouped(&mut none)?;
        it.counted(&mut none)?;
        let answers = it.answers(&mut none)?;
        it.table(&mut none)?;

        let mut out = Text { file: Some(file), text: Vec::with_capacity(2 * FULL) };
        out.add(match goal {
            _ if end.is_none() => "goal some\n",
            Goal::All | Goal::Optimum(None) => "goal all\n",
            Goal::Optimum(Some(_)) => "goal optimum\n",
            Goal::Optima => "goal optima\n",
        });
        out.head("sums", it.sums.all.len());
        for sum in it.sums.all.iter() {
            out.add(":- 0<=");
            out.add(&names.sums[*sum]);
            out.add(".\n");
            out.pass()?;
        }
        out.head("atoms", it.atoms.all.len());
        it.table(&mut out)?;
        out.head("answers", answers);
        it.answers(&mut out)?;
        out.head("lists", it.used_lists.all.len());
        it.counted(&mut out)?;
        out.head("groups", it.groups.all.len());
        it.grouped(&mut out)?;
        out.head("variables", it.vars.all.len());
        it.variables(&mut out)?;
        out.head("costs", it.versions.all.len());
        it.costs(&mut out)?;
        out.head("clauses", clauses);
        it.clauses(&mut out)?;
        out.add("proof\n");
        it.follows(&mut out)?;
        out.flush()
    }
}

/// How much text is kept until it goes to the file.
const FULL: usize = 1 << 16;

/// Text on its way to a file, or to nowhere.
struct Text<'a> {
    file: Option<&'a mut dyn Write>,
    text: Vec<u8>,
}

impl Text<'_> {
    fn add(&mut self, it: &str) {
        if self.file.is_some() {
            self.text.extend_from_slice(it.as_bytes());
        }
    }

    fn number(&mut self, mut it: usize) {
        if self.file.is_none() {
            return;
        }
        let mut digits = [0u8; 20];
        let mut at = digits.len();
        loop {
            at -= 1;
            digits[at] = b'0' + (it % 10) as u8;
            it /= 10;
            if it == 0 {
                break;
            }
        }
        self.text.extend_from_slice(&digits[at..]);
    }

    /// A blank and a number.
    fn then(&mut self, it: usize) {
        self.add(" ");
        self.number(it);
    }

    fn head(&mut self, name: &str, count: usize) {
        self.add(name);
        self.then(count);
        self.add("\n");
    }

    fn flush(&mut self) -> Result<()> {
        if let Some(file) = &mut self.file {
            file.write_all(&self.text)?;
        }
        self.text.clear();
        Ok(())
    }

    /// Writes what there is once it is enough.
    fn pass(&mut self) -> Result<()> {
        if self.text.len() < FULL { Ok(()) } else { self.flush() }
    }
}

/// The parts of a proof. Each gives numbers to what it is the first to use.
struct Writer<'a> {
    log: &'a Log,
    meanings: &'a [Meaning],
    lists: &'a [Vec<usize>],
    names: &'a Names<'a>,
    goal: &'a Goal,
    is_used: Vec<bool>,
    /// The number of each clause in the proof.
    place: Vec<u32>,
    vars: Numbers,
    groups: Numbers,
    versions: Numbers,
    atoms: Numbers,
    sums: Numbers,
    used_lists: Numbers,
}

impl Writer<'_> {
    /// The clauses that hold for other reasons than that they follow. It gives how many there are.
    fn clauses(&mut self, out: &mut Text) -> Result<usize> {
        let mut count = 0;
        for i in 0..self.log.len() {
            if !self.is_used[i] {
                continue;
            }
            let (kind, lits) = self.log.step(i);
            if kind == FOLLOWS {
                continue;
            }
            count += 1;
            if out.file.is_some() {
                out.text.push(kind);
                self.vars.lits(lits, out);
            }
            let mut rest = self.log.rest(lits, kind);
            if rest.left > 0 || kind == LOOP {
                out.add(" 0");
            }
            match kind {
                LOOP => {
                    for atom in rest {
                        out.then(self.atoms.of(atom));
                    }
                }
                ITEM | NEXT => {
                    out.then(self.sums.of(rest.read()));
                    out.then(rest.read());
                }
                COST => out.then(self.versions.of(rest.read())),
                ANSWER => out.then(rest.read() + 1),
                _ => {}
            }
            out.add("\n");
            out.pass()?;
        }
        Ok(count)
    }

    /// The clauses that follow from others, as LRAT has them.
    fn follows(&mut self, out: &mut Text) -> Result<()> {
        for i in 0..self.log.len() {
            if !self.is_used[i] {
                continue;
            }
            let (kind, lits) = self.log.step(i);
            if kind != FOLLOWS {
                continue;
            }
            out.number(self.place[i] as usize);
            self.vars.lits(lits, out);
            out.add(" 0");
            for it in self.log.rest(lits, kind) {
                out.then(self.place[i - it] as usize);
            }
            out.add(" 0\n");
            out.pass()?;
        }
        Ok(())
    }

    fn costs(&mut self, out: &mut Text) -> Result<()> {
        for version in self.versions.all.iter() {
            out.add("v");
            for step in self.log.versions[*version].iter() {
                out.then(step.level + 1);
                out.then(self.groups.of(step.group));
                out.add(&format!(" {}", step.weight));
                for var in step.outputs.iter() {
                    out.then(self.vars.of(*var));
                }
                out.add(" 0");
            }
            out.add("\n");
            out.pass()?;
        }
        Ok(())
    }

    fn variables(&mut self, out: &mut Text) -> Result<()> {
        for var in self.vars.all.iter() {
            match &self.meanings[*var] {
                Meaning::Atom(atom) => {
                    out.add("a");
                    out.then(self.atoms.of(*atom));
                }
                Meaning::All(all) => {
                    out.add("b");
                    for (atom, is_true) in all.iter() {
                        out.add(if *is_true { " " } else { " -" });
                        out.number(self.atoms.of(*atom));
                    }
                }
                Meaning::Never => out.add("n"),
                Meaning::Count(list, of, least) => {
                    out.add("c");
                    out.then(self.used_lists.of(*list));
                    out.then(*of);
                    out.then(*least);
                }
                Meaning::Tally(group, least) => {
                    out.add("u");
                    out.then(self.groups.of(*group));
                    out.then(*least);
                }
            }
            out.add("\n");
            out.pass()?;
        }
        Ok(())
    }

    fn grouped(&mut self, out: &mut Text) -> Result<()> {
        for group in self.groups.all.iter() {
            out.add("g");
            self.vars.lits(self.log.groups[*group].iter().copied(), out);
            out.add("\n");
            out.pass()?;
        }
        Ok(())
    }

    fn counted(&mut self, out: &mut Text) -> Result<()> {
        for list in self.used_lists.all.iter() {
            out.add("s");
            for atom in self.lists[*list].iter() {
                out.then(self.atoms.of(*atom));
            }
            out.add("\n");
            out.pass()?;
        }
        Ok(())
    }

    /// It gives how many there are.
    fn answers(&mut self, out: &mut Text) -> Result<usize> {
        let mut count = 0;
        for i in 0..self.log.len() {
            let (kind, lits) = self.log.step(i);
            if kind != ANSWER {
                continue;
            }
            count += 1;
            out.add("t");
            for lit in lits {
                if lit % 2 == 1 {
                    out.then(self.atoms.of(lit / 2));
                }
            }
            out.add("\n");
            out.pass()?;
        }
        if let Goal::Optimum(Some(best)) = self.goal {
            count = 1;
            out.add("t");
            for atom in best.iter() {
                out.then(self.atoms.of(*atom));
            }
            out.add("\n");
        }
        Ok(count)
    }

    fn table(&mut self, out: &mut Text) -> Result<()> {
        for atom in self.atoms.all.iter() {
            match self.names.hidden.of(*atom) {
                Hidden::No => {
                    // That of a cost is as in `:~. [1@0]`, also if the search ignores what answers cost.
                    if self.names.atoms[*atom].starts_with('[') {
                        out.add(":~.");
                        out.add(&self.names.atoms[*atom]);
                    } else {
                        out.add(&self.names.atoms[*atom]);
                        out.add(".");
                    }
                }
                Hidden::Item(sum, at) => {
                    out.add("#item");
                    out.then(self.sums.of(sum));
                    out.then(at);
                }
                Hidden::Sum(sum, count, least) => {
                    out.add("#sum");
                    out.then(self.sums.of(sum));
                    out.add(&format!(" {count} {least}"));
                }
            }
            out.add("\n");
            out.pass()?;
        }
        Ok(())
    }

    /// Numbers all variables that the proof needs, the older ones first, so that groups are about earlier variables.
    fn number(&mut self) {
        let (log, meanings) = (self.log, self.meanings);
        let mut is_needed = vec![false; meanings.len()];
        let mut is_named = vec![false; log.versions.len()];
        for i in 0..log.len() {
            if !self.is_used[i] {
                continue;
            }
            let (kind, lits) = log.step(i);
            for lit in lits {
                is_needed[lit / 2] = true;
            }
            if kind == COST {
                is_named[log.rest(lits, kind).read()] = true;
            }
        }
        for (version, _) in log.versions.iter().zip(is_named.iter()).filter(|it| *it.1) {
            for step in version.iter() {
                for var in step.outputs.iter() {
                    is_needed[*var] = true;
                }
            }
        }
        for var in (0..meanings.len()).rev() {
            if let (true, Meaning::Tally(group, _)) = (is_needed[var], &meanings[var]) {
                for lit in log.groups[*group].iter() {
                    is_needed[*lit / 2] = true;
                }
            }
        }
        for var in 0..meanings.len() {
            if is_needed[var] {
                self.vars.of(var);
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

    fn lits(&mut self, lits: impl Iterator<Item = Lit>, out: &mut Text) {
        for lit in lits {
            out.add(if lit % 2 == 0 { " " } else { " -" });
            out.number(self.of(lit / 2));
        }
    }
}
