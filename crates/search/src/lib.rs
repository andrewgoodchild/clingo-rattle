//! Looks for stable models of a ground program. Nothing here is trusted by the proof of `stable`,
//! which checks each answer.
//!
//! Each atom is true exactly if a body that supports it is, which clauses say. `loops` rules out atoms that only
//! support each other. `sums` tells what atoms about sums say, in place of the rules for them if those are
//! many. If there are disjunctions, `smaller` tells whether a set is minimal. If answers have costs, `costs` rules out those that cost too much.
//!
//! There are two ways to the least cost, which take turns, so that a problem takes at most about twice as long as with the
//! better one. They share only the best answer. One looks for ever cheaper answers. The other assumes that nothing that
//! costs more is true, and raises what an answer costs at least each time that this fails. It gets less time if it has far
//! to go.

mod cards;
mod costs;
mod fast;
mod heap;
mod inner;
pub mod helpers;
mod lemmas;
mod loops;
mod proof;
mod smaller;
mod solver;
mod sums;
mod tallies;
mod team;

use cards::Cards;
use costs::Costs;
pub use lemmas::Sink;
pub use helpers::{Checks, Helper, Hint, Linear, Modifier, View};
use helpers::{Acyclic, Helped};
use inner::{Found, Inner};
use loops::Loops;
use minimal::{Either, Step};
use proof::{Goal, Log, Meaning, Why};
pub use proof::{Hidden, Kinds, Names, Parts};
pub use team::{Crew, Job, manner};
pub use solver::{Lit, Solver, Value, negate};
use solver::NONE;
use stable::{Head, Rule};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use sums::Sums;
use tables::{Ids, Lists, components, hash};
use tallies::Tallies;

/// How many conflicts it may take to make a core smaller.
const SHRINKING: usize = 1000;

/// How many clauses one way to the least cost looks at before it is the other's turn. Each has half as much again the next
/// time.
const TURN: usize = if team::IS_HASTY { 4 } else { 500_000 };

/// A least cost is far from the best answer if it would take more turns like the last one than this, or more groups.
const FAR: i64 = 20;
/// How many times as much work the other way does then.
const SHARE: usize = 4;

/// The strongly connected components of a graph, where each node has a list of others.
pub fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    components::find(edges)
}

pub struct Answer {
    /// For each atom, whether it is true.
    pub model: Vec<bool>,
    /// Rules that derive each true atom from those before it, if there are no disjunctions.
    pub order: Vec<usize>,
    /// Otherwise, why no smaller set would do.
    pub steps: Vec<Step>,
    /// What it costs, by priority, with the highest one first.
    pub costs: Vec<i64>,
    /// With `Mode::Brave` and `Mode::Cautious`, what is known so far of each of the setup's atoms.
    pub known: Option<Vec<bool>>,
}

/// What to look for.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Mode {
    #[default]
    Answers,
    /// What is true in some answer.
    Brave,
    /// What is true in all.
    Cautious,
}

/// What else a search has to keep to. A proof can't tell of any of this.
#[derive(Default, Clone)]
pub struct Setup {
    pub assumptions: Vec<Lit>,
    /// From, to, and the literal that says that the edge is there.
    pub edges: Vec<(usize, usize, Lit)>,
    pub hints: Vec<Hint>,
    pub helpers: Vec<Box<dyn Helper>>,
    /// Answers that differ only elsewhere count as one. The other modes are about these too.
    pub project: Option<Vec<usize>>,
    pub mode: Mode,
    /// Whether costs only are shown, and nothing cheaper is looked for.
    pub is_listing: bool,
    /// Answers may cost no more than this.
    pub bound: Option<Vec<i64>>,
    /// Clauses that aren't in the program.
    pub clauses: Vec<Vec<Lit>>,
    pub linear: Vec<Linear>,
    /// So many variables come right after the one that is always true. Nothing is about them but what else is here.
    pub extra: usize,
    /// How many threads may work on it, and where they come from. With helpers of others it is just one.
    pub threads: usize,
    pub crew: Option<Arc<dyn Crew>>,
    /// Another thread sets it to end the search.
    pub stop: Option<Arc<AtomicBool>>,
    /// Whether to find out what holds in all answers, as far as propagation tells.
    pub is_settling: bool,
    /// Whether `find_optima` will be asked for all answers of the least cost.
    pub is_two_step: bool,
    /// Where to tell what was learned.
    pub lemmas: Option<Arc<dyn Sink>>,
}

impl Setup {
    fn is_plain(&self) -> bool {
        self.assumptions.is_empty()
            && self.edges.is_empty()
            && self.hints.is_empty()
            && self.helpers.is_empty()
            && self.project.is_none()
            && self.mode == Mode::Answers
            && !self.is_listing
            && self.bound.is_none()
            && self.clauses.is_empty()
            && self.linear.is_empty()
    }
}

/// How much work a search was.
#[derive(Clone, Copy, Default, Debug)]
pub struct Effort {
    pub choices: usize,
    pub conflicts: usize,
    pub restarts: usize,
    pub variables: usize,
    /// How many threads may work on it, and which of them found out how it ends.
    pub threads: usize,
    pub winner: usize,
    /// How many seconds all threads but the first were at work.
    pub helped: f64,
}

pub struct Search<'a> {
    ways: Vec<Way<'a>>,
    /// Whose turn it is.
    now: usize,
    names: &'a Names<'a>,
    is_proving: bool,
    /// What ways did that are gone.
    spent: Effort,
    /// There is only one way.
    is_single: bool,
    /// The least cost that was known when the way that raises it had its last turn, and whether that is far from the best
    /// answer.
    rose: Vec<i64>,
    is_far: bool,
    threads: usize,
    /// Where threads come from, if there is to be more than one.
    crew: Option<Arc<dyn Crew>>,
    /// Whether each thread has a way of its own, and how long the next round is.
    is_team: bool,
    round: usize,
    winner: usize,
    helped: f64,
    pub is_stopped: bool,
}

enum Event {
    Answer(Answer),
    /// There are no more answers.
    Done,
    /// Its turn is over.
    Pause,
    Stopped,
}

/// What can tell why it set a literal, once that matters.
#[derive(Clone)]
struct Counters {
    costs: Costs,
    sums: Sums,
    cards: Cards,
    tallies: Tallies,
}

impl Counters {
    /// For a solver that only has clauses.
    fn none() -> Counters {
        Counters { costs: Costs::new(Vec::new()), sums: Sums::new(&[], &Kinds::new([].into_iter()), &[]), cards: Cards::new(), tallies: Tallies::new() }
    }
}

#[derive(Clone)]
struct Way<'a> {
    rules: &'a [Rule],
    eithers: &'a [Either],
    /// If there are disjunctions, for each atom the rules that it is a head of.
    rules_of: Vec<Vec<Support>>,
    names: &'a Names<'a>,
    atoms: usize,
    solver: Solver,
    loops: Loops,
    /// What the variables of bodies stand for, if someone wants to know what was learned.
    bodies: lemmas::Meanings,
    /// The atoms that `inner` is about, the number of each atom's loop, and what finds those of them without support.
    in_inner: Vec<usize>,
    loop_of: Vec<usize>,
    inner: Option<Inner>,
    /// Whether it looks before all variables are set, since it found something the last time.
    is_looking: bool,
    /// For `lost_clause`, the place of each atom in its list.
    marks: Vec<u32>,
    counters: Counters,
    /// Whether it assumes that nothing that costs more is true, as `assumed` says.
    is_rising: bool,
    assumed: Vec<Lit>,
    /// So many of these are true, unless it has gone back since.
    checked: usize,
    /// What the best answer so far costs.
    best: Option<Vec<i64>>,
    goal: Goal,
    /// The atoms that have names.
    meanings: Vec<Meaning>,
    lists: Vec<Vec<usize>>,
    /// How many answers it has found.
    answers: usize,
    /// The clauses that rule out the last answers, each with what was decided for it, and how often clauses had moved.
    excluded: Vec<(usize, Vec<Lit>)>,
    moves: usize,
    /// Whether nothing had to be decided for the last one, so that there is no other.
    was_forced: bool,
    restarts: usize,
    until_restart: usize,
    /// How long its next turn is.
    turn: usize,
    /// How many conflicts there are before the first restart, and whether each next one takes half as many again. Otherwise
    /// they go by Luby's sequence.
    pace: usize,
    is_slowing: bool,
    /// What says that another thread has ended the round.
    halt: Option<Arc<AtomicBool>>,
    seat: Option<team::Seat>,
    /// So many of the first variables mean the same in each way.
    shared: usize,
    setup: Setup,
    helpers: Vec<Helped>,
    /// So many of the setup's assumptions are true, unless it has gone back since.
    held: usize,
    /// Which of the assumptions contradict each other, once the search has ended because of that.
    core: Vec<Lit>,
    is_refuted: bool,
    known: Option<Vec<bool>>,
    /// A clause that is false.
    pending: Option<usize>,
    /// Variables that hints want last.
    late: Vec<usize>,
    settled: Option<Vec<Option<bool>>>,
    /// With helpers of others, or if someone wants to know what was learned, the first assumption, which says that an answer has to be new and cheaper than the best one.
    /// What is learned from that tells so, and once it is dropped, the search can go on with the same solver.
    tag: Lit,
    /// For each atom, the rules whose bodies need it, once an answer was found.
    needed_by: Option<Lists>,
}

/// A rule that an atom is a head of.
#[derive(Clone)]
struct Support {
    /// Those of `eithers` come after the others.
    rule: usize,
    /// What the rule needs for this head.
    body: Lit,
}

struct Builder<'a> {
    solver: Solver,
    /// A literal that is always true.
    yes: Lit,
    bodies: Bodies,
    /// What each atom without a name stands for, if it isn't about a sum. This and `is_wish` are only for proofs.
    hidden: Vec<Option<Meaning>>,
    /// Which atoms are about sums.
    kinds: &'a Kinds,
    /// Which of them the ground program's text has as `a : c`.
    is_wish: Vec<bool>,
    /// If a body has this sum, then it comes before the others in the meaning.
    leading: usize,
    /// What each variable means, if a proof is wanted.
    meanings: Vec<Meaning>,
    /// The atoms that are counted.
    lists: Vec<Vec<usize>>,
    /// The bounds of choices, if no proof is wanted.
    cards: Cards,
}

/// The different bodies of rules.
pub struct Bodies {
    lits: Vec<Lit>,
    /// The atoms of each, first the positive ones.
    atoms: Lists,
    /// How many of these are positive.
    counts: Vec<u32>,
    ids: Ids,
}

fn body_hash(count: usize, atoms: impl Iterator<Item = u32>) -> u64 {
    hash(count as u32, atoms)
}

impl Bodies {
    pub fn len(&self) -> usize {
        self.lits.len()
    }

    /// The literal that says whether it holds.
    pub fn lit(&self, body: usize) -> Lit {
        self.lits[body]
    }

    /// The literals that it consists of.
    fn all(&self, body: usize) -> Vec<Lit> {
        let count = self.counts[body] as usize;
        self.atoms.of(body).iter().enumerate().map(|(i, it)| 2 * *it as usize + (i >= count) as usize).collect()
    }

    pub fn pos(&self, body: usize) -> &[u32] {
        &self.atoms.of(body)[..self.counts[body] as usize]
    }

    fn find(&self, hash: u64, rule: &Rule) -> Option<usize> {
        let is_it = |it: u32| {
            let all = self.atoms.of(it as usize);
            self.counts[it as usize] as usize == rule.pos.len()
                && all.len() == rule.pos.len() + rule.neg.len()
                && all.iter().zip(rule.pos.iter().chain(rule.neg.iter())).all(|(a, b)| *a as usize == *b)
        };
        self.ids.find(hash, is_it).map(|it| it as usize)
    }

    fn add(&mut self, hash: u64, rule: &Rule, lit: Lit) -> usize {
        let id = self.lits.len();
        self.lits.push(lit);
        self.counts.push(rule.pos.len() as u32);
        self.atoms.push(rule.pos.iter().chain(rule.neg.iter()).copied());
        let (atoms, counts) = (&self.atoms, &self.counts);
        self.ids.add(hash, id as u32, |it| body_hash(counts[it as usize] as usize, atoms.of(it as usize).iter().copied()));
        id
    }
}

/// The bodies of each atom, each once and in order.
fn grouped(atoms: usize, mut pairs: Vec<(u32, u32)>) -> Lists {
    pairs.sort();
    pairs.dedup();
    Lists::from(atoms, |add| pairs.iter().for_each(|it| add(it.0 as usize, it.1 as usize)))
}

/// An atom without a name that isn't about a sum stands for `not` of another, or else a constant is left of that.
fn hidden(rules: &[Rule], names: &Names) -> Vec<Option<Meaning>> {
    let mut out = Vec::new();
    for (atom, is_named) in names.is_named.iter().enumerate() {
        out.push(if !is_named && names.hidden.of(atom) == Hidden::No { Some(Meaning::Never) } else { None });
    }
    for rule in rules.iter() {
        if let Head::Atom(atom) = &rule.head {
            if out[*atom].is_some() {
                out[*atom] = Some(Meaning::All(rule.neg.iter().map(|it| (*it, false)).collect()));
            }
        }
    }
    out
}

impl<'a> Builder<'a> {
    fn add_var(&mut self, meaning: Meaning) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(meaning);
        }
        self.solver.add_var()
    }

    /// What a body means, without atoms that have no names.
    fn meaning(&self, rule: &Rule) -> Meaning {
        let mut all: Vec<(usize, bool)> = Vec::new();
        if self.solver.log.is_none() {
            return Meaning::Never;
        }
        // Sums come last, and those of conditional literals after all others, as in the ground program's text.
        let is_plain = |it: &usize| self.kinds.of(*it) == Hidden::No;
        for atom in rule.pos.iter().filter(|it| is_plain(*it)) {
            match &self.hidden[*atom] {
                None => all.push((*atom, true)),
                Some(Meaning::All(of)) if of.is_empty() => {}
                Some(Meaning::All(of)) => all.push((of[0].0, false)),
                Some(_) => return Meaning::Never,
            }
        }
        let mut sums: Vec<(usize, bool)> = Vec::new();
        sums.extend(rule.pos.iter().filter(|it| !is_plain(*it) && !self.is_wish[**it]).map(|it| (*it, true)));
        for atom in rule.neg.iter() {
            if !is_plain(atom) {
                sums.insert(if *atom == self.leading { 0 } else { sums.len() }, (*atom, false));
                continue;
            }
            match &self.hidden[*atom] {
                None => all.push((*atom, false)),
                Some(Meaning::All(of)) if of.is_empty() => return Meaning::Never,
                Some(Meaning::All(of)) if is_plain(&of[0].0) => all.push((of[0].0, true)),
                Some(Meaning::All(of)) => sums.push((of[0].0, true)),
                Some(_) => {}
            }
        }
        all.append(&mut sums);
        all.extend(rule.pos.iter().filter(|it| self.is_wish[**it]).map(|it| (*it, true)));
        Meaning::All(all)
    }

    /// Whether the body has `not` of an atom without a name that is always true. The ground program's text omits that rule.
    fn is_omitted(&self, rule: &Rule) -> bool {
        match self.meaning(rule) {
            Meaning::Never => true,
            _ => false,
        }
    }

    fn body(&mut self, rule: &Rule) -> usize {
        let hash = body_hash(rule.pos.len(), rule.pos.iter().chain(rule.neg.iter()).map(|it| *it as u32));
        if let Some(it) = self.bodies.find(hash, rule) {
            return it;
        }
        let mut lits: Vec<Lit> = Vec::new();
        lits.extend(rule.pos.iter().map(|it| 2 * *it));
        lits.extend(rule.neg.iter().map(|it| 2 * *it + 1));
        let lit = if lits.is_empty() {
            self.yes
        } else if lits.len() == 1 {
            lits[0]
        } else {
            let meaning = self.meaning(rule);
            let lit = 2 * self.add_var(meaning);
            let mut all = vec![lit];
            for it in lits {
                self.solver.add(&[negate(lit), it], Why::Meaning);
                all.push(negate(it));
            }
            self.solver.add(&all, Why::Meaning);
            lit
        };
        self.bodies.add(hash, rule, lit)
    }

    /// Says that a body is false, without a variable for it unless it has one.
    fn forbid(&mut self, rule: &Rule, why: Why) {
        if self.solver.is_closed {
            // The log ends with this.
            return;
        }
        let hash = body_hash(rule.pos.len(), rule.pos.iter().chain(rule.neg.iter()).map(|it| *it as u32));
        if let Some(it) = self.bodies.find(hash, rule) {
            self.solver.add(&[negate(self.bodies.lit(it))], why);
            return;
        }
        let mut clause: Vec<Lit> = Vec::new();
        clause.extend(rule.pos.iter().map(|it| 2 * *it + 1));
        clause.extend(rule.neg.iter().map(|it| 2 * *it));
        if self.solver.log.is_none() {
            self.solver.add(&clause, why);
            return;
        }
        if clause.len() < 2 {
            let clause = if clause.is_empty() { vec![negate(self.yes)] } else { clause };
            self.solver.add(&clause, why);
            return;
        }
        // Only the proof has a variable for the body.
        let meaning = self.meaning(rule);
        let body = 2 * self.add_var(meaning);
        self.solver.fix(body / 2);
        let no = self.solver.note(&[negate(body)], why);
        let mut whole = vec![body];
        whole.extend_from_slice(&clause);
        let whole = self.solver.note(&whole, Why::Meaning);
        self.solver.add(&clause, Why::Follows(vec![no, whole]));
    }

    /// Literals that say whether at least 1, 2 and up to `most` of these are true. Each is fixed by them.
    fn count(&mut self, atoms: &[usize], most: usize) -> Vec<Lit> {
        let list = self.lists.len();
        self.lists.push(atoms.to_vec());
        let no = negate(self.yes);
        let mut row = vec![no; most + 1];
        row[0] = self.yes;
        for i in 0..atoms.len() {
            let lit = 2 * atoms[i];
            let mut next = row.clone();
            for j in 1..=most {
                let (same, less) = (row[j], row[j - 1]);
                if less == no {
                    break;
                }
                let it = 2 * self.add_var(Meaning::Count(list, i + 1, j));
                self.solver.add(&[negate(same), it], Why::Count);
                self.solver.add(&[negate(less), negate(lit), it], Why::Count);
                self.solver.add(&[negate(it), same, less], Why::Count);
                self.solver.add(&[negate(it), same, lit], Why::Count);
                next[j] = it;
            }
            row = next;
        }
        row
    }

    fn bounds(&mut self, body: Lit, atoms: &[usize], lower: usize, upper: usize, is_omitted: bool) {
        let why = || if is_omitted { Why::Meaning } else { Why::Bounds };
        let lits: Vec<Lit> = atoms.iter().map(|it| 2 * *it).collect();
        let not_body = negate(body);
        if lower > lits.len() || lower > upper {
            self.solver.add(&[not_body], why());
            return;
        }
        if lower == 1 {
            let mut all = vec![not_body];
            all.extend_from_slice(&lits);
            self.solver.add(&all, why());
        }
        let mut most = if lower > 1 { lower } else { 0 };
        if upper == 0 {
            for it in lits.iter() {
                self.solver.add(&[not_body, negate(*it)], why());
            }
        } else if upper == 1 && lits.len() <= 6 {
            for i in 0..lits.len() {
                for j in 0..i {
                    self.solver.add(&[not_body, negate(lits[i]), negate(lits[j])], why());
                }
            }
        } else if upper < lits.len() {
            most = most.max(upper + 1);
        }
        if most == 0 {
            return;
        }
        if self.solver.log.is_none() {
            if lower > 1 {
                self.cards.add(body, lits.iter().map(|it| negate(*it)), lits.len() - lower);
            }
            if upper < most {
                self.cards.add(body, lits.iter().copied(), upper);
            }
            return;
        }
        let row = self.count(atoms, most);
        if lower > 1 {
            self.solver.add(&[not_body, row[lower]], why());
        }
        if upper < most {
            self.solver.add(&[not_body, negate(row[upper + 1])], why());
        }
    }
}

/// Why the clauses hold that say what an atom about a sum means.
fn defined(kind: Hidden) -> Option<Why> {
    match kind {
        Hidden::No => None,
        Hidden::Item(sum, at) => Some(Why::Item(sum, at)),
        Hidden::Sum(sum, count, _) => Some(Why::Next(sum, count - 1)),
    }
}

/// If a sum has more atoms than this for each of its items, then `Sums` works it out in proofs too. With fewer, its rules
/// make for a shorter proof.
const MOST_TOTALS: usize = 10;

/// Whether `Sums` works out what this atom says.
fn is_native(kind: Hidden, natives: &[bool]) -> bool {
    match kind {
        Hidden::Sum(sum, _, _) => natives[sum],
        _ => false,
    }
}

fn natives(names: &Names, is_proving: bool) -> Vec<bool> {
    let mut counts = vec![0; names.weights.len()];
    for (_, it) in names.hidden.iter() {
        if let Hidden::Sum(sum, _, _) = it {
            counts[sum] += 1;
        }
    }
    // Only rules can tell what depends on itself.
    (0..counts.len()).map(|it| !names.recursive[it] && counts[it] > if is_proving { MOST_TOTALS * names.weights[it].len() } else { 0 }).collect()
}

/// The number of each atom's loop, where an atom leads to what its rules need. One that is in no loop has a number of its
/// own.
fn loops_of(rules: &[Rule], eithers: &[Either], atoms: usize) -> Vec<usize> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); atoms];
    for rule in rules.iter() {
        match &rule.head {
            Head::Constraint => {}
            Head::Atom(atom) => edges[*atom].extend_from_slice(&rule.pos),
            Head::Among(choice) => choice.atoms.iter().for_each(|it| edges[*it].extend_from_slice(&rule.pos)),
        }
    }
    for it in eithers.iter() {
        it.heads.iter().for_each(|atom| edges[*atom].extend_from_slice(&it.pos));
    }
    let mut out = vec![0; atoms];
    for (i, all) in components::find(&edges).iter().enumerate() {
        all.iter().for_each(|it| out[*it] = i);
    }
    out
}

/// The atoms that a rule needs. Those of `eithers` have numbers after the others.
fn pos_of<'a>(rules: &'a [Rule], eithers: &'a [Either], i: usize) -> &'a [usize] {
    match rules.get(i) {
        Some(it) => &it.pos,
        None => &eithers[i - rules.len()].pos,
    }
}

/// How many conflicts there are before this restart, if each takes half as many again as the one before.
fn slow(pace: usize, restart: usize) -> usize {
    let mut out = pace;
    for _ in 0..restart.min(50) {
        out += out / 2;
    }
    out
}

/// The restarts' lengths: 1, 1, 2, 1, 1, 2, 4, ..
fn luby(mut i: usize) -> usize {
    loop {
        let mut size = 1;
        while size < i + 1 {
            size = 2 * size + 1;
        }
        if size == i + 1 {
            return (size + 1) / 2;
        }
        i -= size / 2;
    }
}

impl<'a> Search<'a> {
    /// With `is_proving`, `write_proof` can tell why there are no more answers. If answers have costs, each is cheaper than the
    /// one before.
    pub fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool) -> Search<'a> {
        Search::with(rules, eithers, names, is_proving, Setup::default())
    }

    pub fn with(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool, setup: Setup) -> Search<'a> {
        let has_costs = !names.costs.is_empty();
        let is_single = !setup.is_plain();
        let threads = setup.threads;
        let crew = setup.crew.clone().filter(|_| threads > 1);
        Search {
            ways: vec![Way::new(rules, eithers, names, is_proving, has_costs && !is_single, setup)],
            now: 0,
            names,
            is_proving,
            is_single,
            is_stopped: false,
            rose: Vec::new(),
            is_far: false,
            threads,
            crew,
            is_team: false,
            round: 0,
            winner: 0,
            helped: 0.0,
            spent: Effort::default(),
        }
    }

    fn effort_of(way: &Way) -> Effort {
        Effort { choices: way.solver.choices, conflicts: way.solver.conflicts, restarts: way.restarts, variables: way.solver.var_count(), ..Effort::default() }
    }

    pub fn effort(&self) -> Effort {
        let mut out = self.spent;
        (out.threads, out.winner, out.helped) = (self.threads.max(1), self.winner, self.helped);
        for it in self.ways.iter() {
            let own = Search::effort_of(it);
            out.choices += own.choices;
            out.conflicts += own.conflicts;
            out.restarts += own.restarts;
            out.variables = own.variables;
        }
        out
    }

    /// What each atom is in all answers, as far as that was known when the first one was found.
    pub fn settled(&self) -> Option<&Vec<Option<bool>>> {
        self.ways.iter().find_map(|it| it.settled.as_ref())
    }

    /// What answers were found to cost at least, one after the other.
    pub fn lowers(&self) -> Vec<Vec<i64>> {
        if self.ways[0].is_rising { self.ways[0].counters.costs.lowers() } else { Vec::new() }
    }

    /// Which assumptions contradict each other, once there are no more answers. Without any, there would be none either way.
    pub fn core(&self) -> &[Lit] {
        &self.ways[self.now].core
    }

    /// Rules out answers in which all of these are false, from now on.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        for way in self.ways.iter_mut() {
            way.setup.clauses.push(lits.to_vec());
            way.solver.add_later(lits);
        }
    }

    /// The solver, for example to see what is settled already.
    pub fn solver(&self) -> &Solver {
        &self.ways[self.now].solver
    }

    /// Tells the helpers that all is undone.
    pub fn finish(&mut self) {
        for way in self.ways.iter_mut() {
            way.finish();
        }
    }

    /// The next answer, or `None` once there are no more.
    pub fn next(&mut self) -> Option<Answer> {
        loop {
            if self.is_team {
                match self.play() {
                    team::Outcome::Answer(it) => return Some(it),
                    team::Outcome::Done => return None,
                    team::Outcome::Stopped => {
                        self.is_stopped = true;
                        return None;
                    }
                    team::Outcome::Nothing => continue,
                }
            }
            match self.ways[self.now].next() {
                Event::Answer(it) => {
                    self.tell_cost(&it);
                    return Some(it);
                }
                Event::Done => return None,
                Event::Stopped => {
                    self.is_stopped = true;
                    return None;
                }
                Event::Pause => {}
            }
            if self.is_single || !self.ways[self.now].goal.is_optimum() {
                if self.may_team() {
                    self.start_team();
                }
                continue;
            }
            if self.ways.len() == 1 {
                let first = &self.ways[0];
                let setup = Setup {
                    stop: first.setup.stop.clone(),
                    clauses: first.setup.clauses.clone(),
                    is_settling: first.setup.is_settling,
                    is_two_step: first.setup.is_two_step,
                    threads: first.setup.threads,
                    crew: first.setup.crew.clone(),
                    lemmas: first.setup.lemmas.clone(),
                    ..Setup::default()
                };
                let mut other = Way::new(first.rules, first.eithers, self.names, self.is_proving, false, setup);
                if let Some(costs) = &first.best {
                    other.improve(first.goal.clone(), costs);
                }
                self.ways.push(other);
            }
            self.note_rise();
            // One that has far to go gets a part of the time only.
            let stays = self.now == 1 && self.is_far && self.ways[1].solver.work < SHARE * self.ways[0].solver.work;
            if !stays {
                self.now = 1 - self.now;
            }
            if self.may_team() && self.ways.iter().map(|it| it.solver.work).sum::<usize>() > team::ALONE {
                self.start_team();
            }
        }
    }

    /// Finds out whether the way that raises the least cost is still far from the best answer, once its turn is over.
    fn note_rise(&mut self) {
        let Some(best) = self.ways.get(1).and_then(|it| it.best.as_ref()) else { return };
        if self.now != 0 || !self.ways[0].is_rising {
            return;
        }
        let costs = &self.ways[0].counters.costs;
        let now = costs.least();
        let level = (0..now.len()).find(|it| now[*it] != best[*it]).unwrap_or(0);
        if let (Some(before), Some(step)) = (self.rose.get(level), costs.last_step()) {
            let gap = best[level] - now[level];
            self.is_far = gap > FAR * (now[level] - before).max(step);
        }
        self.rose = now.to_vec();
    }

    /// Tells the other ways what this answer costs.
    fn tell_cost(&mut self, answer: &Answer) {
        for i in 0..self.ways.len() {
            if i != self.now {
                let goal = self.ways[self.now].goal.clone();
                self.ways[i].improve(goal, &answer.costs);
            }
        }
    }

    /// Finds out what follows without a decision, before the search.
    pub fn simplify(&mut self) {
        let way = &mut self.ways[0];
        if !way.setup.is_settling || !way.helpers.is_empty() || way.solver.is_closed {
            return;
        }
        way.pending = way.settle();
        if way.pending.is_none() && !way.solver.is_closed {
            way.note_settled();
        }
    }

    /// Whether the last answer was the last one there is, as far as that shows without a search.
    pub fn is_spent(&mut self) -> bool {
        let way = &mut self.ways[self.now];
        // Consequences may be complete before the answers are. As clingo does, this only looks at the answers.
        if way.setup.mode == Mode::Answers && (way.solver.is_closed || way.is_refuted) {
            return true;
        }
        if self.is_proving || way.helpers.iter().any(|it| !it.is_built_in) {
            return false;
        }
        if way.was_forced {
            return true;
        }
        // Answers that only differ elsewhere were ruled out along with the last one.
        if way.goal.is_optimum() || way.setup.mode != Mode::Answers || way.setup.project.is_none() {
            return false;
        }
        way.finish();
        let is_false = |way: &Way| way.setup.assumptions.iter().any(|it| way.solver.value(*it) == Value::False);
        way.pending = way.settle();
        way.pending.is_some() || way.solver.is_closed || is_false(way)
    }

    /// Changes what to look for, before the first answer.
    pub fn look_for(&mut self, mode: Mode, project: Option<Vec<usize>>) {
        for way in self.ways.iter_mut() {
            way.setup.mode = mode;
            way.setup.project = project.clone();
        }
    }

    /// Looks for all answers that cost no more than this from now on, which has to be the least that one costs. It takes
    /// the way that found this out.
    pub fn find_optima(&mut self, costs: &[i64], mode: Mode, project: Option<Vec<usize>>) {
        self.finish();
        self.is_team = false;
        self.ways.iter_mut().for_each(|it| it.halt = None);
        // One that can take its bound back keeps all that it has learned.
        let is_open = |it: &Way| it.tag != NONE && !it.solver.is_closed;
        let next = if is_open(&self.ways[self.now]) { Some(self.now) } else { self.ways.iter().position(is_open) };
        if let Some(next) = next {
            self.keep_only(next);
            self.is_single = true;
            return self.ways[0].go_on(costs, mode, project);
        }
        let spent = self.effort();
        let is_rising = self.now == 0 && !self.is_single;
        let old = &mut self.ways[self.now];
        let (rules, eithers) = (old.rules, old.eithers);
        let mut setup = std::mem::take(&mut old.setup);
        setup.helpers = std::mem::take(&mut old.helpers).into_iter().filter(|it| !it.is_built_in).map(|it| it.helper).collect();
        setup.mode = mode;
        setup.project = project;
        let mut way = Way::new(rules, eithers, self.names, self.is_proving, is_rising, setup);
        way.counters.costs.limit(costs, false);
        way.goal = Goal::Optima;
        self.ways = vec![way];
        self.spent = spent;
        self.now = 0;
    }

    /// The priorities of costs, with the highest one first.
    pub fn priorities(&self) -> &[i64] {
        &self.ways[0].counters.costs.priorities
    }

    /// For each loop with several heads of a disjunction, the problem that says whether its atoms support each other. Before
    /// the search.
    pub fn testers(&mut self) -> Vec<String> {
        let way = &mut self.ways[0];
        way.pending = way.settle();
        let mut loops: Vec<usize> = way.in_inner.iter().map(|it| way.loop_of[*it]).collect();
        loops.sort();
        loops.dedup();
        loops.iter().map(|it| way.inner_of(&way.in_inner.iter().copied().filter(|atom| way.loop_of[*atom] == *it).collect::<Vec<usize>>()).text()).collect()
    }

    /// Whether it can prove that there are no more answers, once `next` has found none.
    pub fn has_proof(&self) -> bool {
        self.ways[self.now].solver.log.as_ref().is_some_and(|it| it.end().is_some())
    }

    /// Writes that proof.
    pub fn write_proof(&self, out: &mut dyn std::io::Write) -> std::io::Result<()> {
        let way = &self.ways[self.now];
        match &way.solver.log {
            Some(log) => log.write(&way.meanings, &way.lists, self.names, &way.goal, out),
            None => Ok(()),
        }
    }
}

impl<'a> Way<'a> {
    fn new(rules: &'a [Rule], eithers: &'a [Either], names: &'a Names<'a>, is_proving: bool, is_rising: bool, mut setup: Setup) -> Way<'a> {
        let atoms = names.hidden.len();
        let natives = natives(names, is_proving);
        let mut solver = Solver::new();
        solver.reserve(atoms + 1);
        if is_proving {
            solver.log = Some(Log::new());
        }
        let mut builder = Builder {
            solver,
            yes: 2 * atoms,
            bodies: Bodies { lits: Vec::new(), atoms: Lists::new(), counts: Vec::new(), ids: Ids::new() },
            hidden: if is_proving { hidden(rules, names) } else { Vec::new() },
            kinds: names.hidden,
            is_wish: (0..if is_proving { atoms } else { 0 }).map(|it| matches!(names.hidden.of(it), Hidden::Sum(sum, _, 0) if names.wishes[sum])).collect(),
            leading: NONE,
            meanings: Vec::new(),
            lists: Vec::new(),
            cards: Cards::new(),
        };
        for atom in 0..atoms {
            let meaning = match builder.hidden.get(atom).unwrap_or(&None) {
                None => Meaning::Atom(atom),
                Some(Meaning::All(of)) => Meaning::All(of.clone()),
                Some(_) => Meaning::Never,
            };
            let var = builder.add_var(meaning);
            if let Hidden::Sum(sum, count, _) = names.hidden.of(atom) {
                if natives[sum] && count < names.weights[sum].len() {
                    // Nothing in the search is about it.
                    builder.solver.fix(var);
                }
            }
        }
        builder.add_var(Meaning::All(Vec::new()));
        builder.solver.add(&[2 * atoms], Why::Meaning);
        for _ in 0..setup.extra {
            builder.add_var(Meaning::Never);
        }

        // Atoms, each with one of its bodies.
        let mut supports: Vec<(u32, u32)> = Vec::new();
        let mut rules_of: Vec<Vec<Support>> = Vec::new();
        rules_of.resize_with(if eithers.is_empty() { 0 } else { atoms }, Vec::new);
        // Constraints wait until it is known which bodies have variables.
        let mut forbidden: Vec<(usize, Why)> = Vec::new();
        for (i, rule) in rules[..rules.len() - names.extra].iter().enumerate() {
            if let Head::Atom(atom) = &rule.head {
                if is_native(names.hidden.of(*atom), &natives) {
                    continue;
                }
            }
            let is_omitted = is_proving && builder.is_omitted(rule);
            if let Head::Constraint = &rule.head {
                forbidden.push((i, if is_omitted { Why::Meaning } else { Why::Constraint }));
                continue;
            }
            let body = builder.body(rule);
            let lit = builder.bodies.lit(body);
            if !eithers.is_empty() {
                let heads = match &rule.head {
                    Head::Constraint => &[][..],
                    Head::Atom(atom) => std::slice::from_ref(atom),
                    Head::Among(choice) => &choice.atoms[..],
                };
                for atom in heads.iter() {
                    rules_of[*atom].push(Support { rule: i, body: lit });
                }
            }
            match &rule.head {
                Head::Constraint => {}
                Head::Atom(atom) => {
                    let is_plain = !is_proving || !is_omitted && builder.hidden[*atom].is_none();
                    let why = match defined(names.hidden.of(*atom)) {
                        Some(it) => it,
                        None if is_plain => Why::Rule,
                        None => Why::Meaning,
                    };
                    builder.solver.add(&[negate(lit), 2 * *atom], why);
                    supports.push((*atom as u32, body as u32));
                }
                Head::Among(choice) => {
                    supports.extend(choice.atoms.iter().map(|it| (*it as u32, body as u32)));
                    builder.bounds(lit, &choice.atoms, choice.lower, choice.upper, is_omitted);
                }
            }
        }
        for (i, why) in forbidden {
            builder.forbid(&rules[i], why);
        }
        // What supports an atom while its loop is looked at: a head in the same loop may be false without it.
        let mut in_loops = if eithers.is_empty() { Vec::new() } else { supports.clone() };
        let loop_of = if eithers.is_empty() { Vec::new() } else { loops_of(rules, eithers, atoms) };
        for (i, it) in eithers.iter().enumerate() {
            let parts = &names.parts[i];
            let mut rule = Rule { head: Head::Constraint, pos: it.pos.clone(), neg: it.neg.clone() };
            if builder.is_omitted(&rule) && is_proving {
                continue;
            }
            if let Some(some) = parts.some {
                rule.neg.push(some);
                builder.leading = some;
                builder.forbid(&rule, Why::Constraint);
                builder.leading = NONE;
            }
            for (k, atom) in parts.atoms.iter().enumerate() {
                let mut needs = it.neg.clone();
                needs.extend_from_slice(&parts.needs[k]);
                rule.neg = needs.clone();
                let body = builder.body(&rule);
                let lit = builder.bodies.lit(body);
                rules_of[*atom].push(Support { rule: rules.len() + i, body: lit });
                // The other heads. With another condition, this one isn't one of them.
                let others: Vec<usize> = (0..it.heads.len()).filter(|m| parts.atoms[*m] != *atom).map(|m| it.heads[m]).collect();
                // If a head has no condition, then its clause says all that the others would.
                if parts.some.is_some() || parts.needs[..k].iter().all(|it| !it.is_empty()) && parts.needs[k].is_empty() {
                    let mut clause = vec![negate(lit), 2 * *atom];
                    clause.extend(others.iter().map(|it| 2 * *it));
                    builder.solver.add(&clause, Why::Rule);
                }
                for (list, is_whole) in [(&mut supports, true), (&mut in_loops, false)] {
                    rule.neg = needs.clone();
                    rule.neg.extend(others.iter().filter(|it| is_whole || loop_of[**it] != loop_of[*atom]));
                    list.push((*atom as u32, builder.body(&rule) as u32));
                }
            }
        }
        let supports = grouped(atoms, supports);
        let mut clause = Vec::new();
        for atom in 0..atoms {
            if is_native(names.hidden.of(atom), &natives) {
                continue;
            }
            clause.clear();
            clause.push(2 * atom + 1);
            clause.extend(supports.of(atom).iter().map(|it| builder.bodies.lit(*it as usize)));
            let why = match defined(names.hidden.of(atom)) {
                Some(it) => it,
                None if is_proving && builder.hidden[atom].is_none() => Why::Loop(vec![atom]),
                None => Why::Meaning,
            };
            builder.solver.add(&clause, why);
        }
        let sums = Sums::new(names.weights, names.hidden, &natives);
        for (greater, less) in sums.pairs() {
            builder.solver.add(&[2 * greater + 1, 2 * less], Why::Total);
        }
        for it in setup.clauses.iter() {
            builder.solver.add(it, Why::Meaning);
        }
        let mut helpers: Vec<Helped> = std::mem::take(&mut setup.helpers).into_iter().map(|it| Helped::new(it, false)).collect();
        for it in std::mem::take(&mut setup.linear) {
            helpers.push(Helped::new(Box::new(it), true));
        }
        if !setup.edges.is_empty() {
            helpers.push(Helped::new(Box::new(Acyclic::new(std::mem::take(&mut setup.edges))), true));
        }
        let mut weights = names.costs.to_vec();
        let mut at = 0;
        while at < helpers.len() && !builder.solver.is_closed {
            let solver = &mut builder.solver;
            // It is there to see what follows from facts.
            if solver.propagate().is_some() {
                solver.is_closed = true;
                break;
            }
            let (wanted, linear) = helpers[at].init(solver);
            for (lit, weight, priority) in wanted {
                let var = solver.add_var();
                solver.add_anywhere(&[2 * var + 1, lit], true);
                solver.add_anywhere(&[2 * var, negate(lit)], true);
                weights.push((var, weight, priority));
            }
            helpers.extend(linear.into_iter().map(|it| Helped::new(Box::new(it), true)));
            at += 1;
        }
        let has_costs = !weights.is_empty();
        builder.solver.goes_by_use = !has_costs;
        let mut costs = Costs::new(weights);
        if let Some(it) = &setup.bound {
            costs.limit(&it[..it.len().min(costs.priorities.len())], false);
        }
        for it in costs.cheap() {
            builder.solver.prefer(it);
        }
        let shared = builder.solver.var_count();
        let mut tag = NONE;
        if !is_rising && !is_proving && (setup.is_two_step || setup.lemmas.is_some() || helpers.iter().any(|it| !it.is_built_in)) {
            tag = 2 * builder.solver.add_var();
            setup.assumptions.insert(0, tag);
            costs.given = tag;
        }
        let mut cards = builder.cards;
        cards.start();
        let in_inner = inner::needed(atoms, &loop_of, &mut eithers.iter().enumerate().map(|(i, _)| &names.parts[i].atoms[..]));
        let loops = Loops::new(if eithers.is_empty() { supports } else { grouped(atoms, in_loops) }, &builder.bodies);
        let bodies = if setup.lemmas.is_some() { lemmas::meanings(&builder.bodies, atoms) } else { Default::default() };
        Way {
            bodies,
            rules,
            eithers,
            rules_of,
            in_inner,
            loop_of,
            inner: None,
            is_looking: false,
            marks: Vec::new(),
            names,
            atoms,
            solver: builder.solver,
            loops,
            counters: Counters { costs, sums, cards, tallies: Tallies::new() },
            is_rising,
            assumed: Vec::new(),
            checked: 0,
            best: None,
            goal: if has_costs && !setup.is_listing { Goal::Optimum(None) } else { Goal::All },
            meanings: builder.meanings,
            lists: builder.lists,
            answers: 0,
            excluded: Vec::new(),
            moves: 0,
            was_forced: false,
            needed_by: None,
            restarts: 0,
            until_restart: 100,
            turn: if has_costs { TURN } else { team::ALONE },
            pace: 100,
            is_slowing: !has_costs,
            halt: None,
            seat: None,
            shared,
            setup,
            helpers,
            held: 0,
            core: Vec::new(),
            is_refuted: false,
            known: None,
            pending: None,
            late: Vec::new(),
            settled: None,
            tag,
        }
    }

    /// Notes what holds at the root, if that is so in all answers.
    fn note_settled(&mut self) {
        if !self.setup.is_settling || !self.setup.clauses.is_empty() || self.setup.bound.is_some() {
            return;
        }
        let solver = &self.solver;
        let of = |it: usize| if solver.value(2 * it) != Value::Open && solver.level_of(2 * it) == 0 { Some(solver.value(2 * it) == Value::True) } else { None };
        self.settled = Some((0..self.atoms).map(of).collect());
    }

    /// Looks for all answers that cost no more than this.
    fn go_on(&mut self, costs: &[i64], mode: Mode, project: Option<Vec<usize>>) {
        self.setup.assumptions.retain(|it| *it != self.tag);
        self.solver.add_anywhere(&[negate(self.tag)], true);
        self.tag = 2 * self.solver.add_var();
        self.setup.assumptions.insert(0, self.tag);
        self.counters.costs.given = self.tag;
        self.counters.costs.limit(costs, false);
        self.goal = Goal::Optima;
        self.setup.mode = mode;
        self.setup.project = project;
        self.held = 0;
        self.checked = 0;
        self.core.clear();
        self.is_refuted = false;
        self.known = None;
    }

    /// Another way has found an answer that costs this.
    fn improve(&mut self, goal: Goal, costs: &[i64]) {
        self.goal = goal;
        self.counters.costs.limit(costs, true);
        if self.is_rising {
            // The new bound is only looked at there.
            self.finish();
            if let Some(clause) = self.pending.take() {
                self.solver.remind(clause);
            }
        }
    }

    /// Propagates until nothing follows, from clauses, loops or costs.
    fn settle(&mut self) -> Option<usize> {
        if self.pending.is_some() {
            return self.pending.take();
        }
        'again: loop {
            if let Some(it) = self.solver.propagate() {
                return Some(it);
            }
            if self.solver.is_closed {
                return None;
            }
            let cut = self.solver.take_cut();
            if cut != NONE {
                self.checked = 0;
                self.held = 0;
            }
            for it in self.helpers.iter_mut() {
                it.went_back(&mut self.solver, cut);
            }
            self.loops.went_back(cut);
            self.counters.costs.went_back(cut);
            self.counters.tallies.went_back(cut);
            self.counters.sums.went_back(cut);
            self.counters.cards.went_back(cut);
            let length = self.solver.trail.len();
            if let Some(it) = self.counters.cards.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some(it) = self.counters.sums.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some(it) = self.counters.tallies.propagate(&mut self.solver) {
                return Some(it);
            }
            if self.solver.trail.len() > length {
                continue;
            }
            // What is too much for the best answer would tell little about what an answer costs at least.
            let is_paying = !self.is_rising || self.solver.is_at_root();
            if let (true, Some(clause)) = (is_paying, self.counters.costs.propagate(&mut self.solver)) {
                return Some(self.solver.store_passing(&clause));
            }
            if self.solver.trail.len() > length {
                continue;
            }
            if let Some((clause, group)) = self.loops.find(&self.solver) {
                if let Some(it) = self.solver.learn_here(clause, Why::Loop(group)) {
                    return Some(it);
                }
                continue;
            }
            for it in self.helpers.iter_mut() {
                let found = it.propagate(&mut self.solver);
                if found.is_some() {
                    return found;
                }
                if self.solver.trail.len() > length || self.solver.is_closed {
                    continue 'again;
                }
            }
            return None;
        }
    }

    /// Asks the helpers whether this is an answer. It gives `None` if so, and otherwise a clause that is false, if any.
    fn check(&mut self) -> Option<Option<usize>> {
        let length = self.solver.trail.len();
        for it in self.helpers.iter_mut() {
            if !it.helper.checks().at_total {
                continue;
            }
            let found = it.check(&mut self.solver);
            if found.is_some() || self.solver.is_closed || self.solver.trail.len() > length || !self.solver.is_total() {
                return Some(found);
            }
        }
        None
    }

    fn finish(&mut self) {
        self.solver.undo(0);
        let cut = self.solver.take_cut();
        if cut != NONE {
            self.loops.went_back(cut);
            self.counters.costs.went_back(cut);
            self.counters.tallies.went_back(cut);
            self.counters.sums.went_back(cut);
            self.counters.cards.went_back(cut);
            self.checked = 0;
            self.held = 0;
            for it in self.helpers.iter_mut() {
                it.went_back(&mut self.solver, cut);
            }
        }
    }

    fn is_stopped(&self) -> bool {
        self.helpers.iter().any(|it| it.helper.failure()) || self.setup.stop.as_ref().is_some_and(|it| it.load(Ordering::Relaxed))
    }

    /// Assumes the next of the setup's literals. If that is false, then this says which of them are to blame. It gives
    /// `false` if all are true.
    fn hold(&mut self) -> bool {
        while self.held < self.setup.assumptions.len() {
            let lit = self.setup.assumptions[self.held];
            match self.solver.value(lit) {
                Value::True => self.held += 1,
                Value::Open => {
                    self.solver.assume(lit);
                    return true;
                }
                Value::False => {
                    let (clause, _) = self.solver.core(lit, &self.counters);
                    self.core = clause.iter().map(|it| negate(*it)).collect();
                    self.core.sort();
                    self.core.dedup();
                    self.core.retain(|it| *it != self.tag);
                    self.is_refuted = true;
                    return true;
                }
            }
        }
        false
    }

    fn decide(&mut self) -> bool {
        let hints = &self.setup.hints;
        let hinted = if !hints.is_empty() { helpers::choose(hints, &self.solver) } else { None };
        let mut wanted = match hinted {
            Some((level, _, lit)) if level > 0 => Some(lit),
            _ => None,
        };
        if wanted.is_none() {
            while let Some(lit) = self.solver.pick() {
                if !hints.is_empty() && helpers::is_last(hints, &self.solver, lit / 2) {
                    self.late.push(lit / 2);
                    continue;
                }
                if let Some((0, score, hlit)) = hinted {
                    if score > self.solver.activity(lit / 2) {
                        self.solver.put_back(lit / 2);
                        wanted = Some(hlit);
                        break;
                    }
                }
                wanted = Some(match helpers::sign(hints, &self.solver, lit / 2) {
                    Some(it) => 2 * (lit / 2) + !it as usize,
                    None => lit,
                });
                break;
            }
            if wanted.is_none() {
                if let Some((_, _, hlit)) = hinted {
                    wanted = Some(hlit);
                }
            }
            for var in std::mem::take(&mut self.late) {
                if wanted.is_none() {
                    wanted = Some(match helpers::sign(hints, &self.solver, var) {
                        Some(it) => 2 * var + !it as usize,
                        None => 2 * var + !self.solver.liked(var) as usize,
                    });
                }
                self.solver.put_back(var);
            }
        }
        let usual = match wanted {
            Some(it) => it,
            None => return false,
        };
        let mut lit = usual;
        for it in self.helpers.iter_mut() {
            if it.helper.decides() {
                lit = it.decide(&mut self.solver, usual);
                if lit != usual {
                    break;
                }
            }
        }
        if self.solver.value(lit) != Value::Open {
            lit = usual;
        }
        if lit != usual {
            self.solver.put_back(usual / 2);
        }
        self.solver.decide(lit);
        true
    }

    /// The next answer, or `None` once there are no more.
    fn next(&mut self) -> Event {
        let end = self.solver.work + self.turn;
        loop {
            if self.solver.is_closed || self.is_refuted {
                return Event::Done;
            }
            if self.is_stopped() {
                return Event::Stopped;
            }
            if let Some(conflict) = self.settle() {
                self.resolve(conflict);
                self.until_restart = self.until_restart.saturating_sub(1);
                continue;
            }
            if self.solver.is_closed {
                return Event::Done;
            }
            if self.is_halted() {
                return Event::Pause;
            }
            if (self.goal.is_optimum() || self.setup.threads > 1) && self.solver.work > end {
                if self.halt.is_none() {
                    self.turn += self.turn / 2;
                }
                return Event::Pause;
            }
            if self.until_restart == 0 || self.is_slowing && self.solver.is_full() {
                if self.until_restart == 0 {
                    self.restarts += 1;
                    self.until_restart = if self.is_slowing { slow(self.pace, self.restarts) } else { self.pace * luby(self.restarts) };
                }
                self.solver.undo(0);
                self.trade();
                self.solver.forget();
                self.grow(&[]);
                continue;
            }
            if self.held < self.setup.assumptions.len() && self.hold() {
                continue;
            }
            if self.is_rising && self.assume() {
                continue;
            }
            if self.is_looking {
                match self.look_inside() {
                    Found::Nothing => {}
                    Found::Stopped => return if self.is_halted() { Event::Pause } else { Event::Stopped },
                    Found::Lost(lost) => {
                        self.learn_lost(&lost);
                        continue;
                    }
                }
            }
            if self.decide() {
                continue;
            }
            if let Some(found) = self.check() {
                self.pending = found;
                continue;
            }
            if self.is_stopped() {
                return Event::Stopped;
            }

            match self.look_inside() {
                Found::Nothing => {}
                Found::Stopped => return if self.is_halted() { Event::Pause } else { Event::Stopped },
                Found::Lost(lost) => {
                    self.learn_lost(&lost);
                    continue;
                }
            }

            let mut model = Vec::new();
            for atom in 0..self.atoms {
                model.push(self.solver.value(2 * atom) == Value::True);
            }
            self.fill(&mut model);
            let solver = &self.solver;
            let costs = self.counters.costs.of(&|it| if it < model.len() { model[it] } else { solver.value(2 * it) == Value::True });
            if self.counters.costs.is_too_much(&costs) {
                // Some group has more true literals than its outputs can tell.
                self.solver.undo(0);
                if !self.grow(&[]) {
                    panic!("a cost is lost");
                }
                continue;
            }
            let mut steps = Vec::new();
            if !self.eithers.is_empty() {
                match smaller::find(self.rules, self.eithers, &model, &|| self.is_stopped() || self.is_halted()) {
                    None => return if self.is_stopped() { Event::Stopped } else { Event::Pause },
                    Some(Ok(it)) => steps = it,
                    Some(Err(inside)) => {
                        let lost: Vec<usize> = (0..self.atoms).filter(|it| model[*it] && !inside[*it]).collect();
                        self.learn_lost(&lost);
                        continue;
                    }
                }
            }
            if self.answers == 0 && self.best.is_none() {
                self.note_settled();
            }
            self.was_forced = self.solver.decisions().iter().all(|it| self.setup.assumptions.contains(it));
            if let Goal::Optimum(best) = &mut self.goal {
                *best = Some((0..self.atoms).filter(|it| self.names.is_named[*it] && model[*it]).collect());
                self.counters.costs.limit(&costs, true);
                self.best = Some(costs.clone());
            } else if self.setup.mode != Mode::Answers || self.setup.project.is_some() {
                self.advance(&model);
            } else {
                self.exclude(&model);
            }
            if self.is_rising {
                // The new bound is only looked at there.
                self.solver.undo(0);
            }
            let order = if self.eithers.is_empty() { self.justify(&model) } else { Vec::new() };
            return Event::Answer(Answer { model, order, steps, costs, known: self.known.clone() });
        }
    }

    /// What finds those of these atoms that lack support.
    fn inner_of(&self, atoms: &[usize]) -> Inner {
        let (rules, eithers, parts) = (self.rules, self.eithers, self.names.parts);
        let given = inner::Given {
            rules_of: &self.rules_of,
            loop_of: &self.loop_of,
            heads: &|i| (&eithers[i].heads[..], &parts[i].atoms[..]),
            either: &|i| i.checked_sub(rules.len()),
            pos: &|i| pos_of(rules, eithers, i),
        };
        Inner::new(atoms, &given, &self.solver)
    }

    /// Atoms that lack support, in loops with several heads of a disjunction.
    fn look_inside(&mut self) -> Found {
        if self.in_inner.is_empty() {
            return Found::Nothing;
        }
        let mut inner = self.inner.take().unwrap_or_else(|| self.inner_of(&self.in_inner));
        let found = inner.find(&self.solver, &|| self.is_stopped() || self.is_halted());
        self.inner = Some(inner);
        self.is_looking = matches!(found, Found::Lost(_));
        found
    }

    /// Learns that some of these atoms, of which none is false, need support from elsewhere.
    fn learn_lost(&mut self, lost: &[usize]) {
        let (clause, group) = self.lost_clause(lost);
        if let Some(conflict) = self.solver.learn_here(clause, Why::Loop(group)) {
            self.resolve(conflict);
        }
        self.until_restart = self.until_restart.saturating_sub(1);
    }

    /// The clause which says that one of the atoms is false or has support, with the atoms.
    fn lost_clause(&mut self, lost: &[usize]) -> (Vec<Lit>, Vec<usize>) {
        const NOWHERE: u32 = u32::MAX;
        let mut marks = std::mem::take(&mut self.marks);
        marks.resize(self.atoms, NOWHERE);
        for (i, it) in lost.iter().enumerate() {
            marks[*it] = i as u32;
        }
        let is_true = |lit: Lit| self.solver.value(lit) == Value::True;
        let holds = |it: &Support| self.solver.value(it.body) != Value::False;
        let marked = |it: &Support, marks: &[u32]| -> Vec<usize> {
            let all = pos_of(self.rules, self.eithers, it.rule).iter().map(|it| marks[*it]);
            all.filter(|it| *it != NOWHERE).map(|it| it as usize).collect()
        };
        let mut edges: Vec<Vec<usize>> = Vec::new();
        for atom in lost.iter() {
            let all = self.rules_of[*atom].iter().filter(|it| holds(it));
            edges.push(all.flat_map(|it| marked(it, &marks)).collect());
        }
        // The first component needs nothing of the others. All else that is lost may only follow from it.
        let mut group: Vec<usize> = components::find(&edges).into_iter().next().unwrap_or_default().into_iter().map(|it| lost[it]).collect();
        group.sort();
        lost.iter().for_each(|it| marks[*it] = NOWHERE);
        group.iter().for_each(|it| marks[*it] = 0);
        let mut clause = Vec::new();
        for atom in group.iter() {
            for it in self.rules_of[*atom].iter() {
                if !marked(it, &marks).is_empty() {
                    continue;
                }
                if !holds(it) {
                    clause.push(it.body);
                } else if it.rule >= self.rules.len() {
                    let i = it.rule - self.rules.len();
                    let heads = self.eithers[i].heads.iter().zip(self.names.parts[i].atoms.iter());
                    clause.extend(heads.into_iter().find(|it| is_true(2 * *it.0) && marks[*it.1] == NOWHERE).map(|it| 2 * *it.0 + 1));
                }
            }
        }
        group.iter().for_each(|it| marks[*it] = NOWHERE);
        self.marks = marks;
        clause.sort();
        clause.dedup();
        let first = group.iter().find(|it| is_true(2 * **it)).unwrap_or(&group[0]);
        clause.insert(0, 2 * *first + 1);
        (clause, group)
    }

    /// Works out the atoms that say what the first items of a sum come to. The search has done without them, but the rules
    /// that an answer is checked with have them.
    fn fill(&self, model: &mut [bool]) {
        let mut totals: Vec<Vec<i64>> = Vec::new();
        for items in self.names.weights.iter() {
            let mut all = vec![0];
            let mut total = 0;
            for (weight, atom, is_true) in items.iter() {
                if model[*atom] == *is_true {
                    total += *weight;
                }
                all.push(total);
            }
            totals.push(all);
        }
        for (atom, it) in self.names.hidden.iter() {
            // What depends on itself has rules in the search, and these may be true with less, until that is found out.
            if let Hidden::Sum(sum, count, least) = it {
                if self.names.recursive[sum] {
                    continue;
                }
                model[atom] = totals[sum][count] >= least;
            }
        }
    }

    /// Assumes one more literal. If one is false, then this learns why. It gives `false` if all are true.
    fn assume(&mut self) -> bool {
        if self.solver.is_at_root() {
            if self.grow(&[]) {
                return true;
            }
            let level = match self.counters.costs.open_level() {
                Some(it) => it,
                None => {
                    self.is_rising = false;
                    return false;
                }
            };
            let open = self.counters.costs.at(level).iter().filter(|it| self.solver.value(**it) == Value::Open);
            self.assumed = open.map(|it| negate(*it)).collect();
            self.checked = 0;
        }
        while self.checked < self.assumed.len() {
            let lit = self.assumed[self.checked];
            self.solver.work += 1;
            match self.solver.value(lit) {
                Value::True => self.checked += 1,
                Value::Open => {
                    self.solver.assume(lit);
                    return true;
                }
                Value::False => {
                    let (clause, id) = self.solver.core(lit, &self.counters);
                    let (clause, id) = self.shrink(lit, clause, id);
                    self.solver.undo(0);
                    if !self.solver.is_closed && (clause.len() == 1 || clause.iter().all(|it| self.solver.value(*it) == Value::Open)) {
                        self.relax(clause, id);
                    }
                    return true;
                }
            }
        }
        false
    }

    /// Leaves out literals that a clause can do without, as far as that is quick to see. `last` is the assumption that was
    /// found false.
    fn shrink(&mut self, last: Lit, mut clause: Vec<Lit>, mut id: usize) -> (Vec<Lit>, usize) {
        // These contradict each other only with the last one, so they are needed.
        let mut needed = vec![last];
        let mut left = SHRINKING;
        loop {
            let mut order = needed.clone();
            order.extend(self.assumed.iter().filter(|it| clause.contains(&negate(**it)) && !needed.contains(it)));
            if order.len() == needed.len() {
                return (clause, id);
            }
            let found = match self.contradiction(&order, &mut left) {
                Some(it) => it,
                None => return (clause, id),
            };
            (clause, id) = self.solver.core(found, &self.counters);
            if needed.contains(&found) {
                return (clause, id);
            }
            needed.push(found);
        }
    }

    /// Assumes these in turn, and gives the first that is false then. It gives up if that takes more conflicts than are
    /// left.
    fn contradiction(&mut self, lits: &[Lit], left: &mut usize) -> Option<Lit> {
        self.solver.undo(0);
        self.checked = 0;
        loop {
            if let Some(conflict) = self.settle() {
                if *left == 0 {
                    return None;
                }
                *left -= 1;
                self.resolve(conflict);
                continue;
            }
            if self.solver.is_closed {
                return None;
            }
            while self.checked < lits.len() && self.solver.value(lits[self.checked]) == Value::True {
                self.checked += 1;
                self.solver.work += 1;
            }
            let next = *lits.get(self.checked)?;
            if self.solver.value(next) == Value::False {
                return Some(next);
            }
            self.solver.assume(next);
        }
    }

    /// Its number in the log, if there is one.
    fn name_group(&mut self, lits: &[Lit]) -> usize {
        match &mut self.solver.log {
            Some(log) => {
                log.groups.push(lits.to_vec());
                log.groups.len() - 1
            }
            None => NONE,
        }
    }

    fn add_output(&mut self, group: usize, named: usize, least: usize) -> usize {
        if self.solver.log.is_some() {
            self.meanings.push(Meaning::Tally(named, least));
        }
        let var = self.solver.add_fixed();
        self.counters.tallies.add_output(group, var);
        var
    }

    /// One of these literals has to be true, and each costs something, so this raises what an answer costs at least.
    fn relax(&mut self, mut clause: Vec<Lit>, id: usize) {
        if clause.len() == 1 {
            // (if it is an output, then `grow` sees that it is true)
            self.solver.learn(&mut clause, id);
            return;
        }
        self.solver.add_kept(&clause, id);
        self.grow(&clause);
        let group = self.counters.costs.splits.len();
        self.counters.tallies.add(&clause);
        let named = self.name_group(&clause);
        let one = self.add_output(group, named, 1);
        let two = self.add_output(group, named, 2);
        let mut from: Vec<usize> = clause.iter().map(|it| self.solver.note(&[2 * one, negate(*it)], Why::Tally)).collect();
        from.push(id);
        let id = self.solver.note(&[2 * one], Why::Follows(from));
        self.solver.set_unit(2 * one, id);
        self.counters.costs.split(&clause, named, vec![one, two]);

        // All that is counted in advance needs just one literal as its reason.
        let ones: Vec<Lit> = self.counters.costs.splits.iter().map(|it| 2 * it.outputs[0]).collect();
        let named = self.name_group(&ones);
        if self.solver.log.is_some() {
            self.meanings.push(Meaning::Tally(named, ones.len()));
        }
        let all = self.solver.add_fixed();
        let mut whole = vec![2 * all];
        whole.extend(ones.iter().map(|it| negate(*it)));
        let whole = self.solver.note(&whole, Why::Tally);
        let mut id = NONE;
        if let Some(log) = &mut self.solver.log {
            let mut from: Vec<usize> = ones.iter().map(|it| log.units[*it / 2]).collect();
            from.push(whole);
            id = log.push(&[2 * all], Why::Follows(from));
        }
        self.solver.set_unit(2 * all, id);
        self.counters.costs.given = 2 * all;
        self.name_version();
    }

    /// Tells the log how costs are counted from now on.
    fn name_version(&mut self) {
        if let Some(log) = &mut self.solver.log {
            log.versions.push(self.counters.costs.splits.clone());
            self.solver.version = log.versions.len() - 1;
        }
    }

    /// Adds outputs to groups that need more, if one of these literals will cost less. Only level 0 may be open. It tells
    /// whether there were any.
    fn grow(&mut self, lits: &[Lit]) -> bool {
        let groups = self.counters.tallies.short(lits, &self.solver);
        for &group in groups.iter() {
            let step = &self.counters.costs.splits[group];
            let (named, least) = (step.group, step.outputs.len() + 1);
            let output = self.add_output(group, named, least);
            self.counters.costs.grow(group, output);
        }
        if !groups.is_empty() {
            self.name_version();
        }
        !groups.is_empty()
    }

    /// Rules out this answer. All else follows from what was decided, so it is enough to change that.
    fn exclude(&mut self, model: &[bool]) {
        let mut clause: Vec<Lit> = self.solver.decisions().iter().map(|it| negate(*it)).collect();
        let mut id = NONE;
        if self.solver.log.is_some() {
            let answer: Vec<Lit> = (0..self.atoms).filter(|it| self.names.is_named[*it]).map(|it| if model[it] { 2 * it + 1 } else { 2 * it }).collect();
            id = self.solver.note_answer(&answer, self.answers, &clause, &self.counters);
        }
        self.answers += 1;
        if clause.is_empty() {
            self.solver.is_closed = true;
            return;
        }
        self.solver.undo(clause.len() - 1);
        if self.moves != self.solver.moves {
            self.moves = self.solver.moves;
            self.excluded.clear();
        }
        // Whatever else began with the same decisions is ruled out by this, too.
        while let Some(last) = self.excluded.last() {
            if !last.1.ends_with(&clause) {
                break;
            }
            self.solver.drop(last.0);
            self.excluded.pop();
        }
        let decided = clause.clone();
        let clause = self.solver.learn(&mut clause, id);
        if clause != NONE {
            self.solver.keep(clause);
            self.excluded.push((clause, decided));
        }
    }

    /// Asks for an answer that tells more about the atoms that matter.
    fn advance(&mut self, model: &[bool]) {
        let atoms = self.setup.project.clone().unwrap_or_default();
        let mode = self.setup.mode;
        let known: Vec<bool> = match (&self.known, mode) {
            (Some(all), Mode::Brave) => all.iter().zip(atoms.iter()).map(|(it, atom)| *it || model[*atom]).collect(),
            (Some(all), Mode::Cautious) => all.iter().zip(atoms.iter()).map(|(it, atom)| *it && model[*atom]).collect(),
            _ => atoms.iter().map(|it| model[*it]).collect(),
        };
        let mut clause: Vec<Lit> = Vec::new();
        for (atom, it) in atoms.iter().zip(known.iter()) {
            match mode {
                Mode::Answers => clause.push(2 * *atom + *it as usize),
                Mode::Brave if !*it => clause.push(2 * *atom),
                Mode::Cautious if *it => clause.push(2 * *atom + 1),
                _ => {}
            }
        }
        if mode != Mode::Answers {
            self.known = Some(known);
        }
        self.answers += 1;
        if self.tag != NONE {
            clause.push(negate(self.tag));
        }
        if clause.is_empty() {
            self.solver.is_closed = true;
            return;
        }
        self.solver.add_later(&clause);
    }

    fn justify(&mut self, model: &[bool]) -> Vec<usize> {
        let rules = self.rules;
        let users = self.needed_by.get_or_insert_with(|| {
            Lists::from(model.len(), |add| {
                for (i, rule) in rules.iter().enumerate() {
                    rule.pos.iter().for_each(|it| add(*it, i));
                }
            })
        });
        let mut order = Vec::new();
        let mut is_derived = vec![false; model.len()];
        let mut missing: Vec<u32> = Vec::with_capacity(rules.len());
        let mut ready = Vec::new();
        for (i, rule) in rules.iter().enumerate() {
            // One that never gets ready has one more.
            let is_out = rule.neg.iter().any(|it| model[*it]);
            missing.push((rule.pos.len() + is_out as usize) as u32);
            if rule.pos.is_empty() && !is_out {
                ready.push(i);
            }
        }
        while let Some(i) = ready.pop() {
            let one: Vec<usize>;
            let heads: &[usize] = match &rules[i].head {
                Head::Constraint => &[],
                Head::Atom(atom) => {
                    one = vec![*atom];
                    &one
                }
                Head::Among(choice) => &choice.atoms,
            };
            let mut is_needed = false;
            for &atom in heads.iter() {
                if !model[atom] || is_derived[atom] {
                    continue;
                }
                is_derived[atom] = true;
                is_needed = true;
                for user in users.of(atom).iter() {
                    let user = *user as usize;
                    missing[user] -= 1;
                    if missing[user] == 0 {
                        ready.push(user);
                    }
                }
            }
            if is_needed {
                order.push(i);
            }
        }
        order
    }
}
