//! Brings the trees of statements into the form of `Program`: pools, chains of comparisons, heads with several atoms and
//! directives become rules with simpler parts.

mod chains;
mod heads;

use crate::parser::{Around, Sink, Stop, read, read_term};
use crate::theory::{self, TheoryElement};
use crate::tree::{self, Atom, Cost, Expr, ExprKind, Extent, Item, Lit, Loc, Members, Sign, Signature, Statement, Test};
use crate::{
    Aggregate, Block, COST, Constant, EDGE, EXTERNAL, Element, HEURISTIC, Head, Include, Inside, Literal, Member, Mention, PROJECT, Place, Program,
    Rel, Rule, SHOW, Script, Span, Term,
};
use std::sync::Arc;
use chains::{apart, conditional, has_many, has_pool, not_all, opposite, shared_variables};

/// Reads a file that a text includes. It gets the part that the text is in, the part that the text started in, and the
/// program. It returns whether it read the file now.
pub type Reader<'a> = dyn FnMut(Include, usize, usize, &mut Program) -> Result<bool, String> + 'a;

struct Lower<'p, 'r> {
    program: &'p mut Program,
    /// The files that it includes stay in the program's list without this.
    read: Option<&'p mut Reader<'r>>,
    /// The program part that rules are added to, and the one that this text started in.
    part: usize,
    first: usize,
    /// Where all of this is said to be, if it isn't at its place in the text.
    fixed: Option<Place>,
    /// How many names were made up.
    made: usize,
    mentions: Vec<Mention>,
    /// What is wrong with statements that clingo's grammar allows.
    wrong: Vec<String>,
    /// Why a file that is included can't be read.
    halted: String,
}

/// What a rule's head is read as.
#[derive(Default)]
struct Reading {
    /// Heads of which one has to be true, or a choice.
    elements: Vec<Element>,
    choice: Option<(Option<Term>, Option<Term>)>,
    /// `not a` as a head is `not not a` in the body, and so on.
    body: Vec<Literal>,
    /// The variables of comparisons in the head, which the body has to give values.
    needs: Vec<String>,
    /// For a choice whose bounds are written as a constraint, what may not hold.
    against: Option<Literal>,
}

/// Adds the rules, constants and directives of this text to `program`. Included files stay in the program's list.
pub fn parse(source: &str, program: &mut Program) -> Result<(), String> {
    parse_all(source, 0, 0, program, None)
}

/// The same, but what comes before any `#program` is in this part, and `read` reads the files that it includes. As in
/// clingo, what comes after such a file is in the part `first`, whatever `#program` came before. Errors start with a file.
pub fn parse_part(source: &str, part: usize, first: usize, program: &mut Program, read: &mut Reader) -> Result<(), String> {
    parse_all(source, part, first, program, Some(read))
}

fn parse_all(source: &str, part: usize, first: usize, program: &mut Program, reader: Option<&mut Reader>) -> Result<(), String> {
    let file = program.file.clone();
    let wrong = lower(source, part, first, None, program, reader)?;
    if wrong.is_empty() {
        return Ok(());
    }
    Err(wrong.iter().map(|it| format!("{file}:{it}")).collect::<Vec<String>>().join("\n\n"))
}

/// The same for a text that was written for something at this place. An error names that place.
pub fn parse_placed(source: &str, part: Block, place: Place, program: &mut Program) -> Result<(), String> {
    let part = place_of(part, program);
    let wrong = lower(source, part, part, Some(place.clone()), program, None)?;
    match wrong.first() {
        Some(it) => Err(format!("{}: {}", place.text(), it.split_once(": ").map_or(it.as_str(), |it| it.1))),
        None => Ok(()),
    }
}

/// Returns what is wrong with the text, each with its line and columns, or fails if a file can't be read.
fn lower(source: &str, part: usize, first: usize, fixed: Option<Place>, program: &mut Program, reader: Option<&mut Reader>) -> Result<Vec<String>, String> {
    let mut it = Lower { program, read: reader, part, first, fixed, made: 0, mentions: Vec::new(), wrong: Vec::new(), halted: String::new() };
    let Ok(wrong) = read(source, &mut it) else { return Err(it.halted) };
    if !wrong.is_empty() {
        return Ok(wrong);
    }
    if it.wrong.is_empty() {
        it.program.mentions.append(&mut it.mentions);
    }
    Ok(it.wrong)
}

/// The number of this part, which is a new one if it has to be.
pub fn place_of(part: Block, program: &mut Program) -> usize {
    if let Some(it) = program.parts.iter().position(|it| *it == part) {
        return it;
    }
    program.parts.push(part);
    program.parts.len() - 1
}

/// One term, with nothing after it.
pub fn parse_term(source: &str) -> Result<Term, String> {
    let mut program = Program::default();
    let mut it =
        Lower { program: &mut program, read: None, part: 0, first: 0, fixed: None, made: 0, mentions: Vec::new(), wrong: Vec::new(), halted: String::new() };
    Ok(it.term(read_term(source)?))
}

fn negated(rel: Rel) -> Rel {
    match rel {
        Rel::Eq => Rel::Ne,
        Rel::Ne => Rel::Eq,
        Rel::Lt => Rel::Ge,
        Rel::Le => Rel::Gt,
        Rel::Gt => Rel::Le,
        Rel::Ge => Rel::Lt,
    }
}

/// The relation with its sides exchanged.
fn flipped(rel: Rel) -> Rel {
    match rel {
        Rel::Lt => Rel::Gt,
        Rel::Le => Rel::Ge,
        Rel::Gt => Rel::Lt,
        Rel::Ge => Rel::Le,
        _ => rel,
    }
}

/// `-p(X)` as an atom, whose name is `-p`. Any other term stays as it is.
fn as_atom(term: Term) -> Term {
    let of = match term {
        Term::Neg(of, _) if is_atom(&of) => *of,
        _ => return term,
    };
    match of {
        Term::Sym(name) if !name.starts_with('-') => Term::Sym(format!("-{name}")),
        Term::Fun(name, all) if !name.starts_with('-') => Term::Fun(format!("-{name}"), all),
        Term::Pool(all) => Term::Pool(all.into_iter().map(|it| as_atom(Term::Neg(Box::new(it), Place::default()))).collect()),
        _ => Term::Neg(Box::new(of), Place::default()),
    }
}

fn is_atom(term: &Term) -> bool {
    match term {
        Term::Sym(_) => true,
        Term::Fun(name, _) => !name.is_empty(),
        Term::Pool(all) => all.iter().all(is_atom),
        _ => false,
    }
}

impl Sink for Lower<'_, '_> {
    fn statement(&mut self, it: Statement, whole: Extent, around: &Around) -> Result<(), Stop> {
        if let Statement::Include { name, is_builtin } = it {
            return self.include(name, is_builtin, whole);
        }
        if let Err(error) = self.add(it, whole, around) {
            // Those that only have a line get the form of all others.
            let line = whole.loc.0.0;
            self.wrong.push(match error.strip_prefix("line ") {
                Some(rest) => format!("{line}:1-2: error: {rest}"),
                None => error,
            });
        }
        Ok(())
    }
}

fn unsupported<T>(what: &str) -> Result<T, String> {
    Err(format!("line {what} isn't supported yet"))
}

impl Lower<'_, '_> {
    fn include(&mut self, name: String, is_builtin: bool, whole: Extent) -> Result<(), Stop> {
        let it = Include { place: self.place(whole.loc), name, is_builtin };
        match &mut self.read {
            Some(read) if !is_builtin => {
                // After an error, what is wrong with other files doesn't matter.
                if !self.wrong.is_empty() {
                    return Ok(());
                }
                match read(it, self.part, self.first, self.program) {
                    Ok(true) => self.part = self.first,
                    Ok(false) => {}
                    Err(error) => {
                        self.halted = error;
                        return Err(Stop::Halt);
                    }
                }
            }
            _ => self.program.includes.push(it),
        }
        Ok(())
    }

    // Places

    fn place(&self, (from, to): Loc) -> Place {
        match &self.fixed {
            Some(it) => it.clone(),
            None => Place(Some(Arc::new(Span { file: self.program.file.clone(), from, to, inside: None }))),
        }
    }

    /// The same for a whole rule, with what messages about it need. `weight` is where the weight of a cost is.
    fn whole(&self, whole: Extent, weight: Option<Place>, around: &Around) -> Place {
        let mut variables: Vec<(String, Place)> = Vec::new();
        for it in around.variables.iter().filter(|it| it.at >= whole.at && it.at < whole.end) {
            let name = if it.number > 0 { format!("_{}", it.number) } else { it.name.to_string() };
            if !variables.iter().any(|it| it.0 == name) {
                variables.push((name, self.place(it.loc)));
            }
        }
        let place = self.place(whole.loc);
        match place.0 {
            Some(span) if !variables.is_empty() || weight.is_some() => {
                let text = around.source[whole.at..whole.end].split_whitespace().collect::<Vec<&str>>().join(" ");
                Place(Some(Arc::new(Span { inside: Some(Box::new(Inside { text, variables, weight })), ..(*span).clone() })))
            }
            it => Place(it),
        }
    }

    // Statements

    fn add(&mut self, it: Statement, whole: Extent, around: &Around) -> Result<(), String> {
        let line = whole.loc.0.0;
        match it {
            Statement::Rule(head, body) => self.rule(head, body, whole, around),
            Statement::Weak(body, cost) => {
                let body = self.body(body)?;
                let (head, weight) = self.cost(cost, false);
                self.push(line, self.whole(whole, Some(weight), around), head, body);
                Ok(())
            }
            // Each element of `#minimize` is a weak constraint.
            Statement::Optimize { is_gain, cost, body } => {
                let own = cost.whole;
                let (head, weight) = self.cost(cost, is_gain);
                let place = self.whole(own, Some(weight), around);
                let body = self.literals(body);
                self.push(own.loc.0.0, place, head, body);
                Ok(())
            }
            Statement::ShowSignature(it) => {
                let shown = it.map(|it| signature(&it));
                if let Some((name, arity)) = &shown {
                    let (name, arity) = (name.clone(), *arity);
                    let text = format!("{name}/{arity}");
                    self.mentions.push(Mention { name, arity, part: self.part, place: self.place(whole.loc), text, is_signature: true });
                }
                self.program.shown.get_or_insert_with(Vec::new).extend(shown);
                Ok(())
            }
            Statement::Show(term, body) => {
                let term = self.term(term);
                let body = self.body(body)?;
                self.push(line, self.whole(whole, None, around), Head::Atom(Term::Fun(SHOW.to_string(), vec![term])), body);
                Ok(())
            }
            Statement::Defined(it) => {
                self.program.defined.push(signature(&it));
                Ok(())
            }
            Statement::ProjectSignature(it) => {
                self.program.projected.get_or_insert_with(Vec::new).push(signature(&it));
                Ok(())
            }
            Statement::Project(atom, body) => {
                self.program.projected.get_or_insert_with(Vec::new);
                self.about(PROJECT, atom, Vec::new(), body, whole, around)
            }
            Statement::Heuristic { atom, body, bias, priority, modifier } => {
                let bias = self.term(bias);
                let priority = priority.map_or(Term::Num(0), |it| self.term(it));
                let modifier = self.term(modifier);
                self.about(HEURISTIC, atom, vec![bias, priority, modifier], body, whole, around)
            }
            Statement::External { atom, body, value } => {
                let value = value.map_or(Term::Sym("false".to_string()), |it| self.term(it));
                self.about(EXTERNAL, atom, vec![value], body, whole, around)
            }
            Statement::Edge(pairs, body) => {
                let body = self.body(body)?;
                for (from, to) in pairs {
                    let pair = vec![self.term(from), self.term(to)];
                    self.push(line, self.whole(whole, None, around), Head::Atom(Term::Fun(EDGE.to_string(), pair)), body.clone());
                }
                Ok(())
            }
            Statement::Const { name, value, is_default } => {
                let place = self.place(whole.loc);
                let at = place.text();
                let at = at.strip_prefix(&format!("{}:", self.program.file)).unwrap_or(&at).to_string();
                let value = self.term(value);
                self.program.define(Constant { name, value, is_default, place }).map_err(|it| format!("{at}: {it}"))
            }
            Statement::Program(name, parameters) => {
                let part = Block { name, parameters: parameters.into_iter().map(|it| it.1).collect() };
                self.part = place_of(part, self.program);
                Ok(())
            }
            Statement::Script { language, code } => {
                self.program.scripts.push(Script { place: self.place(whole.loc), language, code });
                Ok(())
            }
            Statement::Theory { name, terms, atoms } => {
                self.program.theories.push(theory_definition(name, terms, atoms));
                Ok(())
            }
            Statement::Include { .. } => Ok(()),
        }
    }

    fn push(&mut self, line: usize, place: Place, head: Head, body: Vec<Literal>) {
        self.program.rules.push(Rule { line, place, part: self.part, head, body });
    }

    fn rule(&mut self, head: Option<tree::Head>, body: Vec<Item>, whole: Extent, around: &Around) -> Result<(), String> {
        let line = whole.loc.0.0;
        let place = self.whole(whole, None, around);
        let reading = match head {
            Some(tree::Head::Theory(it)) => {
                let head = Head::Theory(self.theory_atom(it));
                let body = self.body(body)?;
                self.push(line, place, head, body);
                return Ok(());
            }
            Some(it) => self.head(it)?,
            None => Reading::default(),
        };
        let mut body = self.body(body)?;
        let shared = shared_variables(&body);
        if let Some(it) = reading.needs.iter().find(|it| !shared.contains(it)) {
            let text = place.unsafe_text(std::slice::from_ref(it));
            return Err(text.trim_start_matches(&format!("{}:", self.program.file)).trim_end().to_string());
        }
        body.extend(reading.body);
        if let Some((lower, upper)) = reading.choice {
            // Each value of a pool would have a limit of its own, so then there is none.
            let limit = match &reading.against {
                Some(Literal::Aggregate(it)) if !it.guards.iter().any(|it| has_pool(&it.1)) => Some(Aggregate { nots: 0, ..it.clone() }),
                _ => None,
            };
            let head = Head::Choice { lower, elements: reading.elements, upper, limit };
            self.push(line, place.clone(), head, body.clone());
            if let Some(it) = reading.against {
                body.push(it);
                self.push(line, place, Head::Constraint, body);
            }
            return Ok(());
        }
        if let ([it], true) = (&reading.elements[..], reading.elements.len() == 1 && reading.elements[0].condition.is_empty()) {
            // By far the most rules are like this.
            self.push(line, place, Head::Atom(it.atom.clone()), body);
            return Ok(());
        }
        for (mut elements, more) in self.spread(&reading.elements, &body, line) {
            let mut body = body.clone();
            body.extend(more);
            let head = match &elements[..] {
                [] => Head::Constraint,
                [it] if it.condition.is_empty() => Head::Atom(elements.remove(0).atom),
                _ => Head::Either(elements),
            };
            self.push(line, place.clone(), head, body);
        }
        Ok(())
    }

    /// A weight, perhaps a priority, and the rest of a tuple. The place is that of the weight.
    fn cost(&mut self, it: Cost, is_gain: bool) -> (Head, Place) {
        let place = self.place(it.weight.at);
        let weight = self.term(it.weight);
        let mut all = vec![if is_gain { Term::Neg(Box::new(weight), Place::default()) } else { weight }];
        all.push(it.priority.map_or(Term::Num(0), |it| self.term(it)));
        all.extend(it.more.into_iter().map(|it| self.term(it)));
        (Head::Atom(Term::Fun(COST.to_string(), all)), place)
    }

    /// A rule for a directive about an atom.
    fn about(&mut self, name: &str, atom: Atom, more: Vec<Term>, body: Vec<Item>, whole: Extent, around: &Around) -> Result<(), String> {
        let atom = as_atom(self.term(atom.term));
        let body = self.body(body)?;
        let place = self.whole(whole, None, around);
        // A pool of atoms stands for a directive for each.
        for atom in crate::pooled(&atom) {
            let mut all = vec![atom];
            all.extend(more.iter().cloned());
            self.push(whole.loc.0.0, place.clone(), Head::Atom(Term::Fun(name.to_string(), all)), body.clone());
        }
        Ok(())
    }

    fn theory_atom(&mut self, it: tree::TheoryAtom) -> theory::TheoryAtom {
        let name = self.term(it.name);
        let mut elements = Vec::new();
        for (tuple, condition) in it.elements {
            let tuple: Vec<theory::TheoryTerm> = tuple.into_iter().map(theory_term).collect();
            elements.extend(apart(self.literals(condition)).into_iter().map(|condition| TheoryElement { tuple: tuple.clone(), condition }));
        }
        theory::TheoryAtom { place: self.place(it.whole), name, elements, guard: it.guard.map(|it| (it.0, theory_term(it.1))) }
    }

    /// Notes an atom that some rule should give.
    fn mention(&mut self, atom: &Term, place: Place) {
        for it in crate::pooled(atom) {
            let (name, arity) = match &it {
                Term::Sym(name) => (name.clone(), 0),
                Term::Fun(name, all) => (name.clone(), all.len()),
                _ => continue,
            };
            self.mentions.push(Mention { name, arity, part: self.part, place: place.clone(), text: it.text(), is_signature: false });
        }
    }

    // Bodies

    fn body(&mut self, all: Vec<Item>) -> Result<Vec<Literal>, String> {
        let mut out = Vec::new();
        for it in all {
            match it {
                Item::Literal(it) => self.literal(it, false, &mut out),
                Item::Aggregate(_, nots, it) => {
                    let it = self.aggregate(nots, it);
                    out.push(it);
                }
                Item::Theory(_, nots, it) => {
                    let it = self.theory_atom(it);
                    out.push(Literal::Theory(nots, it));
                }
                Item::Conditional(it) => {
                    let mut own = Vec::new();
                    self.literal(it.literal, false, &mut own);
                    if own.len() > 1 && own.iter().any(|it| matches!(it, Literal::Compare(_, _, b) if has_many(b))) {
                        return unsupported("an interval or a pool in a chain of comparisons before a condition");
                    }
                    let condition = self.literals(it.condition);
                    out.push(conditional(own, condition));
                }
            }
        }
        Ok(out)
    }

    /// The literals of a condition.
    fn literals(&mut self, all: Vec<Lit>) -> Vec<Literal> {
        let mut out = Vec::new();
        all.into_iter().for_each(|it| self.literal(it, false, &mut out));
        out
    }

    fn aggregate(&mut self, nots: u8, it: tree::Aggregate) -> Literal {
        let own = it.own;
        let left = it.left.map(|(rel, it)| (flipped(rel), self.term(it)));
        let mut members = Vec::new();
        match it.members {
            Members::Set(all) => {
                for it in all {
                    let mut literals = Vec::new();
                    self.literal(it.literal, false, &mut literals);
                    let is_atom = matches!(literals[..], [Literal::Atom(_, _)]);
                    let heads = self.counted(literals, members.len());
                    let more = self.literals(it.condition);
                    for (tuple, mut condition) in heads {
                        condition.extend(more.iter().cloned());
                        members.extend(apart(condition).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom, is_chosen: false, condition }));
                    }
                }
            }
            Members::Body(all) => {
                for (tuple, condition) in all {
                    let place = tuple.first().map_or(Place::default(), |it| self.place(it.at));
                    let tuple: Vec<Term> = tuple.into_iter().map(|it| self.term(it)).collect();
                    let condition = self.literals(condition);
                    members.extend(apart(condition).into_iter().map(|condition| Member { place: place.clone(), tuple: tuple.clone(), is_atom: false, is_chosen: false, condition }));
                }
            }
            Members::Head(_) => {}
        }
        let mut guards = Vec::new();
        guards.extend(left);
        guards.extend(it.right.map(|(rel, it)| (rel, self.term(it))));
        self.place_empty(&mut members, own);
        Literal::Aggregate(Aggregate { nots, fold: it.fold, members, guards, split: Vec::new() })
    }

    /// Messages about an empty tuple name the whole aggregate, which is here.
    fn place_empty(&self, members: &mut [Member], own: Loc) {
        for it in members.iter_mut().filter(|it| it.tuple.is_empty()) {
            it.place = self.place(own);
        }
    }

    /// Adds what a literal says. An atom that is a head needs no rule that gives it.
    fn literal(&mut self, it: Lit, is_head: bool, all: &mut Vec<Literal>) {
        match it.test {
            Test::Bool(it) => all.push(Literal::Compare(Term::Num(0), if it { Rel::Eq } else { Rel::Ne }, Term::Num(0))),
            Test::Atom(atom) => {
                let term = as_atom(self.term(atom.term));
                if !is_head || it.nots > 0 {
                    let place = self.place(atom.at);
                    self.mention(&term, place);
                }
                all.push(Literal::Atom(it.nots, term));
            }
            Test::Compare(left, guards) => {
                let mut left = self.term(left);
                let mut own = Vec::new();
                for (rel, right) in guards {
                    let right = self.term(right);
                    own.push(Literal::Compare(left, rel, right.clone()));
                    left = right;
                }
                if own.len() > 1 {
                    own = self.shared(own, all);
                }
                if it.nots == 1 && own.len() > 1 {
                    all.push(not_all(own));
                } else if it.nots == 1 {
                    all.extend(own.into_iter().map(opposite));
                } else {
                    all.append(&mut own);
                }
            }
        }
    }

    fn term(&mut self, it: Expr) -> Term {
        match it.kind {
            ExprKind::Num(it) => Term::Num(it),
            ExprKind::Str(it) => Term::Str(it),
            ExprKind::Inf => Term::Inf,
            ExprKind::Sup => Term::Sup,
            ExprKind::Sym(name) => Term::Sym(name),
            ExprKind::Var(name) => Term::Var(name),
            // Each `_` is a variable of its own.
            ExprKind::Unnamed(it) => Term::Var(format!("_{it}")),
            ExprKind::Fun(name, all) if all.is_empty() => Term::Sym(name),
            ExprKind::Fun(name, all) => Term::Fun(name, self.terms(all)),
            ExprKind::Tuple(all) => Term::Fun(String::new(), self.terms(all)),
            ExprKind::Call(name, all) => Term::Call(name, self.terms(all), self.place(it.at)),
            ExprKind::Pool(all) => Term::Pool(self.terms(all)),
            ExprKind::Range(from, to) => {
                let from = Box::new(self.term(*from));
                Term::Range(from, Box::new(self.term(*to)))
            }
            ExprKind::Binary(op, left, right) => {
                let left = Box::new(self.term(*left));
                Term::Bin(op, left, Box::new(self.term(*right)), self.place(it.at))
            }
            ExprKind::Unary(sign, of) => {
                let (of, place) = (self.term(*of), self.place(it.at));
                match (sign, of) {
                    (Sign::Minus, Term::Num(it)) => Term::Num((-it) as i32 as i64),
                    (Sign::Minus, of) => Term::Neg(Box::new(of), place),
                    (Sign::Complement, of) => Term::Not(Box::new(of), place),
                    (Sign::Absolute, Term::Pool(all)) => Term::Pool(all.into_iter().map(|it| Term::Abs(Box::new(it), place.clone())).collect()),
                    (Sign::Absolute, of) => Term::Abs(Box::new(of), place),
                }
            }
        }
    }

    fn terms(&mut self, all: Vec<Expr>) -> Vec<Term> {
        all.into_iter().map(|it| self.term(it)).collect()
    }
}

fn signature(it: &Signature) -> (String, usize) {
    (format!("{}{}", if it.is_negative { "-" } else { "" }, it.name), it.arity as usize)
}

fn theory_term(it: tree::TheoryTerm) -> theory::TheoryTerm {
    use crate::theory::TheoryTerm;
    use crate::tree::TheoryKind;
    let list = |all: Vec<tree::TheoryTerm>| all.into_iter().map(theory_term).collect();
    match it.kind {
        TheoryKind::Num(it) => TheoryTerm::Num(it),
        TheoryKind::Str(it) => TheoryTerm::Str(it),
        TheoryKind::Inf => TheoryTerm::Inf,
        TheoryKind::Sup => TheoryTerm::Sup,
        TheoryKind::Sym(it) => TheoryTerm::Sym(it),
        TheoryKind::Var(it) => TheoryTerm::Var(it),
        TheoryKind::Fun(name, all) => TheoryTerm::Fun(name, list(all)),
        TheoryKind::Tuple(all) => TheoryTerm::Tuple(list(all)),
        TheoryKind::List(all) => TheoryTerm::List(list(all)),
        TheoryKind::Set(all) => TheoryTerm::Set(list(all)),
        TheoryKind::Mixed(all) => TheoryTerm::Mixed(all.into_iter().map(|it| (it.0, theory_term(it.1))).collect()),
    }
}

fn theory_definition(name: String, terms: Vec<tree::TermDef>, atoms: Vec<tree::AtomDef>) -> theory::TheoryDef {
    let operator = |it: tree::OperatorDef| theory::Operator {
        name: it.name,
        priority: it.priority,
        is_unary: it.arity == tree::Arity::Unary,
        is_right: it.arity == tree::Arity::Right,
    };
    let term = |it: tree::TermDef| theory::TermDef { name: it.name, operators: it.operators.into_iter().map(operator).collect() };
    let atom = |it: tree::AtomDef| theory::AtomDef { name: it.name, arity: it.arity as usize, elements: it.elements, guard: it.guard, kind: it.kind };
    theory::TheoryDef { name, terms: terms.into_iter().map(term).collect(), atoms: atoms.into_iter().map(atom).collect() }
}
