//! Brings the trees of statements into the form of `Program`: pools, chains of comparisons, heads with several atoms and
//! directives become rules with simpler parts.

use crate::parser::{Around, Sink, Stop, read, read_term};
use crate::theory::{self, TheoryElement};
use crate::tree::{self, Atom, Conditional, Cost, Expr, ExprKind, Extent, Item, Lit, Loc, Members, Sign, Signature, Statement, Test};
use crate::{
    ALL, Aggregate, Block, COST, Constant, EDGE, EXTERNAL, Element, Fold, HEURISTIC, Head, Include, Inside, Literal, Member, Mention, Op, PROJECT, Place, Program,
    Rel, Rule, SHOW, Script, Span, Term,
};
use std::sync::Arc;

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
            let head = Head::Choice { lower, elements: reading.elements, upper };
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

    /// A disjunction with heads such as `p(1..2)`, of which all have to be true together, as several without.
    fn spread(&mut self, elements: &[Element], body: &[Literal], line: usize) -> Vec<(Vec<Element>, Vec<Literal>)> {
        let is_plain = |it: &[Element]| it.len() == 1 && it[0].condition.is_empty();
        if is_plain(elements) || !elements.iter().any(|it| has_many(&it.atom)) {
            return vec![(elements.to_vec(), Vec::new())];
        }
        let shared = shared_variables(body);
        let mut out: Vec<(Vec<Element>, Vec<Literal>)> = vec![(Vec::new(), Vec::new())];
        for it in elements.iter() {
            let mut own = Vec::new();
            variables(&it.atom, &mut own);
            if has_many(&it.atom) && !it.condition.is_empty() && own.iter().any(|it| !shared.contains(it)) {
                let head = self.together(it, own, line);
                out.iter_mut().for_each(|one| one.0.push(head.clone()));
                continue;
            }
            let mut next = Vec::new();
            for (atom, more) in self.singles(&it.atom) {
                for (heads, body) in out.iter() {
                    let (mut heads, mut body) = (heads.clone(), body.clone());
                    heads.push(Element { atom: atom.clone(), condition: it.condition.clone() });
                    body.extend(more.iter().cloned());
                    next.push((heads, body));
                }
            }
            out = next;
        }
        out
    }

    /// A new atom that is true exactly if all atoms are that this head stands for, for one binding of its variables.
    fn together(&mut self, it: &Element, names: Vec<String>, line: usize) -> Element {
        self.made += 1;
        let mut arguments = vec![Term::Num(self.part as i64), Term::Num(line as i64), Term::Num(self.made as i64)];
        arguments.extend(names.into_iter().map(Term::Var));
        let whole = Term::Fun(ALL.to_string(), arguments);
        let mut needs = it.condition.clone();
        let singles = self.singles(&it.atom);
        for (atom, more) in singles {
            let mut body = vec![Literal::Atom(0, whole.clone())];
            body.extend(more.iter().cloned());
            self.push(line, Place::default(), Head::Atom(atom.clone()), body);
            needs.push(if more.is_empty() { Literal::Atom(0, atom) } else { conditional(vec![Literal::Atom(0, atom)], more) });
        }
        self.push(line, Place::default(), Head::Atom(whole.clone()), needs);
        Element { atom: whole, condition: it.condition.clone() }
    }

    /// The atoms that this one stands for, each with a variable for an interval or a pool in it, and what that is.
    fn singles(&mut self, atom: &Term) -> Vec<(Term, Vec<Literal>)> {
        if let Term::Pool(all) = atom {
            let mut out = Vec::new();
            for it in all.iter() {
                out.append(&mut self.singles(it));
            }
            return out;
        }
        let mut more = Vec::new();
        vec![(self.single(atom, &mut more), more)]
    }

    fn single(&mut self, term: &Term, more: &mut Vec<Literal>) -> Term {
        match term {
            Term::Pool(_) | Term::Range(_, _) | Term::Call(_, _, _) => {
                self.made += 1;
                // Unlike `_`, this has a value of its own.
                let var = Term::Var(format!("__I{}", self.made));
                more.push(Literal::Compare(var.clone(), Rel::Eq, term.clone()));
                var
            }
            Term::Fun(name, all) => Term::Fun(name.clone(), all.iter().map(|it| self.single(it, more)).collect()),
            Term::Bin(op, a, b, at) => {
                let a = self.single(a, more);
                Term::Bin(*op, Box::new(a), Box::new(self.single(b, more)), at.clone())
            }
            Term::Neg(a, at) => Term::Neg(Box::new(self.single(a, more)), at.clone()),
            Term::Not(a, at) => Term::Not(Box::new(self.single(a, more)), at.clone()),
            Term::Abs(a, at) => Term::Abs(Box::new(self.single(a, more)), at.clone()),
            _ => term.clone(),
        }
    }

    /// These comparisons, which are a chain, with a variable for each pool or interval. So that has one value at a time, on
    /// both of its sides. `needs` gets what these variables are.
    fn shared(&mut self, chain: Vec<Literal>, needs: &mut Vec<Literal>) -> Vec<Literal> {
        let (mut out, mut last) = (Vec::new(), None);
        for it in chain {
            out.push(match it {
                Literal::Compare(a, rel, b) => {
                    let a = match last.take() {
                        Some(it) => it,
                        None => self.single(&a, needs),
                    };
                    let b = self.single(&b, needs);
                    last = Some(b.clone());
                    Literal::Compare(a, rel, b)
                }
                _ => it,
            });
        }
        out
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

    // Heads

    fn head(&mut self, it: tree::Head) -> Result<Reading, String> {
        let all = match it {
            tree::Head::Aggregate(it) => return self.choice(it),
            tree::Head::Literal(it) => vec![Conditional { at: it.at, literal: it, condition: Vec::new() }],
            tree::Head::Either(_, all) => all,
            tree::Head::Theory(_) => Vec::new(),
        };
        let mut out = Reading::default();
        for it in all {
            let mut all = Vec::new();
            self.literal(it.literal, true, &mut all);
            match all.pop() {
                Some(Literal::Atom(0, atom)) => {
                    let condition = self.literals(it.condition);
                    out.elements.extend(ways(Element { atom, condition }));
                }
                Some(last) => {
                    if !it.condition.is_empty() {
                        return unsupported("a condition on such a head");
                    }
                    all.push(last);
                    out.needs.extend(comparison_variables(&all));
                    against(all, &mut out.body)?;
                }
                None => {}
            }
        }
        Ok(out)
    }

    /// The tuple by which a literal counts in `{..}`, and its conditions, once for each part of a pool. `which` is a number
    /// that no other one there has.
    fn counted(&mut self, all: Vec<Literal>, which: usize) -> Vec<(Vec<Term>, Vec<Literal>)> {
        if let [Literal::Atom(nots, atom)] = &all[..] {
            let nots = *nots;
            let mut out = Vec::new();
            // As clingo has it, so that an atom doesn't count again.
            for (atom, mut condition) in self.singles(atom) {
                condition.push(Literal::Atom(nots, atom.clone()));
                out.push((vec![Term::Num(nots as i64), atom], condition));
            }
            return out;
        }
        // Each comparison counts on its own, and once for each value of a pool or an interval.
        let mut needs = Vec::new();
        let own = if all.len() == 1 { self.shared(all, &mut needs) } else { all };
        let mut tuple = vec![Term::Num(3 + which as i64)];
        for it in own.iter().flat_map(|it| if let Literal::Aggregate(it) = it { &it.members[0].condition[..] } else { std::slice::from_ref(it) }) {
            if let Literal::Compare(a, _, b) = it {
                if !has_many(b) {
                    tuple.extend([a.clone(), b.clone()]);
                }
            }
        }
        needs.extend(own);
        vec![(tuple, needs)]
    }

    /// `{a : c; b} >= 1`, or `#sum{1 : a : c; 2 : b} >= 1`.
    fn choice(&mut self, it: tree::Aggregate) -> Result<Reading, String> {
        let (fold, own) = (it.fold, it.own);
        let is_set = matches!(it.members, Members::Set(_));
        let elements: Vec<(Vec<Expr>, Conditional)> = match it.members {
            Members::Set(all) => all.into_iter().map(|it| (Vec::new(), it)).collect(),
            Members::Head(all) => all,
            Members::Body(_) => Vec::new(),
        };
        let left = it.left.map(|(rel, it)| (flipped(rel), self.term(it)));
        let (mut all, mut members, mut has_others) = (Vec::new(), Vec::new(), false);
        for (tuple, it) in elements {
            let place = tuple.first().map_or(Place::default(), |it| self.place(it.at));
            let tuple: Vec<Term> = tuple.into_iter().map(|it| self.term(it)).collect();
            let mut literals = Vec::new();
            self.literal(it.literal, true, &mut literals);
            let condition = self.literals(it.condition);
            if let [Literal::Atom(0, atom)] = &literals[..] {
                all.push((Element { atom: atom.clone(), condition }, tuple, place));
                continue;
            }
            // This can't be chosen, but it counts.
            has_others = true;
            for (own, mut all) in self.counted(literals, members.len()) {
                all.extend(condition.iter().cloned());
                let tuple = if is_set { own } else { tuple.clone() };
                members.extend(apart(all).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom: false, condition }));
            }
        }
        let mut guards = Vec::new();
        guards.extend(left);
        guards.extend(it.right.map(|(rel, it)| (rel, self.term(it))));

        // As in clingo, a weight matters less if there is no guard. Then an atom can be chosen without one if it is the only
        // one here, or if no element has a condition.
        let (is_free, is_single) = (guards.is_empty(), all.len() == 1 && !has_others);
        let is_plain = is_free && !has_others && all.iter().all(|it| it.0.condition.is_empty());
        let mut elements = Vec::new();
        for (mut element, tuple, place) in all {
            let is_ignored = !is_free && fold == Fold::SumPlus && matches!(tuple.first(), Some(Term::Num(it)) if *it < 0);
            let has_weight = is_set || fold == Fold::Count || is_plain || is_free && is_single || !tuple.is_empty();
            let counted = if is_set { self.singles(&element.atom) } else { vec![(element.atom.clone(), Vec::new())] };
            for (atom, mut condition) in counted {
                condition.push(Literal::Atom(0, atom.clone()));
                condition.extend(element.condition.iter().cloned());
                let tuple = if is_set { vec![Term::Num(0), atom] } else { tuple.clone() };
                members.extend(apart(condition).into_iter().map(|condition| Member { place: place.clone(), tuple: tuple.clone(), is_atom: is_set, condition }));
            }
            if let (Fold::Sum | Fold::SumPlus, Some(it), true) = (fold, tuple.first(), is_single || !is_plain) {
                if !matches!(it, Term::Num(_)) {
                    // Only a number is a weight. Clingo tells which one isn't, and so does the sum if there is one.
                    let place = if is_free { place } else { Place::default() };
                    let same = Term::Bin(Op::Add, Box::new(it.clone()), Box::new(Term::Num(0)), place);
                    element.condition.push(Literal::Compare(same, Rel::Eq, it.clone()));
                    if fold == Fold::SumPlus && !is_free {
                        element.condition.push(Literal::Compare(it.clone(), Rel::Ge, Term::Num(0)));
                    }
                }
            }
            if has_weight && !is_ignored {
                elements.extend(ways(element));
            }
        }
        self.place_empty(&mut members, own);

        let mut out = Reading { elements, ..Reading::default() };
        let bounds = match &guards[..] {
            _ if !is_set || has_others && !guards.is_empty() => None,
            _ if guards.iter().any(|it| has_pool(&it.1)) => None,
            [] => Some((None, None)),
            [(Rel::Ge, it)] => Some((Some(it.clone()), None)),
            [(Rel::Le, it)] => Some((None, Some(it.clone()))),
            [(Rel::Eq, it)] => Some((Some(it.clone()), Some(it.clone()))),
            [(Rel::Ge, lower), (Rel::Le, upper)] => Some((Some(lower.clone()), Some(upper.clone()))),
            _ => None,
        };
        if bounds.is_none() && !guards.is_empty() {
            // If a guard has no value, there is nothing to choose either.
            for (_, it) in guards.iter() {
                let is_simple = matches!(it, Term::Num(_) | Term::Str(_) | Term::Var(_)) || matches!(it, Term::Fun(_, all) if all.is_empty());
                if !is_simple {
                    out.body.push(Literal::Compare(it.clone(), Rel::Eq, it.clone()));
                }
            }
            out.against = Some(Literal::Aggregate(Aggregate { nots: 1, fold, members, guards, split: Vec::new() }));
        }
        out.choice = Some(bounds.unwrap_or((None, None)));
        Ok(out)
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
                        members.extend(apart(condition).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom, condition }));
                    }
                }
            }
            Members::Body(all) => {
                for (tuple, condition) in all {
                    let place = tuple.first().map_or(Place::default(), |it| self.place(it.at));
                    let tuple: Vec<Term> = tuple.into_iter().map(|it| self.term(it)).collect();
                    let condition = self.literals(condition);
                    members.extend(apart(condition).into_iter().map(|condition| Member { place: place.clone(), tuple: tuple.clone(), is_atom: false, condition }));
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

/// Adds what holds if not all of these do.
fn against(mut all: Vec<Literal>, out: &mut Vec<Literal>) -> Result<(), String> {
    if let [Literal::Aggregate(it)] = &all[..] {
        // It is `not` of a chain of comparisons.
        out.extend(it.members[0].condition.iter().cloned());
        return Ok(());
    }
    if all.iter().any(|it| matches!(it, Literal::Compare(a, _, b) if has_many(a) || has_many(b))) {
        return unsupported("an interval or a pool in a comparison in a head");
    }
    if all.len() > 1 {
        out.push(not_all(all));
        return Ok(());
    }
    match all.pop() {
        Some(Literal::Atom(nots, atom)) => out.push(Literal::Atom(3 - nots, atom)),
        Some(Literal::Compare(a, rel, b)) => out.push(Literal::Compare(a, negated(rel), b)),
        _ => {}
    }
    Ok(())
}

/// `not` of these comparisons together, as a count of one that holds if they do.
fn not_all(all: Vec<Literal>) -> Literal {
    let members = vec![Member { place: Place::default(), tuple: vec![Term::Sym(CHAIN.to_string())], is_atom: false, condition: all }];
    Literal::Aggregate(Aggregate { nots: 1, fold: Fold::Count, members, guards: vec![(Rel::Ge, Term::Num(1))], split: Vec::new() })
}

/// The tuple by which `is_chain` knows what `not_all` gives. No program can write it.
const CHAIN: &str = "#chain";

fn is_chain(it: &Aggregate) -> bool {
    matches!(&it.members[..], [it] if matches!(&it.tuple[..], [Term::Sym(it)] if it == CHAIN))
}

/// The opposite of a comparison.
fn opposite(it: Literal) -> Literal {
    match it {
        Literal::Compare(a, rel, b) => Literal::Compare(a, negated(rel), b),
        _ => it,
    }
}

/// Conditions of which one has to hold for this one to hold. They have no `not` of a chain, which holds if one of its
/// comparisons doesn't.
fn apart(condition: Vec<Literal>) -> Vec<Vec<Literal>> {
    let mut out = vec![Vec::new()];
    for it in condition {
        let options = match it {
            Literal::Aggregate(it) if is_chain(&it) => it.members.into_iter().flat_map(|it| it.condition).map(opposite).collect(),
            _ => vec![it],
        };
        out = out.iter().flat_map(|old: &Vec<Literal>| options.iter().map(move |it| old.iter().chain([it]).cloned().collect())).collect();
    }
    out
}

/// The same for the condition of an element.
fn ways(it: Element) -> Vec<Element> {
    let atom = it.atom;
    apart(it.condition).into_iter().map(|condition| Element { atom: atom.clone(), condition }).collect()
}

/// Whether this stands for several terms.
fn has_pool(term: &Term) -> bool {
    match term {
        Term::Pool(_) => true,
        Term::Fun(_, all) | Term::Call(_, all, _) => all.iter().any(has_pool),
        Term::Bin(_, a, b, _) => has_pool(a) || has_pool(b),
        Term::Range(a, b) => has_pool(a) || has_pool(b),
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => has_pool(a),
        _ => false,
    }
}

fn has_many(term: &Term) -> bool {
    match term {
        Term::Pool(_) | Term::Range(_, _) | Term::Call(_, _, _) => true,
        Term::Fun(_, all) => all.iter().any(has_many),
        Term::Bin(_, a, b, _) => has_many(a) || has_many(b),
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => has_many(a),
        _ => false,
    }
}

/// `literal : condition` in a body. A chain of comparisons is several literals.
fn conditional(literal: Vec<Literal>, condition: Vec<Literal>) -> Literal {
    let mut names = Vec::new();
    for it in condition.iter().chain(&literal) {
        match it {
            Literal::Atom(_, atom) => variables(atom, &mut names),
            _ => comparison_variables(std::slice::from_ref(it)).into_iter().for_each(|it| variables(&Term::Var(it), &mut names)),
        }
    }
    let mut members = Vec::new();
    let both = condition.iter().cloned().chain(literal).collect();
    for (first, all) in [(1, condition), (0, both)] {
        let mut tuple = vec![Term::Num(first)];
        tuple.extend(names.iter().map(|it| Term::Var(it.clone())));
        members.extend(apart(all).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom: false, condition }));
    }
    Literal::Aggregate(Aggregate { nots: 0, fold: Fold::All, members, guards: Vec::new(), split: Vec::new() })
}

/// The variables that a whole rule with this body shares.
fn shared_variables(body: &[Literal]) -> Vec<String> {
    let mut out = Vec::new();
    for it in body.iter() {
        match it {
            Literal::Atom(_, atom) => variables(atom, &mut out),
            Literal::Compare(a, _, b) => {
                variables(a, &mut out);
                variables(b, &mut out);
            }
            Literal::Aggregate(it) => it.guards.iter().for_each(|it| variables(&it.1, &mut out)),
            Literal::Theory(_, it) => variables(&it.name, &mut out),
        }
    }
    out
}

/// The variables of comparisons, also of those in `not` of a chain.
fn comparison_variables(all: &[Literal]) -> Vec<String> {
    let mut out = Vec::new();
    for it in all.iter() {
        match it {
            Literal::Atom(_, _) | Literal::Theory(_, _) => {}
            Literal::Compare(_, _, _) => out.extend(shared_variables(std::slice::from_ref(it))),
            Literal::Aggregate(it) => it.members.iter().for_each(|it| out.extend(comparison_variables(&it.condition))),
        }
    }
    out
}

/// Adds the names of a term's variables, each once.
fn variables(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(it) => {
            if !out.contains(it) {
                out.push(it.clone());
            }
        }
        Term::Fun(_, all) | Term::Pool(all) | Term::Call(_, all, _) => {
            for it in all.iter() {
                variables(it, out);
            }
        }
        Term::Bin(_, a, b, _) | Term::Range(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::Neg(a, _) | Term::Not(a, _) | Term::Abs(a, _) => variables(a, out),
        _ => {}
    }
}
