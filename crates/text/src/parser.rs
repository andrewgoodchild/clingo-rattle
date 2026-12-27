use crate::lexer::{Token, tokens};
use crate::{Aggregate, COST, Element, Fold, Head, Literal, Member, Op, Program, Rel, Rule, SHOW, Term};

/// How deeply terms may nest, so that a hostile input can't overflow the stack.
const MAX_DEPTH: usize = 200;

struct Parser {
    tokens: Vec<(Token, usize)>,
    at: usize,
    depth: usize,
    /// Each `_` becomes a variable of its own.
    unnamed: usize,
    /// The program part `base`, or outside of any. Clingo leaves out the others unless it is told to use them.
    is_base: bool,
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

/// Adds the rules, constants and `#show`s of this text to `program`.
pub fn parse(source: &str, program: &mut Program) -> Result<(), String> {
    let mut parser = Parser {
        tokens: tokens(source)?,
        at: 0,
        depth: 0,
        unnamed: 0,
        is_base: true,
    };
    while *parser.peek() != Token::End {
        let (rules, shows) = (program.rules.len(), program.shows.len());
        parser.statement(program)?;
        if !parser.is_base {
            program.rules.truncate(rules);
            program.shows.truncate(shows);
        }
    }
    Ok(())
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

/// How tightly an operator binds. All but `**` group to the left.
fn binary(mark: &str) -> Option<(Op, u8)> {
    match mark {
        "^" => Some((Op::Xor, 1)),
        "?" => Some((Op::Or, 2)),
        "&" => Some((Op::And, 3)),
        "+" => Some((Op::Add, 4)),
        "-" => Some((Op::Sub, 4)),
        "*" => Some((Op::Mul, 5)),
        "/" => Some((Op::Div, 5)),
        "\\" => Some((Op::Mod, 5)),
        "**" => Some((Op::Pow, 6)),
        _ => None,
    }
}

/// `-p(X)` as an atom, whose name is `-p`. Any other term stays as it is.
fn as_atom(term: Term) -> Term {
    let of = match term {
        Term::Neg(of) if is_atom(&of) => *of,
        _ => return term,
    };
    match of {
        Term::Sym(name) if !name.starts_with('-') => Term::Sym(format!("-{name}")),
        Term::Fun(name, all) if !name.starts_with('-') => Term::Fun(format!("-{name}"), all),
        Term::Pool(all) => Term::Pool(all.into_iter().map(|it| as_atom(Term::Neg(Box::new(it)))).collect()),
        _ => Term::Neg(Box::new(of)),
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

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.at].0
    }

    fn line(&self) -> usize {
        self.tokens[self.at].1
    }

    fn step(&mut self) {
        if self.at + 1 < self.tokens.len() {
            self.at += 1;
        }
    }

    fn fail<T>(&self, wanted: &str) -> Result<T, String> {
        let found = match self.peek() {
            Token::Num(it) => format!("`{it}`"),
            Token::Name(it) | Token::Var(it) => format!("`{it}`"),
            Token::Str(it) => format!("\"{it}\""),
            Token::Directive(it) => format!("`#{it}`"),
            Token::Mark(it) => format!("`{it}`"),
            Token::End => "the end of the input".to_string(),
        };
        Err(format!("line {}: expected {wanted}, found {found}", self.line()))
    }

    fn unsupported<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("line {}: {what} isn't supported yet", self.line()))
    }

    fn sees(&self, mark: &str) -> bool {
        match self.peek() {
            Token::Mark(it) => *it == mark,
            _ => false,
        }
    }

    fn takes(&mut self, mark: &str) -> bool {
        let is_there = self.sees(mark);
        if is_there {
            self.step();
        }
        is_there
    }

    fn expect(&mut self, mark: &str) -> Result<(), String> {
        if self.takes(mark) { Ok(()) } else { self.fail(&format!("`{mark}`")) }
    }

    fn name(&mut self) -> Result<String, String> {
        if let Token::Name(it) = self.peek() {
            let name = it.clone();
            self.step();
            return Ok(name);
        }
        self.fail("a name")
    }

    fn statement(&mut self, program: &mut Program) -> Result<(), String> {
        let line = self.line();
        if let Token::Directive(it) = self.peek() {
            let directive = it.clone();
            let is_head = self.sees_aggregate() || matches!(directive.as_str(), "inf" | "sup" | "true" | "false");
            if !is_head {
                self.step();
                return self.directive(&directive, program);
            }
        }
        if self.sees(":~") {
            self.step();
            let body = if self.sees(".") { Vec::new() } else { self.literals(true)? };
            self.expect(".")?;
            self.expect("[")?;
            let head = self.cost(false)?;
            self.expect("]")?;
            program.rules.push(Rule { line, head, body });
            return Ok(());
        }
        let reading = if self.sees(":-") { Reading::default() } else { self.head()? };
        let mut body = Vec::new();
        if self.takes(":-") && !self.sees(".") {
            body = self.literals(true)?;
        }
        self.expect(".")?;
        let shared = shared_variables(&body);
        if let Some(it) = reading.needs.iter().find(|it| !shared.contains(it)) {
            return Err(format!("line {line}: unsafe variables: {it}"));
        }
        body.extend(reading.body);
        if let Some((lower, upper)) = reading.choice {
            let head = Head::Choice { lower, elements: reading.elements, upper };
            program.rules.push(Rule { line, head, body: body.clone() });
            if let Some(it) = reading.against {
                body.push(it);
                program.rules.push(Rule { line, head: Head::Constraint, body });
            }
            return Ok(());
        }
        for (mut elements, more) in self.spread(&reading.elements, &body, line)? {
            let mut body = body.clone();
            body.extend(more);
            let head = match &elements[..] {
                [] => Head::Constraint,
                [it] if it.condition.is_empty() => Head::Atom(elements.remove(0).atom),
                _ => Head::Either(elements),
            };
            program.rules.push(Rule { line, head, body });
        }
        Ok(())
    }

    /// A disjunction with heads such as `p(1..2)`, of which all have to be true together, as several without.
    fn spread(&mut self, elements: &[Element], body: &[Literal], line: usize) -> Result<Vec<(Vec<Element>, Vec<Literal>)>, String> {
        let is_plain = |it: &[Element]| it.len() == 1 && it[0].condition.is_empty();
        if is_plain(elements) || !elements.iter().any(|it| has_many(&it.atom)) {
            return Ok(vec![(elements.to_vec(), Vec::new())]);
        }
        let shared = shared_variables(body);
        let mut out: Vec<(Vec<Element>, Vec<Literal>)> = vec![(Vec::new(), Vec::new())];
        for it in elements.iter() {
            let mut own = Vec::new();
            variables(&it.atom, &mut own);
            if has_many(&it.atom) && !it.condition.is_empty() && own.iter().any(|it| !shared.contains(it)) {
                return Err(format!(
                    "line {line}: an interval or a pool in the head of a disjunction, with a variable of its condition, isn't supported yet"
                ));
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
        Ok(out)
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
            Term::Pool(_) | Term::Range(_, _) => {
                self.unnamed += 1;
                let var = Term::Var(format!("_{}", self.unnamed));
                more.push(Literal::Compare(var.clone(), Rel::Eq, term.clone()));
                var
            }
            Term::Fun(name, all) => Term::Fun(name.clone(), all.iter().map(|it| self.single(it, more)).collect()),
            Term::Bin(op, a, b) => {
                let a = self.single(a, more);
                Term::Bin(*op, Box::new(a), Box::new(self.single(b, more)))
            }
            Term::Neg(a) => Term::Neg(Box::new(self.single(a, more))),
            Term::Not(a) => Term::Not(Box::new(self.single(a, more))),
            Term::Abs(a) => Term::Abs(Box::new(self.single(a, more))),
            _ => term.clone(),
        }
    }

    /// A weight, perhaps a priority, and the rest of a tuple.
    fn cost(&mut self, is_gain: bool) -> Result<Head, String> {
        let weight = self.term()?;
        let priority = if self.takes("@") { self.term()? } else { Term::Num(0) };
        let mut all = vec![if is_gain { Term::Neg(Box::new(weight)) } else { weight }, priority];
        while self.takes(",") {
            all.push(self.term()?);
        }
        Ok(Head::Atom(Term::Fun(COST.to_string(), all)))
    }

    /// Each element of `#minimize` is a weak constraint.
    fn optimize(&mut self, is_gain: bool, program: &mut Program) -> Result<(), String> {
        self.expect("{")?;
        while !self.sees("}") {
            let line = self.line();
            let head = self.cost(is_gain)?;
            let is_bare = !self.takes(":") || self.sees(";") || self.sees("}");
            let body = if is_bare { Vec::new() } else { self.literals(false)? };
            program.rules.push(Rule { line, head, body });
            if !self.takes(";") {
                break;
            }
        }
        self.expect("}")?;
        self.expect(".")
    }

    fn directive(&mut self, directive: &str, program: &mut Program) -> Result<(), String> {
        match directive {
            "const" => {
                let name = self.name()?;
                self.expect("=")?;
                let value = self.term()?;
                self.expect(".")?;
                // An earlier one is from the command line, which wins.
                if !program.constants.iter().any(|it| it.0 == name) {
                    program.constants.push((name, value));
                }
                Ok(())
            }
            "minimize" | "minimise" => self.optimize(false, program),
            "maximize" | "maximise" => self.optimize(true, program),
            "show" => {
                let before = program.shown.clone();
                if program.shown.is_none() {
                    program.shown = Some(Vec::new());
                }
                if self.takes(".") {
                    return Ok(());
                }
                if let Some(it) = self.signature() {
                    self.expect(".")?;
                    if let Some(shown) = &mut program.shown {
                        shown.push(it);
                    }
                    return Ok(());
                }
                program.shown = before;
                let line = self.line();
                let head = Head::Atom(Term::Fun(SHOW.to_string(), vec![self.term()?]));
                let body = self.end_with_body()?;
                program.shows.push(Rule { line, head, body });
                Ok(())
            }
            // These only say how to search, or what is wanted from it by other options.
            "defined" | "project" | "heuristic" => {
                if self.signature().is_some() {
                    return self.expect(".");
                }
                if directive == "defined" {
                    return self.fail("a name and an arity");
                }
                self.atom()?;
                self.end_with_body()?;
                if directive == "heuristic" {
                    self.expect("[")?;
                    self.term()?;
                    if self.takes("@") {
                        self.term()?;
                    }
                    self.expect(",")?;
                    self.term()?;
                    self.expect("]")?;
                }
                Ok(())
            }
            // It is false unless a rule gives it, as any other atom.
            "external" => {
                self.atom()?;
                self.end_with_body()?;
                if self.takes("[") {
                    if self.term()? != Term::Sym("false".to_string()) {
                        return self.unsupported("an `#external` that isn't false");
                    }
                    self.expect("]")?;
                }
                Ok(())
            }
            "program" => {
                let name = self.name()?;
                let mut has_parameters = false;
                if self.takes("(") {
                    while !self.sees(")") {
                        self.name()?;
                        has_parameters = true;
                        if !self.takes(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                self.is_base = name == "base" && !has_parameters;
                self.expect(".")
            }
            _ => Err(format!("line {}: `#{directive}` isn't supported yet", self.line())),
        }
    }

    /// `p/2` or `-p/2`, if that is what comes, up to a `.`.
    fn signature(&mut self) -> Option<(String, usize)> {
        let start = self.at;
        let sign = if self.takes("-") { "-" } else { "" };
        if let Ok(name) = self.name() {
            if self.takes("/") {
                if let Token::Num(arity) = *self.peek() {
                    self.step();
                    if self.sees(".") {
                        return Some((format!("{sign}{name}"), arity as usize));
                    }
                }
            }
        }
        self.at = start;
        None
    }

    fn atom(&mut self) -> Result<Term, String> {
        let atom = self.term()?;
        let atom = as_atom(atom);
        if is_atom(&atom) { Ok(atom) } else { self.fail("an atom before this") }
    }

    /// `: body.`, or only the `.`.
    fn end_with_body(&mut self) -> Result<Vec<Literal>, String> {
        let has_body = self.takes(":") && !self.sees(".");
        let body = if has_body { self.literals(true)? } else { Vec::new() };
        self.expect(".")?;
        Ok(body)
    }

    fn head(&mut self) -> Result<Reading, String> {
        if self.sees_aggregate() {
            return self.choice(None);
        }
        let is_term = match self.peek() {
            Token::Directive(it) => it != "true" && it != "false",
            Token::Name(it) => it != "not",
            _ => true,
        };
        if is_term {
            let start = (self.at, self.unnamed);
            let first = self.term()?;
            if self.sees_aggregate() {
                return self.choice(Some((Rel::Ge, first)));
            }
            if let Some(rel) = self.relation() {
                if self.sees_aggregate() {
                    return self.choice(Some((flipped(rel), first)));
                }
            }
            (self.at, self.unnamed) = start;
        }
        let mut out = Reading::default();
        loop {
            let mut all = Vec::new();
            self.literal(false, &mut all)?;
            match all.pop() {
                Some(Literal::Atom(0, atom)) => {
                    let element = self.element(atom)?;
                    out.elements.push(element);
                }
                Some(last) => {
                    if self.sees(":") && !matches!(last, Literal::Aggregate(_)) {
                        return self.unsupported("a condition on such a head");
                    }
                    all.push(last);
                    out.needs.extend(comparison_variables(&all));
                    self.against(all, &mut out.body)?;
                }
                None => return self.fail("a head"),
            }
            // After a condition, `,` goes on with that.
            if !(self.takes(";") || self.takes("|") || self.takes(",")) {
                return Ok(out);
            }
        }
    }

    /// Adds what holds if not all of these do.
    fn against(&mut self, mut all: Vec<Literal>, out: &mut Vec<Literal>) -> Result<(), String> {
        if let [Literal::Aggregate(it)] = &all[..] {
            // It is `not` of a chain of comparisons.
            out.extend(it.members[0].condition.iter().cloned());
            return Ok(());
        }
        for it in all.iter() {
            if matches!(it, Literal::Compare(a, _, b) if has_many(a) || has_many(b)) {
                return self.unsupported("an interval or a pool in a comparison in a head");
            }
        }
        if all.len() > 1 {
            out.push(not_all(all));
            return Ok(());
        }
        match all.pop() {
            Some(Literal::Atom(nots, atom)) => out.push(Literal::Atom(3 - nots, atom)),
            Some(Literal::Compare(a, rel, b)) => out.push(Literal::Compare(a, negated(rel), b)),
            _ => return self.fail("a head"),
        }
        Ok(())
    }

    fn element(&mut self, atom: Term) -> Result<Element, String> {
        let has_condition = self.takes(":") && ![";", "|", "}", ":-", "."].iter().any(|it| self.sees(it));
        let condition = if has_condition { self.literals(false)? } else { Vec::new() };
        Ok(Element { atom, condition })
    }

    /// `{a : c; b} >= 1`, or `#sum{1 : a : c; 2 : b} >= 1`, after a guard on its left.
    fn choice(&mut self, left: Option<(Rel, Term)>) -> Result<Reading, String> {
        let is_set = self.sees("{");
        let fold = self.fold();
        self.expect("{")?;
        let (mut elements, mut members) = (Vec::new(), Vec::new());
        while !self.sees("}") {
            let mut tuple = Vec::new();
            if !is_set {
                if !self.sees(":") {
                    tuple.push(self.term()?);
                    while self.takes(",") {
                        tuple.push(self.term()?);
                    }
                }
                self.expect(":")?;
            }
            let atom = self.atom()?;
            let mut element = self.element(atom)?;
            // Clingo leaves out an element without a weight, so its atom can't be chosen either.
            let has_weight = is_set || fold == Fold::Count || !tuple.is_empty();
            if let (Fold::Sum | Fold::SumPlus, Some(it)) = (fold, tuple.first()) {
                if !matches!(it, Term::Num(_)) {
                    let same = Term::Bin(Op::Add, Box::new(it.clone()), Box::new(Term::Num(0)));
                    element.condition.push(Literal::Compare(same, Rel::Eq, it.clone()));
                }
            }
            let counted = if is_set { self.singles(&element.atom) } else { vec![(element.atom.clone(), Vec::new())] };
            if has_weight {
                for (atom, mut condition) in counted {
                    condition.push(Literal::Atom(0, atom.clone()));
                    condition.extend(element.condition.iter().cloned());
                    let tuple = if is_set { vec![Term::Num(0), atom] } else { tuple.clone() };
                    members.push(Member { tuple, is_atom: is_set, condition });
                }
                elements.push(element);
            }
            if !self.takes(";") {
                break;
            }
        }
        self.expect("}")?;
        let mut guards = Vec::new();
        guards.extend(left);
        if let Some(rel) = self.relation() {
            guards.push((rel, self.term()?));
        } else if !self.sees(":-") && !self.sees(".") {
            guards.push((Rel::Le, self.term()?));
        }

        let mut out = Reading { elements, ..Reading::default() };
        let bounds = match &guards[..] {
            _ if !is_set => None,
            [] => Some((None, None)),
            [(Rel::Ge, it)] => Some((Some(it.clone()), None)),
            [(Rel::Le, it)] => Some((None, Some(it.clone()))),
            [(Rel::Eq, it)] => Some((Some(it.clone()), Some(it.clone()))),
            [(Rel::Ge, lower), (Rel::Le, upper)] => Some((Some(lower.clone()), Some(upper.clone()))),
            _ => None,
        };
        if bounds.is_none() && !guards.is_empty() {
            out.against = Some(Literal::Aggregate(Aggregate { nots: 1, fold, members, guards, is_split: false }));
        }
        out.choice = Some(bounds.unwrap_or((None, None)));
        Ok(out)
    }

    /// In a body `;` separates literals as `,` does, and in a condition it ends them.
    fn literals(&mut self, in_body: bool) -> Result<Vec<Literal>, String> {
        let mut all = Vec::new();
        loop {
            let count = all.len();
            self.literal(in_body, &mut all)?;
            if in_body && self.takes(":") {
                let literal = match all.pop() {
                    Some(it) if all.len() == count && !matches!(it, Literal::Aggregate(_)) => it,
                    _ => return self.fail("one literal before a condition, and"),
                };
                let is_bare = self.sees(";") || self.sees(".");
                let condition = if is_bare { Vec::new() } else { self.literals(false)? };
                all.push(conditional(literal, condition));
                if !self.takes(";") {
                    return Ok(all);
                }
                continue;
            }
            if !(self.takes(",") || in_body && self.takes(";")) {
                return Ok(all);
            }
        }
    }

    fn relation(&mut self) -> Option<Rel> {
        let rel = match self.peek() {
            Token::Mark("=") | Token::Mark("==") => Rel::Eq,
            Token::Mark("!=") | Token::Mark("<>") => Rel::Ne,
            Token::Mark("<") => Rel::Lt,
            Token::Mark("<=") => Rel::Le,
            Token::Mark(">") => Rel::Gt,
            Token::Mark(">=") => Rel::Ge,
            _ => return None,
        };
        self.step();
        Some(rel)
    }

    fn nots(&mut self) -> u8 {
        let mut nots = 0;
        while *self.peek() == Token::Name("not".to_string()) {
            self.step();
            nots += 1;
        }
        // `not not not a` is `not a`.
        if nots > 2 { 2 - nots % 2 } else { nots }
    }

    fn sees_aggregate(&self) -> bool {
        match self.peek() {
            Token::Mark(it) => *it == "{",
            Token::Directive(it) => matches!(it.as_str(), "count" | "sum" | "sum+" | "min" | "max"),
            _ => false,
        }
    }

    /// Takes an aggregate's name, if there is one.
    fn fold(&mut self) -> Fold {
        let fold = match self.peek() {
            Token::Directive(it) => match it.as_str() {
                "count" => Fold::Count,
                "sum" => Fold::Sum,
                "min" => Fold::Min,
                "max" => Fold::Max,
                _ => Fold::SumPlus,
            },
            _ => return Fold::Count,
        };
        self.step();
        fold
    }

    /// Starts at the aggregate's name, or at `{`, which counts atoms.
    fn aggregate(&mut self, nots: u8, left: Option<(Rel, Term)>, in_body: bool) -> Result<Literal, String> {
        if !in_body {
            return self.fail("no aggregate in a condition");
        }
        let is_set = self.sees("{");
        let fold = self.fold();
        self.expect("{")?;
        let mut members = Vec::new();
        while !self.sees("}") {
            let mut heads = Vec::new();
            if is_set {
                let nots = self.nots();
                let atom = self.atom()?;
                // As clingo has it, so that an atom doesn't count again.
                for (atom, mut condition) in self.singles(&atom) {
                    condition.push(Literal::Atom(nots, atom.clone()));
                    heads.push((vec![Term::Num(nots as i64), atom], condition));
                }
            } else {
                let mut tuple = Vec::new();
                if !self.sees(":") {
                    tuple.push(self.term()?);
                    while self.takes(",") {
                        tuple.push(self.term()?);
                    }
                }
                heads.push((tuple, Vec::new()));
            }
            let has_condition = self.takes(":") && !self.sees(";") && !self.sees("}");
            let more = if has_condition { self.literals(false)? } else { Vec::new() };
            for (tuple, mut condition) in heads {
                condition.extend(more.iter().cloned());
                members.push(Member { tuple, is_atom: is_set, condition });
            }
            if !self.takes(";") {
                break;
            }
        }
        self.expect("}")?;
        let mut guards = Vec::new();
        guards.extend(left);
        if let Some(rel) = self.relation() {
            guards.push((rel, self.term()?));
        } else if !self.sees(",") && !self.sees(";") && !self.sees(".") && !self.sees(":") {
            guards.push((Rel::Le, self.term()?));
        }
        Ok(Literal::Aggregate(Aggregate {
            nots,
            fold,
            members,
            guards,
            is_split: false,
        }))
    }

    fn literal(&mut self, in_body: bool, all: &mut Vec<Literal>) -> Result<(), String> {
        let nots = self.nots();
        if self.sees_aggregate() {
            all.push(self.aggregate(nots, None, in_body)?);
            return Ok(());
        }
        if let Token::Directive(it) = self.peek() {
            if it == "true" || it == "false" {
                let is_true = (it == "true") != (nots == 1);
                self.step();
                let rel = if is_true { Rel::Eq } else { Rel::Ne };
                all.push(Literal::Compare(Term::Num(0), rel, Term::Num(0)));
                return Ok(());
            }
            if it != "inf" && it != "sup" {
                let what = format!("`#{it}` in a body");
                return self.unsupported(&what);
            }
        }

        let mut left = self.term()?;
        if self.sees_aggregate() {
            all.push(self.aggregate(nots, Some((Rel::Ge, left)), in_body)?);
            return Ok(());
        }
        let start = all.len();
        while let Some(rel) = self.relation() {
            if self.sees_aggregate() {
                if all.len() > start {
                    return self.fail("one term before an aggregate");
                }
                all.push(self.aggregate(nots, Some((flipped(rel), left)), in_body)?);
                return Ok(());
            }
            if let Token::Directive(it) = self.peek() {
                if it != "inf" && it != "sup" {
                    let what = format!("`#{it}` in a body");
                    return self.unsupported(&what);
                }
            }
            let right = self.term()?;
            all.push(Literal::Compare(left, rel, right.clone()));
            left = right;
        }
        if nots == 1 && all.len() > start {
            let mut own = all.split_off(start);
            all.push(match own.pop() {
                Some(Literal::Compare(a, rel, b)) if own.is_empty() => Literal::Compare(a, negated(rel), b),
                last => {
                    own.extend(last);
                    not_all(own)
                }
            });
        }
        if all.len() == start {
            let left = as_atom(left);
            if !is_atom(&left) {
                return self.fail("a comparison");
            }
            all.push(Literal::Atom(nots, left));
        }
        Ok(())
    }

    /// A term, which may be an interval.
    fn term(&mut self) -> Result<Term, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("line {}: this term nests too deeply", self.line()));
        }
        let mut term = self.binary(1)?;
        if self.takes("..") {
            let end = self.binary(1)?;
            term = Term::Range(Box::new(term), Box::new(end));
        }
        self.depth -= 1;
        Ok(term)
    }

    fn binary(&mut self, least: u8) -> Result<Term, String> {
        let mut left = self.unary()?;
        loop {
            let (op, level) = match self.peek() {
                Token::Mark(it) => match binary(it) {
                    Some(it) => it,
                    None => return Ok(left),
                },
                _ => return Ok(left),
            };
            if level < least {
                return Ok(left);
            }
            self.step();
            self.depth += 1;
            if self.depth > MAX_DEPTH {
                return Err(format!("line {}: this term nests too deeply", self.line()));
            }
            let right = self.binary(if op == Op::Pow { level } else { level + 1 })?;
            self.depth -= 1;
            left = Term::Bin(op, Box::new(left), Box::new(right));
        }
    }

    fn unary(&mut self) -> Result<Term, String> {
        let is_minus = self.sees("-");
        if !is_minus && !self.sees("~") {
            return self.primary();
        }
        self.step();
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("line {}: this term nests too deeply", self.line()));
        }
        let of = self.unary()?;
        self.depth -= 1;
        Ok(match of {
            Term::Num(it) if is_minus => Term::Num(-it),
            _ if is_minus => Term::Neg(Box::new(of)),
            _ => Term::Not(Box::new(of)),
        })
    }

    /// What is between two parentheses, for each part of a pool. The flag says that a comma came last.
    fn arguments(&mut self) -> Result<Vec<(Vec<Term>, bool)>, String> {
        let mut pool = Vec::new();
        loop {
            let (mut all, mut ends_in_comma) = (Vec::new(), false);
            while !self.sees(")") && !self.sees(";") {
                all.push(self.term()?);
                ends_in_comma = self.takes(",");
                if !ends_in_comma {
                    break;
                }
            }
            pool.push((all, ends_in_comma));
            if !self.takes(";") {
                self.expect(")")?;
                return Ok(pool);
            }
        }
    }

    fn primary(&mut self) -> Result<Term, String> {
        let token = self.peek().clone();
        match token {
            Token::Num(it) => {
                self.step();
                Ok(Term::Num(it))
            }
            Token::Str(it) => {
                self.step();
                Ok(Term::Str(it))
            }
            Token::Var(it) => {
                self.step();
                if it == "_" {
                    self.unnamed += 1;
                    return Ok(Term::Var(format!("_{}", self.unnamed)));
                }
                Ok(Term::Var(it))
            }
            Token::Directive(it) if it == "inf" => {
                self.step();
                Ok(Term::Inf)
            }
            Token::Directive(it) if it == "sup" => {
                self.step();
                Ok(Term::Sup)
            }
            Token::Name(name) if name != "not" => {
                self.step();
                if !self.takes("(") {
                    return Ok(Term::Sym(name));
                }
                let mut all = Vec::new();
                for (arguments, _) in self.arguments()? {
                    all.push(if arguments.is_empty() {
                        Term::Sym(name.clone())
                    } else {
                        Term::Fun(name.clone(), arguments)
                    });
                }
                Ok(one_or_pool(all))
            }
            Token::Mark("(") => {
                self.step();
                let mut all = Vec::new();
                for (mut arguments, ends_in_comma) in self.arguments()? {
                    all.push(if arguments.len() == 1 && !ends_in_comma {
                        arguments.remove(0)
                    } else {
                        Term::Fun(String::new(), arguments)
                    });
                }
                Ok(one_or_pool(all))
            }
            Token::Mark("|") => {
                self.step();
                let of = self.term()?;
                self.expect("|")?;
                Ok(Term::Abs(Box::new(of)))
            }
            _ => self.fail("a term"),
        }
    }
}

/// `not` of these comparisons together, as a count of one that holds if they do.
fn not_all(all: Vec<Literal>) -> Literal {
    let members = vec![Member { tuple: vec![Term::Num(1)], is_atom: false, condition: all }];
    Literal::Aggregate(Aggregate { nots: 1, fold: Fold::Count, members, guards: vec![(Rel::Ge, Term::Num(1))], is_split: false })
}

/// Whether this stands for several terms.
fn has_many(term: &Term) -> bool {
    match term {
        Term::Pool(_) | Term::Range(_, _) => true,
        Term::Fun(_, all) => all.iter().any(has_many),
        Term::Bin(_, a, b) => has_many(a) || has_many(b),
        Term::Neg(a) | Term::Not(a) | Term::Abs(a) => has_many(a),
        _ => false,
    }
}

/// `literal : condition` in a body.
fn conditional(literal: Literal, condition: Vec<Literal>) -> Literal {
    let mut names = Vec::new();
    for it in condition.iter().chain([&literal]) {
        match it {
            Literal::Atom(_, atom) => variables(atom, &mut names),
            Literal::Compare(a, _, b) => {
                variables(a, &mut names);
                variables(b, &mut names);
            }
            Literal::Aggregate(_) => {}
        }
    }
    let tuple = |first: i64| {
        let mut out = vec![Term::Num(first)];
        out.extend(names.iter().map(|it| Term::Var(it.clone())));
        out
    };
    let mut both = condition.clone();
    both.push(literal);
    let members = vec![
        Member { tuple: tuple(1), is_atom: false, condition },
        Member { tuple: tuple(0), is_atom: false, condition: both },
    ];
    Literal::Aggregate(Aggregate { nots: 0, fold: Fold::All, members, guards: Vec::new(), is_split: false })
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
        }
    }
    out
}

/// The variables of comparisons, also of those in `not` of a chain.
fn comparison_variables(all: &[Literal]) -> Vec<String> {
    let mut out = Vec::new();
    for it in all.iter() {
        match it {
            Literal::Atom(_, _) => {}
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
        Term::Fun(_, all) | Term::Pool(all) => {
            for it in all.iter() {
                variables(it, out);
            }
        }
        Term::Bin(_, a, b) | Term::Range(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Term::Neg(a) | Term::Not(a) | Term::Abs(a) => variables(a, out),
        _ => {}
    }
}

fn one_or_pool(mut all: Vec<Term>) -> Term {
    if all.len() == 1 { all.remove(0) } else { Term::Pool(all) }
}
