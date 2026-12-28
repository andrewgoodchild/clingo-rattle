use crate::lexer::{Placed, Token, tokens};
use crate::wording;
use crate::theory::{Text, TheoryAtom, TheoryElement};
use crate::{
    ALL, Aggregate, Block, COST, Constant, EDGE, EXTERNAL, Element, Fold, HEURISTIC, Head, Include, Inside, Literal, Member, Mention, Op, PROJECT, Place, Program,
    Rel, Rule, SHOW, Script, Span, Term,
};
use std::sync::Arc;

/// The words after `#` that mean something.
const DIRECTIVES: [&str; 23] = [
    "const", "count", "defined", "edge", "external", "false", "heuristic", "include", "inf", "max", "maximize", "maximise", "min",
    "minimize", "minimise", "program", "project", "show", "sum", "sum+", "sup", "theory", "true",
];

/// How deeply terms may nest, so that a hostile input can't overflow the stack.
const MAX_DEPTH: usize = 200;

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Placed>,
    at: usize,
    depth: usize,
    /// Each `_` becomes a variable of its own.
    unnamed: usize,
    /// The program part that rules are added to.
    part: usize,
    file: String,
    /// Where all of this is said to be, if it isn't at its place in the text.
    fixed: Option<Place>,
    mentions: Vec<Mention>,
    /// What is read is a head, which no rule has to give.
    is_head: bool,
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
    parse_part(source, 0, 0, program, &mut |it, _, _, program| {
        program.includes.push(it);
        Ok(false)
    })
}

/// Reads a file that a text includes. It gets the part that the text is in, the part that the text started in, and the
/// program. It returns whether it read the file now.
pub type Reader<'a> = dyn FnMut(Include, usize, usize, &mut Program) -> Result<bool, String> + 'a;

/// Puts an error that only has a line into the form of all others.
fn positioned(error: String) -> String {
    match error.strip_prefix("line ").and_then(|it| it.split_once(": ")) {
        Some((line, rest)) => format!("{line}:1-2: error: {rest}"),
        None => error,
    }
}

/// The same, but what comes before any `#program` is in this part, and `read` reads the files that it includes. As in
/// clingo, what comes after such a file is in the part `first`, whatever `#program` came before. Errors in this text start
/// with its line, while those of `read` start with a file.
pub fn parse_part(source: &str, part: usize, first: usize, program: &mut Program, read: &mut Reader) -> Result<(), String> {
    let file = program.file.clone();
    let placed = |error: String| format!("{file}:{}", positioned(error));
    // Of a text with syntax errors, this says what clingo does.
    let reworded = |errors: String| {
        let all: Vec<String> = wording::errors(source).iter().map(|it| format!("{file}:{it}")).collect();
        if all.is_empty() { errors } else { all.join("\n\n") }
    };
    let mut parser = Parser::new(source).map_err(placed).map_err(reworded)?;
    parser.part = part;
    parser.file = file.clone();
    let mut wrong = Vec::new();
    // As in clingo, an error soon after another isn't told.
    let mut again = 0;
    while *parser.peek() != Token::End {
        let (count, start) = (program.includes.len(), parser.at);
        if let Err(error) = parser.statement(program) {
            if parser.drop_bad() {
                // Without what is no token at all, the statement may be right.
                wrong.push(placed(error));
                parser.at = start;
                continue;
            }
            if parser.at >= again {
                wrong.push(placed(error));
            }
            if !parser.recover() {
                break;
            }
            again = parser.at + 2;
            continue;
        }
        if !wrong.is_empty() {
            continue;
        }
        if program.includes.len() > count && !program.includes[count].is_builtin {
            let it = program.includes.remove(count);
            if read(it, parser.part, first, program)? {
                parser.part = first;
            }
        }
    }
    if !wrong.is_empty() {
        return Err(reworded(wrong.join("\n\n")));
    }
    program.mentions.append(&mut parser.mentions);
    Ok(())
}

/// The same for a text that was written for something at this place. An error names that place.
pub fn parse_placed(source: &str, part: Block, place: Place, program: &mut Program) -> Result<(), String> {
    let at = place.text();
    let moved = |error: String| match error.split_once(": ") {
        Some((_, rest)) => format!("{at}: {rest}"),
        None => error,
    };
    let mut parser = Parser::new(source).map_err(positioned).map_err(moved)?;
    parser.part = place_of(part, program);
    parser.fixed = Some(place.clone());
    while *parser.peek() != Token::End {
        parser.statement(program).map_err(positioned).map_err(moved)?;
    }
    program.mentions.append(&mut parser.mentions);
    Ok(())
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
    let mut parser = Parser::new(source).map_err(positioned)?;
    parser.file = "<string>".to_string();
    let term = parser.term().map_err(positioned)?;
    if *parser.peek() == Token::End { Ok(term) } else { parser.fail("the end of the term") }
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

impl<'a> Parser<'a> {
    fn new(source: &'a str) -> Result<Parser<'a>, String> {
        Ok(Parser { source, tokens: tokens(source)?, at: 0, depth: 0, unnamed: 0, part: 0, file: String::new(), fixed: None, mentions: Vec::new(), is_head: false })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.at].token
    }

    fn line(&self) -> usize {
        self.tokens[self.at].line
    }

    /// The line and the column of a place in the source.
    fn position(&self, line: usize, at: usize) -> (usize, usize) {
        let bytes = &self.source.as_bytes()[..at.min(self.source.len())];
        let start = bytes.iter().rposition(|it| *it == b'\n').map_or(0, |it| it + 1);
        // Clingo counts characters.
        (line, bytes[start..].iter().filter(|it| **it & 0xC0 != 0x80).count() + 1 + (at - bytes.len()))
    }

    /// From this token up to the one before the next.
    fn since(&self, start: usize) -> Place {
        if let Some(it) = &self.fixed {
            return it.clone();
        }
        let first = &self.tokens[start];
        let last = &self.tokens[self.at.max(start + 1) - 1];
        // No token but a script has several lines.
        let line = if matches!(last.token, Token::Script(_, _)) { self.tokens[self.at].line } else { last.line };
        let (from, to) = (self.position(first.line, first.at), self.position(line, last.end));
        Place(Some(Arc::new(Span { file: self.file.clone(), from, to, inside: None })))
    }

    /// The same for a whole rule, with what messages about it need. `weight` is where the weight of a cost is.
    fn whole(&self, start: usize, weight: Option<Place>) -> Place {
        let place = self.since(start);
        let mut variables: Vec<(String, Place)> = Vec::new();
        let all = &self.tokens[start..self.at.max(start + 1)];
        // The last of them has the last number.
        let mut unnamed = self.unnamed.saturating_sub(all.iter().filter(|it| matches!(&it.token, Token::Var(it) if it == "_")).count());
        for i in start..self.at.max(start + 1) {
            if let Token::Var(name) = &self.tokens[i].token {
                let mut name = name.clone();
                if name == "_" {
                    unnamed += 1;
                    name = format!("_{unnamed}");
                }
                if !variables.iter().any(|it| it.0 == name) {
                    let it = &self.tokens[i];
                    let (from, to) = (self.position(it.line, it.at), self.position(it.line, it.end));
                    let place = Place(Some(Arc::new(Span { file: self.file.clone(), from, to, inside: None })));
                    variables.push((name, self.fixed.clone().unwrap_or(place)));
                }
            }
        }
        match place.0 {
            Some(span) if !variables.is_empty() || weight.is_some() => {
                let text = &self.source[self.tokens[start].at..self.tokens[self.at.max(start + 1) - 1].end];
                let text = text.split_whitespace().collect::<Vec<&str>>().join(" ");
                Place(Some(Arc::new(Span { inside: Some(Box::new(Inside { text, variables, weight })), ..(*span).clone() })))
            }
            it => Place(it),
        }
    }

    /// Takes away the next token if it is none of the language.
    fn drop_bad(&mut self) -> bool {
        let is_bad = self.is_bad();
        if is_bad {
            self.tokens.remove(self.at);
            self.depth = 0;
        }
        is_bad
    }

    fn is_bad(&self) -> bool {
        match self.peek() {
            Token::Bad(_) | Token::Mark("$") => true,
            Token::Directive(it) => !DIRECTIVES.contains(&it.as_str()),
            _ => false,
        }
    }

    /// Goes on after the next `.`, if there is one.
    fn recover(&mut self) -> bool {
        self.depth = 0;
        while !self.sees(".") {
            if *self.peek() == Token::End {
                return false;
            }
            self.step();
        }
        self.step();
        true
    }

    /// Reads on from here with the lexer for theories.
    fn theory_text(&self) -> Text<'a> {
        Text::new(self.source.as_bytes(), self.tokens[self.at].at, self.line())
    }

    /// Goes on after what the lexer for theories has read.
    fn resume(&mut self, text: &Text) {
        while self.at + 1 < self.tokens.len() && self.tokens[self.at].at < text.at {
            self.at += 1;
        }
    }

    fn step(&mut self) {
        if self.at + 1 < self.tokens.len() {
            self.at += 1;
        }
    }

    fn fail<T>(&self, wanted: &str) -> Result<T, String> {
        let found = match self.peek() {
            Token::Num(_) => "<NUMBER>".to_string(),
            Token::Name(it) if it == "not" => it.clone(),
            Token::Name(_) => "<IDENTIFIER>".to_string(),
            Token::Var(it) if it == "_" => "<ANONYMOUS>".to_string(),
            Token::Var(_) => "<VARIABLE>".to_string(),
            Token::Str(_) => "<STRING>".to_string(),
            Token::Directive(it) => format!("#{it}"),
            Token::Mark(it) => it.to_string(),
            Token::Script(_, _) => "#script".to_string(),
            Token::Bad(it) => it.clone(),
            Token::End => "EOF".to_string(),
        };
        let at = &self.tokens[self.at];
        let (mut from, mut to) = (self.position(at.line, at.at), self.position(at.line, at.end));
        if at.at == self.source.len() && !self.source.ends_with('\n') {
            // As if the last line had an end.
            (from, to) = ((at.line + 1, 1), (at.line + 1, 2));
        }
        let place = format!("{}:{}-{}", from.0, from.1, to.1);
        if self.is_bad() {
            return Err(format!("{place}: error: lexer error, unexpected {found}"));
        }
        let wanted = if wanted.is_empty() { String::new() } else { format!(", expecting {wanted}") };
        Err(format!("{place}: error: syntax error, unexpected {found}{wanted}"))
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
        if self.takes(mark) { Ok(()) } else { self.fail(if mark == "." { "" } else { mark }) }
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
        let (line, start) = (self.line(), self.at);
        if let Token::Directive(it) = self.peek() {
            let directive = it.clone();
            let is_head = self.sees_aggregate() || matches!(directive.as_str(), "inf" | "sup" | "true" | "false");
            if !is_head {
                self.step();
                return self.directive(&directive, program);
            }
        }
        if let Token::Script(language, code) = self.peek() {
            let (language, code) = (language.clone(), code.clone());
            self.step();
            self.expect(".")?;
            program.scripts.push(Script { place: self.since(start), language, code });
            return Ok(());
        }
        if self.sees(":~") {
            self.step();
            let body = if self.sees(".") { Vec::new() } else { self.literals(true)? };
            self.expect(".")?;
            self.expect("[")?;
            let (head, weight) = self.cost(false)?;
            self.expect("]")?;
            program.rules.push(Rule { line, place: self.whole(start, Some(weight)), part: self.part, head, body });
            return Ok(());
        }
        if self.sees_theory() {
            let head = Head::Theory(self.theory_atom()?);
            let body = if self.takes(":-") && !self.sees(".") { self.literals(true)? } else { Vec::new() };
            self.expect(".")?;
            program.rules.push(Rule { line, place: self.whole(start, None), part: self.part, head, body });
            return Ok(());
        }
        let reading = if self.sees(":-") { Reading::default() } else { self.head()? };
        let mut body = Vec::new();
        if self.takes(":-") && !self.sees(".") {
            body = self.literals(true)?;
        }
        self.expect(".")?;
        let place = self.whole(start, None);
        let shared = shared_variables(&body);
        if let Some(it) = reading.needs.iter().find(|it| !shared.contains(it)) {
            let text = place.unsafe_text(std::slice::from_ref(it));
            return Err(text.trim_start_matches(&format!("{}:", self.file)).trim_end().to_string());
        }
        body.extend(reading.body);
        if let Some((lower, upper)) = reading.choice {
            let head = Head::Choice { lower, elements: reading.elements, upper };
            program.rules.push(Rule { line, place: place.clone(), part: self.part, head, body: body.clone() });
            if let Some(it) = reading.against {
                body.push(it);
                program.rules.push(Rule { line, place, part: self.part, head: Head::Constraint, body });
            }
            return Ok(());
        }
        for (mut elements, more) in self.spread(&reading.elements, &body, line, &mut program.rules)? {
            let mut body = body.clone();
            body.extend(more);
            let head = match &elements[..] {
                [] => Head::Constraint,
                [it] if it.condition.is_empty() => Head::Atom(elements.remove(0).atom),
                _ => Head::Either(elements),
            };
            program.rules.push(Rule { line, place: place.clone(), part: self.part, head, body });
        }
        Ok(())
    }

    /// A disjunction with heads such as `p(1..2)`, of which all have to be true together, as several without.
    fn spread(&mut self, elements: &[Element], body: &[Literal], line: usize, rules: &mut Vec<Rule>) -> Result<Vec<(Vec<Element>, Vec<Literal>)>, String> {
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
                let head = self.together(it, own, line, rules);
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
        Ok(out)
    }

    /// A new atom that is true exactly if all atoms are that this head stands for, for one binding of its variables.
    fn together(&mut self, it: &Element, names: Vec<String>, line: usize, rules: &mut Vec<Rule>) -> Element {
        self.unnamed += 1;
        let mut arguments = vec![Term::Num(self.part as i64), Term::Num(line as i64), Term::Num(self.unnamed as i64)];
        arguments.extend(names.into_iter().map(Term::Var));
        let whole = Term::Fun(ALL.to_string(), arguments);
        let part = self.part;
        let mut rule = |head: &Term, body: Vec<Literal>| {
            rules.push(Rule { line, place: Place::default(), part, head: Head::Atom(head.clone()), body });
        };
        let mut needs = it.condition.clone();
        let singles = self.singles(&it.atom);
        for (atom, more) in singles {
            let mut body = vec![Literal::Atom(0, whole.clone())];
            body.extend(more.iter().cloned());
            rule(&atom, body);
            needs.push(if more.is_empty() { Literal::Atom(0, atom) } else { conditional(vec![Literal::Atom(0, atom)], more) });
        }
        rule(&whole, needs);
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
                self.unnamed += 1;
                // Unlike `_`, this has a value of its own.
                let var = Term::Var(format!("__I{}", self.unnamed));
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

    /// A weight, perhaps a priority, and the rest of a tuple.
    fn cost(&mut self, is_gain: bool) -> Result<(Head, Place), String> {
        let start = self.at;
        let weight = self.term()?;
        let place = self.since(start);
        let priority = if self.takes("@") { self.term()? } else { Term::Num(0) };
        let mut all = vec![if is_gain { Term::Neg(Box::new(weight), Place::default()) } else { weight }, priority];
        while self.takes(",") {
            all.push(self.term()?);
        }
        Ok((Head::Atom(Term::Fun(COST.to_string(), all)), place))
    }

    /// Each element of `#minimize` is a weak constraint.
    fn optimize(&mut self, is_gain: bool, program: &mut Program) -> Result<(), String> {
        self.expect("{")?;
        while !self.sees("}") {
            let (line, start) = (self.line(), self.at);
            let (head, weight) = self.cost(is_gain)?;
            let place = self.whole(start, Some(weight));
            let is_bare = !self.takes(":") || self.sees(";") || self.sees("}");
            let body = if is_bare { Vec::new() } else { self.literals(false)? };
            program.rules.push(Rule { line, place, part: self.part, head, body });
            if !self.has_more()? {
                break;
            }
        }
        self.expect("}")?;
        self.expect(".")
    }

    fn directive(&mut self, directive: &str, program: &mut Program) -> Result<(), String> {
        let (line, start) = (self.line(), self.at - 1);
        match directive {
            "const" => {
                let name = self.name()?;
                if !self.takes("==") {
                    self.expect("=")?;
                }
                let first = self.at;
                let value = self.term()?;
                // Neither variables nor pools may be in it.
                if let Some(it) = (first..self.at).find(|it| matches!(self.tokens[*it].token, Token::Var(_) | Token::Mark(".." | ";"))) {
                    self.at = it;
                    return self.fail("a constant term");
                }
                self.expect(".")?;
                let mut is_default = true;
                if self.takes("[") {
                    is_default = match self.name()?.as_str() {
                        "default" => true,
                        "override" => false,
                        _ => return self.fail("`default` or `override`"),
                    };
                    self.expect("]")?;
                }
                let place = self.since(start);
                let at = place.text();
                let at = at.strip_prefix(&format!("{}:", self.file)).unwrap_or(&at).to_string();
                program.define(Constant { name, value, is_default, place }).map_err(|it| format!("{at}: {it}"))
            }
            "minimize" | "minimise" => self.optimize(false, program),
            "maximize" | "maximise" => self.optimize(true, program),
            "show" => {
                let was_none = program.shown.is_none();
                if was_none {
                    program.shown = Some(Vec::new());
                }
                if self.takes(".") {
                    return Ok(());
                }
                if let Some(it) = self.signature() {
                    self.expect(".")?;
                    let (name, arity) = it.clone();
                    let text = format!("{name}/{arity}");
                    self.mentions.push(Mention { name, arity, part: self.part, place: self.since(start), text, is_signature: true });
                    if let Some(shown) = &mut program.shown {
                        shown.push(it);
                    }
                    return Ok(());
                }
                if was_none {
                    program.shown = None;
                }
                let line = self.line();
                let head = Head::Atom(Term::Fun(SHOW.to_string(), vec![self.term()?]));
                let is_bare = self.sees(".");
                let body = self.end_with_body()?;
                // Other statements may have nothing after the `:`.
                if !is_bare && body.is_empty() {
                    self.at -= 1;
                    return self.fail("a condition");
                }
                program.rules.push(Rule { line, place: self.whole(start, None), part: self.part, head, body });
                Ok(())
            }
            "defined" => match self.signature() {
                Some(it) => {
                    program.defined.push(it);
                    self.expect(".")
                }
                None => self.fail("a name and an arity"),
            },
            "project" => {
                let signature = self.signature();
                let projected = program.projected.get_or_insert_with(Vec::new);
                if let Some(it) = signature {
                    projected.push(it);
                    return self.expect(".");
                }
                let atom = self.atom()?;
                let body = self.end_with_body()?;
                self.about(PROJECT, &atom, Vec::new(), body, (line, start), program);
                Ok(())
            }
            "heuristic" => {
                let atom = self.atom()?;
                let body = self.end_with_body()?;
                self.expect("[")?;
                let bias = self.term()?;
                let priority = if self.takes("@") { self.term()? } else { Term::Num(0) };
                self.expect(",")?;
                let modifier = self.term()?;
                self.expect("]")?;
                self.about(HEURISTIC, &atom, vec![bias, priority, modifier], body, (line, start), program);
                Ok(())
            }
            "external" => {
                let atom = self.atom()?;
                let body = self.end_with_body()?;
                let mut value = Term::Sym("false".to_string());
                if self.takes("[") {
                    value = self.term()?;
                    self.expect("]")?;
                }
                self.about(EXTERNAL, &atom, vec![value], body, (line, start), program);
                Ok(())
            }
            "edge" => {
                self.expect("(")?;
                let mut pairs = Vec::new();
                loop {
                    let from = self.term()?;
                    self.expect(",")?;
                    pairs.push(vec![from, self.term()?]);
                    if !self.takes(";") {
                        break;
                    }
                }
                self.expect(")")?;
                let body = self.end_with_body()?;
                for it in pairs {
                    let head = Head::Atom(Term::Fun(EDGE.to_string(), it));
                    program.rules.push(Rule { line, place: self.whole(start, None), part: self.part, head, body: body.clone() });
                }
                Ok(())
            }
            "include" => {
                let (name, is_builtin) = if self.takes("<") {
                    let name = self.name()?;
                    self.expect(">")?;
                    (name, true)
                } else {
                    let name = match self.peek() {
                        Token::Str(it) => it.clone(),
                        _ => return self.fail("a file's name in quotes"),
                    };
                    self.step();
                    (name, false)
                };
                self.expect(".")?;
                program.includes.push(Include { place: self.since(start), name, is_builtin });
                Ok(())
            }
            "theory" => {
                let mut text = self.theory_text();
                let it = text.definition()?;
                self.resume(&text);
                program.theories.push(it);
                self.expect(".")
            }
            "program" => {
                let name = self.name()?;
                let mut parameters = Vec::new();
                if self.takes("(") {
                    if !self.sees(")") {
                        loop {
                            parameters.push(self.name()?);
                            if !self.takes(",") {
                                break;
                            }
                        }
                    }
                    self.expect(")")?;
                }
                let part = Block { name, parameters };
                self.part = place_of(part, program);
                self.expect(".")
            }
            _ => Err(format!("line {}: `#{directive}` isn't supported yet", self.line())),
        }
    }

    /// A rule for a directive about an atom.
    fn about(&mut self, name: &str, atom: &Term, more: Vec<Term>, body: Vec<Literal>, (line, start): (usize, usize), program: &mut Program) {
        // A pool of atoms stands for a directive for each.
        for atom in crate::pooled(atom) {
            let mut all = vec![atom];
            all.extend(more.iter().cloned());
            let head = Head::Atom(Term::Fun(name.to_string(), all));
            program.rules.push(Rule { line, place: self.whole(start, None), part: self.part, head, body: body.clone() });
        }
    }

    /// `&` before a name.
    fn sees_theory(&self) -> bool {
        self.sees("&") && matches!(self.tokens.get(self.at + 1).map(|it| &it.token), Some(Token::Name(it)) if it != "not")
    }

    fn theory_atom(&mut self) -> Result<TheoryAtom, String> {
        let start = self.at;
        self.expect("&")?;
        let name = self.primary()?;
        let (mut elements, mut guard) = (Vec::new(), None);
        if self.takes("{") {
            let mut text = self.theory_text();
            while text.peek() != b'}' {
                let mut tuple = Vec::new();
                if text.peek() != b':' || text.peek_operator().is_some() {
                    tuple.push(text.term()?);
                    while text.takes(b',') {
                        tuple.push(text.term()?);
                    }
                }
                let mut condition = Vec::new();
                if text.bytes[text.at..].starts_with(b":-") {
                    return text.fail("`:`");
                }
                if text.takes(b':') {
                    self.resume(&text);
                    if !self.sees(";") && !self.sees("}") {
                        condition = self.literals(false)?;
                    }
                    text = self.theory_text();
                }
                elements.extend(apart(condition).into_iter().map(|condition| TheoryElement { tuple: tuple.clone(), condition }));
                if !text.has_more(b';', b'}')? {
                    break;
                }
            }
            text.expect(b'}')?;
            if let Some(it) = text.peek_operator() {
                text.at += it.len();
                guard = Some((it, text.term()?));
            }
            self.resume(&text);
        }
        Ok(TheoryAtom { place: self.since(start), name, elements, guard })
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

    /// Notes an atom that some rule should give, which was read since this token.
    fn mention(&mut self, atom: &Term, start: usize) {
        let place = self.since(start);
        for it in crate::pooled(atom) {
            let (name, arity) = match &it {
                Term::Sym(name) => (name.clone(), 0),
                Term::Fun(name, all) => (name.clone(), all.len()),
                _ => continue,
            };
            self.mentions.push(Mention { name, arity, part: self.part, place: place.clone(), text: it.text(), is_signature: false });
        }
    }

    /// Whether the term that starts at this token is in parentheses, perhaps after a `-`.
    fn is_enclosed(&self, start: usize) -> bool {
        let at = if self.tokens[start].token == Token::Mark("-") { start + 1 } else { start };
        self.tokens[at].token == Token::Mark("(")
    }

    fn atom(&mut self) -> Result<Term, String> {
        if self.is_enclosed(self.at) {
            return self.fail("an atom");
        }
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
            self.is_head = true;
            let result = self.literal(false, &mut all);
            self.is_head = false;
            result?;
            match all.pop() {
                Some(Literal::Atom(0, atom)) => {
                    let element = self.element(atom)?;
                    out.elements.extend(ways(element));
                }
                Some(last) => {
                    if self.sees(":") && !matches!(last, Literal::Aggregate(_) | Literal::Theory(_, _)) {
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

    /// `{a : c; b} >= 1`, or `#sum{1 : a : c; 2 : b} >= 1`, after a guard on its left.
    fn choice(&mut self, left: Option<(Rel, Term)>) -> Result<Reading, String> {
        let whole = self.at;
        let is_set = self.sees("{");
        let fold = self.fold();
        self.expect("{")?;
        let (mut all, mut members, mut has_others) = (Vec::new(), Vec::new(), false);
        while !self.sees("}") {
            let mut tuple = Vec::new();
            let (start, mut place) = (self.at, Place::default());
            if !is_set {
                if !self.sees(":") {
                    tuple.push(self.term()?);
                    place = self.since(start);
                    while self.takes(",") {
                        tuple.push(self.term()?);
                    }
                }
                self.expect(":")?;
            }
            let mut literals = Vec::new();
            self.is_head = true;
            let result = self.literal(false, &mut literals);
            self.is_head = false;
            result?;
            let atom = match &literals[..] {
                [Literal::Atom(0, atom)] => atom.clone(),
                _ => {
                    // This can't be chosen, but it counts.
                    has_others = true;
                    let condition = self.element(Term::Num(0))?.condition;
                    for (own, mut all) in self.counted(literals, members.len()) {
                        all.extend(condition.iter().cloned());
                        let tuple = if is_set { own } else { tuple.clone() };
                        members.extend(apart(all).into_iter().map(|condition| Member { place: Place::default(), tuple: tuple.clone(), is_atom: false, condition }));
                    }
                    if !self.has_more()? {
                        break;
                    }
                    continue;
                }
            };
            all.push((self.element(atom)?, tuple, place));
            if !self.has_more()? {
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
        self.place_empty(&mut members, whole);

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

    /// In a body `;` separates literals as `,` does, and in a condition it ends them.
    fn literals(&mut self, in_body: bool) -> Result<Vec<Literal>, String> {
        let mut all = Vec::new();
        loop {
            let count = all.len();
            self.literal(in_body, &mut all)?;
            if in_body && self.takes(":") {
                let own = all.split_off(count);
                let is_plain = |it: &Literal| match it {
                    Literal::Aggregate(it) => is_chain(it),
                    Literal::Theory(_, _) => false,
                    _ => true,
                };
                if own.is_empty() || !own.iter().all(is_plain) {
                    return self.fail("one literal before a condition, and");
                }
                if own.len() > 1 && own.iter().any(|it| matches!(it, Literal::Compare(_, _, b) if has_many(b))) {
                    return self.unsupported("an interval or a pool in a chain of comparisons before a condition");
                }
                let is_bare = self.sees(";") || self.sees(".");
                let condition = if is_bare { Vec::new() } else { self.literals(false)? };
                all.push(conditional(own, condition));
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
        let whole = self.at;
        let is_set = self.sees("{");
        let fold = self.fold();
        self.expect("{")?;
        let mut members = Vec::new();
        while !self.sees("}") {
            let (mut heads, mut is_atom) = (Vec::new(), false);
            let (start, mut place) = (self.at, Place::default());
            if is_set {
                let mut literals = Vec::new();
                self.literal(false, &mut literals)?;
                is_atom = matches!(literals[..], [Literal::Atom(_, _)]);
                heads = self.counted(literals, members.len());
            } else {
                let mut tuple = Vec::new();
                if !self.sees(":") {
                    tuple.push(self.term()?);
                    place = self.since(start);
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
                members.extend(apart(condition).into_iter().map(|condition| Member { place: place.clone(), tuple: tuple.clone(), is_atom, condition }));
            }
            if !self.has_more()? {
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
        self.place_empty(&mut members, whole);
        Ok(Literal::Aggregate(Aggregate {
            nots,
            fold,
            members,
            guards,
            split: Vec::new(),
        }))
    }

    /// Messages about an empty tuple name the whole aggregate, which starts here.
    fn place_empty(&self, members: &mut [Member], start: usize) {
        for it in members.iter_mut().filter(|it| it.tuple.is_empty()) {
            it.place = self.since(start);
        }
    }

    fn literal(&mut self, in_body: bool, all: &mut Vec<Literal>) -> Result<(), String> {
        let nots = self.nots();
        if self.sees_theory() {
            if !in_body {
                return self.fail("no theory atom here");
            }
            all.push(Literal::Theory(nots, self.theory_atom()?));
            return Ok(());
        }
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

        let first = self.at;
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
        let mut own = all.split_off(start);
        if own.len() > 1 {
            own = self.shared(own, all);
        }
        if nots == 1 && own.len() > 1 {
            all.push(not_all(own));
        } else if nots == 1 {
            all.extend(own.into_iter().map(opposite));
        } else {
            all.append(&mut own);
        }
        if all.len() == start {
            let left = as_atom(left);
            if !is_atom(&left) || self.is_enclosed(first) {
                return self.fail("");
            }
            if !self.is_head || nots > 0 {
                self.mention(&left, first);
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
        while self.takes("..") {
            let end = self.binary(1)?;
            term = Term::Range(Box::new(term), Box::new(end));
        }
        self.depth -= 1;
        Ok(term)
    }

    fn binary(&mut self, least: u8) -> Result<Term, String> {
        let start = self.at;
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
            left = Term::Bin(op, Box::new(left), Box::new(right), self.since(start));
        }
    }

    fn unary(&mut self) -> Result<Term, String> {
        let is_minus = self.sees("-");
        if !is_minus && !self.sees("~") {
            return self.primary();
        }
        let start = self.at;
        self.step();
        if is_minus {
            if let Token::Num(it) = *self.peek() {
                self.step();
                return Ok(Term::Num(-it));
            }
        }
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("line {}: this term nests too deeply", self.line()));
        }
        let of = self.unary()?;
        self.depth -= 1;
        Ok(match of {
            Term::Num(it) if is_minus => Term::Num((-it) as i32 as i64),
            _ if is_minus => Term::Neg(Box::new(of), self.since(start)),
            _ => Term::Not(Box::new(of), self.since(start)),
        })
    }

    /// Whether another element of `{..}` comes, which has to be there after a `;`.
    fn has_more(&mut self) -> Result<bool, String> {
        let has_more = self.takes(";");
        if has_more && self.sees("}") { self.fail("an element") } else { Ok(has_more) }
    }

    /// What is between two parentheses, for each part of a pool. The flag says that a comma came last, as in `(1,)`, which
    /// only a tuple may have.
    fn arguments(&mut self, is_tuple: bool) -> Result<Vec<(Vec<Term>, bool)>, String> {
        let mut pool = Vec::new();
        loop {
            let (mut all, mut ends_in_comma) = (Vec::new(), is_tuple && self.takes(","));
            while !ends_in_comma && !self.sees(")") && !self.sees(";") {
                all.push(self.term()?);
                if !self.takes(",") {
                    break;
                }
                ends_in_comma = self.sees(")") || self.sees(";");
                if ends_in_comma && !is_tuple {
                    return self.fail("a term");
                }
            }
            pool.push((all, ends_in_comma));
            if !self.takes(";") {
                if !self.takes(")") {
                    return self.fail(") or ;");
                }
                return Ok(pool);
            }
        }
    }

    fn primary(&mut self) -> Result<Term, String> {
        let (token, start) = (self.peek().clone(), self.at);
        match token {
            Token::Num(it) => {
                if it > i32::MAX as i64 {
                    return Err(format!("line {}: this number doesn't fit in 32 bits", self.line()));
                }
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
                for (arguments, _) in self.arguments(false)? {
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
                for (mut arguments, ends_in_comma) in self.arguments(true)? {
                    all.push(if arguments.len() == 1 && !ends_in_comma {
                        arguments.remove(0)
                    } else {
                        Term::Fun(String::new(), arguments)
                    });
                }
                Ok(one_or_pool(all))
            }
            Token::Mark("@") => {
                self.step();
                let name = self.name()?;
                let mut all = Vec::new();
                if self.takes("(") {
                    for (arguments, _) in self.arguments(false)? {
                        all.push(Term::Call(name.clone(), arguments, self.since(start)));
                    }
                } else {
                    all.push(Term::Call(name, Vec::new(), self.since(start)));
                }
                Ok(one_or_pool(all))
            }
            Token::Mark("|") => {
                self.step();
                let mut all = vec![self.term()?];
                while self.takes(";") {
                    all.push(self.term()?);
                }
                self.expect("|")?;
                let place = self.since(start);
                Ok(one_or_pool(all.into_iter().map(|it| Term::Abs(Box::new(it), place.clone())).collect()))
            }
            _ => self.fail("a term"),
        }
    }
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

fn one_or_pool(mut all: Vec<Term>) -> Term {
    if all.len() == 1 { all.remove(0) } else { Term::Pool(all) }
}
