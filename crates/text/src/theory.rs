//! Theories: their definitions, and atoms such as `&diff{a - b} <= 3`. Their operators are any runs of marks, so they have
//! a lexer of their own.

use crate::lexer::{is_word, text_of};
use crate::{Literal, Term};

#[derive(Clone, PartialEq, Debug)]
pub enum TheoryTerm {
    Num(i64),
    Str(String),
    Sym(String),
    Inf,
    Sup,
    Var(String),
    Fun(String, Vec<TheoryTerm>),
    Tuple(Vec<TheoryTerm>),
    List(Vec<TheoryTerm>),
    Set(Vec<TheoryTerm>),
    /// Terms, each after its operators. All but the first one's first operator are in front of one term only.
    Mixed(Vec<(Vec<String>, TheoryTerm)>),
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryElement {
    pub tuple: Vec<TheoryTerm>,
    pub condition: Vec<Literal>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryAtom {
    pub place: crate::Place,
    /// Its name, perhaps with arguments.
    pub name: Term,
    pub elements: Vec<TheoryElement>,
    pub guard: Option<(String, TheoryTerm)>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Operator {
    pub name: String,
    pub priority: i64,
    pub is_unary: bool,
    pub is_right: bool,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TermDef {
    pub name: String,
    pub operators: Vec<Operator>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Head,
    Body,
    Any,
    Directive,
}

#[derive(Clone, PartialEq, Debug)]
pub struct AtomDef {
    pub name: String,
    pub arity: usize,
    /// The definition for the terms of its elements.
    pub elements: String,
    /// The operators of its guard, and the definition for the term there.
    pub guard: Option<(Vec<String>, String)>,
    pub kind: Kind,
}

#[derive(Clone, PartialEq, Debug)]
pub struct TheoryDef {
    pub name: String,
    pub terms: Vec<TermDef>,
    pub atoms: Vec<AtomDef>,
}

/// How deeply terms may nest.
const MAX_DEPTH: usize = 200;

pub struct Text<'a> {
    pub bytes: &'a [u8],
    pub at: usize,
    pub line: usize,
    depth: usize,
}

fn is_mark(b: u8) -> bool {
    b"/!<=>+-*\\?&@|:;~^.".contains(&b)
}

impl<'a> Text<'a> {
    pub fn new(bytes: &'a [u8], at: usize, line: usize) -> Text<'a> {
        Text { bytes, at, line, depth: 0 }
    }

    pub fn fail<T>(&self, wanted: &str) -> Result<T, String> {
        let end = self.bytes.len().min(self.at + 10);
        let found = if self.at >= end { "the end of the input".to_string() } else { format!("`{}`", text_of(&self.bytes[self.at..end])) };
        Err(format!("line {}: expected {wanted}, found {found}", self.line))
    }

    fn skip(&mut self) {
        while self.at < self.bytes.len() {
            let b = self.bytes[self.at];
            if b == b'\n' {
                self.line += 1;
            } else if self.bytes[self.at..].starts_with(b"%*") {
                crate::lexer::comment(self.bytes, &mut self.at, &mut self.line);
                continue;
            } else if b == b'%' || self.bytes[self.at..].starts_with(b"#!") {
                while self.at < self.bytes.len() && self.bytes[self.at] != b'\n' {
                    self.at += 1;
                }
                continue;
            } else if !b.is_ascii_whitespace() {
                return;
            }
            self.at += 1;
        }
        self.at = self.at.min(self.bytes.len());
    }

    /// The next byte that isn't space, or 0 at the end.
    pub fn peek(&mut self) -> u8 {
        self.skip();
        if self.at < self.bytes.len() { self.bytes[self.at] } else { 0 }
    }

    pub fn takes(&mut self, mark: u8) -> bool {
        let is_there = self.peek() == mark;
        if is_there {
            self.at += 1;
        }
        is_there
    }

    pub fn expect(&mut self, mark: u8) -> Result<(), String> {
        if self.takes(mark) { Ok(()) } else { self.fail(&format!("`{}`", mark as char)) }
    }

    /// Whether another element comes, which has to be there after this mark.
    pub fn has_more(&mut self, mark: u8, end: u8) -> Result<bool, String> {
        let has_more = self.takes(mark);
        if has_more && self.peek() == end { self.fail("another one") } else { Ok(has_more) }
    }

    fn peek_word(&mut self) -> String {
        self.skip();
        let mut end = self.at;
        while end < self.bytes.len() && is_word(self.bytes[end]) {
            end += 1;
        }
        text_of(&self.bytes[self.at..end])
    }

    fn word(&mut self) -> Result<String, String> {
        let word = self.peek_word();
        if word.is_empty() {
            return self.fail("a name");
        }
        self.at += word.len();
        Ok(word)
    }

    /// The name of a theory, or of something in it, which can't be a variable or `_`.
    fn name(&mut self) -> Result<String, String> {
        let first = self.peek_word().trim_start_matches(['_', '\'']).chars().next();
        if first.is_some_and(|it| it.is_ascii_lowercase()) { self.word() } else { self.fail("a name") }
    }

    fn number(&mut self) -> Result<i64, String> {
        if self.peek().is_ascii_digit() { crate::lexer::number(self.bytes, &mut self.at, self.line) } else { self.fail("a number") }
    }

    /// An operator, but not a mark that ends a term.
    pub fn peek_operator(&mut self) -> Option<String> {
        self.skip();
        let mut end = self.at;
        while end < self.bytes.len() && is_mark(self.bytes[end]) {
            end += 1;
        }
        if end == self.at {
            return if self.peek_word() == "not" { Some("not".to_string()) } else { None };
        }
        let text = text_of(&self.bytes[self.at..end]);
        if matches!(text.as_str(), "." | ":" | ";" | ":-") { None } else { Some(text) }
    }

    fn operator(&mut self) -> Option<String> {
        let found = self.peek_operator()?;
        self.at += found.len();
        Some(found)
    }

    pub fn term(&mut self) -> Result<TheoryTerm, String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("line {}: this term nests too deeply", self.line));
        }
        let mut all = Vec::new();
        loop {
            let mut operators = Vec::new();
            while let Some(it) = self.operator() {
                operators.push(it);
            }
            all.push((operators, self.primary()?));
            if self.peek_operator().is_none() {
                break;
            }
        }
        self.depth -= 1;
        if all.len() == 1 && all[0].0.is_empty() {
            return Ok(all.remove(0).1);
        }
        Ok(TheoryTerm::Mixed(all))
    }

    /// Terms up to this mark. The flag says that a comma came last.
    fn terms(&mut self, end: u8, is_tuple: bool) -> Result<(Vec<TheoryTerm>, bool), String> {
        let (mut all, mut ends_in_comma) = (Vec::new(), false);
        while self.peek() != end {
            all.push(self.term()?);
            if !self.takes(b',') {
                break;
            }
            ends_in_comma = self.peek() == end;
            // Only `(a,)` may have one.
            if ends_in_comma && !(is_tuple && all.len() == 1) {
                return self.fail("a theory term");
            }
        }
        self.expect(end)?;
        Ok((all, ends_in_comma))
    }

    fn primary(&mut self) -> Result<TheoryTerm, String> {
        let b = self.peek();
        if b == b'(' {
            self.at += 1;
            let (mut all, ends_in_comma) = self.terms(b')', true)?;
            return Ok(if all.len() == 1 && !ends_in_comma { all.remove(0) } else { TheoryTerm::Tuple(all) });
        }
        if b == b'[' {
            self.at += 1;
            return Ok(TheoryTerm::List(self.terms(b']', false)?.0));
        }
        if b == b'{' {
            self.at += 1;
            return Ok(TheoryTerm::Set(self.terms(b'}', false)?.0));
        }
        if b == b'"' {
            return Ok(TheoryTerm::Str(crate::lexer::string(self.bytes, &mut self.at, self.line)?));
        }
        if b.is_ascii_digit() {
            let it = crate::lexer::number(self.bytes, &mut self.at, self.line)?;
            if it > i32::MAX as i64 {
                return Err(format!("line {}: this number doesn't fit in 32 bits", self.line));
            }
            return Ok(TheoryTerm::Num(it));
        }
        for (word, term) in [("#infimum", TheoryTerm::Inf), ("#supremum", TheoryTerm::Sup), ("#inf", TheoryTerm::Inf), ("#sup", TheoryTerm::Sup)] {
            if self.bytes[self.at..].starts_with(word.as_bytes())
                && !self.bytes.get(self.at + word.len()).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'\'')
            {
                self.at += word.len();
                return Ok(term);
            }
        }
        if !is_word(b) {
            return self.fail("a theory term");
        }
        let word = self.word()?;
        let first = word.trim_start_matches(['_', '\'']).chars().next();
        if !first.is_some_and(|it| it.is_ascii_alphabetic()) {
            return self.fail("a theory term");
        }
        if !first.is_some_and(|it| it.is_ascii_lowercase()) {
            return Ok(TheoryTerm::Var(word));
        }
        if !self.takes(b'(') {
            return Ok(TheoryTerm::Sym(word));
        }
        let (all, _) = self.terms(b')', false)?;
        Ok(TheoryTerm::Fun(word, all))
    }

    /// What comes after `#theory`, up to the `}`.
    pub fn definition(&mut self) -> Result<TheoryDef, String> {
        let mut out = TheoryDef { name: self.name()?, terms: Vec::new(), atoms: Vec::new() };
        self.expect(b'{')?;
        while self.peek() != b'}' {
            if self.takes(b'&') {
                let it = self.atom_definition()?;
                out.atoms.push(it);
            } else {
                let name = self.name()?;
                self.expect(b'{')?;
                let mut operators = Vec::new();
                while self.peek() != b'}' {
                    operators.push(self.operator_definition()?);
                    if !self.has_more(b';', b'}')? {
                        break;
                    }
                }
                self.expect(b'}')?;
                out.terms.push(TermDef { name, operators });
            }
            if !self.has_more(b';', b'}')? {
                break;
            }
        }
        self.expect(b'}')?;
        Ok(out)
    }

    fn operator_definition(&mut self) -> Result<Operator, String> {
        let name = match self.operator() {
            Some(it) => it,
            None => return self.fail("an operator"),
        };
        self.expect(b':')?;
        let priority = self.number()?;
        self.expect(b',')?;
        let is_unary = match self.word()?.as_str() {
            "unary" => true,
            "binary" => false,
            _ => return self.fail("`unary` or `binary` before this"),
        };
        let mut is_right = false;
        if !is_unary {
            self.expect(b',')?;
            is_right = match self.word()?.as_str() {
                "right" => true,
                "left" => false,
                _ => return self.fail("`left` or `right` before this"),
            };
        }
        Ok(Operator { name, priority, is_unary, is_right })
    }

    fn atom_definition(&mut self) -> Result<AtomDef, String> {
        let name = self.name()?;
        self.expect(b'/')?;
        let arity = self.number()? as usize;
        self.expect(b':')?;
        let elements = self.name()?;
        self.expect(b',')?;
        let mut guard = None;
        if self.takes(b'{') {
            let mut operators = Vec::new();
            while let Some(it) = self.operator() {
                operators.push(it);
                if !self.has_more(b',', b'}')? {
                    break;
                }
            }
            self.expect(b'}')?;
            self.expect(b',')?;
            guard = Some((operators, self.name()?));
            self.expect(b',')?;
        }
        let kind = match self.word()?.as_str() {
            "head" => Kind::Head,
            "body" => Kind::Body,
            "any" => Kind::Any,
            "directive" => Kind::Directive,
            _ => return self.fail("`head`, `body`, `any` or `directive` before this"),
        };
        Ok(AtomDef { name, arity, elements, guard, kind })
    }
}

/// Adds the names of the variables, each once.
pub fn variables(term: &TheoryTerm, out: &mut Vec<String>) {
    match term {
        TheoryTerm::Var(it) => {
            if !out.contains(it) {
                out.push(it.clone());
            }
        }
        TheoryTerm::Fun(_, all) | TheoryTerm::Tuple(all) | TheoryTerm::List(all) | TheoryTerm::Set(all) => {
            all.iter().for_each(|it| variables(it, out));
        }
        TheoryTerm::Mixed(all) => all.iter().for_each(|it| variables(&it.1, out)),
        _ => {}
    }
}
