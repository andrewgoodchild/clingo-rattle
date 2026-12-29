//! Reads a program's text by clingo's grammar, and hands on each statement as a tree. What is wrong with a text is told in
//! clingo's words, which `wording` finds.

mod statements;
mod terms;
mod theory;

use crate::lexer::{Comment, Lexer, Loc, Mode, Point, Token, value};
use crate::tree::*;
use crate::{Fold, Rel, wording};

/// How deeply anything may nest, so that a hostile input can't overflow the stack.
const MAX_DEPTH: usize = 400;

/// Why reading stops. After a mistake, which is noted already, it goes on with the next statement.
pub enum Stop {
    Mistake,
    /// Whoever gets the statements wants no more.
    Halt,
}

type Read<T = ()> = Result<T, Stop>;

/// A variable that a statement has, in the order of the text.
pub struct Variable<'a> {
    pub name: &'a str,
    /// For `_`, which one it is.
    pub number: usize,
    pub loc: Loc,
    pub at: usize,
}

/// What a statement was read from.
pub struct Around<'a> {
    pub source: &'a str,
    pub variables: Vec<Variable<'a>>,
}

/// Gets what is read, in the order of the text.
pub trait Sink {
    fn statement(&mut self, it: Statement, whole: Extent, around: &Around) -> Read;

    fn comment(&mut self, _it: Comment, _source: &str) -> Read {
        Ok(())
    }
}

/// Where a token starts or ends, in bytes, and by its line and column.
#[derive(Clone, Copy)]
struct Pos {
    at: usize,
    place: (usize, usize),
}

struct Parser<'a, S: Sink> {
    sink: &'a mut S,
    lexer: Lexer<'a>,
    around: Around<'a>,
    /// The next token, the mode that it was read in, and where the lexer was before.
    next: Option<(Mode, Point, Token)>,
    /// Where the last token that was taken ends.
    last: Pos,
    depth: usize,
    unnamed: usize,
    /// What is wrong, in case that `wording` finds nothing.
    wrong: Vec<String>,
}

/// Reads all of the text. It returns what is wrong with it, each with its line and columns, or `Halt`.
pub fn read<S: Sink>(source: &str, sink: &mut S) -> Result<Vec<String>, Stop> {
    let mut parser = Parser::new(source, sink);
    parser.statements()?;
    if parser.wrong.is_empty() && parser.lexer.wrong.is_empty() {
        return Ok(Vec::new());
    }
    let all = wording::errors(source);
    if !all.is_empty() {
        return Ok(all);
    }
    parser.wrong.append(&mut parser.lexer.wrong);
    Ok(parser.wrong)
}

struct Nothing;

impl Sink for Nothing {
    fn statement(&mut self, _it: Statement, _whole: Extent, _around: &Around) -> Read {
        Ok(())
    }
}

/// One term, with nothing after it.
pub fn read_term(source: &str) -> Result<Expr, String> {
    let mut sink = Nothing;
    let mut parser = Parser::new(source, &mut sink);
    let term = parser.term();
    let is_over = term.is_err() || parser.sees("EOF") || parser.unexpected::<()>().is_ok();
    match term {
        Ok(it) if is_over && parser.lexer.wrong.is_empty() => Ok(it),
        _ => Err(parser.lexer.wrong.first().or(parser.wrong.first()).cloned().unwrap_or_default()),
    }
}

impl<'a, S: Sink> Parser<'a, S> {
    fn new(source: &'a str, sink: &'a mut S) -> Parser<'a, S> {
        Parser {
            sink,
            lexer: Lexer::new(source),
            around: Around { source, variables: Vec::new() },
            next: None,
            last: Pos { at: 0, place: (1, 1) },
            depth: 0,
            unnamed: 0,
            wrong: Vec::new(),
        }
    }

    // Tokens

    fn look(&mut self) -> Token {
        if let Some((mode, before, token)) = self.next {
            if mode == self.lexer.mode {
                return token;
            }
            self.lexer.go_back(before);
        }
        let before = self.lexer.point();
        let token = self.lexer.next();
        self.next = Some((self.lexer.mode, before, token));
        token
    }

    fn peek(&mut self) -> &'static str {
        self.look().name
    }

    fn step(&mut self) -> Token {
        let token = self.look();
        if token.name != "EOF" {
            self.next = None;
        }
        self.last = Pos { at: token.end, place: token.loc.1 };
        token
    }

    fn text(&self, it: Token) -> &'a str {
        &self.around.source[it.at..it.end]
    }

    fn sees(&mut self, name: &str) -> bool {
        self.peek() == name
    }

    fn sees_any(&mut self, names: &[&str]) -> bool {
        let name = self.peek();
        names.contains(&name)
    }

    fn takes(&mut self, name: &str) -> bool {
        let is_there = self.sees(name);
        if is_there {
            self.step();
        }
        is_there
    }

    fn unexpected<T>(&mut self) -> Read<T> {
        let it = self.look();
        self.mistake(it.loc, &format!("syntax error, unexpected {}", it.name))
    }

    fn mistake<T>(&mut self, at: Loc, what: &str) -> Read<T> {
        self.wrong.push(format!("{}: error: {what}", crate::lexer::shown(at)));
        Err(Stop::Mistake)
    }

    fn expect(&mut self, name: &str) -> Read {
        if self.takes(name) { Ok(()) } else { self.unexpected() }
    }

    fn sees_name(&mut self) -> bool {
        // In a definition, some names mean something, but only at some places.
        let is_special = self.lexer.mode == Mode::Definition;
        match self.peek() {
            "<IDENTIFIER>" | "default" | "override" => true,
            "left" | "right" | "head" | "body" | "any" | "binary" | "unary" | "directive" => is_special,
            _ => false,
        }
    }

    fn name(&mut self) -> Read<String> {
        if !self.sees_name() {
            return self.unexpected();
        }
        let it = self.step();
        Ok(self.text(it).to_string())
    }

    fn number(&mut self) -> Read<i64> {
        if !self.sees("<NUMBER>") {
            return self.unexpected();
        }
        let it = self.step();
        self.number_of(it, i32::MAX as i64)
    }

    fn number_of(&mut self, it: Token, most: i64) -> Read<i64> {
        match value(self.text(it)).filter(|it| *it <= most) {
            Some(it) => Ok(it),
            None => self.mistake(it.loc, "this number doesn't fit in 32 bits"),
        }
    }

    /// Where the next token starts.
    fn start(&mut self) -> Pos {
        let it = self.look();
        Pos { at: it.at, place: it.loc.0 }
    }

    /// From there up to the last token.
    fn since(&self, from: Pos) -> Loc {
        // What has no token is where the last one ends.
        if from.at >= self.last.at { (self.last.place, self.last.place) } else { (from.place, self.last.place) }
    }

    fn extent(&self, from: Pos) -> Extent {
        Extent { loc: self.since(from), at: from.at, end: self.last.at.max(from.at) }
    }

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Parser<'a, S>) -> Read<T>) -> Read<T> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            let at = self.look().loc;
            return self.mistake(at, "this nests too deeply");
        }
        let out = f(self);
        self.depth -= 1;
        out
    }

    fn within<T>(&mut self, mode: Mode, f: impl FnOnce(&mut Parser<'a, S>) -> Read<T>) -> Read<T> {
        let before = std::mem::replace(&mut self.lexer.mode, mode);
        let out = f(self);
        self.lexer.mode = before;
        out
    }

    /// Notes a variable.
    fn variable(&mut self, it: Token, number: usize) {
        let name = self.text(it);
        self.around.variables.push(Variable { name, number, loc: it.loc, at: it.at });
    }

    // Aggregates

    fn sees_aggregate(&mut self) -> bool {
        self.sees_any(&["{", "#count", "#sum", "#sum+", "#min", "#max"])
    }

    fn tuple(&mut self) -> Read<Vec<Expr>> {
        if self.sees(":") { Ok(Vec::new()) } else { self.terms(false) }
    }

    /// Whether another one comes. After a `;` it has to.
    fn members<T>(&mut self, mut one: impl FnMut(&mut Parser<'a, S>) -> Read<T>) -> Read<Vec<T>> {
        let mut all = Vec::new();
        self.expect("{")?;
        while !(all.is_empty() && self.sees("}")) {
            all.push(one(self)?);
            if !self.takes(";") {
                break;
            }
        }
        self.expect("}")?;
        Ok(all)
    }

    /// `end` is where its place ends for clingo, if that is odd.
    fn aggregate(&mut self, start: Pos, end: Option<(usize, usize)>, is_head: bool, left: Option<(Rel, Expr)>) -> Read<Aggregate> {
        let own = self.start();
        let fold = match self.peek() {
            "#sum" => Fold::Sum,
            "#sum+" => Fold::SumPlus,
            "#min" => Fold::Min,
            "#max" => Fold::Max,
            _ => Fold::Count,
        };
        let members = if self.sees("{") {
            Members::Set(self.members(|it| it.conditional())?)
        } else if is_head {
            self.step();
            Members::Head(self.members(|it| {
                let tuple = it.tuple()?;
                it.expect(":")?;
                Ok((tuple, it.conditional()?))
            })?)
        } else {
            self.step();
            Members::Body(self.members(|it| Ok((it.tuple()?, it.optional_condition()?)))?)
        };
        let right = match self.relation() {
            Some(it) => Some((it, self.term()?)),
            None => {
                let marks = ["<NUMBER>", "<VARIABLE>", "<STRING>", "<ANONYMOUS>", "#inf", "#sup", "(", "-", "~", "@", "|"];
                // After a head's `{..}`, a `|` can't be the next head.
                if self.sees_name() || self.sees_any(&marks) { Some((Rel::Le, self.term()?)) } else { None }
            }
        };
        let at = end.map_or_else(|| self.since(start), |it| (start.place, it));
        Ok(Aggregate { at, own: self.since(own), fold, members, left, right })
    }

    /// What a head or a part of a body starts with, up to a `:`.
    fn item(&mut self, is_head: bool) -> Read<Item> {
        let start = self.start();
        let end = self.look().loc.1;
        let nots = self.nots();
        let first = self.start();
        // A sign before an aggregate doesn't start its place, but ends it, and that of the literal too.
        let signed_end = (nots > 0).then_some(end);
        let can_count = !is_head || nots == 0;
        let place = |parser: &Parser<'a, S>| signed_end.map_or_else(|| parser.since(first), |it| (first.place, it));
        if can_count && self.sees("&") {
            let it = self.theory_atom()?;
            return Ok(Item::Theory(place(self), nots, it));
        }
        if can_count && self.sees_aggregate() {
            let it = self.aggregate(first, signed_end, is_head, None)?;
            return Ok(Item::Aggregate(place(self), nots, it));
        }
        if self.sees_any(&["#true", "#false"]) {
            return Ok(Item::Literal(self.signed(start, nots)?));
        }
        let left = self.term()?;
        let relation = if can_count && self.sees_aggregate() { None } else { self.relation() };
        if can_count && self.sees_aggregate() {
            let it = self.aggregate(first, signed_end, is_head, Some((relation.unwrap_or(Rel::Le), left)))?;
            return Ok(Item::Aggregate(place(self), nots, it));
        }
        Ok(Item::Literal(self.from_term(start, nots, first, left, relation)?))
    }

    /// What is before the `.`, which this takes too.
    fn body(&mut self) -> Read<Vec<Item>> {
        let mut all = Vec::new();
        if self.takes(".") {
            return Ok(all);
        }
        loop {
            let start = self.start();
            let mut it = self.item(false)?;
            let mut has_condition = false;
            if let Item::Literal(literal) = it {
                it = if self.takes(":") {
                    has_condition = true;
                    let condition = self.condition()?;
                    Item::Conditional(Conditional { at: self.since(start), literal, condition })
                } else {
                    Item::Literal(literal)
                };
            }
            all.push(it);
            if self.takes(".") {
                return Ok(all);
            }
            if !(self.takes(";") || !has_condition && self.takes(",")) {
                return self.unexpected();
            }
        }
    }

    /// `: body.`, or only the `.`.
    fn optional_body(&mut self) -> Read<Vec<Item>> {
        if self.takes(":") {
            return self.body();
        }
        self.expect(".")?;
        Ok(Vec::new())
    }

    fn head(&mut self) -> Read<Head> {
        let start = self.start();
        let mut it = match self.item(true)? {
            Item::Aggregate(_, _, it) => return Ok(Head::Aggregate(it)),
            Item::Theory(_, _, it) => return Ok(Head::Theory(it)),
            Item::Literal(it) => it,
            Item::Conditional(_) => return self.unexpected(),
        };
        let mut all = Vec::new();
        loop {
            let has_condition = self.takes(":");
            let has_more = !has_condition && self.sees_any(&[",", ";", "|"]);
            if !has_condition && !has_more && all.is_empty() {
                return Ok(Head::Literal(it));
            }
            let condition = if has_condition { self.condition()? } else { Vec::new() };
            all.push(Conditional { at: it.at, literal: it, condition });
            if !(has_more || has_condition && self.sees_any(&[";", "|"])) {
                return Ok(Head::Either(self.since(start), all));
            }
            self.step();
            it = self.literal()?;
        }
    }
}
