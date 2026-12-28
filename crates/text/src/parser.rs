//! Reads a program's text by clingo's grammar, and hands on each statement as a tree. What is wrong with a text is told in
//! clingo's words, which `wording` finds.

use crate::lexer::{Comment, Lexer, Loc, Mode, Point, Token, unquoted, value};
use crate::theory::Kind;
use crate::tree::*;
use crate::{Fold, Op, Rel, wording};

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

/// An operator, and how tightly it binds. All but `**` group to the left. An interval has none.
fn binary(mark: &str) -> Option<(Option<Op>, u8)> {
    Some(match mark {
        ".." => (None, 0),
        "^" => (Some(Op::Xor), 1),
        "?" => (Some(Op::Or), 2),
        "&" => (Some(Op::And), 3),
        "+" => (Some(Op::Add), 4),
        "-" => (Some(Op::Sub), 4),
        "*" => (Some(Op::Mul), 5),
        "/" => (Some(Op::Div), 5),
        "\\" => (Some(Op::Mod), 5),
        "**" => (Some(Op::Pow), 6),
        _ => return None,
    })
}

/// Whether a term has the form of an atom.
fn is_atom(term: &Expr) -> bool {
    match &term.kind {
        ExprKind::Sym(_) | ExprKind::Fun(_, _) => true,
        ExprKind::Pool(all) => all.iter().all(is_atom),
        ExprKind::Unary(Sign::Minus, it) => !matches!(it.kind, ExprKind::Unary(_, _)) && is_atom(it),
        _ => false,
    }
}

fn pool(at: Loc, mut all: Vec<Expr>) -> Expr {
    if all.len() == 1 { all.remove(0) } else { Expr { at, kind: ExprKind::Pool(all) } }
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

    // Terms

    fn term(&mut self) -> Read<Expr> {
        self.operation(0, false)
    }

    /// `is_constant` for the value of a `#const`, which has no variables, pools or intervals.
    fn operation(&mut self, least: u8, is_constant: bool) -> Read<Expr> {
        let start = self.start();
        let mut left = self.operand(is_constant)?;
        loop {
            let Some((operator, level)) = binary(self.peek()) else { return Ok(left) };
            if level < least || is_constant && operator.is_none() {
                return Ok(left);
            }
            self.step();
            let above = if operator == Some(Op::Pow) { level } else { level + 1 };
            let right = Box::new(self.deeper(|it| it.operation(above, is_constant))?);
            let kind = match operator {
                Some(it) => ExprKind::Binary(it, Box::new(left), right),
                None => ExprKind::Range(Box::new(left), right),
            };
            left = Expr { at: self.since(start), kind };
        }
    }

    fn operand(&mut self, is_constant: bool) -> Read<Expr> {
        let start = self.start();
        let sign = match self.peek() {
            "-" => Sign::Minus,
            "~" => Sign::Complement,
            _ => return self.primary(is_constant),
        };
        self.step();
        let of = if sign == Sign::Minus && self.sees("<NUMBER>") {
            // The least number has no opposite.
            let it = self.step();
            Expr { at: it.loc, kind: ExprKind::Num(self.number_of(it, -(i32::MIN as i64))?) }
        } else {
            self.deeper(|it| it.operand(is_constant))?
        };
        Ok(Expr { at: self.since(start), kind: ExprKind::Unary(sign, Box::new(of)) })
    }

    /// At least one term, and more after commas.
    fn terms(&mut self, is_constant: bool) -> Read<Vec<Expr>> {
        let mut all = vec![self.operation(0, is_constant)?];
        while self.takes(",") {
            all.push(self.operation(0, is_constant)?);
        }
        Ok(all)
    }

    /// `(a,b;c)` after a name: one term for each part.
    fn arguments(&mut self, start: Pos, is_constant: bool, make: impl Fn(Vec<Expr>) -> ExprKind) -> Read<Expr> {
        let mut parts = Vec::new();
        if self.takes("(") {
            loop {
                let is_empty = self.sees_any(&[")", ";"]);
                parts.push(if is_empty { Vec::new() } else { self.terms(is_constant)? });
                if is_constant || !self.takes(";") {
                    break;
                }
            }
            self.expect(")")?;
        } else {
            parts.push(Vec::new());
        }
        let at = self.since(start);
        Ok(pool(at, parts.into_iter().map(|it| Expr { at, kind: make(it) }).collect()))
    }

    /// What is in parentheses without a name. Each part's place is without them, except in a constant.
    fn tuples(&mut self, start: Pos, is_constant: bool) -> Read<Expr> {
        let mut all = Vec::new();
        loop {
            let from = self.start();
            let (mut parts, mut is_tuple) = (Vec::new(), true);
            if !self.takes(",") {
                while !self.sees_any(&[")", ";"]) {
                    parts.push(self.operation(0, is_constant)?);
                    is_tuple = self.takes(",");
                    if !is_tuple {
                        break;
                    }
                }
            }
            let is_tuple = is_tuple || parts.len() != 1;
            let mut at = self.since(from);
            if is_constant {
                self.expect(")")?;
                at = self.since(start);
            }
            all.push(if is_tuple { Expr { at, kind: ExprKind::Tuple(parts) } } else { parts.remove(0) });
            if is_constant {
                return Ok(all.remove(0));
            }
            if !self.takes(";") {
                break;
            }
        }
        self.expect(")")?;
        Ok(pool(self.since(start), all))
    }

    fn primary(&mut self, is_constant: bool) -> Read<Expr> {
        let token = self.look();
        let start = self.start();
        let kind = match token.name {
            "<NUMBER>" => {
                self.step();
                return Ok(Expr { at: token.loc, kind: ExprKind::Num(self.number_of(token, i32::MAX as i64)?) });
            }
            "<STRING>" => ExprKind::Str(unquoted(self.text(token))),
            "#inf" => ExprKind::Inf,
            "#sup" => ExprKind::Sup,
            "<VARIABLE>" if !is_constant => {
                self.variable(token, 0);
                ExprKind::Var(self.text(token).to_string())
            }
            "<ANONYMOUS>" if !is_constant => {
                self.unnamed += 1;
                self.variable(token, self.unnamed);
                ExprKind::Unnamed(self.unnamed)
            }
            "@" => {
                self.step();
                let name = self.name()?;
                return self.deeper(|it| it.arguments(start, is_constant, |all| ExprKind::Call(name.clone(), all)));
            }
            "(" => {
                self.step();
                return self.deeper(|it| it.tuples(start, is_constant));
            }
            "|" => {
                self.step();
                let mut all = vec![self.deeper(|it| it.operation(0, is_constant))?];
                while !is_constant && self.takes(";") {
                    all.push(self.deeper(|it| it.term())?);
                }
                self.expect("|")?;
                let at = self.since(start);
                return Ok(Expr { at, kind: ExprKind::Unary(Sign::Absolute, Box::new(pool(at, all))) });
            }
            _ if self.sees_name() => {
                self.step();
                let name = self.text(token).to_string();
                if self.sees("(") {
                    return self.deeper(|it| it.arguments(start, is_constant, |all| ExprKind::Fun(name.clone(), all)));
                }
                return Ok(Expr { at: token.loc, kind: ExprKind::Sym(name) });
            }
            _ => return self.unexpected(),
        };
        self.step();
        Ok(Expr { at: token.loc, kind })
    }

    // Literals

    fn relation(&mut self) -> Option<Rel> {
        let it = match self.peek() {
            ">" => Rel::Gt,
            "<" => Rel::Lt,
            "<=" => Rel::Le,
            ">=" => Rel::Ge,
            "!=" => Rel::Ne,
            "=" => Rel::Eq,
            _ => return None,
        };
        self.step();
        Some(it)
    }

    /// An atom of a directive.
    fn atom(&mut self) -> Read<Atom> {
        let start = self.start();
        let is_minus = self.takes("-");
        let from = self.start();
        let name = self.name()?;
        let mut term = self.arguments(from, false, |all| ExprKind::Fun(name.clone(), all))?;
        if is_minus {
            term = Expr { at: self.since(start), kind: ExprKind::Unary(Sign::Minus, Box::new(term)) };
        }
        Ok(Atom { term, at: self.since(start) })
    }

    /// Whether what starts here is in parentheses, perhaps after a `-`. Then it is no atom.
    fn is_enclosed(&self, first: Pos) -> bool {
        let rest = self.around.source[first.at..].trim_start_matches(['-', ' ', '\t', '\r', '\n']);
        rest.starts_with('(')
    }

    /// A comparison or an atom that starts with this term, after this many `not`.
    fn from_term(&mut self, start: Pos, nots: u8, first: Pos, left: Expr, mut relation: Option<Rel>) -> Read<Lit> {
        let mut guards = Vec::new();
        while let Some(it) = relation.take().or_else(|| self.relation()) {
            guards.push((it, self.term()?));
        }
        let test = if !guards.is_empty() {
            Test::Compare(left, guards)
        } else if is_atom(&left) && !self.is_enclosed(first) {
            Test::Atom(Atom { term: left, at: self.since(first) })
        } else {
            return self.unexpected();
        };
        Ok(Lit { at: self.since(start), nots, test })
    }

    fn nots(&mut self) -> u8 {
        let mut nots = 0;
        while nots < 2 && self.takes("not") {
            nots += 1;
        }
        nots
    }

    fn literal(&mut self) -> Read<Lit> {
        let start = self.start();
        let nots = self.nots();
        self.signed(start, nots)
    }

    fn signed(&mut self, start: Pos, nots: u8) -> Read<Lit> {
        if self.sees_any(&["#true", "#false"]) {
            let is_true = self.step().name == "#true";
            return Ok(Lit { at: self.since(start), nots: 0, test: Test::Bool(is_true != (nots == 1)) });
        }
        let first = self.start();
        let left = self.term()?;
        self.from_term(start, nots, first, left, None)
    }

    /// At least one literal.
    fn literals(&mut self) -> Read<Vec<Lit>> {
        let mut all = vec![self.literal()?];
        while self.takes(",") {
            all.push(self.literal()?);
        }
        Ok(all)
    }

    /// The literals after a `:`, which may be none.
    fn condition(&mut self) -> Read<Vec<Lit>> {
        if self.sees_any(&[";", "}", ".", ":-", "|"]) { Ok(Vec::new()) } else { self.literals() }
    }

    fn optional_condition(&mut self) -> Read<Vec<Lit>> {
        if self.takes(":") { self.condition() } else { Ok(Vec::new()) }
    }

    /// With a condition or without one, and with the literal's place.
    fn conditional(&mut self) -> Read<Conditional> {
        let literal = self.literal()?;
        let condition = self.optional_condition()?;
        Ok(Conditional { at: literal.at, literal, condition })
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

    // Theories

    fn theory_atom(&mut self) -> Read<TheoryAtom> {
        let whole = self.start();
        self.expect("&")?;
        let start = self.start();
        let name = self.name()?;
        let is_plain = !self.sees("(");
        let mut name = self.arguments(start, false, |all| ExprKind::Fun(name.clone(), all))?;
        if let (true, ExprKind::Fun(it, _)) = (is_plain, &name.kind) {
            name.kind = ExprKind::Sym(it.clone());
        }
        let at = self.since(start);
        let (mut elements, mut guard) = (Vec::new(), None);
        if self.sees("{") {
            (elements, guard) = self.within(Mode::Theory, |it| {
                let elements = it.theory_elements()?;
                Ok((elements, match it.theory_operator() {
                    Some(operator) => Some((operator, it.theory_term()?)),
                    None => None,
                }))
            })?;
        }
        Ok(TheoryAtom { at, whole: self.since(whole), name, elements, guard })
    }

    fn theory_elements(&mut self) -> Read<Vec<(Vec<TheoryTerm>, Vec<Lit>)>> {
        let mut elements = Vec::new();
        self.expect("{")?;
        while !(elements.is_empty() && self.sees("}")) {
            let terms = if self.sees(":") { Vec::new() } else { self.theory_terms()? };
            let (condition, has_more) = if self.takes(":") {
                self.within(Mode::Normal, |it| {
                    let condition = it.condition()?;
                    Ok((condition, it.takes(";")))
                })?
            } else {
                (Vec::new(), self.takes(";"))
            };
            elements.push((terms, condition));
            if !has_more {
                break;
            }
        }
        self.expect("}")?;
        Ok(elements)
    }

    fn theory_operator(&mut self) -> Option<String> {
        if !self.sees_any(&["<THEORYOP>", "not"]) {
            return None;
        }
        let it = self.step();
        Some(self.text(it).to_string())
    }

    /// At least one, separated by commas.
    fn theory_terms(&mut self) -> Read<Vec<TheoryTerm>> {
        let mut all = vec![self.theory_term()?];
        while self.takes(",") {
            all.push(self.theory_term()?);
        }
        Ok(all)
    }

    /// Terms with operators between them, or one term.
    fn theory_term(&mut self) -> Read<TheoryTerm> {
        let start = self.start();
        let all = self.deeper(|it| it.theory_parts())?;
        Ok(self.joined(start, all))
    }

    fn joined(&self, start: Pos, mut all: Vec<(Vec<String>, TheoryTerm)>) -> TheoryTerm {
        if all.len() == 1 && all[0].0.is_empty() {
            return all.remove(0).1;
        }
        TheoryTerm { at: self.since(start), kind: TheoryKind::Mixed(all) }
    }

    fn theory_parts(&mut self) -> Read<Vec<(Vec<String>, TheoryTerm)>> {
        let mut all = Vec::new();
        loop {
            let mut operators = Vec::new();
            while let Some(it) = self.theory_operator() {
                operators.push(it);
            }
            if !all.is_empty() && operators.is_empty() {
                return Ok(all);
            }
            all.push((operators, self.theory_primary()?));
        }
    }

    /// Terms up to this mark, which may be none.
    fn theory_list(&mut self, end: &str) -> Read<Vec<TheoryTerm>> {
        let all = if self.sees(end) { Vec::new() } else { self.theory_terms()? };
        self.expect(end)?;
        Ok(all)
    }

    fn theory_primary(&mut self) -> Read<TheoryTerm> {
        let (token, start) = (self.look(), self.start());
        let kind = match token.name {
            "<NUMBER>" => {
                self.step();
                TheoryKind::Num(self.number_of(token, i32::MAX as i64)?)
            }
            "<STRING>" => {
                self.step();
                TheoryKind::Str(unquoted(self.text(token)))
            }
            "#inf" | "#sup" => if self.step().name == "#inf" { TheoryKind::Inf } else { TheoryKind::Sup },
            "<IDENTIFIER>" => {
                self.step();
                let name = self.text(token).to_string();
                if self.takes("(") { TheoryKind::Fun(name, self.theory_list(")")?) } else { TheoryKind::Sym(name) }
            }
            "<VARIABLE>" => {
                self.step();
                self.variable(token, 0);
                TheoryKind::Var(self.text(token).to_string())
            }
            "{" => {
                self.step();
                TheoryKind::Set(self.theory_list("}")?)
            }
            "[" => {
                self.step();
                TheoryKind::List(self.theory_list("]")?)
            }
            "(" => {
                self.step();
                if self.takes(")") {
                    TheoryKind::Tuple(Vec::new())
                } else {
                    let first = self.start();
                    let parts = self.deeper(|it| it.theory_parts())?;
                    if self.takes(")") {
                        return Ok(self.joined(start, parts));
                    }
                    let mut all = vec![self.joined(first, parts)];
                    self.expect(",")?;
                    all.append(&mut self.theory_list(")")?);
                    TheoryKind::Tuple(all)
                }
            }
            _ => return self.unexpected(),
        };
        Ok(TheoryTerm { at: self.since(start), kind })
    }

    fn definitions(&mut self) -> Read<(Vec<TermDef>, Vec<AtomDef>)> {
        let (mut terms, mut atoms) = (Vec::new(), Vec::new());
        self.members(|it| {
            if it.sees("&") {
                atoms.push(it.atom_definition()?);
            } else {
                terms.push(it.term_definition()?);
            }
            Ok(())
        })?;
        Ok((terms, atoms))
    }

    fn term_definition(&mut self) -> Read<TermDef> {
        let start = self.start();
        let name = self.name()?;
        self.expect("{")?;
        let mut operators = Vec::new();
        while !(operators.is_empty() && self.within(Mode::Theory, |it| Ok(it.sees("}")))?) {
            let (from, name) = self.within(Mode::Theory, |it| Ok((it.start(), it.theory_operator())))?;
            let Some(name) = name else { return self.unexpected() };
            self.expect(":")?;
            let priority = self.number()?;
            self.expect(",")?;
            let arity = if self.takes("unary") {
                Arity::Unary
            } else {
                self.expect("binary")?;
                self.expect(",")?;
                if self.takes("left") {
                    Arity::Left
                } else {
                    self.expect("right")?;
                    Arity::Right
                }
            };
            operators.push(OperatorDef { at: self.since(from), name, priority, arity });
            if !self.takes(";") {
                break;
            }
        }
        self.expect("}")?;
        Ok(TermDef { at: self.since(start), name, operators })
    }

    fn atom_definition(&mut self) -> Read<AtomDef> {
        let start = self.start();
        self.expect("&")?;
        let name = self.name()?;
        self.expect("/")?;
        let arity = self.number()?;
        self.expect(":")?;
        let elements = self.name()?;
        self.expect(",")?;
        let mut guard = None;
        if self.takes("{") {
            let operators = self.within(Mode::Theory, |it| {
                let mut all = Vec::new();
                while let Some(operator) = it.theory_operator() {
                    all.push(operator);
                    if !it.takes(",") {
                        break;
                    }
                }
                Ok(all)
            })?;
            self.expect("}")?;
            self.expect(",")?;
            guard = Some((operators, self.name()?));
            self.expect(",")?;
        }
        let kind = match self.peek() {
            "head" => Kind::Head,
            "body" => Kind::Body,
            "any" => Kind::Any,
            "directive" => Kind::Directive,
            _ => return self.unexpected(),
        };
        self.step();
        Ok(AtomDef { at: self.since(start), name, arity, elements, guard, kind })
    }

    // Statements

    /// Hands on what was read from there on.
    fn give(&mut self, start: Pos, it: Statement) -> Read {
        let whole = self.extent(start);
        self.give_comments(usize::MAX)?;
        self.sink.statement(it, whole, &self.around)
    }

    /// The same if `count` comments came before the statement's end, and more behind it.
    fn give_before(&mut self, start: Pos, count: usize, it: Statement) -> Read {
        let whole = self.extent(start);
        self.give_comments(count)?;
        self.sink.statement(it, whole, &self.around)
    }

    fn give_comments(&mut self, most: usize) -> Read {
        let count = self.lexer.comments.len().min(most);
        for it in self.lexer.comments.drain(..count) {
            self.sink.comment(it, self.around.source)?;
        }
        Ok(())
    }

    /// `/2.` after a name.
    fn arity(&mut self, is_negative: bool, name: String) -> Read<Signature> {
        self.expect("/")?;
        let arity = self.number()?;
        self.expect(".")?;
        Ok(Signature { is_negative, name, arity })
    }

    /// `p/2.` for `#show` and the like.
    fn signature(&mut self) -> Read<Signature> {
        let is_negative = self.takes("-");
        let name = self.name()?;
        self.arity(is_negative, name)
    }

    fn cost(&mut self) -> Read<Cost> {
        let start = self.start();
        let weight = self.term()?;
        let priority = if self.takes("@") { Some(self.term()?) } else { None };
        let at = self.since(start);
        let more = if self.takes(",") { self.terms(false)? } else { Vec::new() };
        Ok(Cost { weight, priority, more, at, whole: self.extent(start) })
    }

    fn optimize(&mut self, is_gain: bool) -> Read {
        // An element's place starts with the first one.
        let mut first = None;
        self.members(|it| {
            let start = it.start();
            let start = *first.get_or_insert(start);
            let cost = it.cost()?;
            let has_body = it.takes(":") && !it.sees_any(&[";", "}"]);
            let body = if has_body { it.literals()? } else { Vec::new() };
            it.give(start, Statement::Optimize { is_gain, cost, body })
        })?;
        self.expect(".")
    }

    fn statement(&mut self) -> Read {
        let start = self.start();
        let it = match self.peek() {
            "." => {
                let it = self.step();
                self.wrong.push(format!("{}: error: syntax error, unexpected .", crate::lexer::shown(it.loc)));
                return Ok(());
            }
            ":-" => {
                self.step();
                Statement::Rule(None, self.body()?)
            }
            ":~" => {
                self.step();
                let body = self.body()?;
                self.expect("[")?;
                let cost = self.cost()?;
                self.expect("]")?;
                Statement::Weak(body, cost)
            }
            "#minimize" | "#maximize" => {
                let is_gain = self.step().name == "#maximize";
                return self.optimize(is_gain);
            }
            "#showsig" => {
                self.step();
                Statement::ShowSignature(Some(self.signature()?))
            }
            "#show" => {
                self.step();
                if self.takes(".") {
                    Statement::ShowSignature(None)
                } else {
                    let term = self.term()?;
                    let mut body = Vec::new();
                    if self.takes(":") {
                        // Other statements may have nothing after the `:`.
                        if self.sees(".") {
                            return self.unexpected();
                        }
                        body = self.body()?;
                    } else {
                        self.expect(".")?;
                    }
                    Statement::Show(term, body)
                }
            }
            "#defined" => {
                self.step();
                Statement::Defined(self.signature()?)
            }
            "#project" => {
                self.step();
                let atom = self.atom()?;
                let signature = if self.sees("/") { plain_name(&atom.term) } else { None };
                match signature {
                    Some((is_negative, name)) => Statement::ProjectSignature(self.arity(is_negative, name)?),
                    None => Statement::Project(atom, self.optional_body()?),
                }
            }
            "#edge" => {
                self.step();
                self.expect("(")?;
                let mut pairs = Vec::new();
                loop {
                    let from = self.term()?;
                    self.expect(",")?;
                    pairs.push((from, self.term()?));
                    if !self.takes(";") {
                        break;
                    }
                }
                self.expect(")")?;
                Statement::Edge(pairs, self.optional_body()?)
            }
            "#heuristic" => {
                self.step();
                let atom = self.atom()?;
                let body = self.optional_body()?;
                self.expect("[")?;
                let bias = self.term()?;
                let priority = if self.takes("@") { Some(self.term()?) } else { None };
                self.expect(",")?;
                let modifier = self.term()?;
                self.expect("]")?;
                Statement::Heuristic { atom, body, bias, priority, modifier }
            }
            "#const" => {
                self.step();
                let name = self.name()?;
                self.expect("=")?;
                let value = self.operation(0, true)?;
                self.expect(".")?;
                let count = self.lexer.comments.len();
                if !self.sees("[") {
                    return self.give_before(start, count, Statement::Const { name, value, is_default: true });
                }
                self.step();
                let is_default = self.takes("default");
                if !is_default {
                    self.expect("override")?;
                }
                self.expect("]")?;
                Statement::Const { name, value, is_default }
            }
            "#external" => {
                self.step();
                let atom = self.atom()?;
                let body = self.optional_body()?;
                let count = self.lexer.comments.len();
                if !self.sees("[") {
                    return self.give_before(start, count, Statement::External { atom, body, value: None });
                }
                self.step();
                let value = Some(self.term()?);
                self.expect("]")?;
                Statement::External { atom, body, value }
            }
            "#program" => {
                self.step();
                let name = self.name()?;
                let mut all = Vec::new();
                if self.takes("(") {
                    while !(all.is_empty() && self.sees(")")) {
                        let at = self.look().loc;
                        all.push((at, self.name()?));
                        if !self.takes(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                self.expect(".")?;
                Statement::Program(name, all)
            }
            "<SCRIPT>" => {
                self.step();
                self.expect("(")?;
                let language = self.name()?;
                self.expect(")")?;
                if !self.sees("<CODE>") {
                    return self.unexpected();
                }
                let code = self.step();
                let code = self.text(code);
                let code = code[..code.len() - 4].trim_end_matches([' ', '\t', '\r']).to_string();
                self.expect(".")?;
                Statement::Script { language, code }
            }
            "#theory" => {
                self.step();
                let name = self.name()?;
                let (terms, atoms) = self.within(Mode::Definition, |it| it.definitions())?;
                self.expect(".")?;
                Statement::Theory { name, terms, atoms }
            }
            "#include" => {
                self.step();
                let is_builtin = self.takes("<");
                let name = if is_builtin {
                    let name = self.name()?;
                    self.expect(">")?;
                    name
                } else {
                    if !self.sees("<STRING>") {
                        return self.unexpected();
                    }
                    let it = self.step();
                    unquoted(self.text(it))
                };
                self.expect(".")?;
                Statement::Include { name, is_builtin }
            }
            _ => {
                let head = self.head()?;
                let mut body = Vec::new();
                if self.takes(":-") {
                    body = self.body()?;
                } else {
                    self.expect(".")?;
                }
                Statement::Rule(Some(head), body)
            }
        };
        self.give(start, it)
    }

    fn statements(&mut self) -> Read {
        while !self.sees("EOF") {
            self.around.variables.clear();
            let result = self.statement();
            self.lexer.mode = Mode::Normal;
            self.depth = 0;
            if let Err(Stop::Halt) = result {
                return result;
            }
            if result.is_err() {
                // Clingo goes on after the next `.`.
                while !self.sees("EOF") && self.step().name != "." {}
            }
        }
        self.give_comments(usize::MAX)
    }
}

/// `p` or `-p`, without parentheses.
fn plain_name(term: &Expr) -> Option<(bool, String)> {
    match &term.kind {
        ExprKind::Fun(name, all) if all.is_empty() => Some((false, name.clone())),
        ExprKind::Unary(Sign::Minus, it) => plain_name(it).map(|it| (true, it.1)),
        _ => None,
    }
}
