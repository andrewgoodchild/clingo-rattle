//! Programs as syntax trees. This follows clingo's grammar, also in what it takes for a node's place.

use crate::ast::{Ast, Node, Val, fixed};
use crate::attributes::*;
use crate::control::{Ctl, Location, Logger, ctl};
use crate::glue::*;
use crate::kinds;
use crate::symbols::{self, Symbol};
use engine::loader::Loader;
use std::path::PathBuf;

/// What the lexer looks for. A `#theory` has rules of its own, and so do theory atoms.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Normal,
    Theory,
    Definition,
}

#[derive(Clone, PartialEq)]
enum Token {
    Num(i32),
    Id(String),
    Var(String),
    Str(String),
    /// An operator of a theory.
    Op(String),
    Mark(&'static str),
    Not,
    /// `#const`, without its mark.
    Word(String),
    End,
}

const MARKS: [&str; 34] = [
    ":-", ":~", "..", "**", "<=", ">=", "!=", "<>", "==", "(", ")", "{", "}", "[", "]", ",", ";", ":", ".", "+", "-",
    "*", "/", "\\", "^", "?", "&", "~", "|", "<", ">", "=", "@", "_",
];
const DEFINITION_MARKS: [&str; 8] = ["{", "}", ",", ";", ":", ".", "/", "&"];
const THEORY_MARKS: [&str; 11] = [":-", "(", ")", "{", "}", "[", "]", ",", ";", ":", "."];
const WORDS: [&str; 25] = [
    "include", "edge", "heuristic", "project", "show", "const", "minimize", "minimise", "maximize", "maximise",
    "program", "external", "defined", "true", "false", "sum", "count", "min", "max", "theory", "script", "inf", "sup",
    "infimum", "supremum",
];

#[derive(Clone, Copy)]
struct Pos {
    at: usize,
    line: usize,
    column: usize,
}

/// How deeply anything may nest, so that a hostile input can't overflow the stack.
const MAX_DEPTH: usize = 400;

/// Why reading stops. A mistake is reported already, and reading goes on with the next statement.
enum Stop {
    Mistake,
    /// The user's function has failed.
    Known,
}

type Read<T = ()> = Result<T, Stop>;

/// Gets the trees.
struct Output {
    f: u64,
    data: u64,
    log: Logger,
    has_error: bool,
    seen: Vec<PathBuf>,
    is_incremental: bool,
}

impl Output {
    fn emit(&mut self, it: Ast) -> Read {
        call(self.f, &[it.pointer() as u64, self.data]).map_err(|_| Stop::Known)
    }

    fn mistake(&mut self, at: &str, text: &str) {
        self.has_error = true;
        self.log.say(1, &format!("{at}: error: {text}\n"));
    }
}

struct Parser<'a> {
    out: &'a mut Output,
    file: &'static str,
    bytes: Vec<u8>,
    /// After the last token that was taken.
    pos: Pos,
    /// Where the last token that was taken ends.
    last: Pos,
    next: Option<(Mode, Token, Pos, Pos)>,
    mode: Mode,
    /// Comments up to here were given out.
    commented: usize,
    /// Comments that wait for the statement before them.
    stored: Option<Vec<Ast>>,
    depth: usize,
    /// The program part that this text starts in.
    part: (String, Vec<Ast>),
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn is_operator(b: u8) -> bool {
    b"/!<=>+-*\\?&@|:;~^.".contains(&b)
}

fn number(value: i32) -> Val {
    Val::Num(value)
}

fn text(it: &str) -> Val {
    Val::Str(fixed(it))
}

fn symbolic(at: Location, symbol: Symbol) -> Ast {
    Ast::new(kinds::SYMBOLIC_TERM, vec![(LOCATION, Val::At(at)), (SYMBOL, Val::Sym(symbol))])
}

fn function(at: Location, name: &str, args: Vec<Ast>, is_external: bool) -> Ast {
    let values = vec![(LOCATION, Val::At(at)), (NAME, text(name)), (ARGUMENTS, Val::Nodes(args)), (EXTERNAL, number(is_external as i32))];
    Ast::new(kinds::FUNCTION, values)
}

fn pool(at: Location, mut all: Vec<Ast>) -> Ast {
    if all.len() == 1 { all.remove(0) } else { Ast::new(kinds::POOL, vec![(LOCATION, Val::At(at)), (ARGUMENTS, Val::Nodes(all))]) }
}

fn unary(at: Location, operator: i32, argument: Ast) -> Ast {
    let values = vec![(LOCATION, Val::At(at)), (OPERATOR_TYPE, number(operator)), (ARGUMENT, Val::Node(argument))];
    Ast::new(kinds::UNARY_OPERATION, values)
}

fn literal(at: Location, sign: i32, atom: Ast) -> Ast {
    Ast::new(kinds::LITERAL, vec![(LOCATION, Val::At(at)), (SIGN, number(sign)), (ATOM, Val::Node(atom))])
}

fn boolean(at: Location, value: bool) -> Ast {
    literal(at, 0, Ast::new(kinds::BOOLEAN_CONSTANT, vec![(VALUE, number(value as i32))]))
}

fn atom_node(symbol: Ast) -> Ast {
    Ast::new(kinds::SYMBOLIC_ATOM, vec![(SYMBOL, Val::Node(symbol))])
}

fn guard(comparison: i32, term: Ast) -> Ast {
    Ast::new(kinds::GUARD, vec![(COMPARISON, number(comparison)), (TERM, Val::Node(term))])
}

fn conditional(at: Location, literal: Ast, condition: Vec<Ast>) -> Ast {
    let values = vec![(LOCATION, Val::At(at)), (LITERAL, Val::Node(literal)), (CONDITION, Val::Nodes(condition))];
    Ast::new(kinds::CONDITIONAL_LITERAL, values)
}

/// With its sides exchanged.
fn flipped(comparison: i32) -> i32 {
    match comparison {
        0 => 1,
        1 => 0,
        2 => 3,
        3 => 2,
        it => it,
    }
}

const AT_MOST: i32 = 2;

/// An operator's number for clingo, and how tightly it binds. An interval has -1.
fn binary(mark: &str) -> Option<(i32, u8)> {
    Some(match mark {
        ".." => (-1, 0),
        "^" => (0, 1),
        "?" => (1, 2),
        "&" => (2, 3),
        "+" => (3, 4),
        "-" => (4, 4),
        "*" => (5, 5),
        "/" => (6, 5),
        "\\" => (7, 5),
        "**" => (8, 6),
        _ => return None,
    })
}

/// What starts with a literal, or an aggregate.
enum Item {
    Literal(Ast),
    /// Where it starts, and the node.
    Aggregate(Ast),
}

impl<'a> Parser<'a> {
    fn new(out: &'a mut Output, file: &str, source: &str, part: (String, Vec<Ast>)) -> Parser<'a> {
        let pos = Pos { at: 0, line: 1, column: 1 };
        Parser {
            out,
            file: fixed(file),
            bytes: source.as_bytes().to_vec(),
            pos,
            last: pos,
            next: None,
            mode: Mode::Normal,
            commented: 0,
            stored: None,
            depth: 0,
            part,
        }
    }

    // Tokens

    fn place(&self, from: Pos, to: Pos) -> Location {
        let file = self.file.as_ptr();
        Location { begin_file: file, end_file: file, begin_line: from.line, end_line: to.line, begin_column: from.column, end_column: to.column }
    }

    fn after(&self, mut pos: Pos, end: usize) -> Pos {
        while pos.at < end {
            let b = self.bytes[pos.at];
            if b == b'\n' {
                pos.line += 1;
                pos.column = 1;
            } else if b & 0xC0 != 0x80 {
                pos.column += 1;
            }
            pos.at += 1;
        }
        pos
    }

    fn byte(&self, at: usize) -> u8 {
        self.bytes.get(at).copied().unwrap_or(0)
    }

    fn cut(&self, from: usize, to: usize) -> String {
        String::from_utf8_lossy(&self.bytes[from..to]).into_owned()
    }

    fn comment(&mut self, from: Pos, to: Pos, is_block: bool) -> Read {
        if from.at < self.commented {
            return Ok(());
        }
        self.commented = to.at.max(from.at + 1);
        let values = vec![
            (LOCATION, Val::At(self.place(from, to))),
            (VALUE, text(&self.cut(from.at, to.at))),
            (COMMENT_TYPE, number(is_block as i32)),
        ];
        let it = Ast::new(kinds::COMMENT, values);
        match &mut self.stored {
            Some(all) => all.push(it),
            None => return self.out.emit(it),
        }
        Ok(())
    }

    fn flush(&mut self) -> Read {
        for it in self.stored.take().unwrap_or_default() {
            self.out.emit(it)?;
        }
        Ok(())
    }

    /// The first place from here on that is neither blank nor in a comment.
    fn skip(&mut self, mut pos: Pos) -> Read<Pos> {
        loop {
            let b = self.byte(pos.at);
            if pos.at >= self.bytes.len() {
                return Ok(pos);
            }
            if b == b'\n' || b == b' ' || b == b'\t' || b == b'\r' {
                pos = self.after(pos, pos.at + 1);
            } else if self.bytes[pos.at..].starts_with(b"%*") {
                // Such comments nest, and a line comment in one hides what ends it.
                let (mut at, mut level) = (pos.at + 2, 1);
                while level > 0 {
                    if at >= self.bytes.len() {
                        let end = self.after(pos, at);
                        let place = self.place(pos, end).text();
                        self.out.mistake(&place, "lexer error, unexpected <EOF>");
                        return Ok(end);
                    }
                    let rest = &self.bytes[at..];
                    if rest.starts_with(b"*%") {
                        (at, level) = (at + 2, level - 1);
                    } else if rest.starts_with(b"%*") {
                        (at, level) = (at + 2, level + 1);
                    } else if rest[0] == b'%' {
                        at = self.line_end(at);
                    } else {
                        at += 1;
                    }
                }
                let end = self.after(pos, at);
                self.comment(pos, end, true)?;
                pos = end;
            } else if b == b'%' || self.bytes[pos.at..].starts_with(b"#!") {
                let mut end = self.after(pos, self.line_end(pos.at));
                let next = end;
                while end.at > pos.at && self.bytes[end.at - 1] == b'\r' {
                    end = Pos { at: end.at - 1, line: end.line, column: end.column - 1 };
                }
                self.comment(pos, end, false)?;
                pos = next;
            } else {
                return Ok(pos);
            }
        }
    }

    fn line_end(&self, mut at: usize) -> usize {
        while at < self.bytes.len() && self.bytes[at] != b'\n' {
            at += 1;
        }
        at
    }

    fn word_end(&self, mut at: usize) -> usize {
        while is_word(self.byte(at)) {
            at += 1;
        }
        at
    }

    /// The token that starts here, and where it ends. Without one, this is a mistake.
    fn token(&mut self, at: usize) -> Option<(Token, usize)> {
        let (mode, b) = (self.mode, self.byte(at));
        if at >= self.bytes.len() {
            return Some((Token::End, at));
        }
        if b.is_ascii_digit() {
            let mut end = at;
            return match text::lexer::number(&self.bytes, &mut end, 0) {
                Ok(it) => Some((Token::Num(it as i32), end)),
                Err(_) => None,
            };
        }
        if b == b'"' && mode != Mode::Definition {
            let mut end = at;
            return match text::lexer::string(&self.bytes, &mut end, 0) {
                Ok(it) => Some((Token::Str(it), end)),
                Err(_) => None,
            };
        }
        if b == b'#' && mode != Mode::Definition {
            let mut end = self.word_end(at + 1);
            let mut word = self.cut(at + 1, end);
            if word == "sum" && self.byte(end) == b'+' {
                word.push('+');
                end += 1;
            }
            let is_known = WORDS.contains(&word.trim_end_matches('+'));
            let is_extreme = matches!(word.as_str(), "inf" | "sup" | "infimum" | "supremum");
            if !is_known || mode == Mode::Theory && !is_extreme {
                return None;
            }
            word.truncate(if is_extreme { 3 } else { word.len() });
            return Some((Token::Word(word), end));
        }
        if is_word(b) {
            let end = self.word_end(at);
            let mut first = at;
            while matches!(self.byte(first), b'_' | b'\'') {
                first += 1;
            }
            let word = self.cut(at, end);
            if word == "not" && mode != Mode::Definition {
                return Some((Token::Not, end));
            }
            if self.byte(first).is_ascii_lowercase() {
                return Some((Token::Id(word), end));
            }
            if self.byte(first).is_ascii_uppercase() && mode != Mode::Definition {
                return Some((Token::Var(word), end));
            }
            return if b == b'_' && mode == Mode::Normal { Some((Token::Mark("_"), at + 1)) } else { None };
        }
        let marks: &[&'static str] = match mode {
            Mode::Normal => &MARKS,
            Mode::Theory => &THEORY_MARKS,
            Mode::Definition => &DEFINITION_MARKS,
        };
        let mark = marks.iter().find(|it| self.bytes[at..].starts_with(it.as_bytes())).copied();
        if mode == Mode::Theory && is_operator(b) {
            let mut end = at;
            while is_operator(self.byte(end)) {
                end += 1;
            }
            if mark.map_or(0, |it| it.len()) < end - at {
                return Some((Token::Op(self.cut(at, end)), end));
            }
        }
        mark.map(|it| (Token::Mark(it), at + it.len()))
    }

    /// The next token, and where it starts.
    fn look(&mut self) -> Read<(Token, Pos)> {
        if let Some((mode, token, from, _)) = &self.next {
            if *mode == self.mode {
                return Ok((token.clone(), *from));
            }
        }
        let mut pos = self.pos;
        loop {
            pos = self.skip(pos)?;
            if let Some((token, end)) = self.token(pos.at) {
                let end = self.after(pos, end);
                self.next = Some((self.mode, token.clone(), pos, end));
                return Ok((token, pos));
            }
            // As much as clingo takes for one unknown token.
            let mut end = if self.byte(pos.at) == b'#' { self.word_end(pos.at + 1) } else { pos.at + 1 };
            while self.byte(end) & 0xC0 == 0x80 {
                end += 1;
            }
            let end = self.after(pos, end);
            let place = self.place(pos, end).text();
            let what = self.cut(pos.at, end.at);
            self.out.mistake(&place, &format!("lexer error, unexpected {what}"));
            pos = end;
        }
    }

    fn peek(&mut self) -> Read<Token> {
        Ok(self.look()?.0)
    }

    fn step(&mut self) -> Read<Token> {
        self.look()?;
        match self.next.take() {
            Some((_, token, _, end)) => {
                (self.pos, self.last) = (end, end);
                Ok(token)
            }
            None => Err(Stop::Mistake),
        }
    }

    fn sees(&mut self, mark: &str) -> Read<bool> {
        Ok(matches!(self.peek()?, Token::Mark(it) if it == mark))
    }

    fn takes(&mut self, mark: &str) -> Read<bool> {
        let is_there = self.sees(mark)?;
        if is_there {
            self.step()?;
        }
        Ok(is_there)
    }

    fn unexpected<T>(&mut self) -> Read<T> {
        let (token, from) = self.look()?;
        let what = match token {
            Token::Num(_) => "<NUMBER>".to_string(),
            Token::Id(it) if it == "default" || it == "override" => it,
            Token::Id(_) => "<IDENTIFIER>".to_string(),
            Token::Var(_) => "<VARIABLE>".to_string(),
            Token::Str(_) => "<STRING>".to_string(),
            Token::Op(_) => "<THEORYOP>".to_string(),
            Token::Mark("_") => "<ANONYMOUS>".to_string(),
            Token::Mark("==") => "=".to_string(),
            Token::Mark("<>") => "!=".to_string(),
            Token::Mark(it) => it.to_string(),
            Token::Not => "not".to_string(),
            Token::Word(it) => format!("#{it}"),
            Token::End => "<EOF>".to_string(),
        };
        let end = self.next.as_ref().map_or(from, |it| it.3);
        let place = self.place(from, end).text();
        self.out.mistake(&place, &format!("syntax error, unexpected {what}"));
        Err(Stop::Mistake)
    }

    fn expect(&mut self, mark: &str) -> Read {
        if self.takes(mark)? { Ok(()) } else { self.unexpected() }
    }

    fn identifier(&mut self) -> Read<String> {
        match self.peek()? {
            Token::Id(it) => {
                self.step()?;
                Ok(it)
            }
            _ => self.unexpected(),
        }
    }

    fn integer(&mut self) -> Read<i32> {
        match self.peek()? {
            Token::Num(it) => {
                self.step()?;
                Ok(it)
            }
            _ => self.unexpected(),
        }
    }

    /// Where the next token starts.
    fn start(&mut self) -> Read<Pos> {
        Ok(self.look()?.1)
    }

    /// From there up to the last token.
    fn since(&self, from: Pos) -> Location {
        // What has no token is where the last one ends.
        if from.at > self.last.at { self.place(self.last, self.last) } else { self.place(from, self.last) }
    }

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Parser<'a>) -> Read<T>) -> Read<T> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            let at = self.start()?;
            let place = self.place(at, at).text();
            self.out.mistake(&place, "this nests too deeply");
            return Err(Stop::Mistake);
        }
        let out = f(self);
        self.depth -= 1;
        out
    }

    // Terms

    fn term(&mut self) -> Read<Ast> {
        self.operation(0, false)
    }

    /// `is_constant` for the value of a `#const`, which has no variables, pools or intervals.
    fn operation(&mut self, least: u8, is_constant: bool) -> Read<Ast> {
        let start = self.start()?;
        let mut left = self.operand(is_constant)?;
        loop {
            let Token::Mark(mark) = self.peek()? else { return Ok(left) };
            let Some((operator, level)) = binary(mark) else { return Ok(left) };
            if level < least || is_constant && operator < 0 {
                return Ok(left);
            }
            self.step()?;
            let above = if operator == 8 { level } else { level + 1 };
            let right = self.deeper(|it| it.operation(above, is_constant))?;
            let at = (LOCATION, Val::At(self.since(start)));
            let sides = [(LEFT, Val::Node(left)), (RIGHT, Val::Node(right))];
            let mut values = vec![at];
            if operator >= 0 {
                values.push((OPERATOR_TYPE, number(operator)));
            }
            values.extend(sides);
            left = Ast::new(if operator < 0 { kinds::INTERVAL } else { kinds::BINARY_OPERATION }, values);
        }
    }

    fn operand(&mut self, is_constant: bool) -> Read<Ast> {
        let start = self.start()?;
        let operator = if self.takes("-")? {
            0
        } else if self.takes("~")? {
            1
        } else {
            return self.primary(is_constant);
        };
        let of = self.deeper(|it| it.operand(is_constant))?;
        Ok(unary(self.since(start), operator, of))
    }

    /// At least one term, and more after commas.
    fn terms(&mut self, is_constant: bool) -> Read<Vec<Ast>> {
        let mut all = vec![self.operation(0, is_constant)?];
        while self.takes(",")? {
            all.push(self.operation(0, is_constant)?);
        }
        Ok(all)
    }

    /// `(a,b;c)` after a name: one function for each part.
    fn arguments(&mut self, start: Pos, name: &str, is_external: bool, is_constant: bool) -> Read<Ast> {
        let mut parts = Vec::new();
        if self.takes("(")? {
            loop {
                let is_empty = self.sees(")")? || self.sees(";")?;
                parts.push(if is_empty { Vec::new() } else { self.terms(is_constant)? });
                if is_constant || !self.takes(";")? {
                    break;
                }
            }
            self.expect(")")?;
        } else {
            parts.push(Vec::new());
        }
        let at = self.since(start);
        Ok(pool(at, parts.into_iter().map(|it| function(at, name, it, is_external)).collect()))
    }

    /// What is in parentheses without a name. Each part's place is without them, except in a constant.
    fn tuples(&mut self, start: Pos, is_constant: bool) -> Read<Ast> {
        let mut all = Vec::new();
        loop {
            let from = self.start()?;
            let (mut parts, mut is_tuple) = (Vec::new(), true);
            if !self.takes(",")? {
                while !self.sees(")")? && !self.sees(";")? {
                    parts.push(self.operation(0, is_constant)?);
                    is_tuple = self.takes(",")?;
                    if !is_tuple {
                        break;
                    }
                }
            }
            let at = self.since(from);
            if is_constant {
                self.expect(")")?;
                let is_tuple = is_tuple || parts.len() != 1;
                return Ok(if is_tuple { function(self.since(start), "", parts, false) } else { parts.remove(0) });
            }
            all.push(if is_tuple || parts.len() != 1 { function(at, "", parts, false) } else { parts.remove(0) });
            if !self.takes(";")? {
                break;
            }
        }
        self.expect(")")?;
        Ok(pool(self.since(start), all))
    }

    fn primary(&mut self, is_constant: bool) -> Read<Ast> {
        let (token, start) = self.look()?;
        let symbol = match token {
            Token::Num(it) => symbols::number(it),
            Token::Str(it) => symbols::text(&it),
            Token::Word(it) if it == "inf" => symbols::INF,
            Token::Word(it) if it == "sup" => symbols::SUP,
            Token::Id(name) => {
                self.step()?;
                if self.sees("(")? {
                    return self.deeper(|it| it.arguments(start, &name, false, is_constant));
                }
                return Ok(symbolic(self.since(start), symbols::function(&name, &[], true)));
            }
            Token::Mark("@") => {
                self.step()?;
                let name = self.identifier()?;
                return self.deeper(|it| it.arguments(start, &name, true, is_constant));
            }
            Token::Mark("(") => {
                self.step()?;
                return self.deeper(|it| it.tuples(start, is_constant));
            }
            Token::Mark("|") => {
                self.step()?;
                let mut all = vec![self.deeper(|it| it.operation(0, is_constant))?];
                while !is_constant && self.takes(";")? {
                    all.push(self.deeper(|it| it.term())?);
                }
                self.expect("|")?;
                let at = self.since(start);
                return Ok(unary(at, 2, pool(at, all)));
            }
            Token::Var(_) | Token::Mark("_") if !is_constant => {
                let name = if let Token::Var(it) = self.step()? { it } else { "_".to_string() };
                return Ok(Ast::new(kinds::VARIABLE, vec![(LOCATION, Val::At(self.since(start))), (NAME, text(&name))]));
            }
            _ => return self.unexpected(),
        };
        self.step()?;
        Ok(symbolic(self.since(start), symbol))
    }

    // Literals

    fn comparison(&mut self) -> Read<Option<i32>> {
        let Token::Mark(mark) = self.peek()? else { return Ok(None) };
        let it = match mark {
            ">" => 0,
            "<" => 1,
            "<=" => 2,
            ">=" => 3,
            "!=" | "<>" => 4,
            "=" | "==" => 5,
            _ => return Ok(None),
        };
        self.step()?;
        Ok(Some(it))
    }

    /// Whether an atom may start here, that is a name, perhaps after `-`.
    fn may_be_atom(&mut self) -> Read<bool> {
        let (token, start) = self.look()?;
        match token {
            Token::Id(_) => Ok(true),
            Token::Mark("-") => {
                let after = self.skip(self.after(start, start.at + 1))?;
                Ok(matches!(self.token(after.at), Some((Token::Id(_), _))))
            }
            _ => Ok(false),
        }
    }

    /// The same as an atom, if it has the form of one.
    fn as_atom(&self, start: Pos, term: &Ast) -> Option<Ast> {
        // All parts of `-p` have the place of the whole.
        let at = self.since(start);
        let moved = |it: &Ast| it.with(&[(LOCATION, Val::At(at))]);
        match term.kind() {
            kinds::SYMBOLIC_TERM => match term.find(SYMBOL) {
                Some(Val::Sym(it)) if symbols::tag(*it) == symbols::FUN => Some(function(at, &symbols::entry(*it).text, Vec::new(), false)),
                _ => None,
            },
            kinds::FUNCTION => Some(moved(term)),
            kinds::POOL => {
                let all = term.nodes(ARGUMENTS).iter().map(moved).collect();
                Some(term.with(&[(LOCATION, Val::At(at)), (ARGUMENTS, Val::Nodes(all))]))
            }
            kinds::UNARY_OPERATION => match (term.number(OPERATOR_TYPE), term.child(ARGUMENT)) {
                (0, Some(it)) if it.kind() != kinds::UNARY_OPERATION => self.as_atom(start, it).map(|it| unary(at, 0, it)),
                _ => None,
            },
            _ => None,
        }
    }

    fn atom(&mut self) -> Read<Ast> {
        let start = self.start()?;
        let is_minus = self.takes("-")?;
        let name = self.identifier()?;
        let it = self.arguments(start, &name, false, false)?;
        Ok(atom_node(if is_minus { unary(self.since(start), 0, it) } else { it }))
    }

    /// A comparison or an atom that starts with this term, after this many `not`.
    fn from_term(&mut self, start: Pos, sign: i32, first: Pos, left: Ast, may_be_atom: bool, mut relation: Option<i32>) -> Read<Ast> {
        let mut guards = Vec::new();
        loop {
            let it = match relation.take() {
                Some(it) => it,
                None => match self.comparison()? {
                    Some(it) => it,
                    None => break,
                },
            };
            guards.push(guard(it, self.term()?));
        }
        let atom = if guards.is_empty() {
            match self.as_atom(first, &left).filter(|_| may_be_atom) {
                Some(it) => atom_node(it),
                None => return self.unexpected(),
            }
        } else {
            Ast::new(kinds::COMPARISON, vec![(TERM, Val::Node(left)), (GUARDS, Val::Nodes(guards))])
        };
        Ok(literal(self.since(start), sign, atom))
    }

    fn nots(&mut self) -> Read<i32> {
        let mut nots = 0;
        while nots < 2 && self.peek()? == Token::Not {
            self.step()?;
            nots += 1;
        }
        Ok(nots)
    }

    fn sees_word(&mut self, all: &[&str]) -> Read<bool> {
        Ok(matches!(self.peek()?, Token::Word(it) if all.contains(&it.as_str())))
    }

    fn literal(&mut self) -> Read<Ast> {
        let start = self.start()?;
        let sign = self.nots()?;
        self.signed(start, sign)
    }

    fn signed(&mut self, start: Pos, sign: i32) -> Read<Ast> {
        if self.sees_word(&["true", "false"])? {
            let is_true = self.step()? == Token::Word("true".to_string());
            return Ok(boolean(self.since(start), is_true != (sign == 1)));
        }
        let (first, may_be_atom) = (self.start()?, self.may_be_atom()?);
        let left = self.term()?;
        self.from_term(start, sign, first, left, may_be_atom, None)
    }

    /// At least one literal.
    fn literals(&mut self) -> Read<Vec<Ast>> {
        let mut all = vec![self.literal()?];
        while self.takes(",")? {
            all.push(self.literal()?);
        }
        Ok(all)
    }

    fn sees_any(&mut self, marks: &[&str]) -> Read<bool> {
        Ok(matches!(self.peek()?, Token::Mark(it) if marks.contains(&it)))
    }

    /// The literals after a `:`, which may be none.
    fn condition(&mut self) -> Read<Vec<Ast>> {
        if self.sees_any(&[";", "}", ".", ":-"])? { Ok(Vec::new()) } else { self.literals() }
    }

    fn optional_condition(&mut self) -> Read<Vec<Ast>> {
        if self.takes(":")? { self.condition() } else { Ok(Vec::new()) }
    }

    /// With a condition or without one, and with its own place.
    fn with_condition(&mut self) -> Read<Ast> {
        let it = self.literal()?;
        let condition = self.optional_condition()?;
        Ok(self.conditioned(it, condition))
    }

    fn conditioned(&self, it: Ast, condition: Vec<Ast>) -> Ast {
        let at = it.place().unwrap_or(self.place(self.last, self.last));
        conditional(at, it, condition)
    }

    // Aggregates

    fn sees_aggregate(&mut self) -> Read<bool> {
        Ok(self.sees("{")? || self.sees_word(&["count", "sum", "sum+", "min", "max"])?)
    }

    fn aggregate(&mut self, start: Pos, end: Option<Pos>, is_head: bool, left: Option<(i32, Ast)>) -> Read<Ast> {
        let fold = match self.peek()? {
            Token::Word(it) => {
                self.step()?;
                ["count", "sum", "sum+", "min", "max"].iter().position(|at| *at == it).map(|it| it as i32)
            }
            _ => None,
        };
        self.expect("{")?;
        let mut elements = Vec::new();
        while !(elements.is_empty() && self.sees("}")?) {
            elements.push(match fold {
                None => self.with_condition()?,
                Some(_) if is_head => {
                    let tuple = if self.sees(":")? { Vec::new() } else { self.terms(false)? };
                    self.expect(":")?;
                    let it = self.with_condition()?;
                    Ast::new(kinds::HEAD_AGGREGATE_ELEMENT, vec![(TERMS, Val::Nodes(tuple)), (CONDITION, Val::Node(it))])
                }
                Some(_) => {
                    let tuple = if self.sees(":")? { Vec::new() } else { self.terms(false)? };
                    let condition = self.optional_condition()?;
                    Ast::new(kinds::BODY_AGGREGATE_ELEMENT, vec![(TERMS, Val::Nodes(tuple)), (CONDITION, Val::Nodes(condition))])
                }
            });
            if !self.takes(";")? {
                break;
            }
        }
        self.expect("}")?;
        let mut right = match self.comparison()? {
            Some(it) => Some((it, self.term()?)),
            None => {
                let has_term = match self.peek()? {
                    Token::Num(_) | Token::Id(_) | Token::Var(_) | Token::Str(_) => true,
                    Token::Word(it) => it == "inf" || it == "sup",
                    Token::Mark(it) => ["(", "-", "~", "@", "|", "_"].contains(&it),
                    _ => false,
                };
                if has_term { Some((AT_MOST, self.term()?)) } else { None }
            }
        };
        let left = match left {
            Some(it) => Some(it),
            // One guard alone is on the left.
            None => right.take().map(|(it, term)| (flipped(it), term)),
        };
        let side = |it: Option<(i32, Ast)>| Val::Maybe(it.map(|(it, term)| guard(it, term)));
        let at = end.map_or_else(|| self.since(start), |it| self.place(start, it));
        let mut values = vec![(LOCATION, Val::At(at)), (LEFT_GUARD, side(left))];
        if let Some(it) = fold {
            values.push((FUNCTION, number(it)));
        }
        values.push((ELEMENTS, Val::Nodes(elements)));
        values.push((RIGHT_GUARD, side(right)));
        let kind = match (fold, is_head) {
            (None, _) => kinds::AGGREGATE,
            (_, true) => kinds::HEAD_AGGREGATE,
            _ => kinds::BODY_AGGREGATE,
        };
        Ok(Ast::new(kind, values))
    }

    /// What a head or a part of a body starts with, up to a `:`.
    fn item(&mut self, is_head: bool) -> Read<Item> {
        let start = self.start()?;
        let sign = self.nots()?;
        let end = if sign > 0 { self.after(start, start.at + 3) } else { start };
        let first = self.start()?;
        // A sign before an aggregate doesn't start its place, but ends it, and that of the literal too.
        let signed_end = (sign > 0).then_some(end);
        let aggregate = |parser: &Parser<'a>, it: Ast| match is_head {
            true => Item::Aggregate(it),
            false => {
                let at = if sign == 0 { parser.since(first) } else { parser.place(first, end) };
                Item::Aggregate(literal(at, sign, it))
            }
        };
        if !is_head || sign == 0 {
            if self.sees("&")? {
                let it = self.theory_atom()?;
                return Ok(aggregate(self, it));
            }
            if self.sees_aggregate()? {
                let it = self.aggregate(first, signed_end, is_head, None)?;
                return Ok(aggregate(self, it));
            }
        }
        if self.sees_word(&["true", "false"])? {
            return Ok(Item::Literal(self.signed(start, sign)?));
        }
        let may_be_atom = self.may_be_atom()?;
        let left = self.term()?;
        let can_count = !is_head || sign == 0;
        if can_count && self.sees_aggregate()? {
            let it = self.aggregate(first, signed_end, is_head, Some((AT_MOST, left)))?;
            return Ok(aggregate(self, it));
        }
        let relation = self.comparison()?;
        if let Some(it) = relation {
            if can_count && self.sees_aggregate()? {
                let it = self.aggregate(first, signed_end, is_head, Some((it, left)))?;
                return Ok(aggregate(self, it));
            }
        }
        Ok(Item::Literal(self.from_term(start, sign, first, left, may_be_atom, relation)?))
    }

    /// What is before the `.`, which this takes too.
    fn body(&mut self) -> Read<Vec<Ast>> {
        let mut all = Vec::new();
        if self.takes(".")? {
            return Ok(all);
        }
        loop {
            let start = self.start()?;
            let mut has_condition = false;
            all.push(match self.item(false)? {
                Item::Literal(it) if self.sees(":")? => {
                    self.step()?;
                    has_condition = true;
                    let condition = self.condition()?;
                    conditional(self.since(start), it, condition)
                }
                Item::Literal(it) | Item::Aggregate(it) => it,
            });
            if self.takes(".")? {
                return Ok(all);
            }
            if !(self.takes(";")? || !has_condition && self.takes(",")?) {
                return self.unexpected();
            }
        }
    }

    /// `: body.`, or only the `.`.
    fn optional_body(&mut self) -> Read<Vec<Ast>> {
        if self.takes(":")? {
            return self.body();
        }
        self.expect(".")?;
        Ok(Vec::new())
    }

    fn head(&mut self) -> Read<Ast> {
        let start = self.start()?;
        let mut it = match self.item(true)? {
            Item::Aggregate(it) => return Ok(it),
            Item::Literal(it) => it,
        };
        let mut all = Vec::new();
        loop {
            let mut is_over = false;
            if self.takes(":")? {
                let condition = self.condition()?;
                all.push(self.conditioned(it, condition));
                is_over = !self.sees_any(&[";", "|"])?;
            } else if self.sees_any(&[",", ";", "|"])? {
                all.push(self.conditioned(it, Vec::new()));
            } else if all.is_empty() {
                return Ok(it);
            } else {
                all.push(self.conditioned(it, Vec::new()));
                is_over = true;
            }
            if is_over {
                return Ok(Ast::new(kinds::DISJUNCTION, vec![(LOCATION, Val::At(self.since(start))), (ELEMENTS, Val::Nodes(all))]));
            }
            self.step()?;
            it = self.literal()?;
        }
    }

    // Theories

    fn within<T>(&mut self, mode: Mode, f: impl FnOnce(&mut Parser<'a>) -> Read<T>) -> Read<T> {
        let before = std::mem::replace(&mut self.mode, mode);
        let out = f(self);
        self.mode = before;
        out
    }

    fn theory_atom(&mut self) -> Read<Ast> {
        self.expect("&")?;
        let start = self.start()?;
        let name = self.identifier()?;
        let term = self.arguments(start, &name, false, false)?;
        let at = self.since(start);
        let (mut elements, mut guard) = (Vec::new(), None);
        if self.takes("{")? {
            (elements, guard) = self.within(Mode::Theory, |it| it.theory_elements())?;
        }
        let values = vec![(LOCATION, Val::At(at)), (TERM, Val::Node(term)), (ELEMENTS, Val::Nodes(elements)), (GUARD, Val::Maybe(guard))];
        Ok(Ast::new(kinds::THEORY_ATOM, values))
    }

    fn theory_elements(&mut self) -> Read<(Vec<Ast>, Option<Ast>)> {
        let mut elements = Vec::new();
        while !(elements.is_empty() && self.sees("}")?) {
            let terms = if self.sees(":")? { Vec::new() } else { self.theory_terms()? };
            let mut condition = Vec::new();
            let mut is_last = false;
            if self.takes(":")? {
                (condition, is_last) = self.within(Mode::Normal, |it| {
                    let condition = it.condition()?;
                    Ok((condition, !it.takes(";")?))
                })?;
            } else if terms.is_empty() {
                return self.unexpected();
            } else {
                is_last = !self.takes(";")?;
            }
            elements.push(Ast::new(kinds::THEORY_ATOM_ELEMENT, vec![(TERMS, Val::Nodes(terms)), (CONDITION, Val::Nodes(condition))]));
            if is_last {
                break;
            }
        }
        self.expect("}")?;
        let Some(operator) = self.theory_operator()? else { return Ok((elements, None)) };
        let term = self.theory_term()?;
        Ok((elements, Some(Ast::new(kinds::THEORY_GUARD, vec![(OPERATOR_NAME, text(&operator)), (TERM, Val::Node(term))]))))
    }

    fn theory_operator(&mut self) -> Read<Option<String>> {
        let it = match self.peek()? {
            Token::Op(it) => it,
            Token::Not => "not".to_string(),
            _ => return Ok(None),
        };
        self.step()?;
        Ok(Some(it))
    }

    /// At least one, separated by commas.
    fn theory_terms(&mut self) -> Read<Vec<Ast>> {
        let mut all = vec![self.theory_term()?];
        while self.takes(",")? {
            all.push(self.theory_term()?);
        }
        Ok(all)
    }

    /// Terms with operators between them, or one term.
    fn theory_term(&mut self) -> Read<Ast> {
        let start = self.start()?;
        let all = self.deeper(|it| it.theory_parts())?;
        Ok(self.joined(start, all))
    }

    fn joined(&self, start: Pos, all: Vec<Ast>) -> Ast {
        if let [it] = &all[..] {
            if let (Some(Val::Strs(operators)), Some(term)) = (it.find(OPERATORS), it.child(TERM)) {
                if operators.is_empty() {
                    return term.clone();
                }
            }
        }
        Ast::new(kinds::THEORY_UNPARSED_TERM, vec![(LOCATION, Val::At(self.since(start))), (ELEMENTS, Val::Nodes(all))])
    }

    fn theory_parts(&mut self) -> Read<Vec<Ast>> {
        let mut all = Vec::new();
        loop {
            let mut operators = Vec::new();
            while let Some(it) = self.theory_operator()? {
                operators.push(fixed(&it));
            }
            if !all.is_empty() && operators.is_empty() {
                return Ok(all);
            }
            let term = self.theory_primary()?;
            all.push(Ast::new(kinds::THEORY_UNPARSED_TERM_ELEMENT, vec![(OPERATORS, Val::Strs(operators)), (TERM, Val::Node(term))]));
        }
    }

    fn theory_primary(&mut self) -> Read<Ast> {
        let (token, start) = self.look()?;
        let sequence = |parser: &Parser<'a>, kind: i32, all: Vec<Ast>| {
            let values = vec![(LOCATION, Val::At(parser.since(start))), (SEQUENCE_TYPE, number(kind)), (TERMS, Val::Nodes(all))];
            Ast::new(kinds::THEORY_SEQUENCE, values)
        };
        self.step()?;
        let symbol = match token {
            Token::Num(it) => symbols::number(it),
            Token::Str(it) => symbols::text(&it),
            Token::Word(it) if it == "inf" => symbols::INF,
            Token::Word(it) if it == "sup" => symbols::SUP,
            Token::Id(name) => {
                if !self.takes("(")? {
                    return Ok(symbolic(self.since(start), symbols::function(&name, &[], true)));
                }
                let all = if self.sees(")")? { Vec::new() } else { self.theory_terms()? };
                self.expect(")")?;
                let values = vec![(LOCATION, Val::At(self.since(start))), (NAME, text(&name)), (ARGUMENTS, Val::Nodes(all))];
                return Ok(Ast::new(kinds::THEORY_FUNCTION, values));
            }
            Token::Var(name) => {
                return Ok(Ast::new(kinds::VARIABLE, vec![(LOCATION, Val::At(self.since(start))), (NAME, text(&name))]));
            }
            Token::Mark(it @ ("{" | "[")) => {
                let (end, kind) = if it == "{" { ("}", 1) } else { ("]", 2) };
                let all = if self.sees(end)? { Vec::new() } else { self.theory_terms()? };
                self.expect(end)?;
                return Ok(sequence(self, kind, all));
            }
            Token::Mark("(") => {
                if self.takes(")")? {
                    return Ok(sequence(self, 0, Vec::new()));
                }
                let first = self.start()?;
                let parts = self.deeper(|it| it.theory_parts())?;
                if self.takes(")")? {
                    return Ok(self.joined(start, parts));
                }
                let mut all = vec![self.joined(first, parts)];
                self.expect(",")?;
                if !self.sees(")")? {
                    all.append(&mut self.theory_terms()?);
                }
                self.expect(")")?;
                return Ok(sequence(self, 0, all));
            }
            _ => {
                // It is the one that was taken.
                (self.pos, self.next) = (start, None);
                return self.unexpected();
            }
        };
        Ok(symbolic(self.since(start), symbol))
    }

    fn theory_definition(&mut self, start: Pos) -> Read<Ast> {
        let name = self.identifier()?;
        let (terms, atoms) = self.within(Mode::Definition, |it| it.definitions())?;
        self.expect(".")?;
        let values = vec![(LOCATION, Val::At(self.since(start))), (NAME, text(&name)), (TERMS, Val::Nodes(terms)), (ATOMS, Val::Nodes(atoms))];
        Ok(Ast::new(kinds::THEORY_DEFINITION, values))
    }

    fn definitions(&mut self) -> Read<(Vec<Ast>, Vec<Ast>)> {
        let (mut terms, mut atoms) = (Vec::new(), Vec::new());
        self.expect("{")?;
        while !(terms.is_empty() && atoms.is_empty() && self.sees("}")?) {
            let start = self.start()?;
            if self.sees("&")? { atoms.push(self.atom_definition(start)?) } else { terms.push(self.term_definition(start)?) }
            if !self.takes(";")? {
                break;
            }
        }
        self.expect("}")?;
        Ok((terms, atoms))
    }

    fn term_definition(&mut self, start: Pos) -> Read<Ast> {
        let name = self.identifier()?;
        self.expect("{")?;
        let mut all = Vec::new();
        while !(all.is_empty() && self.within(Mode::Theory, |it| it.sees("}"))?) {
            let (from, operator) = self.within(Mode::Theory, |it| Ok((it.start()?, it.theory_operator()?)))?;
            let Some(operator) = operator else { return self.unexpected() };
            self.expect(":")?;
            let priority = self.integer()?;
            self.expect(",")?;
            let kind = match self.identifier()?.as_str() {
                "unary" => 0,
                "binary" => {
                    self.expect(",")?;
                    match self.identifier()?.as_str() {
                        "left" => 1,
                        "right" => 2,
                        _ => return self.unexpected(),
                    }
                }
                _ => return self.unexpected(),
            };
            let values = vec![
                (LOCATION, Val::At(self.since(from))),
                (NAME, text(&operator)),
                (PRIORITY, number(priority)),
                (OPERATOR_TYPE, number(kind)),
            ];
            all.push(Ast::new(kinds::THEORY_OPERATOR_DEFINITION, values));
            if !self.takes(";")? {
                break;
            }
        }
        self.expect("}")?;
        let values = vec![(LOCATION, Val::At(self.since(start))), (NAME, text(&name)), (OPERATORS, Val::Nodes(all))];
        Ok(Ast::new(kinds::THEORY_TERM_DEFINITION, values))
    }

    fn atom_definition(&mut self, start: Pos) -> Read<Ast> {
        self.expect("&")?;
        let name = self.identifier()?;
        self.expect("/")?;
        let arity = self.integer()?;
        self.expect(":")?;
        let term = self.identifier()?;
        self.expect(",")?;
        let mut guard = None;
        if self.takes("{")? {
            let operators = self.within(Mode::Theory, |it| {
                let mut all = Vec::new();
                while let Some(operator) = it.theory_operator()? {
                    all.push(fixed(&operator));
                    if !it.takes(",")? {
                        break;
                    }
                }
                Ok(all)
            })?;
            self.expect("}")?;
            self.expect(",")?;
            let term = self.identifier()?;
            self.expect(",")?;
            guard = Some(Ast::new(kinds::THEORY_GUARD_DEFINITION, vec![(OPERATORS, Val::Strs(operators)), (TERM, text(&term))]));
        }
        let kind = match self.identifier()?.as_str() {
            "head" => 0,
            "body" => 1,
            "any" => 2,
            "directive" => 3,
            _ => return self.unexpected(),
        };
        let values = vec![
            (LOCATION, Val::At(self.since(start))),
            (ATOM_TYPE, number(kind)),
            (NAME, text(&name)),
            (ARITY, number(arity)),
            (TERM, text(&term)),
            (GUARD, Val::Maybe(guard)),
        ];
        Ok(Ast::new(kinds::THEORY_ATOM_DEFINITION, values))
    }

    // Statements

    /// Whether `p/2.` or `-p/2.` comes, without a comment in it.
    fn sees_signature(&self) -> bool {
        let blank = |mut at: usize| {
            while matches!(self.byte(at), b' ' | b'\t' | b'\r' | b'\n') {
                at += 1;
            }
            at
        };
        let mut at = blank(self.pos.at);
        if self.byte(at) == b'-' {
            at = blank(at + 1);
        }
        let mut first = at;
        while matches!(self.byte(first), b'_' | b'\'') {
            first += 1;
        }
        if !self.byte(first).is_ascii_lowercase() {
            return false;
        }
        at = blank(self.word_end(at));
        if self.byte(at) != b'/' {
            return false;
        }
        at = blank(at + 1);
        let digits = at;
        while self.byte(at).is_ascii_alphanumeric() {
            at += 1;
        }
        self.byte(digits).is_ascii_digit() && self.byte(blank(at)) == b'.'
    }

    /// `p/2.` for `#show` and the like.
    fn signature(&mut self, start: Pos, kind: i32) -> Read<Ast> {
        let is_negative = self.takes("-")?;
        let name = self.identifier()?;
        self.expect("/")?;
        let arity = self.integer()?;
        self.expect(".")?;
        Ok(self.signature_node(start, kind, &name, arity, !is_negative))
    }

    fn signature_node(&self, start: Pos, kind: i32, name: &str, arity: i32, is_positive: bool) -> Ast {
        let at = (LOCATION, Val::At(self.since(start)));
        Ast::new(kind, vec![at, (NAME, text(name)), (ARITY, number(arity)), (POSITIVE, number(is_positive as i32))])
    }

    /// A weight, a priority and the rest of a tuple.
    fn cost(&mut self) -> Read<(Ast, Ast, Vec<Ast>, Location)> {
        let start = self.start()?;
        let weight = self.term()?;
        let priority = if self.takes("@")? { self.term()? } else { symbolic(self.since(start), symbols::number(0)) };
        let at = self.since(start);
        let more = if self.takes(",")? { self.terms(false)? } else { Vec::new() };
        Ok((weight, priority, more, at))
    }

    fn cost_node(&self, start: Pos, weight: Ast, priority: Ast, more: Vec<Ast>, body: Vec<Ast>) -> Ast {
        let at = (LOCATION, Val::At(self.since(start)));
        let values = vec![at, (WEIGHT, Val::Node(weight)), (PRIORITY, Val::Node(priority)), (TERMS, Val::Nodes(more)), (BODY, Val::Nodes(body))];
        Ast::new(kinds::MINIMIZE, values)
    }

    fn optimize(&mut self, is_gain: bool) -> Read {
        self.expect("{")?;
        if !self.sees("}")? {
            // An element's place starts with the first one.
            let start = self.start()?;
            loop {
                let (mut weight, priority, more, at) = self.cost()?;
                if is_gain {
                    weight = unary(at, 0, weight);
                }
                let body = if self.takes(":")? && !self.sees_any(&[";", "}"])? { self.literals()? } else { Vec::new() };
                let it = self.cost_node(start, weight, priority, more, body);
                self.out.emit(it)?;
                if !self.takes(";")? {
                    break;
                }
            }
        }
        self.expect("}")?;
        self.expect(".")
    }

    fn rule(&mut self, start: Pos, head: Ast, body: Vec<Ast>) -> Read {
        let at = (LOCATION, Val::At(self.since(start)));
        self.out.emit(Ast::new(kinds::RULE, vec![at, (HEAD, Val::Node(head)), (BODY, Val::Nodes(body))]))
    }

    /// `[` after a statement's `.`, for which comments have to wait.
    fn sees_bracket(&mut self) -> Read<bool> {
        self.stored = Some(Vec::new());
        self.sees("[")
    }

    /// Gives out a statement and the comments that were read with it.
    fn finish(&mut self, has_bracket: bool, it: Ast) -> Read {
        if has_bracket {
            return self.out.emit(it);
        }
        self.out.emit(it)?;
        self.flush()
    }

    fn statement(&mut self) -> Read {
        let (token, start) = self.look()?;
        match token {
            Token::Mark(".") => {
                let place = self.place(start, self.after(start, start.at + 1)).text();
                self.step()?;
                self.out.mistake(&place, "syntax error, unexpected .");
                Ok(())
            }
            Token::Mark(":-") => {
                self.step()?;
                let body = self.body()?;
                let head = boolean(self.since(start), false);
                self.rule(start, head, body)
            }
            Token::Mark(":~") => {
                self.step()?;
                let body = self.body()?;
                self.expect("[")?;
                let (weight, priority, more, _) = self.cost()?;
                self.expect("]")?;
                let it = self.cost_node(start, weight, priority, more, body);
                self.out.emit(it)
            }
            Token::Word(it) if !matches!(it.as_str(), "true" | "false" | "sum" | "sum+" | "count" | "min" | "max" | "inf" | "sup") => {
                self.step()?;
                self.directive(start, &it)
            }
            _ => {
                let head = self.head()?;
                let body = if self.takes(":-")? {
                    self.body()?
                } else {
                    self.expect(".")?;
                    Vec::new()
                };
                self.rule(start, head, body)
            }
        }
    }

    fn directive(&mut self, start: Pos, directive: &str) -> Read {
        let at = |parser: &Parser<'a>| (LOCATION, Val::At(parser.since(start)));
        match directive {
            "minimize" | "minimise" => self.optimize(false),
            "maximize" | "maximise" => self.optimize(true),
            "show" => {
                if self.sees_signature() {
                    let it = self.signature(start, kinds::SHOW_SIGNATURE)?;
                    return self.out.emit(it);
                }
                if self.takes(".")? {
                    let it = self.signature_node(start, kinds::SHOW_SIGNATURE, "", 0, true);
                    return self.out.emit(it);
                }
                let term = self.term()?;
                let body = self.optional_body()?;
                let it = Ast::new(kinds::SHOW_TERM, vec![at(self), (TERM, Val::Node(term)), (BODY, Val::Nodes(body))]);
                self.out.emit(it)
            }
            "defined" => {
                let it = self.signature(start, kinds::DEFINED)?;
                self.out.emit(it)
            }
            "project" => {
                if self.sees_signature() {
                    let it = self.signature(start, kinds::PROJECT_SIGNATURE)?;
                    return self.out.emit(it);
                }
                let atom = self.atom()?;
                let body = self.optional_body()?;
                let it = Ast::new(kinds::PROJECT_ATOM, vec![at(self), (ATOM, Val::Node(atom)), (BODY, Val::Nodes(body))]);
                self.out.emit(it)
            }
            "edge" => {
                self.expect("(")?;
                let mut pairs = Vec::new();
                loop {
                    let from = self.term()?;
                    self.expect(",")?;
                    pairs.push((from, self.term()?));
                    if !self.takes(";")? {
                        break;
                    }
                }
                self.expect(")")?;
                let body = self.optional_body()?;
                for (from, to) in pairs {
                    let values = vec![at(self), (NODE_U, Val::Node(from)), (NODE_V, Val::Node(to)), (BODY, Val::Nodes(body.clone()))];
                    self.out.emit(Ast::new(kinds::EDGE, values))?;
                }
                Ok(())
            }
            "heuristic" => {
                let atom = self.atom()?;
                let body = self.optional_body()?;
                self.expect("[")?;
                let bias = self.term()?;
                let priority = if self.takes("@")? { Some(self.term()?) } else { None };
                self.expect(",")?;
                let modifier = self.term()?;
                self.expect("]")?;
                let priority = priority.unwrap_or_else(|| symbolic(self.since(start), symbols::number(0)));
                let values = vec![
                    at(self),
                    (ATOM, Val::Node(atom)),
                    (BODY, Val::Nodes(body)),
                    (BIAS, Val::Node(bias)),
                    (PRIORITY, Val::Node(priority)),
                    (MODIFIER, Val::Node(modifier)),
                ];
                self.out.emit(Ast::new(kinds::HEURISTIC, values))
            }
            "const" => {
                let name = self.identifier()?;
                self.expect("=")?;
                let value = self.operation(0, true)?;
                self.expect(".")?;
                let (mut is_default, has_bracket) = (true, self.sees_bracket()?);
                if has_bracket {
                    self.step()?;
                    is_default = match self.peek()? {
                        Token::Id(it) if it == "default" => true,
                        Token::Id(it) if it == "override" => false,
                        _ => return self.unexpected(),
                    };
                    self.step()?;
                    self.expect("]")?;
                    self.flush()?;
                }
                let values = vec![at(self), (NAME, text(&name)), (VALUE, Val::Node(value)), (IS_DEFAULT, number(is_default as i32))];
                self.finish(has_bracket, Ast::new(kinds::DEFINITION, values))
            }
            "external" => {
                let atom = self.atom()?;
                let body = self.optional_body()?;
                let has_bracket = self.sees_bracket()?;
                let value = if has_bracket {
                    self.step()?;
                    let it = self.term()?;
                    self.expect("]")?;
                    self.flush()?;
                    it
                } else {
                    symbolic(self.since(start), symbols::function("false", &[], true))
                };
                let values = vec![at(self), (ATOM, Val::Node(atom)), (BODY, Val::Nodes(body)), (EXTERNAL_TYPE, Val::Node(value))];
                self.finish(has_bracket, Ast::new(kinds::EXTERNAL, values))
            }
            "program" => {
                let name = self.identifier()?;
                let mut all = Vec::new();
                if self.takes("(")? {
                    while !(all.is_empty() && self.sees(")")?) {
                        let from = self.start()?;
                        let name = self.identifier()?;
                        all.push(Ast::new(kinds::ID, vec![(LOCATION, Val::At(self.since(from))), (NAME, text(&name))]));
                        if !self.takes(",")? {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                self.expect(".")?;
                let at = self.since(start);
                let it = self.part_node(at, &(name, all));
                self.out.emit(it)
            }
            "script" => {
                self.expect("(")?;
                let name = self.identifier()?;
                self.expect(")")?;
                let mut from = self.pos;
                while matches!(self.byte(from.at), b' ' | b'\t' | b'\r') {
                    from = self.after(from, from.at + 1);
                }
                let mut end = from.at;
                while end < self.bytes.len() && !self.bytes[end..].starts_with(b"#end") {
                    end += 1;
                }
                if end >= self.bytes.len() {
                    let end = self.after(from, end);
                    let place = self.place(from, end).text();
                    self.out.mistake(&place, "lexer error, unexpected <EOF>");
                    self.pos = end;
                    return Err(Stop::Mistake);
                }
                let mut trimmed = end;
                while trimmed > from.at && matches!(self.byte(trimmed - 1), b' ' | b'\t' | b'\r') {
                    trimmed -= 1;
                }
                let code = self.cut(from.at, trimmed);
                self.pos = self.after(from, end + 4);
                (self.last, self.next) = (self.pos, None);
                self.expect(".")?;
                self.out.emit(Ast::new(kinds::SCRIPT, vec![at(self), (NAME, text(&name)), (CODE, text(&code))]))
            }
            "theory" => {
                let it = self.theory_definition(start)?;
                self.out.emit(it)
            }
            "include" => {
                let (name, is_builtin) = if self.takes("<")? {
                    let name = self.identifier()?;
                    self.expect(">")?;
                    (name, true)
                } else {
                    match self.peek()? {
                        Token::Str(it) => {
                            self.step()?;
                            (it, false)
                        }
                        _ => return self.unexpected(),
                    }
                };
                self.expect(".")?;
                self.include(start, &name, is_builtin)
            }
            _ => {
                (self.pos, self.next) = (start, None);
                self.unexpected()
            }
        }
    }

    fn part_node(&self, at: Location, (name, parameters): &(String, Vec<Ast>)) -> Ast {
        let values = vec![(LOCATION, Val::At(at)), (NAME, text(name)), (PARAMETERS, Val::Nodes(parameters.clone()))];
        Ast::new(kinds::PROGRAM, values)
    }

    /// Says which part this text starts in.
    fn start_part(&mut self) -> Read {
        let start = Pos { at: 0, line: 1, column: 1 };
        let it = self.part_node(self.place(start, start), &self.part);
        self.out.emit(it)
    }

    fn include(&mut self, start: Pos, name: &str, is_builtin: bool) -> Read {
        let place = self.since(start).text();
        if is_builtin {
            if name != "incmode" {
                self.out.mistake(&place, &format!("file could not be opened:\n  <{name}>"));
            } else if std::mem::replace(&mut self.out.is_incremental, true) {
                self.out.log.say(3, &format!("{place}: warning: already included file:\n  <incmode>\n"));
            }
            return Ok(());
        }
        let Some((path, source)) = open(self.out, &place, name, Some(self.file)) else { return Ok(()) };
        Parser::new(self.out, &path, &source, self.part.clone()).statements()?;
        // As in clingo, what follows is in the part that this text started in, whatever `#program` came since.
        self.start_part()
    }

    fn run(&mut self) -> Read {
        self.start_part()?;
        self.statements()
    }

    fn statements(&mut self) -> Read {
        while self.peek()? != Token::End {
            let result = self.statement();
            self.mode = Mode::Normal;
            self.depth = 0;
            self.flush()?;
            if let Err(Stop::Known) = result {
                return result;
            }
            // Clingo goes on after the next `.`.
            while result.is_err() && self.peek()? != Token::End {
                if self.step()? == Token::Mark(".") {
                    break;
                }
            }
        }
        Ok(())
    }
}

/// The path and the text of a file that wasn't read yet. What is wrong is reported.
fn open(out: &mut Output, place: &str, file: &str, from: Option<&str>) -> Option<(String, String)> {
    let path = if file == "-" { Some(PathBuf::from("-")) } else { Loader::find(file, from) };
    let Some(path) = path else {
        out.mistake(place, &format!("file could not be opened:\n  {file}"));
        return None;
    };
    let whole = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
    if out.seen.contains(&whole) {
        out.log.say(3, &format!("{place}: warning: already included file:\n  {file}\n"));
        return None;
    }
    out.seen.push(whole);
    let mut source = String::new();
    let result = if file == "-" {
        std::io::Read::read_to_string(&mut std::io::stdin(), &mut source).map(|_| ())
    } else {
        std::fs::read_to_string(&path).map(|it| source = it)
    };
    if result.is_err() {
        out.mistake(place, &format!("file could not be opened:\n  {file}"));
        return None;
    }
    Some((if file == "-" { "-".to_string() } else { path.to_string_lossy().to_string() }, source))
}

fn finish(result: Read, out: &Output) -> Done {
    match result {
        Err(Stop::Known) => Err(known()),
        _ if out.has_error => fail("syntax error"),
        _ => Ok(()),
    }
}

fn base() -> (String, Vec<Ast>) {
    ("base".to_string(), Vec::new())
}

fn output(f: u64, data: u64, logger: u64, logger_data: u64, limit: u32) -> Output {
    Output { f, data, log: Logger::new(logger, logger_data, limit), has_error: false, seen: Vec::new(), is_incremental: false }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_parse_string(source: *const u8, f: u64, data: u64, _control: *mut Ctl, logger: u64, logger_data: u64, limit: u32) -> bool {
    crate::control::take_folders();
    let mut out = output(f, data, logger, logger_data, limit);
    let source = unsafe { string(source) };
    let result = Parser::new(&mut out, "<string>", &source, base()).run();
    done(finish(result, &out))
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_ast_parse_files(files: *const *const u8, size: usize, f: u64, data: u64, _control: *mut Ctl, logger: u64, logger_data: u64, limit: u32) -> bool {
    crate::control::take_folders();
    let mut out = output(f, data, logger, logger_data, limit);
    let mut files: Vec<String> = unsafe { slice(files, size).iter().map(|it| string(*it)).collect() };
    if files.is_empty() {
        files.push("-".to_string());
    }
    let mut result = Ok(());
    let mut texts = Vec::new();
    for it in files.iter() {
        texts.extend(open(&mut out, "<cmd>", it, None));
    }
    // Clingo has them on a stack.
    for (path, source) in texts.iter().rev() {
        result = Parser::new(&mut out, path, source, base()).run();
        if result.is_err() {
            break;
        }
    }
    done(finish(result, &out))
}

// A program builder is the control that it adds to.

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_init(it: *mut Ctl, out: *mut *mut Ctl) -> bool {
    unsafe { *out = it };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_begin(it: *mut Ctl) -> bool {
    unsafe { ctl(it).part = ("base".to_string(), Vec::new()) };
    true
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_end(it: *mut Ctl) -> bool {
    done(unsafe { ctl(it) }.after_reading())
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn clingo_program_builder_add(it: *mut Ctl, node: *mut Node) -> bool {
    done(unsafe { ctl(it).add_tree(&Ast::shared(node)) })
}
