//! Reads statements, and gives them and the comments between them away.

use crate::lexer::{Mode, unquoted};
use crate::tree::*;
use super::{Parser, Pos, Read, Sink, Stop};

impl<'a, S: Sink> Parser<'a, S> {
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
    pub(super) fn arity(&mut self, is_negative: bool, name: String) -> Read<Signature> {
        self.expect("/")?;
        let arity = self.number()?;
        self.expect(".")?;
        Ok(Signature { is_negative, name, arity })
    }

    /// `p/2.` for `#show` and the like.
    pub(super) fn signature(&mut self) -> Read<Signature> {
        let is_negative = self.takes("-");
        let name = self.name()?;
        self.arity(is_negative, name)
    }

    pub(super) fn cost(&mut self) -> Read<Cost> {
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

    pub(super) fn statement(&mut self) -> Read {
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

    pub(super) fn statements(&mut self) -> Read {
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
