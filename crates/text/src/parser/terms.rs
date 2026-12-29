//! Reads terms and literals.

use crate::{Op, Rel};
use crate::lexer::{Loc, unquoted};
use crate::tree::*;
use super::{Parser, Pos, Read, Sink};

/// An operator, and how tightly it binds. All but `**` group to the left. An interval has none.
pub(super) fn binary(mark: &str) -> Option<(Option<Op>, u8)> {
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
pub(super) fn is_atom(term: &Expr) -> bool {
    match &term.kind {
        ExprKind::Sym(_) | ExprKind::Fun(_, _) => true,
        ExprKind::Pool(all) => all.iter().all(is_atom),
        ExprKind::Unary(Sign::Minus, it) => !matches!(it.kind, ExprKind::Unary(_, _)) && is_atom(it),
        _ => false,
    }
}

pub(super) fn pool(at: Loc, mut all: Vec<Expr>) -> Expr {
    if all.len() == 1 { all.remove(0) } else { Expr { at, kind: ExprKind::Pool(all) } }
}

impl<'a, S: Sink> Parser<'a, S> {
    // Terms

    pub(super) fn term(&mut self) -> Read<Expr> {
        self.operation(0, false)
    }

    /// `is_constant` for the value of a `#const`, which has no variables, pools or intervals.
    pub(super) fn operation(&mut self, least: u8, is_constant: bool) -> Read<Expr> {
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
    pub(super) fn terms(&mut self, is_constant: bool) -> Read<Vec<Expr>> {
        let mut all = vec![self.operation(0, is_constant)?];
        while self.takes(",") {
            all.push(self.operation(0, is_constant)?);
        }
        Ok(all)
    }

    /// `(a,b;c)` after a name: one term for each part.
    pub(super) fn arguments(&mut self, start: Pos, is_constant: bool, make: impl Fn(Vec<Expr>) -> ExprKind) -> Read<Expr> {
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

    pub(super) fn relation(&mut self) -> Option<Rel> {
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
    pub(super) fn atom(&mut self) -> Read<Atom> {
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
    pub(super) fn from_term(&mut self, start: Pos, nots: u8, first: Pos, left: Expr, mut relation: Option<Rel>) -> Read<Lit> {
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

    pub(super) fn nots(&mut self) -> u8 {
        let mut nots = 0;
        while nots < 2 && self.takes("not") {
            nots += 1;
        }
        nots
    }

    pub(super) fn literal(&mut self) -> Read<Lit> {
        let start = self.start();
        let nots = self.nots();
        self.signed(start, nots)
    }

    pub(super) fn signed(&mut self, start: Pos, nots: u8) -> Read<Lit> {
        if self.sees_any(&["#true", "#false"]) {
            let is_true = self.step().name == "#true";
            return Ok(Lit { at: self.since(start), nots: 0, test: Test::Bool(is_true != (nots == 1)) });
        }
        let first = self.start();
        let left = self.term()?;
        self.from_term(start, nots, first, left, None)
    }

    /// At least one literal.
    pub(super) fn literals(&mut self) -> Read<Vec<Lit>> {
        let mut all = vec![self.literal()?];
        while self.takes(",") {
            all.push(self.literal()?);
        }
        Ok(all)
    }

    /// The literals after a `:`, which may be none.
    pub(super) fn condition(&mut self) -> Read<Vec<Lit>> {
        if self.sees_any(&[";", "}", ".", ":-", "|"]) { Ok(Vec::new()) } else { self.literals() }
    }

    pub(super) fn optional_condition(&mut self) -> Read<Vec<Lit>> {
        if self.takes(":") { self.condition() } else { Ok(Vec::new()) }
    }

    /// With a condition or without one, and with the literal's place.
    pub(super) fn conditional(&mut self) -> Read<Conditional> {
        let literal = self.literal()?;
        let condition = self.optional_condition()?;
        Ok(Conditional { at: literal.at, literal, condition })
    }
}
