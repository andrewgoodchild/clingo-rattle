//! Reads theory atoms, and the definitions of theories.

use crate::lexer::{Mode, unquoted};
use crate::theory::Kind;
use crate::tree::*;
use super::{Parser, Pos, Read, Sink};

impl<'a, S: Sink> Parser<'a, S> {
    // Theories

    pub(super) fn theory_atom(&mut self) -> Read<TheoryAtom> {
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
    pub(super) fn theory_term(&mut self) -> Read<TheoryTerm> {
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

    pub(super) fn definitions(&mut self) -> Read<(Vec<TermDef>, Vec<AtomDef>)> {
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
}
