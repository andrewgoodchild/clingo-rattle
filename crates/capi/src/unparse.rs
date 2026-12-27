//! Trees as text, word for word as clingo writes them.

use crate::ast::{Ast, Val};
use crate::attributes::*;
use crate::{kinds, symbols};

const COMPARISONS: [&str; 6] = [">", "<", "<=", ">=", "!=", "="];
const BINARY: [&str; 9] = ["^", "?", "&", "+", "-", "*", "/", "\\", "**"];
const FUNCTIONS: [&str; 5] = ["#count", "#sum", "#sum+", "#min", "#max"];
const SIGNS: [&str; 3] = ["", "not ", "not not "];
const ATOM_TYPES: [&str; 4] = ["head", "body", "any", "directive"];
const OPERATOR_TYPES: [&str; 3] = ["unary", "binary, left", "binary, right"];

fn word(all: &[&'static str], at: i32) -> &'static str {
    all.get(at as usize).copied().unwrap_or("")
}

struct Text {
    out: String,
    /// Keeps `f()` apart from `f` in theory terms, where clingo's own texts don't.
    is_exact: bool,
}

impl Ast {
    pub fn shown(&self) -> String {
        self.written(false)
    }

    /// The text that means the same once it is parsed.
    pub fn exact(&self) -> String {
        self.written(true)
    }

    fn written(&self, is_exact: bool) -> String {
        let mut text = Text { out: String::new(), is_exact };
        text.node(self);
        text.out
    }
}

impl Text {
    fn add(&mut self, text: &str) {
        self.out.push_str(text);
    }

    fn value(&mut self, it: &Ast, attribute: i32) {
        match it.find(attribute) {
            Some(Val::Num(it)) => self.add(&it.to_string()),
            Some(Val::Sym(it)) => symbols::show(*it, &mut self.out),
            Some(Val::Str(it)) => self.add(it),
            Some(Val::Node(it)) | Some(Val::Maybe(Some(it))) => self.node(it),
            Some(Val::Nodes(all)) => self.join(all, ","),
            Some(Val::Strs(all)) => self.add(&all.join(",")),
            _ => {}
        }
    }

    fn join(&mut self, all: &[Ast], between: &str) {
        for i in 0..all.len() {
            if i > 0 {
                self.add(between);
            }
            self.node(&all[i]);
        }
    }

    /// Nothing if the list is empty.
    fn list(&mut self, all: &[Ast], before: &str, between: &str, after: &str) {
        if !all.is_empty() {
            self.add(before);
            self.join(all, between);
            self.add(after);
        }
    }

    fn body(&mut self, it: &Ast, before: &str) {
        self.list(it.nodes(BODY), before, "; ", "");
        self.add(".");
    }

    fn set(&mut self, it: &Ast, name: &str) {
        if let Some(it) = it.child(LEFT_GUARD) {
            self.value(it, TERM);
            self.add(" ");
            self.add(word(&COMPARISONS, it.number(COMPARISON)));
            self.add(" ");
        }
        self.add(name);
        self.add(if name.is_empty() { "{" } else { " {" });
        self.list(it.nodes(ELEMENTS), " ", "; ", "");
        self.add(" }");
        if let Some(it) = it.child(RIGHT_GUARD) {
            self.node(it);
        }
    }

    fn signature(&mut self, it: &Ast) {
        self.add(if it.number(POSITIVE) != 0 { "" } else { "-" });
        self.value(it, NAME);
        self.add("/");
        self.value(it, ARITY);
        self.add(".");
    }

    fn pool(&mut self, all: &[Ast]) {
        match all {
            // Clingo has this for a pool of nothing, and goes on.
            [] => return self.add("(1/0)()"),
            [it] => return self.node(it),
            _ => {}
        }
        let key = |it: &Ast| if it.kind() == kinds::FUNCTION { Some((it.string(NAME), it.number(EXTERNAL) != 0)) } else { None };
        let first = key(&all[0]);
        let Some((name, is_external)) = first.filter(|_| all.iter().all(|it| key(it) == first)) else {
            return self.list(all, "(", ";", ")");
        };
        self.add(if is_external { "@" } else { "" });
        self.add(name);
        self.add("(");
        for i in 0..all.len() {
            let args = all[i].nodes(ARGUMENTS);
            self.add(if i > 0 { ";" } else { "" });
            self.join(args, ",");
            self.add(if name.is_empty() && args.len() == 1 { "," } else { "" });
        }
        self.add(")");
    }

    fn node(&mut self, it: &Ast) {
        match it.kind() {
            kinds::ID | kinds::VARIABLE => self.value(it, NAME),
            kinds::SYMBOLIC_TERM | kinds::SYMBOLIC_ATOM => self.value(it, SYMBOL),
            kinds::UNARY_OPERATION => {
                let operator = it.number(OPERATOR_TYPE);
                self.add(word(&["-", "~", "|"], operator));
                self.value(it, ARGUMENT);
                self.add(if operator == 2 { "|" } else { "" });
            }
            kinds::BINARY_OPERATION | kinds::INTERVAL => {
                self.add("(");
                self.value(it, LEFT);
                self.add(if it.kind() == kinds::INTERVAL { ".." } else { word(&BINARY, it.number(OPERATOR_TYPE)) });
                self.value(it, RIGHT);
                self.add(")");
            }
            kinds::FUNCTION => {
                let (name, args) = (it.string(NAME), it.nodes(ARGUMENTS));
                self.add(if it.number(EXTERNAL) != 0 { "@" } else { "" });
                self.add(name);
                if name.is_empty() && args.is_empty() {
                    return self.add("()");
                }
                self.list(args, "(", ",", if name.is_empty() && args.len() == 1 { ",)" } else { ")" });
            }
            kinds::POOL => self.pool(it.nodes(ARGUMENTS)),
            kinds::LITERAL => {
                self.add(word(&SIGNS, it.number(SIGN)));
                self.value(it, ATOM);
            }
            kinds::BOOLEAN_CONSTANT => self.add(if it.number(VALUE) != 0 { "#true" } else { "#false" }),
            kinds::COMPARISON => {
                self.value(it, TERM);
                self.list(it.nodes(GUARDS), "", "", "");
            }
            kinds::GUARD => {
                self.add(" ");
                self.add(word(&COMPARISONS, it.number(COMPARISON)));
                self.add(" ");
                self.value(it, TERM);
            }
            kinds::CONDITIONAL_LITERAL => {
                self.value(it, LITERAL);
                self.list(it.nodes(CONDITION), ": ", ", ", "");
            }
            kinds::AGGREGATE => self.set(it, ""),
            kinds::BODY_AGGREGATE | kinds::HEAD_AGGREGATE => self.set(it, word(&FUNCTIONS, it.number(FUNCTION))),
            kinds::BODY_AGGREGATE_ELEMENT | kinds::THEORY_ATOM_ELEMENT => {
                self.value(it, TERMS);
                self.list(it.nodes(CONDITION), ": ", ", ", "");
            }
            kinds::HEAD_AGGREGATE_ELEMENT => {
                self.value(it, TERMS);
                self.add(": ");
                self.value(it, CONDITION);
            }
            kinds::DISJUNCTION => self.join(it.nodes(ELEMENTS), "; "),
            kinds::THEORY_SEQUENCE => {
                let kind = it.number(SEQUENCE_TYPE);
                self.add(word(&["(", "{", "["], kind));
                self.value(it, TERMS);
                self.add(if kind == 0 && it.nodes(TERMS).len() == 1 { "," } else { "" });
                self.add(word(&[")", "}", "]"], kind));
            }
            kinds::THEORY_FUNCTION => {
                self.value(it, NAME);
                let all = it.nodes(ARGUMENTS);
                self.list(all, "(", ",", ")");
                self.add(if all.is_empty() && self.is_exact { "()" } else { "" });
            }
            kinds::THEORY_UNPARSED_TERM_ELEMENT => {
                if let Some(Val::Strs(all)) = it.find(OPERATORS) {
                    all.iter().for_each(|it| self.add(&format!("{it} ")));
                }
                self.value(it, TERM);
            }
            kinds::THEORY_UNPARSED_TERM => {
                let all = it.nodes(ELEMENTS);
                let has_operators = |it: &Ast| matches!(it.find(OPERATORS), Some(Val::Strs(it)) if !it.is_empty());
                let is_group = all.len() != 1 || has_operators(&all[0]);
                self.add(if is_group { "(" } else { "" });
                self.join(all, " ");
                self.add(if is_group { ")" } else { "" });
            }
            kinds::THEORY_GUARD => {
                self.value(it, OPERATOR_NAME);
                self.add(" ");
                self.value(it, TERM);
            }
            kinds::THEORY_ATOM => {
                self.add("&");
                self.value(it, TERM);
                self.add(" {");
                self.list(it.nodes(ELEMENTS), " ", "; ", "");
                self.add(" }");
                if let Some(it) = it.child(GUARD) {
                    self.add(" ");
                    self.node(it);
                }
            }
            kinds::THEORY_OPERATOR_DEFINITION => {
                self.value(it, NAME);
                self.add(" : ");
                self.value(it, PRIORITY);
                self.add(", ");
                self.add(word(&OPERATOR_TYPES, it.number(OPERATOR_TYPE)));
            }
            kinds::THEORY_TERM_DEFINITION => self.term_definition(it, "  ", ""),
            kinds::THEORY_GUARD_DEFINITION => {
                self.add("{");
                if let Some(Val::Strs(all)) = it.find(OPERATORS) {
                    self.add(if all.is_empty() { "" } else { " " });
                    self.add(&all.join(", "));
                }
                self.add(" }, ");
                self.value(it, TERM);
            }
            kinds::THEORY_ATOM_DEFINITION => {
                self.add("&");
                self.value(it, NAME);
                self.add("/");
                self.value(it, ARITY);
                self.add(": ");
                self.value(it, TERM);
                if let Some(it) = it.child(GUARD) {
                    self.add(", ");
                    self.node(it);
                }
                self.add(", ");
                self.add(word(&ATOM_TYPES, it.number(ATOM_TYPE)));
            }
            kinds::THEORY_DEFINITION => {
                self.add("#theory ");
                self.value(it, NAME);
                self.add(" {\n");
                let mut count = 0;
                for it in it.nodes(TERMS).iter().chain(it.nodes(ATOMS)) {
                    self.add(if count > 0 { ";\n  " } else { "  " });
                    count += 1;
                    if it.kind() == kinds::THEORY_TERM_DEFINITION {
                        self.term_definition(it, "    ", "  ");
                    } else {
                        self.node(it);
                    }
                }
                self.add(if count > 0 { "\n}." } else { "}." });
            }
            kinds::RULE => {
                self.value(it, HEAD);
                self.body(it, " :- ");
            }
            kinds::DEFINITION => {
                self.add("#const ");
                self.value(it, NAME);
                self.add(" = ");
                self.value(it, VALUE);
                self.add(if it.number(IS_DEFAULT) != 0 { "." } else { ". [override]" });
            }
            kinds::SHOW_SIGNATURE => {
                self.add("#show");
                if it.string(NAME).is_empty() {
                    return self.add(".");
                }
                self.add(" ");
                self.signature(it);
            }
            kinds::DEFINED => {
                self.add("#defined ");
                self.signature(it);
            }
            kinds::PROJECT_SIGNATURE => {
                self.add("#project ");
                self.signature(it);
            }
            kinds::SHOW_TERM => {
                self.add("#show ");
                self.value(it, TERM);
                self.body(it, " : ");
            }
            kinds::MINIMIZE => {
                self.add(":~ ");
                self.body(it, "");
                self.add(" [");
                self.value(it, WEIGHT);
                self.add("@");
                self.value(it, PRIORITY);
                self.list(it.nodes(TERMS), ",", ",", "");
                self.add("]");
            }
            kinds::SCRIPT => {
                self.add("#script (");
                self.value(it, NAME);
                self.add(")");
                self.value(it, CODE);
                self.add("#end.");
            }
            kinds::PROGRAM => {
                self.add("#program ");
                self.value(it, NAME);
                self.list(it.nodes(PARAMETERS), "(", ", ", ")");
                self.add(".");
            }
            kinds::EXTERNAL => {
                self.add("#external ");
                self.value(it, ATOM);
                self.body(it, " : ");
                self.add(" [");
                self.value(it, EXTERNAL_TYPE);
                self.add("]");
            }
            kinds::EDGE => {
                self.add("#edge (");
                self.value(it, NODE_U);
                self.add(",");
                self.value(it, NODE_V);
                self.add(")");
                self.body(it, " : ");
            }
            kinds::HEURISTIC => {
                self.add("#heuristic ");
                self.value(it, ATOM);
                self.body(it, " : ");
                self.add(" [");
                self.value(it, BIAS);
                self.add("@");
                self.value(it, PRIORITY);
                self.add(",");
                self.value(it, MODIFIER);
                self.add("]");
            }
            kinds::PROJECT_ATOM => {
                self.add("#project ");
                self.value(it, ATOM);
                self.body(it, " : ");
            }
            kinds::COMMENT => self.value(it, VALUE),
            _ => {}
        }
    }

    fn term_definition(&mut self, it: &Ast, inner: &str, outer: &str) {
        self.value(it, NAME);
        self.add(" {\n");
        // Alone, only its first line is moved in, as with clingo.
        let between = if outer.is_empty() { ";\n".to_string() } else { format!(";\n{inner}") };
        self.add(inner);
        self.join(it.nodes(OPERATORS), &between);
        self.add("\n");
        self.add(outer);
        self.add("}");
    }
}
