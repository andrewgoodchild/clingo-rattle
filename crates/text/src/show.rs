//! Writes terms as clingo does in messages.

use crate::{Op, Term};

fn name_of(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::Div => "/",
        Op::Mod => "\\",
        Op::Pow => "**",
        Op::And => "&",
        Op::Or => "?",
        Op::Xor => "^",
    }
}

fn list(all: &[Term], mark: &str, out: &mut String) {
    for i in 0..all.len() {
        if i > 0 {
            out.push_str(mark);
        }
        all[i].show(out);
    }
}

impl Term {
    pub fn text(&self) -> String {
        let mut out = String::new();
        self.show(&mut out);
        out
    }

    pub fn show(&self, out: &mut String) {
        match self {
            Term::Inf => out.push_str("#inf"),
            Term::Sup => out.push_str("#sup"),
            Term::Num(it) => out.push_str(&it.to_string()),
            Term::Sym(it) => out.push_str(if it.is_empty() { "()" } else { it }),
            Term::Str(it) => {
                out.push('"');
                out.push_str(&it.replace('\\', "\\\\").replace('\n', "\\n").replace('"', "\\\""));
                out.push('"');
            }
            Term::Var(it) => out.push_str(if it.starts_with("_") && it[1..].parse::<usize>().is_ok() { "_" } else { it }),
            Term::Fun(name, all) => {
                out.push_str(name);
                out.push('(');
                list(all, ",", out);
                out.push_str(if name.is_empty() && all.len() == 1 { ",)" } else { ")" });
            }
            Term::Call(name, all, _) => {
                out.push('@');
                out.push_str(name);
                out.push('(');
                list(all, ",", out);
                out.push(')');
            }
            Term::Bin(op, a, b, _) => {
                out.push('(');
                a.show(out);
                out.push_str(name_of(*op));
                b.show(out);
                out.push(')');
            }
            Term::Range(a, b) => {
                out.push('(');
                a.show(out);
                out.push_str("..");
                b.show(out);
                out.push(')');
            }
            Term::Neg(a, _) => {
                out.push('-');
                a.show(out);
            }
            Term::Not(a, _) => {
                out.push('~');
                a.show(out);
            }
            Term::Abs(a, _) => {
                out.push('|');
                a.show(out);
                out.push('|');
            }
            Term::Pool(all) => {
                out.push('(');
                list(all, ";", out);
                out.push(')');
            }
        }
    }
}
