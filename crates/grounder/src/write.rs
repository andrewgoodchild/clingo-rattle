//! Writes a ground program as text that clingo and `groundcheck` read.

use crate::totals::Body;
use crate::{Ground, Hidden};
use stable::Head;

/// `:c`, with a space before the sign of `-c`, since `:-` is something else.
pub fn after_colon(condition: &str) -> String {
    format!("{}{condition}", if condition.starts_with('-') { ": " } else { ":" })
}

/// Each literal of a condition, first those without `not`.
pub fn literals((pos, neg): &Body, names: &[String], hidden: &dyn Fn(usize) -> Hidden) -> Vec<String> {
    let mut out: Vec<String> = pos.iter().map(|it| names[*it].clone()).collect();
    for it in neg.iter() {
        out.push(match hidden(*it) {
            Hidden::Not(of) => format!("not not {}", names[of]),
            _ => format!("not {}", names[*it]),
        });
    }
    out
}

fn joined(all: &[String], mark: &str, out: &mut String) {
    for i in 0..all.len() {
        if i > 0 {
            out.push_str(mark);
        }
        out.push_str(&all[i]);
    }
}

impl Ground {
    /// The text of an aggregate that stands behind this atom.
    fn aggregate(&self, atom: usize) -> Option<String> {
        match self.hidden[atom] {
            Hidden::Sum(sum, _, least) => Some(format!("{least}<={}", self.sums[sum])),
            Hidden::Differs(sum, value) => Some(format!("{value}!={}", self.sums[sum])),
            _ => None,
        }
    }

    /// `not not a` is written as such, and not with the atom that stands for `not a`.
    pub fn text(&self) -> String {
        // For each hidden atom, the body of its rule. It has none if `not` of the atom is always false.
        let mut opposite: Vec<Option<Vec<usize>>> = vec![None; self.names.len()];
        for rule in self.rules.iter() {
            if let Head::Atom(atom) = &rule.head {
                if self.names[*atom].is_empty() {
                    opposite[*atom] = Some(rule.neg.clone());
                }
            }
        }

        let mut out = String::new();
        // The last rules only say what a head with a condition stands for.
        for rule in self.rules[..self.rules.len() - self.extra].iter() {
            // It says what a head with a condition stands for.
            if rule.pos.iter().any(|it| self.names[*it].is_empty() && self.aggregate(*it).is_none()) {
                continue;
            }
            let mut line = String::new();
            // The weight, priority and tuple of a weak constraint come last.
            let mut cost = "";
            match &rule.head {
                Head::Constraint => {}
                Head::Atom(atom) => {
                    if self.names[*atom].is_empty() {
                        continue;
                    }
                    if self.costs[*atom].is_some() {
                        cost = &self.names[*atom];
                    } else {
                        line.push_str(&self.names[*atom]);
                    }
                }
                Head::Among(choice) => {
                    if choice.lower > 0 {
                        line.push_str(&format!("{} ", choice.lower));
                    }
                    let all: Vec<String> = choice.atoms.iter().map(|it| self.names[*it].clone()).collect();
                    line.push('{');
                    joined(&all, ";", &mut line);
                    line.push('}');
                    if choice.upper != usize::MAX {
                        line.push_str(&format!(" {}", choice.upper));
                    }
                }
            }
            self.write_rule(line, cost, &rule.pos, &rule.neg, &opposite, &mut out);
        }
        for it in self.disjunctions.iter(){
            let given = it.shown.as_ref().unwrap_or(&it.heads);
            if given.is_empty() {
                continue;
            }
            let mut heads: Vec<String> = Vec::new();
            for head in given.iter() {
                let mut text = self.names[head.atom].clone();
                if !head.is_plain() {
                    let all = literals(&head.cond, &self.names, &|it| self.hidden[it]);
                    text.push_str(&after_colon(&all.join(",")));
                }
                heads.push(text);
            }
            let mut line = String::new();
            joined(&heads, ";", &mut line);
            self.write_rule(line, "", &it.pos, &it.neg, &opposite, &mut out);
        }
        out
    }

    /// Writes a rule whose head is already in this line. `opposite` is for atoms that stand for `not` of another.
    fn write_rule(&self, mut line: String, cost: &str, pos: &[usize], neg: &[usize], opposite: &[Option<Vec<usize>>], out: &mut String) {
        // Aggregates come last. A proof has them there too.
        let mut body: Vec<String> = Vec::new();
        let mut aggregates: Vec<String> = Vec::new();
        // After a condition there has to be `;`, so these come after all others.
        let mut wishes: Vec<String> = Vec::new();
        for it in pos.iter() {
            if let Hidden::Sum(sum, _, 0) = self.hidden[*it] {
                if let Some(text) = &self.wishes[sum] {
                    wishes.push(text.clone());
                    continue;
                }
            }
            match self.aggregate(*it) {
                Some(text) => aggregates.push(text),
                None => body.push(self.names[*it].clone()),
            }
        }
        let mut is_false = false;
        for it in neg.iter() {
            if let Some(text) = self.aggregate(*it) {
                aggregates.push(format!("not {text}"));
                continue;
            }
            if !self.names[*it].is_empty() {
                body.push(format!("not {}", self.names[*it]));
                continue;
            }
            match &opposite[*it] {
                None => {}
                Some(of) if of.is_empty() => is_false = true,
                Some(of) => match self.aggregate(of[0]) {
                    Some(text) => aggregates.push(format!("not not {text}")),
                    None => body.push(format!("not not {}", self.names[of[0]])),
                },
            }
        }
        if is_false {
            return;
        }
        body.append(&mut aggregates);
        if !body.is_empty() {
            wishes.insert(0, body.join(","));
        }
        let is_constraint = line.is_empty();
        if !cost.is_empty() {
            line.push_str(":~");
        } else if is_constraint || !wishes.is_empty() {
            line.push_str(":-");
        }
        joined(&wishes, ";", &mut line);
        out.push_str(&line);
        out.push('.');
        out.push_str(cost);
        out.push('\n');
    }
}
