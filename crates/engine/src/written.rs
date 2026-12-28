//! Writes all that was grounded as text, for `--text`.

use crate::Control;
use grounder::{External, Topic, after_colon};
use search::{Hint, Modifier};

fn name_of(it: Modifier) -> &'static str {
    match it {
        Modifier::Level => "level",
        Modifier::Sign => "sign",
        Modifier::Factor => "factor",
        Modifier::Init => "init",
        Modifier::True => "true",
        Modifier::False => "false",
    }
}

impl Control {
    pub fn text(&self) -> String {
        let mut all = String::new();
        let _ = self.write_text(|it| {
            all.push_str(it);
            Ok(())
        });
        all
    }

    /// The same, a part at a time.
    pub fn write_text(&self, mut give: impl FnMut(&str) -> Result<(), String>) -> Result<(), String> {
        let ground = self.grounder.ground_without_rules(&self.program);
        let opposites = ground.opposites_in(self.grounder.rules());
        let mut out = String::new();
        for rule in self.grounder.rules().iter() {
            ground.write_one(&rule.rule(), &opposites, &mut out);
            if out.len() > 1 << 16 {
                give(&out)?;
                out.clear();
            }
        }
        ground.write_disjunctions(&opposites, &mut out);
        // Writes one that only counts if all of these are true.
        let mut write = |line: String, pos: &[usize], neg: &[usize], end: &str| {
            let Some(body) = ground.body(pos, neg, &opposites) else { return };
            out.push_str(&line);
            if !body.is_empty() {
                out.push_str(&after_colon(&body));
            }
            out.push('.');
            out.push_str(end);
            out.push('\n');
        };
        let split = |lits: &[usize]| -> (Vec<usize>, Vec<usize>) {
            let of = |sign: usize| lits.iter().filter(|it| **it % 2 == sign).map(|it| *it / 2).collect();
            (of(0), of(1))
        };
        let hint = |it: &Hint| (format!("#heuristic {}", ground.names[it.atom]), format!("[{}@{},{}]", it.bias, it.priority, name_of(it.modifier)));

        for (atom, value) in self.grounder.externals.iter() {
            let end = match value {
                External::False => "",
                External::True => "[true]",
                External::Free => "[free]",
                External::Released => continue,
            };
            write(format!("#external {}", ground.names[*atom]), &[], &[], end);
        }
        for (i, it) in self.grounder.directives.iter().enumerate() {
            match (it.topic, it.atom) {
                (Topic::Show, _) => write(format!("#show {}", self.text_of(it.terms[0])), &it.pos, &it.neg, ""),
                (Topic::Edge, _) => write(format!("#edge({},{})", self.text_of(it.terms[0]), self.text_of(it.terms[1])), &it.pos, &it.neg, ""),
                (Topic::Project, Some(atom)) if i >= self.seen_projections => write(format!("#project {}", ground.names[atom]), &[], &[], ""),
                (Topic::Heuristic, Some(atom)) => {
                    if let Some(all) = self.hint(atom, &it.terms, Vec::new()) {
                        let (line, end) = hint(&all);
                        write(line, &it.pos, &it.neg, &end);
                    }
                }
                _ => {}
            }
        }
        for it in self.hints.iter() {
            let (line, end) = hint(it);
            let (pos, neg) = split(&it.when);
            write(line, &pos, &neg, &end);
        }
        for (from, to, lits) in self.links.iter() {
            let (pos, neg) = split(lits);
            write(format!("#edge({from},{to})"), &pos, &neg, "");
        }
        for atom in self.projected.iter().flatten() {
            write(format!("#project {}", ground.names[*atom]), &[], &[], "");
        }
        for (name, arity) in self.program.projected.iter().flatten() {
            write(format!("#project {name}/{arity}"), &[], &[], "");
        }
        if let Some(all) = &self.program.shown {
            if all.is_empty() {
                write("#show".to_string(), &[], &[], "");
            }
            for (name, arity) in all.iter() {
                write(format!("#show {name}/{arity}"), &[], &[], "");
            }
        }
        give(&out)
    }
}
