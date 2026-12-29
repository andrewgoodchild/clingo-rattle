//! Totals as text.

use crate::Grounder;
use crate::write::{after_colon, literals};
use super::{Body, Sum};

impl Grounder {
    /// What clingo writes for a sum that has to come to at least 0, if it is one of a conditional literal: `a:c`.
    pub fn wish_texts(&self, names: &[String]) -> Vec<Option<String>> {
        self.sums.iter().map(|it| self.wish_text(it, names)).collect()
    }

    fn wish_text(&self, sum: &Sum, names: &[String]) -> Option<String> {
        let (cond, met) = match &sum.items[..] {
            [less] => (less, &[][..]),
            [less, one] if one.weight == 1 && one.tuple.len() == 1 => (less, &one.conds[..]),
            _ => return None,
        };
        if sum.fold != 1 || cond.weight != -1 || cond.tuple.len() != 1 || cond.conds.len() != 1 {
            return None;
        }
        let mut heads = Vec::new();
        for it in met.iter() {
            let mut literals = self.literal_texts(it, names);
            if literals.len() != 1 {
                return None;
            }
            heads.append(&mut literals);
        }
        // Several are from one literal with a pool or an interval, so all but their arguments is the same.
        let head = match &heads[..] {
            [] => "#false".to_string(),
            [one] => one.clone(),
            _ => {
                let (start, _) = heads[0].split_once('(')?;
                let mut arguments = Vec::new();
                for it in heads.iter() {
                    arguments.push(it.strip_prefix(start)?.strip_prefix('(')?.strip_suffix(')')?);
                }
                format!("{start}({})", arguments.join(";"))
            }
        };
        Some(format!("{head}{}", after_colon(&self.literal_texts(&cond.conds[0], names).join(","))))
    }

    fn literal_texts(&self, body: &Body, names: &[String]) -> Vec<String> {
        literals(body, names, &|it| self.kind_of(it))
    }

    /// Each sum as clingo writes it, once all atoms have names.
    pub fn sum_texts(&self, names: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        for sum in self.sums.iter() {
            let mut text = ["#count{", "#sum{", "#sum+{"][sum.fold as usize].to_string();
            let mut is_first = true;
            for item in sum.items.iter() {
                for cond in item.conds.iter() {
                    if !is_first {
                        text.push(';');
                    }
                    is_first = false;
                    for i in 0..item.tuple.len() {
                        if i > 0 {
                            text.push(',');
                        }
                        self.values.show(item.tuple[i], &mut text);
                    }
                    text.push_str(&after_colon(&self.literal_texts(cond, names).join(",")));
                }
            }
            text.push('}');
            out.push(text);
        }
        out
    }
}
