//! Reads the other formats that `--mode=clasp` takes, and writes each problem in the intermediate format: the one of
//! smodels, DIMACS for clauses, which may have weights, and OPB for constraints with sums.

use std::collections::HashMap;
use std::fmt::Write;

/// How answers look.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    /// As for DIMACS: a number, which is negative if the variable is false.
    Clauses,
    /// As for OPB: such as `-x1`.
    Sums,
}

/// A problem with variables 1 up to a number, whose names here are `x1` and so on.
#[derive(Clone, Copy, Debug)]
pub struct Variables {
    pub style: Style,
    pub count: usize,
}

/// Whether some format starts with this.
pub fn starts(source: &str) -> bool {
    let trimmed = source.trim_start();
    trimmed.starts_with(|it: char| it.is_ascii_digit() || it == 'c' || it == 'p' || it == '*')
}

/// The problem in the intermediate format. An error has its line.
pub fn translate(source: &str) -> Result<(String, Option<Variables>), (usize, String)> {
    let trimmed = source.trim_start();
    let mut it = Reader { all: trimmed.as_bytes(), at: 0, out: "asp 1 0 0\n".to_string(), last: 0 };
    let done = match trimmed.as_bytes().first() {
        Some(b'c' | b'p') => it.clauses().map(Some),
        Some(b'*') => it.sums().map(Some),
        _ => it.smodels().map(|_| None),
    };
    match done {
        Ok(variables) => {
            it.out.push_str("0\n");
            Ok((it.out, variables))
        }
        Err(text) => Err((source.as_bytes()[..it.at.min(source.len())].iter().filter(|it| **it == b'\n').count() + 1, text)),
    }
}

type Weighted = Vec<(i64, i64)>;

struct Reader<'a> {
    all: &'a [u8],
    at: usize,
    out: String,
    /// The last atom that has a number.
    last: i64,
}

fn list(all: impl ExactSizeIterator<Item = i64>) -> String {
    let mut out = all.len().to_string();
    all.for_each(|it| {
        let _ = write!(out, " {it}");
    });
    out
}

impl Reader<'_> {
    fn peek(&self) -> u8 {
        self.all.get(self.at).copied().unwrap_or(0)
    }

    fn space(&mut self) {
        while self.peek().is_ascii_whitespace() {
            self.at += 1;
        }
    }

    /// Passes by space and all lines that start with this.
    fn comments(&mut self, mark: u8) {
        self.space();
        while self.peek() == mark {
            while !matches!(self.peek(), b'\n' | 0) {
                self.at += 1;
            }
            self.space();
        }
    }

    fn eat(&mut self, word: &str) -> bool {
        self.space();
        let is_next = self.all[self.at..].starts_with(word.as_bytes());
        if is_next {
            self.at += word.len();
        }
        is_next
    }

    fn need(&mut self, word: &str) -> Result<(), String> {
        if self.eat(word) { Ok(()) } else { Err(format!("'{word}' expected")) }
    }

    /// The next number, if that is what comes next.
    fn number(&mut self) -> Option<i64> {
        self.space();
        let start = self.at;
        let mut end = start + matches!(self.peek(), b'-' | b'+') as usize;
        while self.all.get(end).is_some_and(|it| it.is_ascii_digit()) {
            end += 1;
        }
        let it = std::str::from_utf8(&self.all[start..end]).ok()?.parse().ok()?;
        self.at = end;
        Some(it)
    }

    fn count(&mut self, what: &str) -> Result<i64, String> {
        self.number().filter(|it| *it >= 0 && *it < u32::MAX as i64).ok_or_else(|| format!("{what} expected"))
    }

    /// A weight, which has 32 bits.
    fn weight(&mut self, what: &str) -> Result<i64, String> {
        self.number().filter(|it| it.unsigned_abs() <= i32::MAX as u64).ok_or_else(|| what.to_string())
    }

    fn rule(&mut self, heads: &[i64], body: &[i64]) {
        let _ = writeln!(self.out, "1 0 {} 0 {}", list(heads.iter().copied()), list(body.iter().copied()));
    }

    fn weighted(all: &Weighted) -> String {
        let mut out = all.len().to_string();
        for (lit, weight) in all {
            let _ = write!(out, " {lit} {weight}");
        }
        out
    }

    /// Of these literals, those that are true have to come to at least this. If not, then `head` is true, or without one
    /// it is no answer.
    fn at_least(&mut self, all: &Weighted, bound: i64, head: Option<i64>) {
        // How much the literals that are false may come to, where no weight is negative.
        let mut spare = -bound;
        let mut missed = Vec::new();
        for (lit, weight) in all.iter().filter(|it| it.1 != 0) {
            spare += weight.max(&0);
            missed.push(if *weight > 0 { (-lit, *weight) } else { (*lit, -weight) });
        }
        let heads: Vec<i64> = head.into_iter().collect();
        if spare < 0 {
            self.rule(&heads, &[]);
        } else if missed.iter().map(|it| it.1).sum::<i64>() > spare {
            let _ = writeln!(self.out, "1 0 {} 1 {} {}", list(heads.iter().copied()), spare + 1, Self::weighted(&missed));
        }
    }

    fn exactly(&mut self, all: &Weighted, bound: i64, head: Option<i64>) {
        self.at_least(all, bound, head);
        self.at_least(&all.iter().map(|it| (it.0, -it.1)).collect(), -bound, head);
    }

    fn minimize(&mut self, all: &Weighted) {
        let _ = writeln!(self.out, "2 0 {}", Self::weighted(all));
    }

    /// Each variable can be true or false.
    fn variables(&mut self, count: i64) {
        self.last = count;
        if count > 0 {
            let _ = writeln!(self.out, "1 1 {} 0 0", list((0..count as usize).map(|it| it as i64 + 1)));
        }
        for i in 1..=count {
            let name = format!("x{i}");
            let _ = writeln!(self.out, "4 {} {name} 1 {i}", name.len());
        }
    }

    fn fresh(&mut self) -> i64 {
        self.last += 1;
        self.last
    }

    fn literal(&mut self, count: i64) -> Result<i64, String> {
        self.number().filter(|it| it.unsigned_abs() <= count as u64).ok_or_else(|| "invalid variable in constraint".to_string())
    }

    /// `p [w]cnf[+] VARIABLES CLAUSES [WEIGHT]` or `p knf VARIABLES CLAUSES`, and the clauses. One with the given weight has
    /// to hold, and others cost theirs if they don't.
    fn clauses(&mut self) -> Result<Variables, String> {
        self.comments(b'c');
        if !self.eat("p ") {
            return Err("missing problem line".to_string());
        }
        let is_knf = self.eat("knf");
        let has_weights = !is_knf && self.eat("w");
        if !is_knf && !self.eat("cnf") {
            return Err("unrecognized format, [w]cnf expected".to_string());
        }
        let has_sums = !is_knf && self.peek() == b'+';
        self.at += has_sums as usize;
        let count = self.count("#vars")?;
        self.count("#clauses")?;
        while matches!(self.peek(), b' ' | b'\t') {
            self.at += 1;
        }
        let hard = if has_weights && self.peek().is_ascii_digit() { self.number().unwrap_or(0) } else { 0 };
        self.variables(count);
        let mut costs = Vec::new();
        loop {
            self.comments(b'c');
            if self.at >= self.all.len() {
                break;
            }
            let mut weight = 0;
            if has_weights {
                weight = self.number().filter(|it| *it > 0).ok_or("wcnf: positive clause weight expected")?;
                if weight != hard && weight > i32::MAX as i64 {
                    return Err("Clause weight out of bounds".to_string());
                }
            }
            if is_knf && self.eat("k ") {
                let bound = self.count("invalid at-least-k constraint, a number")?;
                let mut all = Vec::new();
                loop {
                    match self.literal(count)? {
                        0 => break,
                        it => all.push((it, 1)),
                    }
                }
                self.at_least(&all, bound, None);
                continue;
            }
            let mut all = Vec::new();
            let mut is_clause = false;
            if has_sums && self.eat("w") {
                while let Some(weight) = self.number() {
                    self.eat("*");
                    match self.literal(count)? {
                        0 => return Err("invalid variable in constraint".to_string()),
                        it => all.push((it, weight)),
                    }
                }
            } else {
                while let Some(it) = self.number() {
                    if it == 0 {
                        is_clause = true;
                        break;
                    }
                    if it.unsigned_abs() > count as u64 {
                        return Err("invalid variable in clause".to_string());
                    }
                    all.push((it, 1));
                }
                if !is_clause && !has_sums {
                    return Err("invalid character in clause - '0' expected".to_string());
                }
            }
            if !is_clause {
                let is_most = self.eat("<=");
                if !is_most && !self.eat(">=") {
                    return Err("constraint operator '<=' or '>=' expected".to_string());
                }
                let bound = self.weight("constraint bound expected")?;
                let sign = if is_most { -1 } else { 1 };
                let head = if has_weights && weight != hard {
                    let broken = self.fresh();
                    costs.push((broken, weight));
                    Some(broken)
                } else {
                    None
                };
                self.at_least(&all.iter().map(|it| (it.0, sign * it.1)).collect(), sign * bound, head);
                continue;
            }
            let mut missed: Vec<i64> = all.iter().map(|it| -it.0).collect();
            missed.sort();
            missed.dedup();
            if missed.iter().any(|it| missed.contains(&-it)) {
                // It always holds, so it isn't there.
                continue;
            }
            if !has_weights || weight == hard {
                self.rule(&[], &missed);
            } else if missed.len() == 1 {
                costs.push((missed[0], weight));
            } else {
                let broken = self.fresh();
                self.rule(&[broken], &missed);
                costs.push((broken, weight));
            }
        }
        if !costs.is_empty() {
            self.minimize(&costs);
        }
        Ok(Variables { style: Style::Clauses, count: count as usize })
    }

    /// `* #variable= VARIABLES #constraint= CONSTRAINTS ..`, then what to minimize, and constraints that end with `;`.
    fn sums(&mut self) -> Result<Variables, String> {
        if !self.eat("* #variable=") {
            return Err("missing problem line '* #variable='".to_string());
        }
        let count = self.count("number of vars")?;
        if !self.eat("#constraint=") {
            return Err("bad problem line: missing '#constraint='".to_string());
        }
        self.count("number of constraints")?;
        while !matches!(self.peek(), b'\n' | 0) {
            self.at += 1;
        }
        self.variables(count);
        self.comments(b'*');
        let mut products = HashMap::new();
        let mut costs = Vec::new();
        let mut most = None;
        let mut has_costs = false;
        if self.eat("min:") {
            has_costs = true;
            costs = self.sum(count, &mut products)?;
            self.need(";")?;
        } else if self.eat("soft:") {
            if !self.eat(";") {
                most = Some(self.number().filter(|it| *it > 0).ok_or("positive integer expected")?);
                self.need(";")?;
            }
        }
        loop {
            self.comments(b'*');
            if self.at >= self.all.len() {
                break;
            }
            let mut broken = None;
            if self.eat("[") {
                has_costs = true;
                let cost = self.weight("invalid soft constraint cost")?;
                if cost <= 0 {
                    return Err("invalid soft constraint cost".to_string());
                }
                self.need("]")?;
                let it = self.fresh();
                costs.push((it, cost));
                broken = Some(it);
            }
            let all = self.sum(count, &mut products)?;
            let is_equal = self.eat("=");
            if !is_equal && !self.eat(">=") {
                return Err("relational operator expected".to_string());
            }
            let bound = self.weight("invalid coefficient on rhs of constraint")?;
            self.need(";")?;
            if is_equal {
                self.exactly(&all, bound, broken);
            } else {
                self.at_least(&all, bound, broken);
            }
        }
        if let Some(most) = most {
            // All that is broken has to cost less than this.
            self.at_least(&costs.iter().map(|it| (it.0, -it.1)).collect(), 1 - most, None);
        }
        if has_costs {
            self.minimize(&costs);
        }
        Ok(Variables { style: Style::Sums, count: count as usize })
    }

    /// Weights with a variable each, or with several, all of which have to be true.
    fn sum(&mut self, count: i64, products: &mut HashMap<Vec<i64>, i64>) -> Result<Weighted, String> {
        let mut out = Vec::new();
        self.space();
        while !matches!(self.peek(), b';' | b'>' | b'=') {
            let weight = self.weight("coefficient expected")?;
            let mut all = Vec::new();
            loop {
                self.eat("*");
                let sign = if self.eat("~") { -1 } else { 1 };
                if !self.eat("x") {
                    return Err("identifier expected".to_string());
                }
                let var = self.count("identifier")?;
                if var == 0 || var > count {
                    return Err("identifier out of range".to_string());
                }
                all.push(sign * var);
                self.space();
                if !matches!(self.peek(), b'*' | b'~' | b'x') {
                    break;
                }
            }
            all.sort();
            all.dedup();
            let lit = match (all.len(), products.get(&all)) {
                (1, _) => all[0],
                (_, Some(it)) => *it,
                _ => {
                    let it = self.fresh();
                    self.rule(&[it], &all);
                    products.insert(all, it);
                    it
                }
            };
            out.push((lit, weight));
        }
        Ok(out)
    }

    /// Atoms of which the first ones are after `not`.
    fn body(&mut self, count: i64, negative: i64) -> Result<Vec<i64>, String> {
        (0..count).map(|i| Ok(self.atom()? * if i < negative { -1 } else { 1 })).collect()
    }

    fn atom(&mut self) -> Result<i64, String> {
        self.count("atom").and_then(|it| if it > 0 { Ok(it) } else { Err("atom expected".to_string()) })
    }

    fn smodels(&mut self) -> Result<(), String> {
        let mut costs = 0;
        loop {
            let kind = self.count("rule type")?;
            match kind {
                0 => break,
                1 | 3 | 8 => {
                    let count = if kind == 1 { 1 } else { self.atom()? };
                    let heads: Vec<i64> = (0..count).map(|_| self.atom()).collect::<Result<_, _>>()?;
                    let (count, negative) = (self.count("a number")?, self.count("a number")?);
                    let body = self.body(count, negative)?;
                    let _ = writeln!(self.out, "1 {} {} 0 {}", (kind == 3) as usize, list(heads.into_iter()), list(body.into_iter()));
                }
                2 | 5 | 6 => {
                    let head = if kind == 6 { 0 } else { self.atom()? };
                    let mut given = [self.count("a number")?, self.count("a number")?, self.count("a number")?];
                    if kind == 2 {
                        // Here the bound comes last.
                        given = [given[2], given[0], given[1]];
                    }
                    let [bound, count, negative] = given;
                    let mut all: Weighted = self.body(count, negative)?.into_iter().map(|it| (it, 1)).collect();
                    if kind != 2 {
                        for it in all.iter_mut() {
                            it.1 = self.count("non-negative weight")?;
                        }
                    }
                    if kind == 6 {
                        let _ = writeln!(self.out, "2 {costs} {}", Self::weighted(&all));
                        costs += 1;
                    } else {
                        let _ = writeln!(self.out, "1 0 1 {head} 1 {bound} {}", Self::weighted(&all));
                    }
                }
                91 => {
                    let (atom, value) = (self.atom()?, self.count("0..2")?);
                    // These are false, true and open there, and open, true and false here.
                    let value = *[2, 1, 0].get(value as usize).ok_or("0..2 expected")?;
                    let _ = writeln!(self.out, "5 {atom} {value}");
                }
                92 => {
                    let atom = self.atom()?;
                    let _ = writeln!(self.out, "5 {atom} 3");
                }
                _ => return Err("unrecognized rule type".to_string()),
            }
        }
        let (mut nodes, mut atoms, mut hints) = (HashMap::new(), HashMap::new(), Vec::new());
        loop {
            let atom = self.count("atom")?;
            if atom == 0 {
                break;
            }
            if self.peek() == b' ' {
                self.at += 1;
            }
            let start = self.at.min(self.all.len());
            while !matches!(self.peek(), b'\n' | 0) {
                self.at += 1;
            }
            let name = String::from_utf8_lossy(&self.all[start..self.at]).trim_end_matches('\r').to_string();
            let _ = writeln!(self.out, "4 {} {name} 1 {atom}", name.len());
            if let Some((from, to)) = edge(&name) {
                let mut node = |name: String| {
                    let next = nodes.len();
                    *nodes.entry(name).or_insert(next)
                };
                let (from, to) = (node(from), node(to));
                let _ = writeln!(self.out, "8 {from} {to} 1 {atom}");
            }
            if let Some(it) = name.strip_prefix("_heuristic(").and_then(|it| it.strip_suffix(')')) {
                hints.push((arguments(it), atom));
            }
            atoms.insert(name, atom);
        }
        for (all, when) in hints {
            let numbers: Vec<i64> = all.iter().skip(2).filter_map(|it| it.parse().ok()).collect();
            let kind = all.get(1).and_then(|it| ["level", "sign", "factor", "init", "true", "false"].iter().position(|name| name == it));
            if let (Some(atom), Some(kind), Some(bias)) = (atoms.get(&all[0]), kind, numbers.first()) {
                let priority = numbers.get(1).copied().unwrap_or(bias.abs());
                let _ = writeln!(self.out, "7 {kind} {atom} {bias} {priority} 1 {when}");
            }
        }
        for (word, sign) in [("B+", -1), ("B-", 1)] {
            if !self.eat(word) {
                return Err("compute statement expected".to_string());
            }
            loop {
                match self.count("atom")? {
                    0 => break,
                    it => self.rule(&[], &[sign * it]),
                }
            }
        }
        if self.eat("E") {
            loop {
                match self.count("atom")? {
                    0 => break,
                    it => {
                        let _ = writeln!(self.out, "5 {it} 0");
                    }
                }
            }
        }
        self.count("number of models")?;
        self.space();
        if self.at < self.all.len() { Err("unrecognized format".to_string()) } else { Ok(()) }
    }
}

/// The parts between commas that aren't in brackets or strings.
fn arguments(text: &str) -> Vec<String> {
    let (mut out, mut depth, mut is_string, mut is_escaped) = (vec![String::new()], 0, false, false);
    for it in text.chars() {
        if it == ',' && depth == 0 && !is_string {
            out.push(String::new());
            continue;
        }
        match it {
            '"' if !is_escaped => is_string = !is_string,
            '(' if !is_string => depth += 1,
            ')' if !is_string => depth -= 1,
            _ => {}
        }
        is_escaped = it == '\\' && !is_escaped;
        if let Some(last) = out.last_mut() {
            last.push(it);
        }
    }
    out
}

/// The nodes that `_edge(a,b)` or `_acyc_1_2_3` leads from and to.
fn edge(name: &str) -> Option<(String, String)> {
    if let Some(it) = name.strip_prefix("_edge(").and_then(|it| it.strip_suffix(')')) {
        let mut all = arguments(it);
        return if all.len() == 2 { Some((all.remove(0), all.remove(0))) } else { None };
    }
    let all: Vec<&str> = name.strip_prefix("_acyc_")?.split('_').collect();
    if all.len() == 3 { Some((all[1].to_string(), all[2].to_string())) } else { None }
}
