//! What clingo says about a text with syntax errors. This is for messages only: the parser has refused the text before. It
//! takes the same steps as clingo's own parser, whose states are in `states`, but builds nothing.

use crate::lexer::text_of;
use crate::states::{
    ACTIONS, CHECK, DEFAULTS, DONE, KINDS, LENGTHS, LONE, NAMES, NEXT, NEXT_DEFAULTS, NO_ACTIONS, TABLE, TO_DEFINITION, TO_NORMAL, TO_THEORY, WRONG,
};

/// What the lexer reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Normal,
    Theory,
    Definition,
}

/// Where a `#script` is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Script {
    Outside,
    Language,
    Code,
}

/// From a line and a column to another.
type Range = ((usize, usize), (usize, usize));

struct Lexer<'a> {
    bytes: &'a [u8],
    at: usize,
    line: usize,
    /// Where the line starts.
    start: usize,
    /// Where the token starts. What is no token is a part of the next one.
    from: (usize, usize),
    first: usize,
    mode: Mode,
    script: Script,
    wrong: Vec<String>,
}

const KEYWORDS: [&str; 24] = [
    "#include", "#edge", "#heuristic", "#project", "#show", "#const", "#minimize", "#maximize", "#program", "#external", "#defined", "#true", "#false", "#sum",
    "#sum+", "#count", "#min", "#max", "#theory", "#inf", "#sup", "#infimum", "#supremum", "#script",
];

const MARKS: [&str; 32] = [
    ":-", ":~", "..", "**", "<=", ">=", "==", "!=", "<>", ";", ".", ":", ",", "|", "[", "]", "(", ")", "{", "}", "+", "-", "\\", "*", ">", "<", "=", "/", "@",
    "&", "^", "~",
];

fn is_part(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// How many bytes from here on are like this.
fn count(bytes: &[u8], is_one: fn(u8) -> bool) -> usize {
    bytes.iter().position(|it| !is_one(*it)).unwrap_or(bytes.len())
}

/// The length of the name or the variable that starts here, and whether it is a name.
fn word(bytes: &[u8]) -> Option<(usize, bool)> {
    let first = bytes.get(count(bytes, |it| matches!(it, b'_' | b'\'')))?;
    if !first.is_ascii_alphabetic() {
        return None;
    }
    Some((count(bytes, is_part), first.is_ascii_lowercase()))
}

fn number(bytes: &[u8]) -> usize {
    let digits = match bytes.get(1) {
        Some(b'x') => count(&bytes[2..], |it| it.is_ascii_hexdigit()),
        Some(b'o') => count(&bytes[2..], |it| matches!(it, b'0'..=b'7')),
        Some(b'b') => count(&bytes[2..], |it| matches!(it, b'0' | b'1')),
        _ => 0,
    };
    match bytes[0] {
        b'0' if digits > 0 => digits + 2,
        b'0' => 1,
        _ => count(bytes, |it| it.is_ascii_digit()),
    }
}

/// The length of the string that starts here, if it ends.
fn string(bytes: &[u8]) -> Option<usize> {
    let mut at = 1;
    loop {
        match bytes.get(at)? {
            b'"' => return Some(at + 1),
            b'\n' => return None,
            b'\\' if matches!(bytes.get(at + 1), Some(b'"' | b'\\' | b'n')) => at += 2,
            b'\\' => return None,
            _ => at += 1,
        }
    }
}

/// Whether `p/1.` or `-p/1.` is here.
fn is_signature(bytes: &[u8]) -> bool {
    let mut at = 0;
    let skip = |at: usize| at + count(&bytes[at..], |it| matches!(it, b'\t' | b'\r' | b'\n' | b' '));
    at = skip(at);
    if matches!(bytes.get(at), Some(b'-' | b'$')) {
        at = skip(at + 1);
    }
    match word(&bytes[at..]) {
        Some((length, true)) => at = skip(at + length),
        _ => return false,
    }
    if bytes.get(at) != Some(&b'/') {
        return false;
    }
    at = skip(at + 1);
    if !bytes.get(at).is_some_and(|it| it.is_ascii_digit()) {
        return false;
    }
    at = skip(at + number(&bytes[at..]));
    bytes.get(at) == Some(&b'.')
}

impl<'a> Lexer<'a> {
    fn here(&self) -> (usize, usize) {
        // Clingo counts characters.
        (self.line, self.bytes[self.start..self.at].iter().filter(|it| **it & 0xC0 != 0x80).count() + 1)
    }

    fn begin(&mut self) {
        self.from = self.here();
        self.first = self.at;
    }

    fn end_line(&mut self) {
        self.at += 1;
        self.line += 1;
        self.start = self.at;
    }

    /// Notes that these bytes are no token.
    fn refuse(&mut self, length: usize) {
        self.at += length;
        let what = text_of(&self.bytes[self.first..self.at]);
        self.note((self.from, self.here()), &format!("lexer error, unexpected {what}"));
    }

    fn note(&mut self, (from, to): Range, what: &str) {
        let end = if from == to { String::new() } else if from.0 == to.0 { format!("-{}", to.1) } else { format!("-{}:{}", to.0, to.1) };
        self.wrong.push(format!("{}:{}{end}: error: {what}", from.0, from.1));
    }

    /// The end of the text, which is a character of its own.
    fn end(&mut self, is_open: bool) -> (&'static str, Range) {
        // The last line always has an end.
        let line = if self.at > self.start { self.line + 1 } else { self.line };
        let place = ((line, 1), (line, 2));
        if is_open {
            self.note(place, "lexer error, unexpected <EOF>");
        }
        ("EOF", place)
    }

    /// Skips a comment. It returns whether that has an end.
    fn comment(&mut self) -> bool {
        let mut depth = 0;
        loop {
            let rest = &self.bytes[self.at..];
            if rest.is_empty() {
                return depth == 0;
            }
            if rest.starts_with(b"%*") {
                depth += 1;
                self.at += 2;
            } else if rest.starts_with(b"*%") && depth > 0 {
                depth -= 1;
                self.at += 2;
                if depth == 0 {
                    return true;
                }
            } else if rest[0] == b'%' || depth == 0 {
                self.at += count(rest, |it| it != b'\n');
                if self.at < self.bytes.len() {
                    self.end_line();
                }
                if depth == 0 {
                    return true;
                }
            } else if rest[0] == b'\n' {
                self.end_line();
            } else {
                self.at += 1;
            }
        }
    }

    /// The name of the next token, and where it is.
    fn next(&mut self) -> (&'static str, Range) {
        self.begin();
        if self.script == Script::Code {
            while !(self.bytes[self.at..].starts_with(b"#end") && !self.bytes.get(self.at + 4).is_some_and(|it| is_part(*it))) {
                match self.bytes.get(self.at) {
                    None => return self.end(true),
                    Some(b'\n') => self.end_line(),
                    Some(_) => self.at += 1,
                }
            }
            self.at += 4;
            self.script = Script::Outside;
            return ("<CODE>", (self.from, self.here()));
        }
        loop {
            let rest = &self.bytes[self.at..];
            if rest.is_empty() {
                return self.end(false);
            }
            let b = rest[0];
            if b == b'\n' {
                self.end_line();
                self.begin();
            } else if matches!(b, b'\t' | b'\r' | b' ') {
                self.at += 1;
                self.begin();
            } else if b == b'%' || rest.starts_with(b"#!") {
                if !self.comment() {
                    return self.end(true);
                }
                // Clingo reads on as if nothing had come before.
                self.script = Script::Outside;
                self.begin();
            } else if let Some((name, length)) = self.token(rest) {
                self.at += length;
                if name == "<SCRIPT>" {
                    self.script = Script::Language;
                } else if name == ")" && self.script == Script::Language {
                    self.script = Script::Code;
                    self.at += count(&self.bytes[self.at..], |it| matches!(it, b'\t' | b'\r' | b' '));
                    self.begin();
                }
                return (name, (self.from, self.here()));
            } else if b == b'#' {
                self.refuse(1 + count(&rest[1..], |it| it.is_ascii_alphanumeric() || it == b'_'));
            } else {
                self.refuse(if b.is_ascii() { 1 } else { count(rest, |it| !it.is_ascii()) });
            }
        }
    }

    /// The name and the length of the token that starts here, if one does.
    fn token(&self, rest: &[u8]) -> Option<(&'static str, usize)> {
        let b = rest[0];
        let is_normal = self.mode == Mode::Normal;
        if self.script == Script::Language {
            return match word(rest) {
                Some((length, true)) => Some(("<IDENTIFIER>", length)),
                _ if b == b'(' => Some(("(", 1)),
                _ if b == b')' => Some((")", 1)),
                _ => None,
            };
        }
        if let Some((length, is_name)) = word(rest) {
            let of = |names: &[&'static str]| names.iter().find(|it| it.as_bytes() == &rest[..length]).map(|it| (*it, length));
            let special = match self.mode {
                Mode::Normal => of(&["not", "default", "override"]),
                Mode::Theory => of(&["not"]),
                Mode::Definition => of(&["left", "right", "head", "body", "any", "binary", "unary", "directive"]),
            };
            return match is_name {
                true => special.or(Some(("<IDENTIFIER>", length))),
                false if self.mode != Mode::Definition => Some(("<VARIABLE>", length)),
                // Its first character is no token.
                false => None,
            };
        }
        if b.is_ascii_digit() {
            return Some(("<NUMBER>", number(rest)));
        }
        if b == b'_' {
            return is_normal.then_some(("<ANONYMOUS>", 1));
        }
        if b == b'"' {
            return if self.mode == Mode::Definition { None } else { string(rest).map(|it| ("<STRING>", it)) };
        }
        if b == b'#' {
            return self.keyword(rest);
        }
        let marks: &[u8] = match self.mode {
            Mode::Normal => return if b == b'?' { Some(("?", 1)) } else { MARKS.iter().find(|it| rest.starts_with(it.as_bytes())).map(|it| (named(it), it.len())) },
            Mode::Theory => b";.:,[](){}",
            Mode::Definition => b";.:,{}/&",
        };
        if self.mode == Mode::Theory {
            let length = count(rest, |it| b"/!<=>+-*\\?&@|:;~^.".contains(&it));
            if &rest[..length] == b":-" {
                return Some((":-", 2));
            }
            if length > 1 || (length == 1 && !marks.contains(&b)) {
                return Some(("<THEORYOP>", length));
            }
        }
        if !marks.contains(&b) {
            return None;
        }
        MARKS.iter().find(|it| it.as_bytes() == &rest[..1]).map(|it| (named(it), 1))
    }

    fn keyword(&self, rest: &[u8]) -> Option<(&'static str, usize)> {
        if self.mode == Mode::Definition {
            return None;
        }
        if self.mode == Mode::Normal && rest.starts_with(b"#show") && is_signature(&rest[5..]) {
            return Some(("#showsig", 5));
        }
        let mut length = 1 + count(&rest[1..], |it| it.is_ascii_alphanumeric() || it == b'_');
        if &rest[..length] == b"#sum" && rest.get(length) == Some(&b'+') {
            length += 1;
        }
        let found = match &rest[..length] {
            b"#minimise" => "#minimize",
            b"#maximise" => "#maximize",
            it => *KEYWORDS.iter().find(|name| name.as_bytes() == it)?,
        };
        let name = match found {
            "#infimum" => "#inf",
            "#supremum" => "#sup",
            "#script" => "<SCRIPT>",
            it => it,
        };
        (self.mode == Mode::Normal || matches!(name, "#inf" | "#sup")).then_some((name, length))
    }
}

/// What messages call this mark.
fn named(mark: &'static str) -> &'static str {
    match mark {
        "==" => "=",
        "<>" => "!=",
        "," => "\",\"",
        it => it,
    }
}

/// The entry for this token or state, among those that start here.
fn entry(start: i16, key: i16) -> Option<i16> {
    let at = usize::try_from(start as i32 + key as i32).ok()?;
    if CHECK.get(at) == Some(&key) { TABLE.get(at).copied() } else { None }
}

fn unexpected(state: usize, token: usize) -> String {
    let mut wanted = Vec::new();
    if ACTIONS[state] != NO_ACTIONS {
        // The second name is the one for errors.
        wanted.extend((0..NAMES.len()).filter(|it| *it != 1 && entry(ACTIONS[state], *it as i16).is_some_and(|it| it != WRONG)));
    }
    let mut out = format!("syntax error, unexpected {}", NAMES[token]);
    if !wanted.is_empty() && wanted.len() < 5 {
        out.push_str(", expecting ");
        out.push_str(&wanted.iter().map(|it| NAMES[*it]).collect::<Vec<&str>>().join(" or "));
    }
    out
}

/// The errors in this text, each with its line and its columns. There may be none, if it is wrong for another reason.
pub fn errors(source: &str) -> Vec<String> {
    let mut lexer = Lexer {
        bytes: source.as_bytes(),
        at: 0,
        line: 1,
        start: 0,
        from: (1, 1),
        first: 0,
        mode: Mode::Normal,
        script: Script::Outside,
        wrong: Vec::new(),
    };
    let mut states: Vec<usize> = vec![0];
    // The text is a program, and not a constant's definition.
    let mut ahead = Some(("<program>", ((1, 1), (1, 1))));
    let mut last = ((1, 1), (1, 1));
    let mut is_over = false;
    // How many tokens have to be right before another error is told.
    let mut quiet = 0;
    loop {
        let state = states[states.len() - 1];
        if state == DONE as usize {
            break;
        }
        let mut action = -DEFAULTS[state];
        let mut token = 0;
        if ACTIONS[state] != NO_ACTIONS {
            let (name, place) = match ahead {
                Some(it) => it,
                None if is_over => ("<EOF>", last),
                None => lexer.next(),
            };
            ahead = Some((name, place));
            is_over = is_over || name == "EOF";
            token = NAMES.iter().position(|it| *it == name).unwrap_or(2);
            if let Some(it) = entry(ACTIONS[state], token as i16) {
                action = if it == WRONG { 0 } else { it };
            }
        }
        if action > 0 {
            quiet = if quiet > 0 { quiet - 1 } else { 0 };
            last = ahead.take().map_or(last, |it| it.1);
            states.push(action as usize);
        } else if action < 0 {
            let rule = -action;
            match rule {
                LONE => lexer.note(last, "syntax error, unexpected ."),
                TO_THEORY => lexer.mode = Mode::Theory,
                TO_DEFINITION => lexer.mode = Mode::Definition,
                TO_NORMAL => lexer.mode = Mode::Normal,
                _ => {}
            }
            states.truncate(states.len() - LENGTHS[rule as usize] as usize);
            let (before, kind) = (states[states.len() - 1] as i16, KINDS[rule as usize] as usize - NAMES.len());
            states.push(entry(NEXT[kind], before).unwrap_or(NEXT_DEFAULTS[kind]) as usize);
        } else {
            if quiet == 0 {
                let place = ahead.map_or(last, |it| it.1);
                lexer.note(place, &unexpected(state, token));
            }
            if quiet == 3 {
                // The same token was wrong before.
                if token == 0 {
                    break;
                }
                ahead = None;
            }
            quiet = 3;
            // Back to where an error may be.
            loop {
                let state = match states.last() {
                    Some(it) => *it,
                    None => return lexer.wrong,
                };
                match entry(ACTIONS[state], 1) {
                    Some(it) if it > 0 && ACTIONS[state] != NO_ACTIONS => {
                        states.push(it as usize);
                        break;
                    }
                    _ => {
                        states.pop();
                    }
                }
            }
        }
    }
    lexer.wrong
}
