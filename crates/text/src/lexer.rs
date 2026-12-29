//! Splits a program's text into tokens, as clingo's lexer does. A `#theory` has rules of its own, and so do theory atoms, so
//! whoever reads the tokens says which mode is next.

/// What the lexer reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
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

/// From a line and a column to another. Both start with 1, and columns count characters.
pub type Loc = ((usize, usize), (usize, usize));

#[derive(Clone, Copy, Debug)]
pub struct Token {
    /// What clingo's messages call it, such as `<IDENTIFIER>`.
    pub name: &'static str,
    pub loc: Loc,
    /// Its bytes in the source.
    pub at: usize,
    pub end: usize,
}

/// A comment, with where it is in the source.
#[derive(Clone, Copy, Debug)]
pub struct Comment {
    pub loc: Loc,
    pub at: usize,
    pub end: usize,
    pub is_block: bool,
}

/// How far the lexer is.
#[derive(Clone, Copy)]
pub struct Point {
    at: usize,
    line: usize,
    column: usize,
    /// Up to where `column` counts.
    counted: usize,
    script: Script,
    wrong: usize,
}

pub struct Lexer<'a> {
    bytes: &'a [u8],
    now: Point,
    /// Where the token starts. What is no token is a part of the next one.
    from: (usize, usize),
    first: usize,
    pub mode: Mode,
    /// What is no token.
    pub wrong: Vec<String>,
    pub comments: Vec<Comment>,
    /// Comments before this place were seen already.
    commented: usize,
}

const KEYWORDS: [&str; 24] = [
    "#include", "#edge", "#heuristic", "#project", "#show", "#const", "#minimize", "#maximize", "#program", "#external", "#defined", "#true", "#false", "#sum",
    "#sum+", "#count", "#min", "#max", "#theory", "#inf", "#sup", "#infimum", "#supremum", "#script",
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

/// What the digits of such a token say, or `None` if that is far too much.
pub fn value(text: &str) -> Option<i64> {
    let (radix, digits) = match text.get(..2) {
        Some("0x") => (16, &text[2..]),
        Some("0o") => (8, &text[2..]),
        Some("0b") => (2, &text[2..]),
        _ => (10, text),
    };
    i64::from_str_radix(digits, radix).ok()
}

/// What a string with these quotes says.
pub fn unquoted(text: &str) -> String {
    let inner = &text[1..text.len() - 1];
    if !inner.contains('\\') {
        return inner.to_string();
    }
    let (mut out, mut is_escaped) = (String::new(), false);
    for it in inner.chars() {
        match it {
            '\\' if !is_escaped => {
                is_escaped = true;
                continue;
            }
            'n' if is_escaped => out.push('\n'),
            _ => out.push(it),
        }
        is_escaped = false;
    }
    out
}

/// The text of these bytes, which came from a `&str` and were cut only beside ASCII.
fn text_of(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// A place as clingo writes it.
pub fn shown((from, to): Loc) -> String {
    let end = if from == to { String::new() } else if from.0 == to.0 { format!("-{}", to.1) } else { format!("-{}:{}", to.0, to.1) };
    format!("{}:{}{end}", from.0, from.1)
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
    pub fn new(source: &'a str) -> Lexer<'a> {
        Lexer {
            bytes: source.as_bytes(),
            now: Point { at: 0, line: 1, column: 1, counted: 0, script: Script::Outside, wrong: 0 },
            from: (1, 1),
            first: 0,
            mode: Mode::Normal,
            wrong: Vec::new(),
            comments: Vec::new(),
            commented: 0,
        }
    }

    pub fn point(&self) -> Point {
        Point { wrong: self.wrong.len(), ..self.now }
    }

    /// Goes back, to read the same in another mode.
    pub fn go_back(&mut self, to: Point) {
        self.now = to;
        self.wrong.truncate(to.wrong);
    }

    fn here(&mut self) -> (usize, usize) {
        let it = &mut self.now;
        it.column += self.bytes[it.counted..it.at].iter().filter(|it| **it & 0xC0 != 0x80).count();
        it.counted = it.at;
        (it.line, it.column)
    }

    fn begin(&mut self) {
        self.from = self.here();
        self.first = self.now.at;
    }

    fn end_line(&mut self) {
        let it = &mut self.now;
        it.at += 1;
        (it.line, it.column, it.counted) = (it.line + 1, 1, it.at);
    }

    /// Notes that these bytes are no token.
    fn refuse(&mut self, length: usize) {
        self.now.at += length;
        let what = text_of(&self.bytes[self.first..self.now.at]);
        let loc = (self.from, self.here());
        self.note(loc, &format!("lexer error, unexpected {what}"));
    }

    pub fn note(&mut self, loc: Loc, what: &str) {
        self.wrong.push(format!("{}: error: {what}", shown(loc)));
    }

    /// The end of the text, which is a character of its own.
    fn end(&mut self, is_open: bool) -> Token {
        // The last line always has an end.
        let line = if self.here().1 > 1 { self.now.line + 1 } else { self.now.line };
        let loc = ((line, 1), (line, 2));
        if is_open {
            self.note(loc, "lexer error, unexpected <EOF>");
        }
        Token { name: "EOF", loc, at: self.now.at, end: self.now.at }
    }

    /// Skips a comment. It returns whether that has an end.
    fn comment(&mut self) -> bool {
        self.begin();
        let mut depth = 0;
        loop {
            let rest = &self.bytes[self.now.at..];
            if rest.is_empty() {
                return depth == 0;
            }
            if rest.starts_with(b"%*") {
                depth += 1;
                self.now.at += 2;
            } else if rest.starts_with(b"*%") && depth > 0 {
                depth -= 1;
                self.now.at += 2;
                if depth == 0 {
                    self.keep(true);
                    return true;
                }
            } else if rest[0] == b'%' || depth == 0 {
                let length = count(rest, |it| it != b'\n');
                let trimmed = rest[..length].iter().rposition(|it| *it != b'\r').map_or(0, |it| it + 1);
                if depth == 0 {
                    self.now.at += trimmed;
                    self.keep(false);
                    self.now.at += length - trimmed;
                    if self.now.at < self.bytes.len() {
                        self.end_line();
                    }
                    return true;
                }
                self.now.at += length;
            } else if rest[0] == b'\n' {
                self.end_line();
            } else {
                self.now.at += 1;
            }
        }
    }

    /// Notes the comment that ends here.
    fn keep(&mut self, is_block: bool) {
        if self.first >= self.commented {
            let loc = (self.from, self.here());
            self.comments.push(Comment { loc, at: self.first, end: self.now.at, is_block });
            self.commented = self.now.at;
        }
    }

    pub fn next(&mut self) -> Token {
        self.begin();
        if self.now.script == Script::Code {
            while !self.bytes[self.now.at..].starts_with(b"#end") {
                match self.bytes.get(self.now.at) {
                    None => return self.end(true),
                    Some(b'\n') => self.end_line(),
                    Some(_) => self.now.at += 1,
                }
            }
            self.now.at += 4;
            self.now.script = Script::Outside;
            return self.found("<CODE>");
        }
        loop {
            let rest = &self.bytes[self.now.at..];
            if rest.is_empty() {
                return self.end(false);
            }
            let b = rest[0];
            if b == b'\n' {
                self.end_line();
                self.begin();
            } else if matches!(b, b'\t' | b'\r' | b' ') {
                self.now.at += 1;
                self.begin();
            } else if b == b'%' || rest.starts_with(b"#!") {
                if !self.comment() {
                    return self.end(true);
                }
                // Clingo reads on as if nothing had come before.
                self.now.script = Script::Outside;
                self.begin();
            } else if let Some((name, length)) = self.token(rest) {
                self.now.at += length;
                let mut out = self.found(name);
                if name == "<SCRIPT>" {
                    self.now.script = Script::Language;
                } else if name == ")" && self.now.script == Script::Language {
                    self.now.script = Script::Code;
                    self.now.at += count(&self.bytes[self.now.at..], |it| matches!(it, b'\t' | b'\r' | b' '));
                    // Clingo says that it is where the code starts.
                    self.begin();
                    out.loc = (self.from, self.from);
                }
                return out;
            } else if b == b'#' {
                self.refuse(1 + count(&rest[1..], |it| it.is_ascii_alphanumeric() || it == b'_'));
            } else {
                self.refuse(if b.is_ascii() { 1 } else { count(rest, |it| !it.is_ascii()) });
            }
        }
    }

    fn found(&mut self, name: &'static str) -> Token {
        Token { name, loc: (self.from, self.here()), at: self.first, end: self.now.at }
    }

    /// The name and the length of the token that starts here, if one does.
    fn token(&self, rest: &[u8]) -> Option<(&'static str, usize)> {
        let b = rest[0];
        let is_normal = self.mode == Mode::Normal;
        if self.now.script == Script::Language {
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
            Mode::Normal => return mark(rest),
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
        mark(&rest[..1])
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

/// The mark that starts here, by its name, and its length.
fn mark(rest: &[u8]) -> Option<(&'static str, usize)> {
    let next = rest.get(1).copied().unwrap_or(0);
    let two = match (rest[0], next) {
        (b':', b'-') => ":-",
        (b':', b'~') => ":~",
        (b'.', b'.') => "..",
        (b'*', b'*') => "**",
        (b'<', b'=') => "<=",
        (b'>', b'=') => ">=",
        (b'=', b'=') => "=",
        (b'!', b'=') | (b'<', b'>') => "!=",
        _ => "",
    };
    if !two.is_empty() {
        return Some((two, 2));
    }
    let one = match rest[0] {
        b';' => ";",
        b'.' => ".",
        b':' => ":",
        b',' => ",",
        b'|' => "|",
        b'[' => "[",
        b']' => "]",
        b'(' => "(",
        b')' => ")",
        b'{' => "{",
        b'}' => "}",
        b'+' => "+",
        b'-' => "-",
        b'\\' => "\\",
        b'*' => "*",
        b'>' => ">",
        b'<' => "<",
        b'=' => "=",
        b'/' => "/",
        b'@' => "@",
        b'&' => "&",
        b'^' => "^",
        b'~' => "~",
        b'?' => "?",
        _ => return None,
    };
    Some((one, 1))
}
