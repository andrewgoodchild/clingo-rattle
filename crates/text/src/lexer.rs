#[derive(Clone, PartialEq, Debug)]
pub enum Token {
    Num(i64),
    /// A lowercase name, or `not`.
    Name(String),
    Var(String),
    Str(String),
    /// `#const`, without its mark.
    Directive(String),
    /// Punctuation and operators.
    Mark(&'static str),
    /// `#script (language) code #end`, without the last `.`.
    Script(String, String),
    /// What is an error outside of a theory atom.
    Bad(String),
    End,
}

/// A token, its line, and where it starts.
pub struct Placed {
    pub token: Token,
    pub line: usize,
    pub at: usize,
    pub end: usize,
}

const MARKS: [&str; 34] = [
    ":-", ":~", "..", "**", "<=", ">=", "!=", "<>", "==", "(", ")", "{", "}", "[", "]", ",", ";", ":", ".", "+", "-",
    "*", "/", "\\", "^", "?", "&", "~", "|", "<", ">", "=", "@", "$",
];

pub fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// The text of these bytes, which came from a `&str` and were cut only beside ASCII.
pub fn text_of(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

pub fn number(bytes: &[u8], at: &mut usize, line: usize) -> Result<i64, String> {
    let radix = if bytes[*at] == b'0' && *at + 1 < bytes.len() {
        match bytes[*at + 1] {
            b'x' => 16,
            b'o' => 8,
            b'b' => 2,
            _ => 10,
        }
    } else {
        10
    };
    if radix != 10 {
        *at += 2;
    }
    let mut value: i64 = 0;
    let start = *at;
    if radix == 10 && bytes[start] == b'0' {
        // As in clingo, `01` is two numbers.
        *at += 1;
        return Ok(0);
    }
    while *at < bytes.len() {
        let digit = match (bytes[*at] as char).to_digit(radix) {
            Some(it) => it as i64,
            None => break,
        };
        value = value * radix as i64 + digit;
        if value > -(i32::MIN as i64) {
            return Err(format!("line {line}: this number doesn't fit in 32 bits"));
        }
        *at += 1;
    }
    if start == *at {
        return Err(format!("line {line}: a number needs a digit"));
    }
    Ok(value)
}

pub fn string(bytes: &[u8], at: &mut usize, line: usize) -> Result<String, String> {
    let mut out: Vec<u8> = Vec::new();
    *at += 1;
    loop {
        if *at >= bytes.len() || bytes[*at] == b'\n' {
            return Err(format!("line {line}: this string has no end"));
        }
        let b = bytes[*at];
        *at += 1;
        if b == b'"' {
            return Ok(text_of(&out));
        }
        if b != b'\\' {
            out.push(b);
            continue;
        }
        let escaped = if *at < bytes.len() { bytes[*at] } else { b'\n' };
        *at += 1;
        match escaped {
            b'n' => out.push(b'\n'),
            b'\\' => out.push(b'\\'),
            b'"' => out.push(b'"'),
            _ => return Err(format!("line {line}: unknown escape in a string")),
        }
    }
}

/// The language and the code after `#script`.
fn script(bytes: &[u8], at: &mut usize, line: &mut usize) -> Result<Token, String> {
    let first = *line;
    let fail = |what: &str| Err(format!("line {first}: {what}"));
    let skip = |at: &mut usize| {
        while *at < bytes.len() && (bytes[*at] == b' ' || bytes[*at] == b'\t') {
            *at += 1;
        }
    };
    skip(at);
    if *at >= bytes.len() || bytes[*at] != b'(' {
        return fail("`#script` needs a language in parentheses");
    }
    *at += 1;
    skip(at);
    let start = *at;
    while *at < bytes.len() && is_word(bytes[*at]) {
        *at += 1;
    }
    let language = text_of(&bytes[start..*at]);
    if !language.trim_start_matches(['_', '\'']).starts_with(|it: char| it.is_ascii_lowercase()) {
        return fail("`#script` needs a language in parentheses");
    }
    skip(at);
    if *at >= bytes.len() || bytes[*at] != b')' {
        return fail("`#script` needs a language in parentheses");
    }
    *at += 1;
    let start = *at;
    while !(bytes[*at..].starts_with(b"#end") && !bytes.get(*at + 4).is_some_and(|b| is_word(*b))) {
        if *at >= bytes.len() {
            return fail("this script has no `#end`");
        }
        if bytes[*at] == b'\n' {
            *line += 1;
        }
        *at += 1;
    }
    let code = text_of(&bytes[start..*at]);
    *at += 4;
    Ok(Token::Script(language, code))
}

/// Skips the `%* .. *%` that starts here, with others inside of it. It returns whether that has an end.
pub fn comment(bytes: &[u8], at: &mut usize, line: &mut usize) -> bool {
    let mut depth = 0;
    while *at < bytes.len() {
        let rest = &bytes[*at..];
        if rest.starts_with(b"%*") {
            depth += 1;
            *at += 2;
        } else if rest.starts_with(b"*%") {
            depth -= 1;
            *at += 2;
            if depth == 0 {
                return true;
            }
        } else if rest[0] == b'%' {
            // The rest of this line doesn't end it.
            *at += rest.iter().position(|it| *it == b'\n').unwrap_or(rest.len());
        } else {
            if rest[0] == b'\n' {
                *line += 1;
            }
            *at += 1;
        }
    }
    false
}

/// The tokens of the text.
pub fn tokens(source: &str) -> Result<Vec<Placed>, String> {
    let bytes = source.as_bytes();
    let mut out: Vec<Placed> = Vec::new();
    let (mut at, mut line) = (0, 1);
    while at < bytes.len() {
        let b = bytes[at];
        if b == b'\n' {
            line += 1;
            at += 1;
        } else if b.is_ascii_whitespace() {
            at += 1;
        } else if bytes[at..].starts_with(b"%*") {
            if !comment(bytes, &mut at, &mut line) {
                out.push(Placed { token: Token::Bad("<EOF>".to_string()), line, at, end: at + 1 });
                out.push(Placed { token: Token::End, line, at, end: at + 1 });
                return Ok(out);
            }
        } else if b == b'%' || bytes[at..].starts_with(b"#!") {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
        } else {
            let (start, first) = (at, line);
            let token = token(bytes, &mut at, &mut line)?;
            out.push(Placed { token, line: first, at: start, end: at });
        }
    }
    out.push(Placed { token: Token::End, line, at, end: at + 1 });
    Ok(out)
}

/// The token that starts here.
fn token(bytes: &[u8], at: &mut usize, line: &mut usize) -> Result<Token, String> {
    let b = bytes[*at];
    if b.is_ascii_digit() {
        return Ok(Token::Num(number(bytes, at, *line)?));
    }
    if b == b'"' {
        // In a theory atom too, but it may hold what only that allows.
        let start = *at;
        return Ok(string(bytes, at, *line).map(Token::Str).unwrap_or_else(|_| {
            // Then only the quote is wrong, and the rest is read on its own.
            *at = start + 1;
            Token::Bad("\"".to_string())
        }));
    }
    if b == b'#' {
        let start = *at + 1;
        *at += 1;
        while *at < bytes.len() && is_word(bytes[*at]) {
            *at += 1;
        }
        if &bytes[start..*at] == b"script" {
            return script(bytes, at, line);
        }
        if &bytes[start..*at] == b"sum" && *at < bytes.len() && bytes[*at] == b'+' {
            *at += 1;
        }
        return Ok(Token::Directive(match &bytes[start..*at] {
            b"infimum" => "inf".to_string(),
            b"supremum" => "sup".to_string(),
            it => text_of(it),
        }));
    }
    if is_word(b) {
        let start = *at;
        while *at < bytes.len() && is_word(bytes[*at]) {
            *at += 1;
        }
        let mut first = start;
        while first < *at && matches!(bytes[first], b'_' | b'\'') {
            first += 1;
        }
        if first == *at || !bytes[first].is_ascii_alphabetic() {
            // As in clingo, `_1` is `_` and a number.
            *at = start + 1;
            return Ok(if b == b'_' { Token::Var("_".to_string()) } else { Token::Bad("'".to_string()) });
        }
        let word = text_of(&bytes[start..*at]);
        let is_name = first < *at && bytes[first].is_ascii_lowercase();
        return Ok(if is_name { Token::Name(word) } else { Token::Var(word) });
    }
    for mark in MARKS.iter() {
        if bytes[*at..].starts_with(mark.as_bytes()) {
            *at += mark.len();
            return Ok(Token::Mark(*mark));
        }
    }
    let start = *at;
    *at += 1;
    while *at < bytes.len() && !bytes[*at].is_ascii() {
        *at += 1;
    }
    Ok(Token::Bad(text_of(&bytes[start..*at])))
}
