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
    End,
}

const MARKS: [&str; 34] = [
    ":-", ":~", "..", "**", "<=", ">=", "!=", "<>", "==", "(", ")", "{", "}", "[", "]", ",", ";", ":", ".", "+", "-",
    "*", "/", "\\", "^", "?", "&", "~", "|", "<", ">", "=", "@", "$",
];

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// The text of these bytes, which came from a `&str` and were cut only beside ASCII.
fn text_of(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn number(bytes: &[u8], at: &mut usize, line: usize) -> Result<i64, String> {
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
    while *at < bytes.len() {
        let digit = match (bytes[*at] as char).to_digit(radix) {
            Some(it) => it as i64,
            None => break,
        };
        value = value * radix as i64 + digit;
        if value > i32::MAX as i64 {
            return Err(format!("line {line}: this number doesn't fit in 32 bits"));
        }
        *at += 1;
    }
    if start == *at {
        return Err(format!("line {line}: a number needs a digit"));
    }
    Ok(value)
}

fn string(bytes: &[u8], at: &mut usize, line: usize) -> Result<String, String> {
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

/// Each token, with its line.
pub fn tokens(source: &str) -> Result<Vec<(Token, usize)>, String> {
    let bytes = source.as_bytes();
    let mut out: Vec<(Token, usize)> = Vec::new();
    let (mut at, mut line) = (0, 1);
    while at < bytes.len() {
        let b = bytes[at];
        if b == b'\n' {
            line += 1;
            at += 1;
        } else if b.is_ascii_whitespace() {
            at += 1;
        } else if bytes[at..].starts_with(b"%*") {
            let first = line;
            at += 2;
            while !bytes[at..].starts_with(b"*%") {
                if at >= bytes.len() {
                    return Err(format!("line {first}: this comment has no end"));
                }
                if bytes[at] == b'\n' {
                    line += 1;
                }
                at += 1;
            }
            at += 2;
        } else if b == b'%' {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
        } else if b.is_ascii_digit() {
            let value = number(bytes, &mut at, line)?;
            out.push((Token::Num(value), line));
        } else if b == b'"' {
            let text = string(bytes, &mut at, line)?;
            out.push((Token::Str(text), line));
        } else if b == b'#' {
            let start = at + 1;
            at += 1;
            while at < bytes.len() && is_word(bytes[at]) {
                at += 1;
            }
            if &bytes[start..at] == b"sum" && at < bytes.len() && bytes[at] == b'+' {
                at += 1;
            }
            out.push((Token::Directive(text_of(&bytes[start..at])), line));
        } else if is_word(b) {
            let start = at;
            while at < bytes.len() && is_word(bytes[at]) {
                at += 1;
            }
            let mut first = start;
            while first < at && bytes[first] == b'_' {
                first += 1;
            }
            let word = text_of(&bytes[start..at]);
            let is_name = first < at && bytes[first].is_ascii_lowercase();
            out.push((if is_name { Token::Name(word) } else { Token::Var(word) }, line));
        } else {
            let mut found = false;
            for mark in MARKS.iter() {
                if bytes[at..].starts_with(mark.as_bytes()) {
                    out.push((Token::Mark(*mark), line));
                    at += mark.len();
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(format!("line {line}: unexpected character"));
            }
        }
    }
    out.push((Token::End, line));
    Ok(out)
}
