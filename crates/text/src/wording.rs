//! What clingo says about a text with syntax errors. This is for messages only: the parser has refused the text before. It
//! takes the same steps as clingo's own parser, whose states are in `states`, but builds nothing.

use crate::lexer::{Lexer, Mode};
use crate::states::{
    ACTIONS, CHECK, DEFAULTS, DONE, KINDS, LENGTHS, LONE, NAMES, NEXT, NEXT_DEFAULTS, NO_ACTIONS, TABLE, TO_DEFINITION, TO_NORMAL, TO_THEORY, WRONG,
};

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
    let mut lexer = Lexer::new(source);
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
                None => {
                    let it = lexer.next();
                    (if it.name == "," { "\",\"" } else { it.name }, it.loc)
                }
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
