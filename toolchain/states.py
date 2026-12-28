#!/usr/bin/env python3
"""Writes crates/text/src/states.rs from the parser that Bison made for clingo.

    toolchain/states.py CLINGO/libgringo/gen/src/input/nongroundgrammar/grammar.cc
"""
import ast
import pathlib
import re
import sys

NOTICE = '''//! The states of clingo's parser, for `wording`. `toolchain/states.py` wrote this file from clingo's `grammar.cc`, which
//! Bison made from clingo's grammar. That is under this license:
//!
//! The MIT License (MIT)
//!
//! Copyright 2017 Roland Kaminski
//!
//! Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated
//! documentation files (the "Software"), to deal in the Software without restriction, including without limitation the
//! rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit
//! persons to whom the Software is furnished to do so, subject to the following conditions:
//!
//! The above copyright notice and this permission notice shall be included in all copies or substantial portions of the
//! Software.
//!
//! THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
//! WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
//! COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
//! OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
'''


def table(source, name):
    inside = re.search(rf"parser::{name}_\[\] = \{{(.*?)\}};", source, re.S)[1]
    return [int(it) for it in inside.split(",") if it.strip()]


def number(source, name):
    return int(re.search(rf"parser::{name}_ = (-?\d+);", source)[1])


def shown(name):
    """What a message calls a token, as `yytnamerr_` has it."""
    if not name.startswith('"'):
        return name
    inside = name[1:-1].replace("\\\\", "\0")
    return name if re.search(r"[',\\]", inside) else inside.replace("\0", "\\")


def rule(source, text):
    """The number of the rule that Bison describes like this."""
    return int(re.search(rf"case (\d+): // {re.escape(text)}\n", source)[1])


def written(about, name, kind, values):
    lines, line = [f"/// {about}", f"pub static {name}: [{kind}; {len(values)}] = ["], "   "
    for it in values:
        if len(line) + len(it) + 2 > 120:
            lines.append(line)
            line = "   "
        line += f" {it},"
    return "\n".join(lines + [line, "];"])


def main():
    source = pathlib.Path(sys.argv[1]).read_text()
    names = re.search(r"parser::yytname_\[\] = \{(.*?)\};", source, re.S)[1]
    names = [ast.literal_eval(it) for it in re.findall(r'"(?:[^"\\]|\\.)*"', names)]
    tokens = names[: names.index("$accept")]
    parts = [NOTICE]
    for about, name, value in [
        ("In `ACTIONS`, for a state that needs no next token.", "NO_ACTIONS", number(source, "yypact_ninf")),
        ("In `TABLE`, for an error.", "WRONG", number(source, "yytable_ninf")),
        ("The state in which all is read.", "DONE", int(re.search(r"\byyfinal_ = (\d+)", (pathlib.Path(sys.argv[1]).parent / "grammar.hh").read_text())[1])),
        ("The rule for a lone `.`, which is an error.", "LONE", rule(source, 'statement: "."')),
        ("The rules that change how theories are read.", "TO_THEORY", rule(source, "enable_theory_lexing: %empty")),
        ("", "TO_DEFINITION", rule(source, "enable_theory_definition_lexing: %empty")),
        ("", "TO_NORMAL", rule(source, "disable_theory_lexing: %empty")),
    ]:
        parts.append((f"/// {about}\n" if about else "") + f"pub const {name}: i16 = {value};")
    parts.append(written("What messages call the tokens.", "NAMES", "&str", ['"' + shown(it).replace("\\", "\\\\").replace('"', '\\"') + '"' for it in tokens]))
    for about, name, other in [
        ("Where the actions of each state start in `TABLE`.", "ACTIONS", "yypact"),
        ("What each state does with any other token: a rule, or 0 for an error.", "DEFAULTS", "yydefact"),
        ("Where the next states after each kind of phrase start in `TABLE`.", "NEXT", "yypgoto"),
        ("The next state after each kind of phrase, where `TABLE` has none.", "NEXT_DEFAULTS", "yydefgoto"),
        ("States to go to, and rules as negative numbers.", "TABLE", "yytable"),
        ("The token or the state that each entry of `TABLE` is for.", "CHECK", "yycheck"),
        ("The kind of phrase that each rule gives, counted on from the tokens.", "KINDS", "yyr1"),
        ("How many tokens and phrases each rule takes.", "LENGTHS", "yyr2"),
    ]:
        parts.append(written(about, name, "i16", [str(it) for it in table(source, other)]))
    target = pathlib.Path(__file__).resolve().parent.parent / "crates/text/src/states.rs"
    target.write_text("\n".join(parts[:1]) + "\n" + "\n\n".join(parts[1:]) + "\n")


if __name__ == "__main__":
    main()
