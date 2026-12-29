#!/usr/bin/env python3
"""Compares the syntax trees that official clingo's Python module and ours give for the same programs.

    tests/trees.py PYTHON [--random 1500] [--seed 1] [--show 5]

PYTHON is one with official clingo's package, and this one has to find ours. The programs are those of tests/programs, of
clingo's own tests if build/reference has its source, and of features.py and errors.py. Each random one is broken by one or
two tokens. All nodes and their attributes have to be the same, with their places, comments and all messages.
"""
import argparse
import json
import os
import pathlib
import random
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
SMALL = 20000


def dump(it, ast):
    if isinstance(it, ast.AST):
        return [str(it.ast_type), {name: dump(value, ast) for name, value in it.items()}]
    if isinstance(it, (ast.ASTSequence, ast.StrSequence, list, tuple)):
        return [dump(one, ast) for one in it]
    if isinstance(it, ast.Location):
        return str(it)
    return repr(it)


def read():
    """What this Python's module makes of the programs that it is given."""
    from clingo import ast
    out = []
    for text in json.load(sys.stdin):
        nodes, words, said = [], [], []

        def add(it):
            nodes.append(dump(it, ast))
            words.append(str(it))

        try:
            ast.parse_string(text, add, logger=lambda code, message: said.append([str(code), message]), message_limit=1000)
            failed = ""
        except RuntimeError as error:
            failed = str(error)
        # What was given out before an error, and in which order, is up to the parser.
        out.append([failed, sorted(said)] if failed else [failed, said, nodes, words])
    json.dump(out, sys.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("python")
    parser.add_argument("--random", type=int, default=1500)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--show", type=int, default=5)
    parser.add_argument("-j", "--jobs", type=int, default=1, help="ignored, as each side is one process")
    args = parser.parse_args()
    import errors
    import features
    r = random.Random(args.seed)
    files = [*(HERE / "tests" / "programs").glob("*.lp"), *(HERE / "build" / "reference" / "clingo").rglob("*.lp")]
    texts = [it.read_text(errors="replace") for it in sorted(files) if it.stat().st_size < SMALL]
    # A file that is included would have to be there.
    whole = [it for it in dict.fromkeys([*texts, *features.PROGRAMS, *errors.MORE]) if "#include" not in it]
    small = [it for it in whole if len(it) < 600]
    broken = [errors.broken(r, small) for _ in range(args.random)]
    texts = whole + [errors.broken(r, [it]) if r.random() < .3 else it for it in broken]
    # Clingo's module has no answer to a text with a zero byte.
    texts = [it for it in texts if "\0" not in it]
    data = json.dumps(texts)
    away = {name: value for name, value in os.environ.items() if name != "PYTHONPATH"}

    def alone(text):
        """What official clingo makes of this program if it has read no other before."""
        done = subprocess.run([args.python, __file__, "--read"], input=json.dumps([text]), capture_output=True, text=True, env=away)
        return json.loads(done.stdout)[0]

    sides = [subprocess.Popen([python, __file__, "--read"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env)
             for python, env in ((sys.executable, None), (args.python, away))]
    import threading
    found = [None, None]
    ask = lambda i: found.__setitem__(i, sides[i].communicate(data)[0])
    threads = [threading.Thread(target=ask, args=(i,)) for i in (0, 1)]
    [it.start() for it in threads]
    [it.join() for it in threads]
    ours, real = map(json.loads, found)
    differ = [i for i in range(len(texts)) if ours[i] != real[i]]
    # What clingo says of a syntax error can depend on the programs that it read before. Then its first answer counts.
    wrong = [i for i in differ if ours[i] != alone(texts[i])]
    for i in wrong[: args.show]:
        print(f"--- {texts[i][:1500]}")
        for a, b in zip(ours[i], real[i]):
            if a != b and isinstance(a, list) and isinstance(b, list):
                k = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                a, b = a[k:k + 1], b[k:k + 1]
            if a != b:
                print(f" ours {str(a)[:1200]}\n real {str(b)[:1200]}")
                break
    print(f"{len(texts)} programs, {sum(1 for it in real if it[0])} with errors: {len(wrong)} differ"
          + (f", and {len(differ) - len(wrong)} only after others" if len(differ) > len(wrong) else ""))
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    if sys.argv[1:] == ["--read"]:
        read()
    else:
        main()
