#!/usr/bin/env python3
"""Checks the code that the patched Rattle compiler makes, with random programs.

    tests/codegen.py [COMPILER] [--random N] [--seed S] [--jobs N]

COMPILER is the one of toolchain/libraries.sh if it isn't given. Its patch has a part that gives registers to variables and
shortens the code, and a mistake there could make any program wrong. Each program here is valid Rust too, so what it prints
has to be the same as with `rustc`, which has to be installed. Programs that differ are kept in build/codegen.
"""
import argparse
import random
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
LIBRARY = HERE / "toolchain" / "libraries" / "rattle" / "library"
CRATES = {"core": "", "os": ",core", "global": ",core", "access": ",core,os", "alloc": ",core,global",
          "heap": ",core,os,access,alloc", "std": ",core,os,access,heap,global,alloc"}
T = ['u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64', 'usize', 'u128', 'i128']


class Gen:
    """Functions with numbers of all sizes, loops, calls, and at times more variables than there are registers."""

    def __init__(g, r): g.r, g.n, g.funcs = r, 0, []
    def lit(g, t):
        bits = 64 if t == 'usize' else int(t[1:]); v = g.r.choice([0, 1, 2, 7, 255, 4095, 4096, 65535, g.r.getrandbits(bits)]) % 2**(bits - 1)
        return f'{v}{t}'
    def var(g, env, t):
        c = [n for n, (u, _) in env.items() if u == t]
        return g.r.choice(c) if c and g.r.random() < .85 else g.lit(t)
    def expr(g, env, t, d):
        r = g.r; k = r.random()
        if d == 0 or k < .15: return g.var(env, t)
        a = lambda: g.expr(env, t, d - 1)
        if k < .5: return f'{a()}.{r.choice(["wrapping_add", "wrapping_sub", "wrapping_mul"])}({a()})'
        if k < .62: return f'({a()} {r.choice("&|^")} {a()})'
        if k < .68:
            w = 64 if t == 'usize' else int(t[1:]); return f'({a()} {r.choice(["<<", ">>"])} ({g.expr(env, "u32", d - 1)} % {w}u32))'
        if k < .73: return f'({a()} {r.choice("/%")} ({g.var(env, t)} & 63{t} | 1{t}))' if t[0] == 'u' else f'{a()}.wrapping_neg()'
        if k < .84: s = r.choice(T); return f'(({g.expr(env, s, d - 1)}) as {t})'
        if k < .92: return f'(if {g.cond(env, d - 1)} {{ {a()} }} else {{ {a()} }})'
        if t == 'u64' and k < .97: return f'v[({g.expr(env, "usize", d - 1)} % 8usize)]'
        f = [x for x in g.funcs if x[1] == t]
        if f and env.get('__calls', (0, 1))[1]:
            n, _, ps = r.choice(f); return f'{n}(v, {", ".join(g.expr(env, p, 0) for p in ps)})'
        return a()
    def cond(g, env, d):
        t = g.r.choice(T); c = f'{g.expr(env, t, d)} {g.r.choice(["<", "<=", "==", "!=", ">", ">="])} {g.expr(env, t, d)}'
        return c if g.r.random() < .8 else f'({c}) {g.r.choice(["&&", "||"])} ({g.expr(env, "u32", 0)} != {g.expr(env, "u32", 0)})'
    def block(g, env, depth, size, loops):
        out, env = [], dict(env); r = g.r
        for _ in range(size):
            k = r.random(); muts = [n for n, (_, m) in env.items() if m and n != '__calls']
            if k < .3 or not muts:
                g.n += 1; t = r.choice(T); out.append(f'let mut x{g.n}: {t} = {g.expr(env, t, 2)};'); env[f'x{g.n}'] = (t, True)
            elif k < .62: n = r.choice(muts); out.append(f'{n} = {g.expr(env, env[n][0], 3)};')
            elif k < .72: out.append(f'v[({g.expr(env, "usize", 1)} % 8usize)] = {g.expr(env, "u64", 2)};')
            elif k < .84 and depth: out.append(f'if {g.cond(env, 1)} {{ {g.block(env, depth - 1, 3, loops)} }} else {{ {g.block(env, depth - 1, 2, loops)} }}')
            elif depth and loops < 2:
                g.n += 1; i = f'i{g.n}'; e = dict(env); e[i] = ('usize', False)
                stop = f'if {g.cond(e, 1)} {{ {r.choice(["break", "continue"])}; }}' if r.random() < .5 else ''
                out.append(f'for {i} in 0usize..{r.randint(1, 9)} {{ {g.block(e, depth - 1, 3, loops + 1)} {stop} {g.block(e, depth - 1, 1, loops + 1)} }}')
        return ' '.join(out) + ' ' + ' '.join(f'v[{r.randrange(8)}] ^= {n} as u64;' for n, (_, m) in env.items() if m and r.random() < .5)
    def program(g, count):
        text = []
        for i in range(count):
            t = g.r.choice(T); ps = [g.r.choice(T) for _ in range(g.r.randint(0, 7))]; env = {f'p{j}': (p, True) for j, p in enumerate(ps)}
            keep = g.funcs; g.funcs = keep[-3:] if i % 3 else []   # no deep chains of calls
            # Many variables that all live to the end, more than there are registers.
            first, last = [], []
            for _ in range(g.r.choice([0, 0, 8, 20, 45, 90])):
                g.n += 1; u = g.r.choice(T); first.append(f'let mut x{g.n}: {u} = {g.expr(env, u, 1)};'); env[f'x{g.n}'] = (u, True)
                last.append(f'v[{g.r.randrange(8)}] = v[{g.r.randrange(8)}].rotate_left(7) ^ (x{g.n} as u64);')
            g.r.shuffle(last)
            body = ' '.join(first) + ' ' + g.block(env, 3, g.r.randint(3, 9), 0) + ' ' + ' '.join(last); g.funcs = keep
            env2 = {n: x for n, x in env.items()}
            text.append(f'#[inline(never)]\nfn f{i}(v: &mut [u64; 8]{"".join(f", mut p{j}: {p}" for j, p in enumerate(ps))}) -> {t} {{ {body} {g.expr({**env2}, t, 1)} }}')
            g.funcs.append((f'f{i}', t, ps))
        main = ['let mut v: [u64; 8] = [1, 2, 3, 5, 8, 13, 1 << 40, u64::MAX];']
        for n, t, ps in g.funcs:
            for _ in range(3): main.append(f'let o = {n}(&mut v, {", ".join(g.lit(p) for p in ps)}); println!("{n} {{}} {{}} {{}}", o, v[0], v[7]);')
        return '\n'.join(text) + '\nfn main() {\n' + '\n'.join(main) + '\n}\n'


def compare(seed, args):
    folder = Path(tempfile.mkdtemp(prefix=f"{seed}-", dir=args.out))
    main = folder / "main.rs"
    main.write_text("#![allow(warnings)]\n" + Gen(random.Random(seed)).program(args.functions))
    builds = {
        "ours": [args.compiler, "build", "--unproved", "--target", "arm64-macos", "-O3", "--crate-name", "app", "--output", folder / "ours",
                 "--library-crates", ",".join(CRATES), *(f"{name}={LIBRARY}/{name}/src/lib.rt{below}" for name, below in CRATES.items()),
                 f"app={main},core,os,std"],
        "rustc": ["rustc", "-O", "-Coverflow-checks=off", "-o", folder / "rustc", main],
    }
    said = []
    # `rustc` is first, since a program that takes long with it says nothing about ours.
    for name, words in reversed(builds.items()):
        built = subprocess.run(words, capture_output=True, text=True)
        if built.returncode != 0:
            return f"{name} can't build {main}: {built.stderr[-600:]}"
        try:
            ran = subprocess.run([folder / name], capture_output=True, text=True, timeout=5 if name == "rustc" else 30)
        except subprocess.TimeoutExpired:
            if name == "rustc":
                shutil.rmtree(folder)
                return None
            return f"{main} takes too long with {name}"
        said.append((ran.returncode, ran.stdout))
    if said[0] != said[1]:
        return f"{main} differs"
    shutil.rmtree(folder)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("compiler", nargs="?", type=Path, default=HERE / "toolchain" / "libraries" / "build" / "stage5" / "rattle")
    parser.add_argument("--random", type=int, default=20)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--functions", type=int, default=20, help="how many each program has")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    args.out = HERE / "build" / "codegen"
    args.out.mkdir(parents=True, exist_ok=True)
    wrong = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for problem in pool.map(lambda it: compare(it, args), range(args.seed * 1000, args.seed * 1000 + args.random)):
            if problem:
                wrong += 1
                print(problem, flush=True)
    print(f"{args.random} programs: {wrong} wrong")
    sys.exit(wrong != 0)


if __name__ == "__main__":
    main()
