#!/usr/bin/env python3
"""Checks the code that the compilers of our fork of Rattle make, with random programs.

    tests/codegen.py [COMPILER] [--random N] [--seed S] [--jobs N]

Without COMPILER, it checks the fork's usual compiler, and also the second, optimizing one if that is built. Both have a
part that gives registers to variables and shortens the code, and a mistake there could make any program wrong. Each program
here is valid Rust too, so what it prints has to be the same as with `rustc`, which has to be installed. Programs that
differ are kept in build/codegen.
"""
import argparse
import os
import random
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
FORK = Path(os.environ.get("RATTLE_FORK", HERE.parent / "rattle")).resolve()
LIBRARY = FORK / "rattle" / "library"
OPTIMIZING = FORK / "build" / "optimizing" / "rattle"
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
        if k < .705: return f'({a()} {r.choice("/%")} {2 ** r.randrange(6)}{t})' if t[0] == 'u' else f'{a()}.wrapping_mul({2 ** r.randrange(6)}{t})'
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
            elif k < .69: out.append(g.pair(env))
            elif k < .76: out.append(f'v[({g.expr(env, "usize", 1)} % 8usize)] = {g.expr(env, "u64", 2)};')
            elif k < .86 and depth: out.append(f'if {g.cond(env, 1)} {{ {g.block(env, depth - 1, 3, loops)} }} else {{ {g.block(env, depth - 1, 2, loops)} }}')
            elif depth and loops < 2:
                g.n += 1; i = f'i{g.n}'; e = dict(env); e[i] = ('usize', False)
                stop = f'if {g.cond(e, 1)} {{ {r.choice(["break", "continue"])}; }}' if r.random() < .5 else ''
                out.append(f'for {i} in 0usize..{r.randint(1, 9)} {{ {g.block(e, depth - 1, 3, loops + 1)} {stop} {g.block(e, depth - 1, 1, loops + 1)} }}')
        return ' '.join(out) + ' ' + ' '.join(f'v[{r.randrange(8)}] ^= {n} as u64;' for n, (_, m) in env.items() if m and r.random() < .5)
    def pair(g, env):
        """Makes a pair or an `Option`, changes and copies it, and takes it apart."""
        r = g.r; g.n += 1; n = f'q{g.n}'; a, b = r.choice([('u32', 'u32'), ('u32', 'u32'), ('u8', 'u32'), ('u16', 'u16'), ('i32', 'u8'), ('u8', 'u8'), ('u64', 'u32')])
        x, y = g.expr(env, a, 1), g.expr(env, b, 1); at = lambda: f'v[{r.randrange(8)}]'
        if r.random() < .3:
            return f'let mut {n}: Option<{a}> = if {g.cond(env, 1)} {{ Some({x}) }} else {{ None }}; if {g.cond(env, 1)} {{ {n} = None; }} if let Some(it) = {n} {{ {at()} ^= it as u64; }}'
        if r.random() < .7:
            # From an array they come and go as a whole, and what is between is in parts.
            place = lambda: f'{n}[({r.choice([at(), "i", "(i + 1)"])} % 6) as usize]'; e = {**env, 'i': ('u64', False), 'it.0': (a, False), 'it.1': (b, False)}
            some = [f'{place()} = ({g.expr(e, a, 1)}, it.1);', f'{place()} = (it.0, {g.expr(e, b, 1)});', f'if {g.cond(e, 1)} {{ {place()} = it; }}', f'{at()} ^= it.0 as u64;', f'{at()} = {at()}.wrapping_add(it.1 as u64);',
                    f'it.0 = {g.expr(e, a, 1)};', f'it.1 = {g.expr(e, b, 1)};', f'let old = it; it = {place()}; {at()} ^= old.0 as u64; {place()} = (old.0, it.1);', f'if {g.cond(e, 1)} {{ {r.choice(["break", "continue"])}; }}']
            body = ' '.join(r.choice(some) for _ in range(r.randint(3, 9)))
            return f'let mut {n} = [({x}, {y}); 6]; for i in 0..{r.randint(3, 30)}u64 {{ let mut it = {place()}; {body} }} for it in {n}.iter() {{ {at()} = {at()}.rotate_left(9) ^ it.0 as u64 ^ (it.1 as u64) << 7; }}'
        some = [f'{n}.0 = {n}.0.wrapping_add({x});', f'{n}.1 ^= {y};', f'let {n}c = {n}; {at()} ^= {n}c.1 as u64;', f'{n} = ({x}, {n}.1);', f'{at()} = {at()}.wrapping_add({n}.0 as u64);',
                f'if {g.cond(env, 1)} {{ {n}.1 = {y}; }}', f'for i in 0..{r.randint(2, 6)}u32 {{ {n}.0 = {n}.0.wrapping_mul(3 as {a}).wrapping_add({n}.1 as {a}); {n}.1 = {n}.1.wrapping_add(i as {b}); }}']
        return f'let mut {n}: ({a}, {b}) = ({x}, {y}); ' + ' '.join(r.choice(some) for _ in range(r.randint(2, 6))) + f' {at()} ^= {n}.0 as u64; {at()} = {at()}.rotate_left(9) ^ {n}.1 as u64;'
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
            if g.r.random() < .25:
                # A frame so large that one instruction doesn't reach all of it, with variables on both sides of the array.
                size = g.r.choice([700, 4200, 6000, 9000]); big = f'big[(p % {size}u64) as usize]'
                first.insert(g.r.randint(0, len(first)), f'let mut big = [3u64; {size}]; let mut p: u64 = v[1];')
                last.append(f'for i in 0..40u64 {{ p = p.wrapping_mul(31).wrapping_add(i); {big} = {big}.rotate_left(5) ^ v[(i % 8) as usize]; v[2] ^= {big}; }}')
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
    }
    if args.has_optimizing:
        script = FORK / "rattle" / "bootstrap" / "macos" / "optimizing" / "compile.py"
        builds["optimizing"] = [sys.executable, "-B", script, "-j", "2", folder / "optimizing", f"app={main},core,os,std"]
    # `rustc` is first, since a program that takes long with it says nothing about ours.
    builds = {"rustc": ["rustc", "-O", "-Coverflow-checks=off", "-o", folder / "rustc", main], **builds}
    expected = None
    for name, words in builds.items():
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
        said = (ran.returncode, ran.stdout)
        if name == "rustc":
            expected = said
        elif said != expected:
            return f"{main} differs with {name}"
    shutil.rmtree(folder)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("compiler", nargs="?", type=Path)
    parser.add_argument("--random", type=int, default=20)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--functions", type=int, default=20, help="how many each program has")
    parser.add_argument("-j", "--jobs", type=int, default=4)
    args = parser.parse_args()
    args.has_optimizing = args.compiler is None and OPTIMIZING.exists()
    args.compiler = args.compiler or FORK / "build" / "rattle"
    args.out = HERE / "build" / "codegen"
    args.out.mkdir(parents=True, exist_ok=True)
    wrong = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        for problem in pool.map(lambda it: compare(it, args), range(args.seed * 1000, args.seed * 1000 + args.random)):
            if problem:
                wrong += 1
                print(problem, flush=True)
    print(f"{args.random} programs with {'both compilers' if args.has_optimizing else 'one compiler'}: {wrong} wrong")
    sys.exit(wrong != 0)


if __name__ == "__main__":
    main()
