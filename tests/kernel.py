#!/usr/bin/env python3
"""Has other kernels than Lean's own check the theorems that `groundcheck` rests on. Build `lean/` first.

    kernel.py [--update]

The theorems and all that they use, also from Lean's library, are written out and read by nanoda, a kernel in Rust that
shares no code with Lean's. It allows only Lean's three standard axioms. Lean's own kernel then goes through the modules
again from what `lake build` left. Both come with Lean. To see that nanoda would notice, it also gets a false theorem from
an axiom of its own, and a theorem whose proof was swapped for another's.

No kernel knows what a theorem should say. So what ours say, and each definition that this rests on, has to be what
`statements.txt` has. After a change that is meant, --update writes that file again, for a person to read what is different.
"""
import argparse
import difflib
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
STATEMENTS = HERE / "statements.txt"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = [
    "Grounding.checkTask_sound", "Grounding.Cert.checkAnswers_shown", "Grounding.Cert.checkAnswers_sound",
    "Grounding.Cert.checkAnswers_empty", "Grounding.Cert.checkAnswers_some", "Grounding.Cert.checkAnswers_optimum",
    "Grounding.Cert.checkAnswers_optima", "Grounding.Parse.shown_of_read", "Grounding.Parse.shown_injective",
    "Grounding.Parse.not_both_of_read", "Grounding.Select.mem_of_selected",
    "Grounding.Program.stable_iff_equilibrium", "Grounding.Program.stable_iff_ferraris", "LeanASP.stable_iff",
    "LeanASP.stableD_iff", "LeanASP.equilibrium_iff", "Grounding.ground_sound",
    "Grounding.Conflict.checkConflict_sound", "Grounding.Conflict.checkClash_sound", "Grounding.Conflict.only_mono",
]
# The programs that they are about. Whether these do what they should is what the theorems say.
PROGRAMS = [
    "Grounding.checkTask", "Grounding.Cert.checkAnswers", "Grounding.Parse.task", "Grounding.Parse.taskOk", "Grounding.ground",
    "Grounding.Conflict.checkConflict", "Grounding.Conflict.checkClash",
]
# A theorem, and others with its name, of which only the first says the same.
SMALL = "def small (n : Nat) : Prop := n < 3\ntheorem same (n : Nat) (h : n = 1) : small n := by subst h; unfold small; decide\n"
CHANGED = {
    "another proof": (True, SMALL.replace("by subst h; unfold small; decide", "h ▸ (Nat.lt_add_of_pos_right (by decide) : 1 < 1 + 2)")),
    "one more condition": (False, SMALL.replace("(h : n = 1)", "(h : n = 1) (_ : n = 2)")),
    "a definition that says less": (False, SMALL.replace("n < 3", "n < 4")),
    "a definition that says nothing": (False, SMALL.replace("n < 3", "True").replace("by subst h; unfold small; decide", "trivial")),
}
FALSE = "axiom wrong : False\ntheorem bad : 1 = 2 := wrong.elim\n"


def run(words, **more):
    return subprocess.run([str(it) for it in words], cwd=LEAN, capture_output=True, text=True, timeout=100, **more)


def nanoda(tools, folder, name, text):
    """Whether it accepts this, and what it says."""
    file, config = Path(folder, f"{name}.export"), Path(folder, f"{name}.json")
    file.write_text(text)
    config.write_text(json.dumps({
        "export_file_path": str(file), "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True, "num_threads": 2,
        "nat_extension": True, "string_extension": True, "print_success_message": True}))
    done = run([tools / "nanoda_bin", config])
    said = (done.stdout + done.stderr).strip()
    return done.returncode == 0 and "no typechecker errors" in said, said


def says(module, theorems, programs=(), path=None):
    """What these theorems say, with the definitions that they use."""
    words = ["lake", "env", *(["env", f"LEAN_PATH={path}"] if path else []), "lean", "--run", HERE / "statements.lean", module]
    done = run([*words, *(f"-{it}" for it in programs), *theorems])
    if done.returncode != 0 or done.stderr.strip():
        sys.exit(f"what the theorems say can't be printed: {(done.stdout + done.stderr)[-2000:]}")
    return done.stdout


def small(folder, name, text):
    """What the theorem in this text says."""
    place = Path(folder, name)
    place.mkdir()
    Path(place, "Small.lean").write_text(text)
    made = run(["lake", "env", "lean", "-R", place, "-o", place / "Small.olean", place / "Small.lean"])
    if made.returncode != 0:
        sys.exit(f"{name} can't be compiled: {made.stdout}{made.stderr}")
    return says("Small", ["same"], path=place)


def compare(text):
    """Prints how this differs from what the theorems should say, and returns whether it does."""
    wanted = STATEMENTS.read_text() if STATEMENTS.exists() else ""
    changes = list(difflib.unified_diff(wanted.splitlines(), text.splitlines(), "statements.txt", "now", lineterm="", n=1))
    print(f"what they say: {'CHANGED' if changes else 'the same as in statements.txt'}")
    if changes:
        print("\n".join(changes[:60]))
        print("If this is meant, run `tests/kernel.py --update`, and read what `git diff tests/statements.txt` shows.")
    return bool(changes)


def swapped(text):
    """The same declarations, but the last theorem has the proof of another one."""
    lines = text.strip().split("\n")
    its = [i for i, it in enumerate(lines) if it.startswith('{"thm":')]
    last, other = json.loads(lines[its[-1]]), json.loads(lines[its[len(its) // 2]])
    last["thm"]["value"] = other["thm"]["value"]
    lines[its[-1]] = json.dumps(last)
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--update", action="store_true")
    if parser.parse_args().update:
        STATEMENTS.write_text(says("Grounding", THEOREMS, PROGRAMS))
        return
    tools = Path(run(["lake", "env", "lean", "--print-prefix"]).stdout.strip()) / "bin"
    if missing := [it for it in ("nanoda_bin", "leanexport", "leanchecker") if not (tools / it).exists()]:
        sys.exit(f"{tools} lacks {', '.join(missing)}")
    wrong = 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(2) as pool:
        def own():
            modules = ["Grounding." + it.stem for it in sorted((LEAN / "Grounding").glob("*.lean"))]
            return len(modules), run(["lake", "env", tools / "leanchecker", *modules])

        again = pool.submit(own)
        wrong += compare(says("Grounding", THEOREMS, PROGRAMS))
        first = small(folder, "first", SMALL)
        for name, (is_same, text) in CHANGED.items():
            noticed = small(folder, name.replace(" ", "-"), text) != first
            print(f"a small theorem with {name}: {'says something else' if noticed else 'says the same'}{', which is WRONG' if noticed == is_same else ''}")
            wrong += noticed == is_same
        done = run(["lake", "env", tools / "leanexport", "Grounding", "--", *THEOREMS])
        if done.returncode != 0 or done.stderr.strip():
            sys.exit(f"the theorems can't be written out: {done.stderr[-2000:]}")
        fine, said = nanoda(tools, folder, "ours", done.stdout)
        print(f"nanoda {'accepts' if fine else 'REFUSES'} {len(THEOREMS)} theorems: {said.split(',')[0]}")
        wrong += not fine

        fine, said = nanoda(tools, folder, "swapped", swapped(done.stdout))
        print(f"ours with another's proof: {'ACCEPTED' if fine else 'refused'}")
        wrong += fine

        Path(folder, "Wrong.lean").write_text(FALSE)
        made = run(["lake", "env", "lean", "-R", folder, "-o", f"{folder}/Wrong.olean", f"{folder}/Wrong.lean"])
        text = run(["env", f"LEAN_PATH={folder}", tools / "leanexport", "Wrong", "--", "bad"])
        if made.returncode != 0 or '"thm"' not in text.stdout:
            sys.exit(f"the false theorem can't be written out: {made.stdout}{made.stderr}{text.stderr}")
        fine, said = nanoda(tools, folder, "wrong", text.stdout)
        print(f"a false one from an axiom: {'ACCEPTED' if fine else 'refused'}")
        wrong += fine

        count, done = again.result()
        print(f"Lean's kernel {'accepts' if done.returncode == 0 else 'REFUSES'} all {count} modules again {(done.stdout + done.stderr).strip()[-500:]}")
        wrong += done.returncode != 0
    print(f"{wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
