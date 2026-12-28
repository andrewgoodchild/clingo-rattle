"""Tests of the Python module that clingo's own don't have. `tests/upstream.py` runs them.

A callback may add several clauses for one answer, all of which that answer breaks. Each has to hold from then on.

A search in its own thread may have an answer before its user first asks for one. `resume` must not drop that.
"""
import time
import unittest

import clingo


class Callbacks(unittest.TestCase):
    def answers(self, count, threads):
        """Has no two answers agree on two atoms that are next to each other."""
        control = clingo.Control(["0", "-t", str(threads)])
        control.add("base", [], f"{{a(1..{count})}}.")
        control.ground([("base", [])])
        atoms = [clingo.Function("a", [clingo.Number(i)]) for i in range(1, count + 1)]
        found = []

        def on_model(model):
            now = [model.contains(it) for it in atoms]
            found.append(now)
            for i in range(count):
                j = (i + 1) % count
                model.context.add_clause([(atoms[i], not now[i]), (atoms[j], not now[j])])

        control.solve(on_model=on_model)
        return found

    def test_rounds(self):
        """Several threads that work for many rounds, in one control after the other call, and with a search that is left."""
        text = "{ in(P,H) : H = 1..n } = 1 :- P = 1..n+e. :- in(P,H), in(Q,H), P < Q. #external e(1). #show in/2."
        counts = []
        for threads in ("1", "4"):
            hard = clingo.Control(["1", "-t", threads, "-c", "n=8", "-c", "e=1"])
            hard.add("base", [], text)
            hard.ground([("base", [])])
            self.assertTrue(hard.solve().unsatisfiable)
            self.assertTrue(hard.solve().unsatisfiable)
            many = clingo.Control(["0", "-t", threads, "-c", "n=5", "-c", "e=0"])
            many.add("base", [], text)
            many.ground([("base", [])])
            with many.solve(yield_=True) as handle:
                self.assertEqual(len([it for it, _ in zip(handle, range(3))]), 3)
            found = []
            many.solve(on_model=lambda it: found.append(tuple(sorted(map(str, it.symbols(shown=True))))))
            counts.append((len(found), len(set(found))))
        self.assertEqual(counts, [(120, 120)] * 2)

    def test_several_clauses(self):
        for threads in (1, 3):
            for count in (3, 4, 5, 6):
                found = self.answers(count, threads)
                self.assertGreater(len(found), 1)
                for k, one in enumerate(found):
                    for other in found[:k]:
                        for i in range(count):
                            j = (i + 1) % count
                            self.assertNotEqual((one[i], one[j]), (other[i], other[j]))

    def test_resume_early(self):
        """Asks for each answer long after it is there."""
        control = clingo.Control(["0"])
        control.add("base", [], "1 {a; b; c} 1.")
        control.ground([("base", [])])
        found = []
        with control.solve(yield_=True, async_=True) as handle:
            while True:
                time.sleep(0.05)
                handle.resume()
                handle.wait()
                model = handle.model()
                if model is None:
                    break
                found.append(str(model))
            self.assertTrue(handle.get().exhausted)
        self.assertEqual(sorted(found), ["a", "b", "c"])

    def test_poll_only(self):
        # The first poll says that an answer is there, and that is all that it does.
        control = clingo.Control(["0"])
        control.add("base", [], "1 {a; b; c} 1.")
        control.ground([("base", [])])
        with control.solve(yield_=True, async_=True) as handle:
            end = time.monotonic() + 10
            while not handle.wait(0):
                self.assertLess(time.monotonic(), end)
                time.sleep(0.005)
            handle.resume()
            found = []
            while handle.model() is not None:
                found.append(str(handle.model()))
                handle.resume()
        self.assertEqual(sorted(found), ["a", "b", "c"])

    def test_leave_early(self):
        # Leaving with an answer that nobody has seen has to end the search.
        control = clingo.Control(["0"])
        control.add("base", [], "{a(1..30)}.")
        control.ground([("base", [])])
        with control.solve(yield_=True, async_=True):
            time.sleep(0.05)

    def test_cancel_waits(self):
        """Once `cancel` is back, the search's thread has told of its end and is done with the control."""
        for threads in ("1", "3"):
            for _ in range(20):
                control = clingo.Control(["0", "-t", threads])
                control.add("base", [], "1 {p(X,1..9)} 1 :- X = 1..10. :- p(X,H), p(Y,H), X < Y.")
                control.ground([("base", [])])
                seen = []

                def on_finish(result):
                    time.sleep(0.002)
                    seen.append(result.interrupted)

                with control.solve(async_=True, on_finish=on_finish) as handle:
                    handle.cancel()
                    self.assertEqual(len(seen), 1)

    def test_interrupt_before(self):
        """An interruption between two calls ends the next one, and only that."""
        control = clingo.Control(["0"])
        control.add("base", [], "{a}.")
        control.ground([("base", [])])
        control.interrupt()
        self.assertTrue(control.solve().interrupted)
        self.assertTrue(control.solve().exhausted)
        with control.solve(yield_=True) as handle:
            handle.model()
            control.interrupt()
        self.assertTrue(control.solve().exhausted)


class Externals(unittest.TestCase):
    def after_release(self, text):
        """Grounds this once an external atom `s` is released, and settled by a call."""
        control = clingo.Control(["0"])
        control.add("base", [], "#external s. {k}.")
        control.add("more", [], text)
        control.ground([("base", [])])
        control.release_external(clingo.Function("s"))
        control.solve()
        control.ground([("more", [])])
        self.assertEqual(len(control.symbolic_atoms), len(list(control.symbolic_atoms)))
        return control, sorted(str(it.symbol) for it in control.symbolic_atoms)

    def test_dropped(self):
        self.assertEqual(self.after_release("#external e : s. {y} :- s. z :- not s.")[1], ["k", "z"])

    def test_defined_again(self):
        control, atoms = self.after_release("s.")
        self.assertEqual(atoms, ["k", "s"])
        self.assertTrue(control.solve(assumptions=[(clingo.Function("s"), False)]).unsatisfiable)

    def test_external_again(self):
        control, atoms = self.after_release("#external s.")
        self.assertEqual(atoms, ["k", "s"])
        self.assertTrue(control.symbolic_atoms[clingo.Function("s")].is_external)
        control.assign_external(clingo.Function("s"), True)
        found = []
        control.solve(on_model=lambda it: found.append(str(it)))
        self.assertEqual(sorted(sorted(it.split()) for it in found), [["k", "s"], ["s"]])


class Inside(unittest.TestCase):
    """Functions that are called while the control is in the middle of something, and that call it back.

    Clingo itself crashes for some of these, and never ends for others, so this isn't for it. Here a change is refused, or
    waits until the control is free."""

    CHANGES = {
        "ground": lambda control: control.ground([("more", [])]),
        "solve": lambda control: control.solve(),
        "backend": lambda control: control.backend().__enter__(),
    }
    EXTERNALS = {
        "assign": lambda control: control.assign_external(clingo.Function("e"), True),
        "release": lambda control: control.release_external(clingo.Function("e")),
    }
    # These wait until the control is free.
    LATER = {
        "add": lambda control: control.add("later", [], "z."),
        "minimize": lambda control: control.remove_minimize(),
        "observer": lambda control: control.register_observer(clingo.Observer()),
        "propagator": lambda control: control.register_propagator(object()),
    }
    LOOKS = {
        "atoms": lambda control: [str(it.symbol) for it in control.symbolic_atoms],
        "find": lambda control: control.symbolic_atoms[clingo.Function("new", [clingo.Number(77)])],
        "theory": lambda control: list(control.theory_atoms),
        "constant": lambda control: control.get_const("n"),
        "cleanup": lambda control: control.cleanup(),
    }

    def run_from(self, place, act):
        """Calls this once from inside, and then checks that the control still works."""
        control = clingo.Control(["0"], logger=lambda *_: fire("logger"))
        seen = []

        def fire(where):
            if where == place and not seen:
                seen.append(None)
                try:
                    act(control)
                    seen[0] = "done"
                except RuntimeError as error:
                    seen[0] = str(error)

        class Observer:
            def rule(self, *_):
                fire("observer")

        class Propagator:
            def init(self, init):
                for it in init.symbolic_atoms:
                    init.add_watch(init.solver_literal(it.literal))
                fire("init")

            def propagate(self, control, changes):
                fire("propagate")

            def check(self, control):
                fire("check")

        class Context:
            def f(self, it):
                fire("function")
                return it

        if place == "observer":
            control.register_observer(Observer())
        if place in ("init", "propagate", "check"):
            control.register_propagator(Propagator())
        control.add("base", [], "#const n = 3. {a(1..n)}. #external e. b(@f(X)) :- X = 1..3. c :- not unknown.")
        control.add("more", [], "{d(1..100)}.")
        control.ground([("base", [])], context=Context())
        control.solve(on_model=lambda _: fire("model"), on_finish=lambda _: fire("finish"), on_statistics=lambda *_: fire("statistics"))
        self.assertEqual(len(seen), 1, place)
        found = []
        control.solve(on_model=lambda it: found.append(str(it)))
        self.assertEqual(len(set(found)), 8)
        return seen[0]

    PLACES = ("function", "logger", "observer", "init", "propagate", "check", "model", "finish", "statistics")

    def test_changes(self):
        for place in self.PLACES:
            for name, act in self.CHANGES.items():
                with self.subTest(place=place, act=name):
                    self.assertIn("the control must not be changed" if place in self.PLACES[:4] else "Program updates not supported", self.run_from(place, act))

    def test_externals(self):
        for place in self.PLACES:
            for name, act in self.EXTERNALS.items():
                with self.subTest(place=place, act=name):
                    self.assertEqual("done" if place in self.PLACES[:4] else "Program updates not supported!", self.run_from(place, act))

    def test_init(self):
        """What a propagator changes when a search starts holds for that search."""
        for name, expected in (("assign", ["e w"]), ("none", [""])):
            control = clingo.Control(["0"])

            class Propagator:
                def init(self, init):
                    if name == "assign":
                        control.assign_external(clingo.Function("e"), True)

            control.register_propagator(Propagator())
            control.add("base", [], "#external e. w :- e.")
            control.ground([("base", [])])
            for _ in range(2):
                found = []
                control.solve(on_model=lambda it: found.append(str(it)))
                self.assertEqual(found, expected)

    def test_nested(self):
        """A search that its caller holds goes on after another was refused, but tells no one any more."""
        # With `async_`, the first search may be telling its caller of something right then, which no library can take back.
        control = clingo.Control(["0"])
        control.add("base", [], "{a(1..3)}.")
        control.ground([("base", [])])
        with control.solve(on_finish=lambda _: self.fail("nobody listens any more"), yield_=True) as handle:
            next(iter(handle))
            with self.assertRaisesRegex(RuntimeError, "Program updates not supported"):
                control.solve()
            self.assertEqual(len(list(handle)), 7)
        self.assertTrue(control.solve().exhausted)

    def test_settled(self):
        """What is false for good is dropped, even if other external atoms are open."""
        control = clingo.Control(["0"])
        control.add("base", [], "#external s. #external e.")
        control.add("step", [], "#external f : s.")
        control.ground([("base", [])])
        control.release_external(clingo.Function("s"))
        control.solve()
        control.ground([("step", [])])
        self.assertIsNone(control.symbolic_atoms[clingo.Function("f")])

    def test_looks(self):
        for place in self.PLACES:
            for name, act in {**self.LOOKS, **self.LATER}.items():
                with self.subTest(place=place, act=name):
                    self.assertEqual(self.run_from(place, act), "done")

    def test_later(self):
        """What only the next call needs is allowed while a search goes on."""
        control = clingo.Control(["0"])
        control.add("base", [], "{a; b}. #minimize{1 : a}.")
        control.ground([("base", [])])
        with control.solve(yield_=True) as handle:
            for _ in handle:
                control.add("more", [], "c.")
                control.remove_minimize()
        control.ground([("more", [])])
        found = []
        control.solve(on_model=lambda it: found.append(it.cost))
        self.assertEqual(found, [[]] * 4)

    def test_handle(self):
        """A search can't wait for itself."""
        for is_async in (False, True):
            control = clingo.Control(["0"])
            control.add("base", [], "{a(1..3)}.")
            control.ground([("base", [])])
            handles, seen = [], []

            def on_finish(_):
                if handles:
                    handles[0].cancel()
                    handles[0].wait()
                    seen.append(str(handles[0].get()))

            handles.append(control.solve(yield_=True, async_=is_async, on_finish=on_finish))
            with handles[0] as handle:
                self.assertEqual(len(list(handle)), 8)
            self.assertEqual(seen, ["SAT"])

    def test_lookups_beside_search(self):
        control = clingo.Control(["0"])
        control.add("base", [], "{a(f(1..9))}.")
        control.ground([("base", [])])
        with control.solve(async_=True, on_model=lambda it: it.symbols(atoms=True)) as handle:
            count = 0
            while not handle.wait(0):
                count += 1
                self.assertIsNone(control.symbolic_atoms[clingo.Function("none", [clingo.Number(count)])])
                self.assertEqual(len([str(it.symbol) for it in control.symbolic_atoms]), 9)


if __name__ == "__main__":
    unittest.main()
