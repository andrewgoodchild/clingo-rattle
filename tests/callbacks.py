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
            time.sleep(0.05)
            self.assertTrue(handle.wait(0))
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


if __name__ == "__main__":
    unittest.main()
