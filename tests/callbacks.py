"""Tests of the Python module that clingo's own don't have. `tests/upstream.py` runs them.

A callback may add several clauses for one answer, all of which that answer breaks. Each has to hold from then on.
"""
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


if __name__ == "__main__":
    unittest.main()
