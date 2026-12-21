"""Two binder crossings with two uses of a partially applied relation."""
import unittest
from itertools import product

from test_context import FREE, checked
from test_named import indexed
from test_substitution import IND, PRED, check, substitute

# Nearest enclosing binder first. Imp is a parameter of this test.
SCOPE = (("y", IND), ("R", (IND, PRED)), ("Imp", ("prop", ("prop", "prop"))))
TYPES = tuple(t for _, t in SCOPE)
NAMES = tuple(n for n, _ in SCOPE)


def app(f, x):
    return ("app", f, x)


def expected(y):
    ry = app(3, y)
    return ("all", IND, ("all", IND, app(app(4, app(ry, 1)), app(ry, 0))))


def evaluate(t, env):
    if type(t) is int:
        return env[t]
    op, f, x = t
    if op == "all":
        return all(evaluate(x, (v,) + env) for v in (0, 1))
    assert op == "app"
    return evaluate(f, env)(evaluate(x, env))


class TwoBinderTest(unittest.TestCase):
    def test_both_occurrences(self):
        for u, v in [("u", "v"), ("y", "v"), ("u", "y")]:
            with self.subTest(u=u, v=v):
                body = app(app("Imp", app("P", u)), app("P", v))
                term = ("all", u, IND, ("all", v, IND, body))
                result = checked(term, "P", app("R", "y"), FREE, SCOPE)
                self.assertEqual(indexed(result, NAMES), expected(2))
                self.assertEqual(substitute(indexed(term, NAMES), "P",
                                            app(1, 0), TYPES), expected(2))

    def test_capture_survives_typing(self):
        # Both captured trees typecheck. Distinguish them by evaluation.
        for y in range(3):
            self.assertEqual(check(expected(y), TYPES), "prop")
        seen = set()
        for table in product((False, True), repeat=4):
            relation = lambda a: lambda b: table[2*a+b]
            for value in (0, 1):
                env = (value, relation, lambda p: lambda q: not p or q)
                correct = evaluate(expected(2), env)
                self.assertEqual(correct, relation(value)(0) == relation(value)(1))
                seen.add(tuple(evaluate(expected(i), env) for i in (2, 1, 0)))
        self.assertTrue({(True, False, True), (True, True, False),
                         (False, False, True), (False, True, False)} <= seen)
        # If both captured universals hold, each row is constant.
        self.assertNotIn((False, True, True), seen)

    def test_wrong_lifts(self):
        with self.assertRaises(TypeError):
            check(expected(3), TYPES)
        with self.assertRaises(TypeError):
            substitute(app("P", 0), "P", app(1, 1), TYPES)
