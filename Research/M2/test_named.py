"""Compare named substitution with the index probes in draft #15.

Run python3 -m unittest discover -s Research/M2. Inputs to named_subst
are well-scoped named terms. Type checking remains a separate experiment.
"""
import unittest
from itertools import product

from test_substitution import IND, PRED, check, substitute


def indexed(t, scope=()):
    match t:
        case ("all", var, ty, body):
            return ("all", ty, indexed(body, (var,) + scope))
        case ("app", f, a):
            return ("app", indexed(f, scope), indexed(a, scope))
        case str():
            return scope.index(t) if t in scope else t
    raise ValueError(t)


def names(t):
    match t:
        case ("all", var, _, body):
            return {var} | names(body)
        case ("app", f, a):
            return names(f) | names(a)
        case str():
            return {t}
    raise ValueError(t)


def named_subst(t, target, value):
    match t:
        case ("all", var, ty, body):
            if var == target:
                return t
            # Conservative alpha-renaming also avoids inner binder names.
            if var in names(value):
                used = names(t) | names(value) | {target}
                fresh = var + "'"
                while fresh in used:
                    fresh += "'"
                body = named_subst(body, var, fresh)
                var = fresh
            return ("all", var, ty, named_subst(body, target, value))
        case ("app", f, a):
            return ("app", named_subst(f, target, value),
                    named_subst(a, target, value))
        case str():
            return value if t == target else t
    raise ValueError(t)


class NamedComparison(unittest.TestCase):
    def compare(self, term, target, value, scope=()):
        stack = (IND,) * len(scope)
        expected = substitute(indexed(term, scope), target,
                              indexed(value, scope), stack)
        actual = indexed(named_subst(term, target, value), scope)
        self.assertEqual(actual, expected)
        self.assertEqual(check(actual, stack), "prop")

    def test_free_and_enclosing_y(self):
        for scope in [(), ("y",)]:
            self.compare(("all", "y", IND, ("app", "P", "x")),
                         "x", "y", scope)

    def test_partial_application(self):
        term = ("all", "Q", PRED, ("all", "y", IND, ("app", "P", "y")))
        self.compare(term, "P", ("app", "R", "y"), ("y",))

    def test_fresh_name_must_avoid_outer_reference(self):
        body = ("app", ("app", "R", "x"), "y'")
        self.compare(("all", "y", IND, body), "x", "y", ("y'",))

    def test_shadowing_and_freshness(self):
        for outer, inner, arg, scope in product(
                ("x", "y", "y'"), ("x", "y", "y'"), ("x", "y"), ((), ("y",))):
            with self.subTest(outer=outer, inner=inner, arg=arg, scope=scope):
                body = ("app", ("app", "R", "x"), arg)
                self.compare(("all", outer, IND, ("all", inner, IND, body)),
                             "x", "y", scope)


if __name__ == "__main__":
    unittest.main()
