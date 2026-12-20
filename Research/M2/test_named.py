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


def named_subst(t, target, value, *, scope):
    """Substitute a free name relative to the enclosing lexical scope."""
    if target in scope:
        return t
    return _subst(t, target, value)


def _subst(t, target, value):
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
                body = _subst(body, var, fresh)
                var = fresh
            return ("all", var, ty, _subst(body, target, value))
        case ("app", f, a):
            return ("app", _subst(f, target, value),
                    _subst(a, target, value))
        case str():
            return value if t == target else t
    raise ValueError(t)


class NamedComparison(unittest.TestCase):
    def compare(self, term, target, value, scope=()):
        stack = (IND,) * len(scope)
        expected = substitute(indexed(term, scope), target,
                              indexed(value, scope), stack)
        actual = indexed(named_subst(term, target, value, scope=scope), scope)
        self.assertEqual(actual, expected)
        self.assertEqual(check(actual, stack), "prop")

    def test_target_bound_outside_fragment(self):
        term = ("app", "P", "x")
        self.compare(term, "x", "y", ("x",))
        self.assertEqual(named_subst(term, "x", "y", scope=("x",)), term)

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
        scopes = [(), ("x",), ("y",), ("x", "y"), ("y", "x"),
                  ("x", "x"), ("y'", "x"), ("y'", "y")]
        binders = ("x", "y", "y'")
        variables = ("x", "y")
        for scope, outer, inner, left, right, target, value in product(
                scopes, binders, binders, variables, variables, variables, variables):
            body = ("app", ("app", "R", left), right)
            term = ("all", outer, IND, ("all", inner, IND, body))
            with self.subTest(term=term, target=target, value=value, scope=scope):
                self.compare(term, target, value, scope)


if __name__ == "__main__":
    unittest.main()
