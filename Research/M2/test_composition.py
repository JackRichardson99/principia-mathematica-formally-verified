"""Sequential substitution under binders. Compare up to alpha equivalence."""
import unittest

from test_context import FREE, checked
from test_named import indexed
from test_substitution import IND, PRED, substitute


def orders(sub, t, u, v, x="x", y="y"):
    # t[x:=u][y:=v] and t[y:=v][x:=u[y:=v]]. Compare both paths even when x = y.
    return (sub(sub(t, x, u), y, v),
            sub(sub(t, y, v), x, sub(u, y, v)))


class CompositionTests(unittest.TestCase):
    def compare(self, binder, u, v, expected):
        scope = (("a", IND),)
        term = ("all", binder, IND, ("app", ("app", "R", "x"), "y"))

        self.assert_orders(term, u, v, expected, scope, "x", "y")

    def assert_orders(self, term, u, v, expected, scope, first, second):
        names, stack = zip(*scope)

        def encode(t):
            return indexed(t, names)

        def named(t, x, value):
            return checked(t, x, value, FREE, scope)

        def indices(t, x, value):
            return substitute(t, x, value, stack)

        self.assertEqual(tuple(map(encode, orders(named, term, u, v, first, second))), expected)
        self.assertEqual(orders(indices, encode(term), encode(u), encode(v), first, second), expected)

    def test_repeated_predicate(self):
        term = ("all", "a", IND, ("app", "P", "a"))
        u = ("app", "R", "a")
        lifted = ("all", IND, ("app", ("app", "R", 1), 0))
        other = ("all", IND, ("app", ("app", "R", "x"), 0))
        for v, right in [(("app", "R", "x"), other), ("P", lifted), (u, lifted)]:
            with self.subTest(v=v):
                self.assert_orders(term, u, v, (lifted, right),
                                   (("a", IND),), "P", "P")

    def test_repeated_bound_predicate(self):
        term = ("all", "P", PRED, ("app", "P", "a"))
        same = ("all", PRED, ("app", 0, 1))
        self.assert_orders(term, ("app", "R", "a"), ("app", "R", "x"),
                           (same, same), (("a", IND),), "P", "P")

    def test_identity_exception_under_binder(self):
        # y occurs in t and x occurs in v, but u[y := v] is exactly x.
        term = ("all", "a", IND, ("app", ("app", "R", "y"), "x"))
        result = ("all", IND, ("app", ("app", "R", "x"), "x"))
        self.assert_orders(term, "y", "x", (result, result),
                           (("a", IND),), "x", "y")

    def test_bound_second_target_does_not_count(self):
        # y is bound in t. Replacing x with outer a still requires lifting.
        term = ("all", "y", IND, ("app", ("app", "R", "y"), "x"))
        result = ("all", IND, ("app", ("app", "R", 0), 1))
        self.assert_orders(term, "a", "x", (result, result),
                           (("a", IND),), "x", "y")

    def test_reference_past_renamed_binder(self):
        expected = ("all", IND, ("app", ("app", "R", 1), 1))
        for binder in ("a", "i"):
            with self.subTest(binder=binder):
                self.compare(binder, "y", "a", (expected, expected))

    def test_target_free_in_second_value_breaks_law(self):
        # The reversed order also replaces the x newly inserted for y.
        left = ("all", IND, ("app", ("app", "R", 1), "x"))
        right = ("all", IND, ("app", ("app", "R", 1), 1))
        self.compare("a", "a", "x", (left, right))

    def test_partial_relation_crosses_two_binders(self):
        # P := R x, then x := enclosing a. Both a and S may be shadowed.
        for outer in ("S", "T"):
            for inner in ("a", "i"):
                with self.subTest(outer=outer, inner=inner):
                    term = ("all", outer, PRED, ("all", inner, IND, ("app", "P", inner)))
                    result = ("all", PRED, ("all", IND, ("app", ("app", "R", 2), 0)))
                    self.assert_orders(term, ("app", "R", "x"), "a", (result, result),
                                       (("a", IND), ("S", PRED)), "P", "x")

    def test_partial_relation_introduces_first_target(self):
        # x := a, then P := R x. Reversal substitutes the newly introduced x.
        term = ("all", "a", IND, ("app", "P", "x"))
        left = ("all", IND, ("app", ("app", "R", "x"), 1))
        right = ("all", IND, ("app", ("app", "R", 1), 1))
        self.assert_orders(term, "a", ("app", "R", "x"), (left, right),
                           (("a", IND),), "x", "P")

    def test_relation_must_have_exactly_one_argument_supplied(self):
        term = ("app", "P", "x")
        for bad in ("R", ("app", ("app", "R", "x"), "y")):
            with self.subTest(value=bad):
                with self.assertRaises(TypeError):
                    checked(term, "P", bad, FREE)
                with self.assertRaises(TypeError):
                    substitute(term, "P", bad)


if __name__ == "__main__":
    unittest.main()
