"""Sequential substitution under binders. Compare up to alpha equivalence."""
import unittest

from test_context import FREE, checked
from test_named import indexed
from test_substitution import IND, substitute


def orders(sub, t, u, v):
    # t[x:=u][y:=v] and t[y:=v][x:=u[y:=v]]. Require x not free in v.
    return (sub(sub(t, "x", u), "y", v),
            sub(sub(t, "y", v), "x", sub(u, "y", v)))


class CompositionTests(unittest.TestCase):
    def compare(self, binder, u, v, expected):
        scope = (("a", IND),)
        term = ("all", binder, IND, ("app", ("app", "R", "x"), "y"))

        def encode(t):
            return indexed(t, ("a",))

        def named(t, x, value):
            return checked(t, x, value, FREE, scope)

        def indices(t, x, value):
            return substitute(t, x, value, (IND,))

        self.assertEqual(tuple(map(encode, orders(named, term, u, v))), expected)
        self.assertEqual(orders(indices, encode(term), encode(u), encode(v)), expected)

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


if __name__ == "__main__":
    unittest.main()
