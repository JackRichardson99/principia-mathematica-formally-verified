"""Finite weakening and substitution probes for #8. No order hierarchy assumed."""
import unittest
from unittest.mock import patch

from test_context import FREE, checked
from test_named import indexed
from test_substitution import ENV, IND, PRED, check, substitute


class WeakeningTests(unittest.TestCase):
    def compare(self, term, target, value, scope, expected, free=FREE):
        names = tuple(x for x, _ in scope)
        stack = tuple(t for _, t in scope)
        actual = checked(term, target, value, free, scope)
        self.assertEqual(indexed(actual, names), expected)
        # The index experiment uses a global signature. Restore it after each case.
        with patch.dict(ENV, dict(free), clear=True):
            result = substitute(indexed(term, names), target, indexed(value, names), stack)
            self.assertEqual(result, expected)
            self.assertEqual(check(result, stack), "prop")

    def test_unused_real_declaration(self):
        term = ("all", "y", IND, ("app", "P", "x"))
        expected = ("all", IND, ("app", "P", "y"))
        # y' may be chosen during alpha conversion. Its unused real declaration
        # should not alter the binding of y, even with a different type.
        for name in ("u", "y'"):
            for ty in (IND, PRED):
                for pos in range(len(FREE) + 1):
                    free = FREE[:pos] + ((name, ty),) + FREE[pos:]
                    with self.subTest(free=free):
                        self.compare(term, "x", "y", (), expected, free)

    def test_insert_apparent_declaration_at_each_cut(self):
        scope = (("a", IND), ("b", IND))
        term = ("all", "a", IND, ("app", ("app", "R", "x"), "b"))
        # The inserted declaration shifts only references at or beyond the cut.
        # First account for the local quantifier, then for the inserted name.
        for cut, pair in enumerate(((2, 3), (1, 3), (1, 2))):
            for ty in (IND, PRED):
                extended = scope[:cut] + (("u", ty),) + scope[cut:]
                expected = ("all", IND, ("app", ("app", "R", pair[0]), pair[1]))
                with self.subTest(cut=cut, ty=ty):
                    self.compare(term, "x", "a", extended, expected)

    def test_replacement_has_its_own_binder(self):
        free = FREE + (("A", "prop"),)
        value = ("all", "i", IND, ("app", ("app", "R", "i"), "a"))
        for depth in range(1, 4):
            term = "A"
            for _ in range(depth):
                term = ("all", "a", IND, term)
            for offset in range(3):
                scope = tuple((f"u{i}", IND) for i in range(offset)) + (("a", IND),)
                # i stays at zero. Only a crosses the new binders.
                outer = 1 + depth + offset
                expected = ("all", IND, ("app", ("app", "R", 0), outer))
                for _ in range(depth):
                    expected = ("all", IND, expected)
                with self.subTest(depth=depth, offset=offset):
                    self.compare(term, "A", value, scope, expected, free)

    def test_same_name_is_shadowing_not_weakening(self):
        term = ("app", "P", "x")
        self.compare(term, "x", "y", (), ("app", "P", "y"))
        self.compare(term, "x", "y", (("x", IND),), ("app", "P", 0))


if __name__ == "__main__":
    unittest.main()
