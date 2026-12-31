"""Independent named typing probes for #8. No index conversion in validation."""
import unittest
from itertools import permutations

from test_named import indexed, named_subst
from test_substitution import IND, PRED, check, substitute


def require_type(t):
    if t in (IND, "prop"):
        return
    if type(t) is not tuple or len(t) != 2:
        raise TypeError(t)
    for component in t:
        require_type(component)


def require_name(name):
    if not isinstance(name, str) or not name:
        raise TypeError(name)


def context(free, scope):
    """Reject repeated real declarations. Lexical binders may shadow."""
    env = {}
    for declarations, real in ((free, True), (reversed(scope), False)):
        for name, ty in declarations:
            require_name(name)
            require_type(ty)
            if real and name in env:
                raise TypeError("duplicate free declaration")
            env[name] = ty
    return env


def infer(term, env):
    match term:
        case str(x) if x in env:
            return env[x]
        case ("all", x, ty, body):
            require_name(x)
            require_type(ty)
            if infer(body, {**env, x: ty}) == "prop":
                return "prop"
        case ("app", f, arg):
            ft = infer(f, env)
            if isinstance(ft, tuple) and infer(arg, env) == ft[0]:
                return ft[1]
    raise TypeError(term)


def checked(term, target, value, free, scope=()):
    real = context(free, ())
    env = context(free, scope)
    before = infer(term, env)
    if target not in real or infer(value, env) != real[target]:
        raise TypeError("invalid free substitution")
    result = named_subst(term, target, value, scope=tuple(x for x, _ in scope))
    if infer(result, env) != before:
        raise TypeError("changed result type")
    return result


FREE = (("x", IND), ("y", IND), ("P", PRED), ("R", (IND, PRED)))
PX = ("app", "P", "x")


class ContextTests(unittest.TestCase):
    def test_invalid_even_if_unused(self):
        for free, scope in [
                (FREE + (("x", IND),), ()),
                (FREE + (("x", PRED),), (("x", IND),)),
                (FREE + (("z", (IND, "bad")),), ()),
                (FREE, (("z", IND), ("z", (IND,)))),
                (FREE, ((False, IND),))]:
            with self.subTest(free=free, scope=scope), self.assertRaises(TypeError):
                checked(PX, "x", "y", free, scope)

    def test_unused_duplicate_before_shadowing(self):
        # z occurs in neither P(x) nor y. The repeated lexical declaration
        # is legal even when there is a free z of a different type.
        scope = (("z", IND), ("z", PRED))
        free = (("z", PRED),) + FREE
        self.assertEqual(checked(PX, "x", "y", free, scope), ("app", "P", "y"))
        for ty in (PRED, IND):
            with self.subTest(ty=ty), self.assertRaisesRegex(
                    TypeError, "duplicate free declaration"):
                checked(PX, "x", "y", free + (("z", ty),), scope)

    def test_invalid_terms_and_replacements(self):
        for term, target, value in [
                (PX, "z", "x"), (PX, "x", "z"), (PX, "x", "P"),
                (("all", "z", IND, PX), "x", "z"),
                (("all", "z", IND, "z"), "x", "y"),
                (("all", "z", "bad", PX), "x", "y"),
                (("all", "", IND, PX), "x", "y"),
                (("app", "P", "P"), "x", "y"),
                (("app", "x", "y"), "x", "y"),
                (("app", "P", "z"), "x", "y")]:
            with self.subTest(term=term, target=target, value=value), self.assertRaises(TypeError):
                checked(term, target, value, FREE)

    def test_shadowed_target_still_checks_free_signature(self):
        scope = (("x", PRED),)
        term = ("app", "x", "y")
        self.assertEqual(checked(term, "x", "y", FREE, scope), term)
        with self.assertRaises(TypeError):
            checked(term, "x", "P", FREE, scope)

    def test_permute_free_keep_scope_order(self):
        scope = (("z", IND), ("z", PRED))
        term = ("all", "z", PRED, PX)
        for free in permutations(FREE):
            with self.subTest(free=free):
                result = checked(term, "x", "z", free, scope)
                self.assertEqual(indexed(result, ("z", "z")),
                                 ("all", PRED, ("app", "P", 1)))
                with self.assertRaisesRegex(TypeError, "invalid free substitution"):
                    checked(term, "x", "z", free, scope[::-1])

    def test_nearest_binder_controls_replacement_type(self):
        scope = (("z", IND), ("z", PRED))
        term = ("all", "z", PRED, PX)
        with self.assertRaises(TypeError):
            checked(term, "x", "z", FREE, scope[::-1])
        result = checked(term, "x", "z", FREE, scope)
        names, stack = zip(*scope)
        expected = ("all", PRED, ("app", "P", 1))
        self.assertEqual(indexed(result, names), expected)
        self.assertEqual(substitute(indexed(term, names), "x", 0, stack), expected)
        self.assertEqual(check(expected, stack), "prop")


if __name__ == "__main__":
    unittest.main()
