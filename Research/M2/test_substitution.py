"""M2 design probes for #8. Run with python3 Research/M2/test_substitution.py.

A binder stack indexes apparent variables from zero. Real variables have
names in a separate context. This tests one candidate interface before a
Lean design decision. No PM inference rule or order hierarchy is assumed.
"""
import unittest

IND = "individual"
PRED = (IND, "prop")
ENV = {"x": IND, "y": IND, "P": PRED, "R": (IND, PRED)}


def valid_type(ty):
    return (ty in (IND, "prop") or
            (isinstance(ty, tuple) and len(ty) == 2 and
             all(valid_type(part) for part in ty)))


def check(term, stack=()):
    match term:
        case str(name):
            return ENV[name]
        case int(i) if type(i) is int and 0 <= i < len(stack):
            return stack[i]
        case ("all", ty, body) if valid_type(ty) and check(body, (ty,) + stack) == "prop":
            return "prop"
        case ("app", f, arg):
            fn = check(f, stack)
            if isinstance(fn, tuple) and fn[0] == check(arg, stack):
                return fn[1]
    raise TypeError(term)


def substitute(term, name, replacement, stack=()):
    """Replace a free name. The replacement can reference enclosing binders."""
    before = check(term, stack)
    if ENV[name] != check(replacement, stack):
        raise TypeError("substitution changes type")

    def walk(t, depth, visit):
        match t:
            case ("all", ty, body):
                return ("all", ty, walk(body, depth + 1, visit))
            case ("app", f, arg):
                return ("app", walk(f, depth, visit), walk(arg, depth, visit))
            case _:
                return visit(t, depth)

    def replace(atom, depth):
        if atom != name:
            return atom

        def lift(a, cutoff):
            return a + depth if type(a) is int and a >= cutoff else a

        return walk(replacement, 0, lift)

    result = walk(term, 0, replace)
    if check(result, stack) != before:
        raise TypeError("result changes type")
    return result


class Substitution(unittest.TestCase):
    def test_free_name_stays_free(self):
        body = ("all", IND, ("app", ("app", "R", "x"), 0))
        self.assertEqual(substitute(body, "x", "y"),
                         ("all", IND, ("app", ("app", "R", "y"), 0)))

    def test_capture_can_pass_typechecking(self):
        body = ("all", IND, ("app", "P", "x"))
        captured = ("all", IND, ("app", "P", 0))
        self.assertEqual(check(captured, (IND,)), "prop")
        self.assertEqual(substitute(body, "x", 0, (IND,)),
                         ("all", IND, ("app", "P", 1)))

    def test_partial_application_under_two_binders(self):
        body = ("all", PRED, ("all", IND, ("app", "P", 0)))
        self.assertEqual(substitute(body, "P", ("app", "R", 0), (IND,)),
                         ("all", PRED, ("all", IND,
                          ("app", ("app", "R", 2), 0))))

    def test_reject_ill_typed_substitutions(self):
        for term, name, arg in [(("app", "P", "x"), "x", "P"),
                                ("P", "P", "x"), ("x", "x", 0),
                                ("x", "x", -1)]:
            with self.subTest(arg=arg), self.assertRaises(TypeError):
                substitute(term, name, arg)

    def test_reject_invalid_binder_types_and_boolean_indices(self):
        for ty in ["bogus", (IND,), (IND, "bogus")]:
            with self.subTest(ty=ty), self.assertRaises(TypeError):
                check(("all", ty, ("app", "P", "x")))
        for index in [False, True]:
            with self.subTest(index=index), self.assertRaises(TypeError):
                check(index, (IND, IND))

    def test_reject_bad_scope_and_application(self):
        for term in [("all", IND, 0), ("all", IND, ("app", "P", 1)),
                     ("app", "P", "P"), ("app", "x", "y")]:
            with self.subTest(term=term), self.assertRaises(TypeError):
                check(term)


if __name__ == "__main__":
    unittest.main()
