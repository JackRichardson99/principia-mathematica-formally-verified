"""Regression guard for Research/SectionA/Alternatives.lean (CL-126).

Every alternative proof kept by the Section A reconciliation must have an
axiom audit line and a statement-equality check against the theorem it
stands beside in Solution.lean, and that theorem must exist there.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALT = ROOT / "Research" / "SectionA" / "Alternatives.lean"
SOL = ROOT / "Solution.lean"


class AlternativesTest(unittest.TestCase):
    def setUp(self):
        self.src = re.sub(r"/-.*?-/", "", ALT.read_text(encoding="utf-8"), flags=re.S)
        self.theorems = re.findall(r"^theorem (\w+)", self.src, re.M)

    def test_each_alternative_is_audited(self):
        audited = set(re.findall(r"^#print axioms Principia\.SectionAAlternatives\.(\w+)$", self.src, re.M))
        self.assertTrue(self.theorems)
        self.assertEqual(set(self.theorems), audited)

    def test_each_alternative_has_a_statement_check(self):
        checks = dict(re.findall(r"^example : type_of% @(\w+) = type_of% @Principia\.(\w+) := rfl$", self.src, re.M))
        self.assertEqual(set(self.theorems), set(checks))
        solution = SOL.read_text(encoding="utf-8")
        for alt, target in checks.items():
            self.assertTrue(alt.startswith(target), (alt, target))
            self.assertRegex(solution, rf"(?m)^theorem Principia\.{target} ", target)


if __name__ == "__main__":
    unittest.main()
