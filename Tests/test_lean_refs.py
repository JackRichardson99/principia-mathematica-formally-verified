"""The "Lean references" column of each chapter report must match the proofs."""
import contextlib
import io
import unittest

from scripts.lean_refs import check, check_direct, load, references

REPORTS = ["CHAPTER-3.md", "CHAPTER-4.md", "CHAPTER-5.md"]


class LeanReferenceTests(unittest.TestCase):
    def setUp(self):
        self.bodies, self.rules = load()

    def test_reports_match_proofs(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            bad = check(REPORTS, self.bodies, self.rules)
        self.assertEqual(bad, 0, out.getvalue())

    def test_chapter_2_direct_references_match_proofs(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            bad = check_direct("CHAPTER-2.md", self.bodies)
        self.assertEqual(bad, 0, out.getvalue())

    def test_rules_are_followed(self):
        # ∗2·08 uses ∗2·05 directly; ∗4·1 reaches ∗3·03 only through the rule eqv.
        self.assertIn("∗2·05", references("PM_2_08", self.bodies, self.rules))
        self.assertIn("∗3·03", references("PM_4_1", self.bodies, self.rules))
        self.assertIn("syll", self.rules)

    def test_local_rule_names(self):
        def refs(proof):
            return references("sample", {"sample": proof, "chain": "PM_2_83"}, {"chain"})

        for binder in ("have", "let"):
            with self.subTest(binder=binder):
                self.assertEqual(refs(f"""by
  {binder} chain : P :=
    PM_4_76
  exact chain"""), {"∗4·76"})
        self.assertEqual(refs("by\n  have chain := chain h\n  exact chain"), {"∗2·83"})
        self.assertEqual(refs("by\n  have chain := h\n  exact Principia.Rule.chain chain"),
                         {"∗2·83"})
        self.assertEqual(refs("""by
  have h := by
    have chain := foo
    exact chain
  exact chain h"""), {"∗2·83"})
        self.assertEqual(refs("by\n  exact h -- chain"), set())

    def test_actual_local_lift(self):
        self.assertEqual(references("PM_2_73", self.bodies, self.rules),
                         {"∗2·38", "∗2·05", "∗2·621"})

    def test_definitions_are_not_references(self):
        refs = references("PM_5_1", self.bodies, self.rules)
        self.assertFalse(refs & {"∗3·01", "∗4·01"})


if __name__ == "__main__":
    unittest.main()
