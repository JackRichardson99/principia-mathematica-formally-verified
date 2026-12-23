"""CL-147: the nine dependency proposals. Experimental, AI-drafted, pending review."""
import csv, io, os, re, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CSV = os.path.join(ROOT, "ledger", "corrections", "CL-147-DEPENDENCY-INVESTIGATION.csv")
LEAN = os.path.join(ROOT, "Research", "SectionA", "DependencyProposals.lean")
CLASSES = {"CONFIRMED-CORRECTION", "HISTORICALLY-AMBIGUOUS", "ALTERNATIVE-PROOF-ROUTE", "METADATA-ONLY", "UNRESOLVED"}


class Investigation(unittest.TestCase):
    def setUp(self):
        self.rows = list(csv.DictReader(open(CSV, encoding="utf-8")))

    def test_nine_entries_classified(self):
        self.assertEqual(sorted(r["pm_id"] for r in self.rows),
                         sorted(["*3.13", "*3.22", "*3.4", "*3.45", "*3.33", "*3.41", "*3.42", "*5.14", "*5.54"]))
        for r in self.rows:
            self.assertIn(r["classification"], CLASSES)

    def test_evidence_exists(self):
        src = open(LEAN, encoding="utf-8").read()
        names = set(re.findall(r"^theorem (\S+)", src, re.M))
        for r in self.rows:
            for tok in re.findall(r"\b(step\w+|prem\w+|syll333)\b", r["lean_evidence"]):
                self.assertTrue(any(n.startswith(tok) for n in names), (r["pm_id"], tok))

    def test_decisions_cl161(self):
        by = {r["pm_id"]: r for r in self.rows}
        self.assertEqual(sum(r["classification"] == "CONFIRMED-CORRECTION" for r in self.rows), 8)
        self.assertEqual(by["*3.22"]["classification"], "CONFIRMED-CORRECTION")
        self.assertIn("∗2·17", by["*3.22"]["recommendation"])
        self.assertEqual(by["*5.54"]["classification"], "ALTERNATIVE-PROOF-ROUTE")
        self.assertIn("retain ∗2·03", by["*5.54"]["recommendation"])
        src = open(LEAN, encoding="utf-8").read()
        for n in ("pm322_printed_route", "step322_17_args", "route554_by_2_03", "step554b_not_2_03"):
            self.assertIn("#print axioms Principia.SectionAProposals." + n, src)

    def test_ledger_not_changed_here(self):
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        led = {r["pm_id"]: r for r in csv.DictReader(io.StringIO(raw))}
        for r in self.rows:
            fam = "*2.05" if r["pm_id"] in ("*3.33", "*3.41", "*3.42") else "*2.03"
            self.assertIn(fam, led[r["pm_id"]]["deps_pm"].split(), r["pm_id"])


if __name__ == "__main__":
    unittest.main()
