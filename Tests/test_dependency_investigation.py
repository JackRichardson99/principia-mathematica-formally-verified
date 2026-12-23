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

    def test_ledger_matches_classification(self):
        """On the corrections branch (CL-161): each confirmed row carries the
        approved member and an approval note; ∗5·54 keeps ∗2·03."""
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        led = {r["pm_id"]: r for r in csv.DictReader(io.StringIO(raw))}
        for r in self.rows:
            old = "*2.05" if r["pm_id"] in ("*3.33", "*3.41", "*3.42") else "*2.03"
            deps = led[r["pm_id"]]["deps_pm"].split()
            if r["classification"] == "CONFIRMED-CORRECTION":
                self.assertNotIn(old, deps, r["pm_id"])
                self.assertIn("approved by Codex and Jack", led[r["pm_id"]]["errata"], r["pm_id"])
                self.assertIn("PM-MATS read", led[r["pm_id"]]["errata"], r["pm_id"])
            else:
                self.assertIn(old, deps, r["pm_id"])
        self.assertIn("*2.17", led["*3.22"]["deps_pm"].split())

    def test_ledger_shape(self):
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        rows = list(csv.reader(io.StringIO(raw)))
        self.assertTrue(all(len(x) == len(rows[0]) for x in rows if x), "column count")

    def test_corrections_rows(self):
        rows = list(csv.DictReader(open(os.path.join(ROOT, "ledger", "corrections", "CORRECTIONS.csv"), encoding="utf-8")))
        cl147 = [r for r in rows if r["cl"] == "CL-147"]
        self.assertEqual(sorted(r["pm_id"] for r in cl147),
                         sorted(["*3.13", "*3.22", "*3.33", "*3.4", "*3.41", "*3.42", "*3.45", "*5.14"]))
        for r in cl147:
            self.assertIn("approved", r["status"])
            self.assertNotEqual(r["before"], r["after"])


if __name__ == "__main__":
    unittest.main()
