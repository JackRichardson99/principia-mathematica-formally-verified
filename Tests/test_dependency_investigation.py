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

    def test_ledger_matches_classification(self):
        """On the proposals branch: confirmed rows carry the proposed member and
        a 'not approved' note; the two others are unchanged."""
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        led = {r["pm_id"]: r for r in csv.DictReader(io.StringIO(raw))}
        for r in self.rows:
            old = "*2.05" if r["pm_id"] in ("*3.33", "*3.41", "*3.42") else "*2.03"
            deps = led[r["pm_id"]]["deps_pm"].split()
            if r["classification"] == "CONFIRMED-CORRECTION":
                self.assertNotIn(old, deps, r["pm_id"])
                self.assertIn("not approved", led[r["pm_id"]]["errata"], r["pm_id"])
            else:
                self.assertIn(old, deps, r["pm_id"])

if __name__ == "__main__":
    unittest.main()
