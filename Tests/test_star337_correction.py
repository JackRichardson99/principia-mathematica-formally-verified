"""CL-146: the ∗3·37 dependency correction. Experimental, AI-drafted, pending review."""
import csv, io, os, re, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Star337Correction(unittest.TestCase):
    def test_ledger_row(self):
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        rows = {r["pm_id"]: r for r in csv.DictReader(io.StringIO(raw))}
        r = rows["*3.37"]
        self.assertEqual(r["deps_pm"], "*1.11 *2.05 *2.16 *3.3 *3.31")
        self.assertIn("PM-MATS read the printed [Transp] as *2.03", r["errata"])
        self.assertEqual(r["pm_name"], "Transp")

    def test_pm_mats_value_preserved(self):
        rows = list(csv.DictReader(open(os.path.join(ROOT, "ledger", "corrections", "CORRECTIONS.csv"), encoding="utf-8")))
        r = [x for x in rows if x["pm_id"] == "*3.37"]
        self.assertEqual(len(r), 1)
        self.assertEqual(r[0]["before"], "*1.11 *2.03 *2.05 *3.3 *3.31")
        self.assertEqual(r[0]["after"], "*1.11 *2.05 *2.16 *3.3 *3.31")

    def test_lean_proof_uses_2_16(self):
        src = open(os.path.join(ROOT, "Solution.lean"), encoding="utf-8").read()
        m = re.search(r"^theorem Principia\.PM_3_37 .*?(?=\n\n)", src, re.S | re.M)
        self.assertIsNotNone(m)
        body = m.group(0)
        self.assertIn("PM_2_16", body)
        self.assertNotIn("PM_2_03", body)


if __name__ == "__main__":
    unittest.main()
