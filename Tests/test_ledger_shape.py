"""CL-159: every ledger row has as many fields as the header. Added after a
proposed errata note with an unquoted comma split a field (CL-147, 165e9f0)."""
import csv, io, os, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class LedgerShape(unittest.TestCase):
    def test_field_counts(self):
        raw = open(os.path.join(ROOT, "ledger", "ledger-m1.csv"), "rb").read().decode("utf-8")
        rows = list(csv.reader(io.StringIO(raw)))
        width = len(rows[0])
        bad = [r[0] for r in rows[1:] if r and len(r) != width]
        self.assertEqual(bad, [])

    def test_corrections_shape(self):
        p = os.path.join(ROOT, "ledger", "corrections", "CORRECTIONS.csv")
        rows = list(csv.reader(open(p, encoding="utf-8")))
        self.assertTrue(all(len(r) == len(rows[0]) for r in rows[1:]))
