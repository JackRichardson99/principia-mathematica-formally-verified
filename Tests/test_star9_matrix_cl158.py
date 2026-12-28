"""CL-158: the per-level ∗9 matrix matches its tables. Experimental, AI-drafted."""
import csv, os, subprocess, sys, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class MatrixCL158(unittest.TestCase):
    def test_up_to_date(self):
        p = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "star9_matrix_cl158.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_shape(self):
        rows = list(csv.DictReader(open(os.path.join(ROOT, "Research", "M2", "STAR-9-COMPLETION-MATRIX-CL158.csv"), encoding="utf-8")))
        self.assertEqual(len(rows), 49)
        classes = [r["historical_class"] for r in rows]
        self.assertEqual(classes.count("Df"), 10)
        self.assertEqual(classes.count("Pp"), 6)
        self.assertEqual(classes.count("verbal definition"), 1)
