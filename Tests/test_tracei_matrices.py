"""CL-165, CL-166, CL-168: TraceI correspondence and substitution matrices. Experimental, AI-drafted."""
import csv, os, re, subprocess, sys, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M2 = os.path.join(ROOT, "Research", "M2")


def theorems(path):
    src = open(path, encoding="utf-8").read()
    return set(re.findall(r"^theorem (\S+)", src, re.M))


class Matrices(unittest.TestCase):
    def test_generator_check(self):
        r = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "star9_matrix_cl168.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_copy_generator_check(self):
        r = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "tracei_star9.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_subst_theorems_exist(self):
        names = theorems(os.path.join(M2, "TraceIStar9Subst.lean"))
        rows = list(csv.DictReader(open(os.path.join(M2, "PREDICATE-SUBSTITUTION-MATRIX.csv"), encoding="utf-8")))
        self.assertEqual(len(rows), 26)
        for r in rows:
            self.assertIn(r["theorem"].split(".", 1)[1], names)
            self.assertIn("keeps each individual", r["side_conditions"])

    def test_counts(self):
        rows = [r for r in csv.DictReader(open(os.path.join(M2, "STAR-9-COMPLETION-MATRIX-CL168.csv"), encoding="utf-8"))
                if r["historical_class"] not in ("Df", "Pp", "verbal definition")]
        self.assertEqual(len(rows), 32)
        count = lambda c: sum(r[c].startswith("yes") for r in rows)
        self.assertEqual(count("elementary_predicate_substitution"), 27)
        self.assertEqual(count("compound_predicate_substitution"), 1)
        self.assertEqual(count("quantified_predicate_substitution"), 0)
        self.assertEqual(count("full_historical_generality"), 0)

    def test_no_sorry(self):
        for f in ("TraceI.lean", "TraceIStar9.lean", "TraceIStar9Subst.lean", "TraceISemantics.lean"):
            src = open(os.path.join(M2, f), encoding="utf-8").read()
            code = re.sub(r"/-.*?-/", "", src, flags=re.S)
            code = re.sub(r"--[^\n]*", "", code)
            self.assertNotRegex(code, r"\bsorry\b|\badmit\b|^axiom ", f)


if __name__ == "__main__":
    unittest.main()
