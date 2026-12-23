"""CL-139: the coincident-name table matches the Lean module and the level table.
Experimental, AI-drafted, pending review."""
import csv, os, re, unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
M2 = os.path.join(ROOT, "Research", "M2")


def lean_names(path, ns):
    src = open(path, encoding="utf-8").read()
    return {ns + "." + m for m in re.findall(r"^theorem (\S+)", src, re.M)}


class CoincidentResults(unittest.TestCase):
    def setUp(self):
        self.rows = list(csv.DictReader(open(os.path.join(M2, "COINCIDENT-NAME-RESULTS.csv"), encoding="utf-8")))
        self.levels = list(csv.DictReader(open(os.path.join(M2, "STAR-9-GENERALITY-LEVELS.csv"), encoding="utf-8")))

    def test_fourteen_entries_are_the_level_two_entries(self):
        level2 = [r["entry"] for r in self.levels if r["restricted_from_level"] == "3"]
        self.assertEqual(len(level2), 14)
        self.assertEqual([r["entry"] for r in self.rows], level2)

    def test_named_theorems_exist(self):
        names = lean_names(os.path.join(M2, "Coincident9.lean"), "Coincident9")
        for r in self.rows:
            self.assertIn(r["coincident_theorem"], names, r["entry"])
            spec = r["specializes_to_general"].split(" ")[0]
            self.assertIn(spec, names, r["entry"])

    def test_each_theorem_is_checked_in_ci(self):
        wf = open(os.path.join(ROOT, ".github", "workflows", "comparator.yml"), encoding="utf-8").read()
        for r in self.rows:
            self.assertIn("'M2.SectionB." + r["coincident_theorem"] + "'", wf, r["entry"])


if __name__ == "__main__":
    unittest.main()


class CompletionMatrix(unittest.TestCase):
    def test_matrix_matches_tables(self):
        import subprocess, sys
        p = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "star9_matrix.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_forty_nine_entries(self):
        rows = list(csv.DictReader(open(os.path.join(M2, "STAR-9-COMPLETION-MATRIX.csv"), encoding="utf-8")))
        self.assertEqual(len(rows), 49)
        self.assertFalse(any(r["values_for_real_variables"].startswith("yes") for r in rows))
