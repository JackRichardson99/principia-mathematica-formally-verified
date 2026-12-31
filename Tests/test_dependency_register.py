"""The dependency register is up to date with the ledger and the Lean proofs (CL-136)."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class DependencyRegisterTest(unittest.TestCase):
    def test_register_is_current(self):
        p = subprocess.run([sys.executable, str(ROOT / "scripts" / "dependency_register.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)


if __name__ == "__main__":
    unittest.main()
