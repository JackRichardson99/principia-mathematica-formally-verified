"""The committed #123 verify.sh logs normalize to the recorded hash (CL-128)."""
import hashlib
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "handover" / "section-a" / "cl-128"
sys.path.insert(0, str(ROOT / "scripts"))
import normalize_verify_log as nv  # noqa: E402


def sums(name):
    out = {}
    for line in (DIR / name).read_text(encoding="utf-8").splitlines():
        digest, file = line.split(maxsplit=1)
        out[file] = digest
    return out


class NormalizedLogsTest(unittest.TestCase):
    def test_raw_logs_are_unchanged(self):
        for file, digest in sums("RAW-SHA256SUMS").items():
            self.assertEqual(hashlib.sha256((DIR / file).read_bytes()).hexdigest(), digest, file)

    def test_all_runs_normalize_to_one_hash(self):
        normalized = sums("NORMALIZED-SHA256SUMS")
        self.assertEqual(len(set(normalized.values())), 1)
        for raw in sums("RAW-SHA256SUMS"):
            lines = (DIR / raw).read_text(encoding="utf-8").split("\n")
            if lines and lines[-1] == "":
                lines.pop()
            text = "\n".join(nv.normalize(lines)) + "\n"
            name = "norm-" + raw[len("raw-"):]
            self.assertEqual(hashlib.sha256(text.encode("utf-8")).hexdigest(), normalized[name], raw)
            self.assertEqual((DIR / name).read_text(encoding="utf-8"), text, name)


if __name__ == "__main__":
    unittest.main()
