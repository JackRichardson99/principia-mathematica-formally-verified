"""The ledger's lean_statement for each claimed theorem must match Challenge.lean."""
import csv
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def challenge_statements():
    src = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = {}
    for m in re.finditer(r"^theorem Principia\.(\w+)\s*(.*?)\s*:=", src, re.M | re.S):
        out[m.group(1)] = " ".join(m.group(2).split())
    return out


def as_ledger(head):
    """Render `(p q : Formula) (h : A) : B` as `∀ p q : Formula, A → B`."""
    m = re.match(r"^\(([a-z ]+) : Formula\)((?: \(\w+ : [^()]*(?:\([^()]*\)[^()]*)*\))*) : (.*)$", head)
    if not m:
        return None
    hyps = re.findall(r"\(\w+ : ((?:[^()]|\([^()]*\))*)\)", m.group(2))
    return f"∀ {m.group(1)} : Formula, " + "".join(h + " → " for h in hyps) + m.group(3)


class LedgerStatementTests(unittest.TestCase):
    def test_claimed_theorems_match_challenge(self):
        stated = challenge_statements()
        rows = csv.DictReader((ROOT / "ledger" / "ledger-m1.csv").open(newline="", encoding="utf-8"))
        checked, wrong = 0, []
        for row in rows:
            if row["kind"] != "theorem" or row["status"] not in {"proved", "landed"}:
                continue
            checked += 1
            head = stated.get(row["lean_name"])
            if head is None or as_ledger(head) != row["lean_statement"]:
                wrong.append(f"{row['pm_id']}: ledger [{row['lean_statement']}], challenge [{head}]")
        self.assertGreater(checked, 0)
        self.assertEqual(wrong, [])

    def test_rendering(self):
        self.assertEqual(as_ledger("(p q : Formula) (hp : Derives p) : Derives (imp q p)"),
                         "∀ p q : Formula, Derives p → Derives (imp q p)")


if __name__ == "__main__":
    unittest.main()
