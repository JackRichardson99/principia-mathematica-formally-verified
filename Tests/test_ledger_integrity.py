"""Regression tests for the metadata check using the committed inventory."""
import copy
import unittest

from scripts.check_ledger import read_inputs, validate


class LedgerIntegrityTests(unittest.TestCase):
    def setUp(self):
        self.rows, self.config = read_inputs()

    def test_current_inventory_is_aligned(self):
        self.assertEqual(validate(self.rows, self.config), [])

    def test_missing_target(self):
        target = next(name for name in self.config["theorem_names"] if "PM_" in name)
        self.config["theorem_names"].remove(target)
        self.assertTrue(any("Missing theorem target" in e for e in validate(self.rows, self.config)))

    def test_unknown_target(self):
        self.config["theorem_names"].append("Principia.NotInLedger")
        self.assertTrue(any("Unaccounted theorem target" in e for e in validate(self.rows, self.config)))

    def test_duplicate_identifier(self):
        self.rows.append(copy.deepcopy(self.rows[0]))
        self.assertTrue(any("Duplicate PM identifier" in e for e in validate(self.rows, self.config)))

    def test_reference_to_missing_pm_id(self):
        self.rows[-1]["deps_pm"] += " *99.9999"
        self.assertTrue(any("unknown historical dependency" in e for e in validate(self.rows, self.config)))

    def test_self_reference(self):
        self.rows[-1]["deps_pm"] += " " + self.rows[-1]["pm_id"]
        self.assertTrue(any("self/forward" in e for e in validate(self.rows, self.config)))

    def test_definition_not_credited_as_theorem(self):
        if not self.config.get("definition_names"):
            self.skipTest("No compared definitions in this inventory")
        target = self.config["definition_names"][0]
        self.config["theorem_names"].append(target)
        self.assertTrue(any("both theorem and definition" in e for e in validate(self.rows, self.config)))

    def test_unproved_row_cannot_claim_comparator_credit(self):
        row = next(r for r in self.rows if r["kind"] == "theorem" and r["status"] in {"proved", "landed"})
        row["status"] = "todo"
        self.assertTrue(any("Unaccounted theorem target" in e for e in validate(self.rows, self.config)))


if __name__ == "__main__":
    unittest.main()
