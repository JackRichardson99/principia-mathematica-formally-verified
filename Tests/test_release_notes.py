"""Tests for the release-notes draft."""
import contextlib
import io
import json
import unittest
from pathlib import Path

from scripts.release_notes import main

RUN = "https://github.com/JackRichardson99/principia-mathematica-formally-verified/actions/runs/1"


class ReleaseNotesTests(unittest.TestCase):
    def draft(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main([RUN, *args]), 0)
        return out.getvalue()

    def test_counts_match_configuration(self):
        config = json.loads(Path("comparator.json").read_text())
        text = self.draft("--version", "v0.2.0")
        self.assertIn(f"{len(config['theorem_names'])} theorems", text)
        self.assertIn(f"{len(config['definition_names'])} definitions", text)
        self.assertIn(RUN, text)
        for definition in config["definition_names"]:
            self.assertIn(f"`{definition}`", text)

    def test_rejects_bad_arguments(self):
        for args in (["not-a-url"], [RUN, "--version", "1.0"]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                main(args)


if __name__ == "__main__":
    unittest.main()
