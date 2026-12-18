# Verification checks

Run the repository's Lean/comparator suite from the root with `bash verify.sh`. It checks the standalone calculus prefix, Lean compilation, named axiom reports, independent kernels and rejection of a changed conclusion. The Python metadata check is complementary and does not verify mathematical proofs.

```sh
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
```

The tests exercise the Section A CSV and comparator alignment, reject missing/misclassified targets and invalid historical dependency references, and allow an explicit distinction between theorem, definition and control targets.

`Tests/test_release_notes.py` checks that `scripts/release_notes.py` reports the configured target counts and refuses a malformed run URL or version.
