# Verification checks

Run the repository's Lean/comparator suite from the root with `bash verify.sh`. It checks the standalone calculus prefix, Lean compilation, named axiom reports, independent kernels and rejection of a changed conclusion. The Python metadata check is complementary and does not verify mathematical proofs.

```sh
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
```

The tests exercise the Section A CSV and comparator alignment, reject missing/misclassified targets and invalid historical dependency references, and allow an explicit distinction between theorem, definition and control targets.

`Tests/test_release_notes.py` checks that `scripts/release_notes.py` reports the configured target counts and refuses a malformed run URL or version.

`Tests/test_lean_refs.py` recomputes the "Lean references" column of the ∗3, ∗4 and ∗5 chapter reports, and the "Direct references" column of the ∗2 report, from `Solution.lean` with `scripts/lean_refs.py`, and fails on any difference.

`Tests/test_ledger_statements.py` checks that the `lean_statement` of every claimed theorem in the ledger matches its statement in `Challenge.lean`.
