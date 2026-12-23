# Reproduction (CC-013 to CC-027)

Lean 4.35.0 (`lean-toolchain`), Python 3. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                    # CC-002 to CC-024, 16 modules
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                    # needs bubblewrap
(cd handover/cc-027 && sha256sum -c SHA256SUMS)
```

`check_cc012.py` compiles the 16 modules and the 49 they import, in order, and
compares every `#print axioms` report with two records, in both directions:
`handover/cc-012/VERIFIED-DECLARATIONS.csv` (368) and
`handover/cc-027/VERIFIED-DECLARATIONS.csv` (286). It fails on an error, a
warning, `sorry`, `admit`, `axiom` or `native_decide`, on a theorem without a
report, and on a declaration recorded twice. It takes about a minute on four
cores.

To see it fail, change the `axioms` column of any row and run it again.

**Checkpoint of the revision that Codex inspected:** `8780159`; see
`CC-013-VERIFICATION.md`.

The other research modules are checked by their own steps in
`.github/workflows/comparator.yml`.

**How the tables were made.** Declaration names and axioms come from Lean's
output. Statements, pages and citations come from the transcription. The columns
on route, features and historical qualification were written by hand.
