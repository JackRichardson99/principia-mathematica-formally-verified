# Reproduction (CC-011)

Lean 4.35.0 (`lean-toolchain`), Python 3. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                    # the 11 new modules
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                    # needs bubblewrap
```

`check_cc012.py` compiles the new modules and their dependencies in order and
compares every `#print axioms` report with `VERIFIED-DECLARATIONS.csv` in both
directions. It fails on an error, warning, `sorry`, `admit`, `axiom` or
`native_decide`, and on a theorem without a report. It takes under a minute on
four cores.

Every other research module is checked by its step in
`.github/workflows/comparator.yml`; the last step there runs
`check_cc012.py`.

`STAR-10-LEDGER.csv`, `STAR-9-GENERALITY-MATRIX.csv` and
`VERIFIED-DECLARATIONS.csv` were generated from the Lean sources, the Lean
output and the transcription; axioms and declaration names were not typed by
hand. The *route* and *historical qualification* columns were written by hand.
