# Reproduction (CC-066 to CC-090)

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean 4.35.0 (`lean-toolchain`), Python 3 with PyYAML. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # CC-002 to CC-090, about 75 seconds
python3 scripts/reducibility_dependencies.py --check
python3 scripts/ramified_regression.py                # 14 controls
python3 scripts/check_handover_names.py
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
for d in cc-012 cc-027 cc-044 cc-065 cc-090; do (cd "handover/$d" && sha256sum -c SHA256SUMS); done
```

- `check_cc012.py` compiles 58 modules and the 49 they import, and compares 1807 axiom
  reports with five records.
- `ramified_regression.py` has three new controls: ∗12·1 for expressions passing under the
  name of the letter form; strict comprehension at a quantified expression; a
  description without its condition of uniqueness.
- `check_handover_names.py` now covers this directory as well as `cc-065`.
- No check was removed, and none was relaxed for the earlier directories.

`STAR-13-HISTORICAL.csv`, `STAR-14-INVENTORY.csv` and `REDUCIBILITY-USES.csv` were
compiled by hand from the theorems and pages they name.
