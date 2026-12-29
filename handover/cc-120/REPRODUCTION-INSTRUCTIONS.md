# Reproduction (CC-091 to CC-120)

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Lean 4.35.0 (`lean-toolchain`), Python 3 with PyYAML. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # CC-002 to CC-120
python3 scripts/reducibility_dependencies.py --check
python3 scripts/ramified_regression.py                # 17 controls
python3 scripts/check_handover_names.py
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
for d in cc-012 cc-027 cc-044 cc-065 cc-090 cc-120; do (cd "handover/$d" && sha256sum -c SHA256SUMS); done
```

- `check_cc012.py` compares 2398 axiom reports in 81 modules with six records, in both
  directions. 591 declarations in 23 modules are new.
- `ramified_regression.py` has three new controls: the hereditary restriction silently
  widened; a class symbol without its condition; capture of a variable when a class symbol is
  eliminated.
- `check_handover_names.py` covers this directory too. It says that a name exists, not that
  the prose describes it rightly.
- No check was removed or relaxed.

The two CSV files of dependencies were put together by a script from `STAR-13-HISTORICAL.csv`,
`STAR-14-ROUTES.csv`, `STAR-20-INVENTORY.csv` and `STAR-21-INVENTORY.csv`. Those were
compiled by hand from the theorems and pages they name.
