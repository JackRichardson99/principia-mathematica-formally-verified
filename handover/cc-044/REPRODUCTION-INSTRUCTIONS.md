# Reproduction (CC-028 to CC-044)

Lean 4.35.0 (`lean-toolchain`), Python 3. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # CC-002 to CC-041
python3 scripts/reducibility_dependencies.py --check  # CC-040
python3 scripts/ramified_regression.py                # CC-043
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
(cd handover/cc-044 && sha256sum -c SHA256SUMS)
```

- `check_cc012.py` compiles 27 modules and the 49 they import, and compares all
  1024 axiom reports with three records, in both directions: 368 (`cc-012`), 286
  (`cc-027`), 370 (here). About a minute on four cores.
- `reducibility_dependencies.py` reads the theory of each result from its
  elaborated Lean statement and rebuilds the register. Without `--check` it
  rewrites it.
- `ramified_regression.py` checks seven defects both ways. The calculus as it
  stands refutes the defect; with one definition altered, the defect is provable.
  It also feeds nine wrong records to the two checkers.

**CI.** The CC checks run in their own job, "Quantifier and ramified calculi",
beside the job "Comparator". The step was moved, with nothing dropped, because
the main job had come within four minutes of its limit.

**Checkpoint before this work:** `d52b0a2`.

**How the tables were made.** Declarations and axioms come from Lean's output, and
the status column of the reducibility register is computed. In the ∗12 ledger the
wording and pages come from the transcription; citations come from a search of it;
requirements, status and classification were written by hand.
