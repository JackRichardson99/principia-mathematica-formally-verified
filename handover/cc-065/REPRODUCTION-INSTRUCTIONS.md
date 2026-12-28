# Reproduction (CC-045 to CC-065)

Lean 4.35.0 (`lean-toolchain`), Python 3. From the repository root:

```sh
lake build Solution Calculus Challenge
python3 scripts/check_cc012.py                        # CC-002 to CC-065, about a minute
python3 scripts/reducibility_dependencies.py --check  # the CC-040 register
python3 scripts/ramified_regression.py                # 11 controls
python3 scripts/check_handover_names.py               # names cited in these files
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test
bash verify.sh                                        # needs bubblewrap
(cd handover/cc-065 && sha256sum -c SHA256SUMS)
```

- `check_cc012.py` compiles 41 modules and the 49 they import and compares 1378
  axiom reports with four records, in both directions. It fails on an error, a
  warning, `sorry`, `admit`, a declared axiom or an unrecorded theorem.
- `ramified_regression.py` has four new controls: a non-predicative binder in the
  restricted fragment; a quantified expression counted as a matrix; reducibility
  hidden in comprehension at every arity; a function variable bound in the
  first-order language. For each, the calculus refutes the defect, and with one
  definition altered the defect becomes provable.
- `check_handover_names.py` checks that every Lean name cited in this directory
  exists in the sources. It does not check what the prose says about it.

`REDUCIBILITY-DEPENDENCIES` in `handover/cc-044` is unchanged, so it still lists
∗13·192, ·21, ·22 as not formalized and ∗12·1 at higher types as undetermined.
`STAR-13-STRENGTH.csv` and `STRENGTH-AND-ARITY.md` here supersede those lines.

`STAR-13-STRENGTH.csv` was compiled by hand from the theorems it names.
