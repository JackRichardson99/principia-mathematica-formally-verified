# Reproduction instructions

1. Linux with Git, Python 3, bubblewrap and user namespaces. Install elan; install `leanprover/lean4:v4.35.0` (or download the GitHub release archive and run `elan toolchain link leanprover/lean4:v4.35.0 <dir>`).
2. Clone the repository and check out the branch under test.
3. Section A: `bash verify.sh`; `python3 scripts/check_ledger.py`; `python3 -m unittest discover -s Tests`.
4. Branch-specific checks: `bash scripts/check_calculus_spec.sh` (#109), `bash scripts/check_statement_forms.sh` (#110), `bash scripts/check_section_a_controls.sh` (#113), `bash scripts/check_negative_tests.sh` (#114).
5. Dependencies (#115): `lake build Solution`, then `FORMAL_DEPS_OUT=Research/Dependencies/formal-dependencies.csv lake env lean Research/Dependencies/FormalDeps.lean` and `python3 Research/Dependencies/compare_dependencies.py`.
6. M2 (#116–#118, on #107): `lake build Calculus`; `mkdir -p .lake/build/lib/lean/Research/M2`; compile `Binding.lean` and `SectionB.lean` with `lake env lean -o .lake/build/lib/lean/Research/M2/<Name>.olean Research/M2/<Name>.lean`; then `lake env lean Research/M2/<File>.lean` and compare the `#print axioms` lines.
7. Compare results with handover/VERIFICATION-RESULTS.md and the CI runs on each PR.
