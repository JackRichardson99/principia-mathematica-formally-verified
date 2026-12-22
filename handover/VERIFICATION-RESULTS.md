# Verification results · Claude, 22 December 2026

Environment: cloud container; Lean 4.35.0 (commit eb6cafb7) from the GitHub release archive linked with `elan toolchain link`; bubblewrap 0.9.0 (apt, with Jack's approval); Python 3. All runs below are local unless a CI run is named. Provisional pending Codex's audit.

| Revision | Command | Result |
| --- | --- | --- |
| `main` 18a14c9 | `bash verify.sh` | exit 0; con-ron accepted 694 declarations; Nanoda and Lean kernels accepted; "Your solution is okay!"; detach and PM_5_75 changed conclusions rejected |
| `main` 18a14c9 | `python3 scripts/check_ledger.py`; `python3 -m unittest discover -s Tests` | 189/189, 2 controls, 6 definitions; 16 tests OK |
| `main` 18a14c9 | `lake env lean Solution.lean` | 197 no-axiom lines; 5 semantic results use propext, Classical.choice, Quot.sound |
| `main` 18a14c9, disposable copy | ∗3·1 unfolded in Solution, `lake comparator` | rejected: "statement do not match: 'Principia.PM_3_1'" |
| `main` 18a14c9, disposable copy | `Derives.taut` misspelled inside a `fail_if_success` block | `lake build Solution` succeeded (vacuous negative) |
| #109 35c8fbb | `bash scripts/check_calculus_spec.sh`; `bash verify.sh` | spec holds in 3 modules; 6 mutations rejected; verify exit 0; CI 51086633227, 51086648842 success |
| #110 8bd78c0 | `bash scripts/check_statement_forms.sh`; `bash verify.sh` | 2 modules keep forms; 3 unfolded copies rejected; verify exit 0; CI success |
| #111 4ff6736 | `bash verify.sh` | role check passes; comparator passes; fails in #81's right-grouped ∗2·33 fixture at Solution.lean:1906 (by design, see CL-006 memo); CI 51086806134, 51087677313 failure |
| #112 caca3b5 | `bash verify.sh`; metadata | exit 0; CI 51088235384, 51088251582 success |
| #113 2cab064 | `bash scripts/check_section_a_controls.sh`; `bash verify.sh` | 6 controls axiom-free in 2 modules; 6 statements match; weakened twin rejected; verify exit 0; CI success |
| #114 9c5ada9 | `bash scripts/check_negative_tests.sh`; `bash verify.sh` | 4/4 negatives fail by type mismatch; self-tests pass; verify exit 0; CI success. Same checker: 7/7 on #69, 9/9 on #106 |
| #115 1fae55f | `FormalDeps.lean`; `compare_dependencies.py` | 189 theorems; 84/52/11/42; scanner disagrees once (∗2·73); CI success |
| #116 d52d6f8 | `lake env lean Research/M2/SectionABridge.lean` | 9 declarations axiom-free; M2 Python tests OK; CI success |
| #117 ed8894f | `lake env lean Research/M2/Renaming.lean` | 5 declarations axiom-free; CI success |
| #118 5c86ce8 | `lake env lean Research/M2/Soundness.lean` | 6 declarations axiom-free; CI success |
| #119 ef94226 | `lake env lean Research/M2/Alpha.lean` | 9 declarations axiom-free, no errors; CI success |
| #120 dd5181b | `section_b_ledger.py` on SectionB output | 321 rows, 117 printed and axiom-free; CI regenerates and diffs; CI success |
| #121 4543786 | `lake env lean Research/M3/RamifiedTypes.lean` | 9 declarations axiom-free, no errors; CI success |
| #122 2af3917 | `lake env lean Research/M2/ExpandsSemantics.lean` | no errors; 4 declarations axiom-free; `expands_iff` uses propext, Classical.choice, Quot.sound; CI success |
| #123 b4b362c | `bash verify.sh`; `check_ledger.py`; unit tests | exit 0; comparator okay; coverage 189/2/25/6; both conclusion controls and six isolated mutations rejected; right-grouped fixture builds, definition check rejects PM_2_33, relocated example fails at GroupingReadings.lean:26:2 by type mismatch; 18 tests OK; log SHA-256 ff6b5c05…62ad2; CI success |
| #124 06b085c | `lake env lean Research/M2/ExistentialImport.lean` | 21 theorems, no errors; 7 axiom-free, 14 classical (permitted set); CI success |
| #107 109d89a | M2 Binding.lean, SectionB.lean | 138 and 117 no-axiom lines; no errors |
| S4+S2+S3 simulation (#82, #81, #84, #83→#106, #16, #43, #107 on main) | `bash verify.sh` | exit 0, including #81 and #84 checks |
| #106 + #69 (#112) | `bash verify.sh` | exit 0 |

Not run: any check needing page images (Wikisource refused); #43's workflow (left for the maintainer).
