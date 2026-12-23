# Reproduction instructions (CL-125)

Lean 4.35.0 (`lean-toolchain`); `export PATH=$HOME/.elan/bin:$PATH`. Python 3 for the scripts, bubblewrap for `verify.sh`. Use a worktree with its own `.lake`: `verify.sh`'s sandbox cannot bind a `.lake` symlink (seen while running CL-113 locally).

## Any branch

```
lake build Solution
bash verify.sh
python3 scripts/check_ledger.py
python3 -m unittest discover -s Tests
python3 scripts/semantic_regression.py --self-test      # where Research/M2 has it
python3 handover/cl-125/tools/run_workflow_locally.py . /tmp/ci.log   # every workflow run step, in order
```

## Rebuild a rehearsal branch

```
git switch -c scratch origin/main
python3 handover/cl-125/tools/build_rehearsal.py . <ref> <ref> ...   # stops on a conflict that needs a person
python3 handover/cl-125/tools/consolidate_workflow.py . origin/main .github/workflows/comparator.yml report.json <same refs>
```

The ref lists for branches A and B are in INTEGRATION-REHEARSAL.md. In branch A, the README conflict from #119 and #120's ledger regeneration had to be resolved by hand.

## The contraction package (#161)

See `Research/M2/CONTRACTION-PACKAGE.md` on that branch. `python3 scripts/contraction/emit_package.py .` regenerates the Lean file and the CSV.

## Hashes at the time of this handover

| Branch | Head |
| --- | --- |
| main | `18a14c9` |
| #158 `research/cl-111-integration-baseline` | `37fcddf` |
| #159 `integration/cl-114-section-a-reconciliation` | `fb3bef9` |
| #160 `research/cl-113-unified-supported-soundness` | `76a046d` |
| #161 `research/cl-116-contraction-package` | `ddb907a` |
| #162 `research/cl-118-star9-generalization` | `5a93234` |
| #163 `research/cl-118-typed-corollaries` | `7d98266` |
| #164 `research/cl-120-typed-gaps` | `be0507a` |
| #165 `research/cl-119-existential-contraction` | `afd26b8` |
| #166 `research/cl-122-star10-advance` | `5f98364` |
| rehearsal A | `398d7d5` (CI 51236871064) |
| rehearsal B | `ea3453c` (CI 51239587839) |
