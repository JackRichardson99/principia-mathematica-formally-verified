# Reproducing M1a

The only target is `Principia.detach`. From ¬p ∨ q and p, infer q. In the left case p contradicts ¬p. In the right case q is given. This tests a modern interpretation of detachment. The historical rule ∗1·11 and the five-line argument for ∗2·08 still require separate source review and reconstruction.

## Run from a clean checkout

On Linux with Git, elan, Python 3, bubblewrap and working user namespaces, run `bash verify.sh`. Lake selects the Lean release in `lean-toolchain`. There are no third-party Lean packages. Run `lake build` alone for a compilation check on other platforms.

1. Inspect the reference statement in [Challenge.lean](Challenge.lean) and the independent proof in [Solution.lean](Solution.lean). Each module builds separately under the same declaration name.
2. Check the axiom report. This control should use no axioms. The comparator allows at most the three standard axioms in [comparator.json](comparator.json).
3. Check the comparator output for the original proof and external kernel replays. A temporary configuration resolves the kernel paths from the pinned toolchain.
4. Inspect the negative control. A fresh copy changes the conclusion to p. It must compile and fail comparison against q. The tracked files stay unchanged.

## Interpreting a run

Record the commit, workflow URL, target, axiom report and negative result together. Recheck modifications to the challenge, script, workflow or configuration independently. A passing run covers the named statement at that revision only. It gives no credit toward the 189 historical theorems.

The original Lean code, verification scripts and their configuration are licensed under Apache-2.0. The grant excludes the book, scans, transcriptions, ledger, editorial materials and third-party works. ChatGPT drafted the infrastructure and both control proofs at Jack Richardson's request.
