# Section A dependency graphs (CL-010)

Two graphs over the 189 numbered theorem entries of Section A, kept separate:

- **Formal graph** (`formal-dependencies.csv`): what each Lean proof term in Solution.lean actually uses, read from the elaborated terms by `FormalDeps.lean`, not from the source text. `direct_refs` keeps named helpers as `rule:<name>` and the substitution metatheorem as `subst`; `expanded_refs` follows helpers to numbered theorems and primitives, the convention of `scripts/lean_refs.py`.
- **Citation graph** (`deps_pm` in `ledger/ledger-m1.csv`): PM-MATS's list of the propositions each printed demonstration cites. This is a secondary index, not a transcription of the page. Its relation to the printed brackets and to other indexes is CL-012.

Both leave out the definitions (∗2·33, ∗3·01, ∗3·02, ∗4·01, ∗4·02, ∗4·34), ∗1·01 and detachment (∗1·1, ∗1·11).

## Reproduce

```
lake build Solution
FORMAL_DEPS_OUT=Research/Dependencies/formal-dependencies.csv lake env lean Research/Dependencies/FormalDeps.lean
python3 Research/Dependencies/compare_dependencies.py
```

## Results at `main` 18a14c9 (Lean 4.35.0)

| Relation between the PM-MATS citations and the proof term | Theorems |
| --- | ---: |
| Same numbered propositions | 84 |
| Every citation used; the proof adds steps | 52 |
| Every citation used, some only through a helper | 11 |
| At least one citation not used anywhere in the term | 42 |

The steps most often added without a citation are Syll (∗2·05 in 24 theorems, ∗2·06 in 16), ∗3·03, ∗4·21, ∗3·26, ∗2·08, ∗3·27 and ∗4·22. The citation most often unused is ∗2·03 (9 theorems), which CHAPTER-3.md explains: PM cites *Transp* for a family, PM-MATS records ∗2·03, and in this encoding another member (∗2·15, ∗2·16 or ∗2·17) is the one that applies. `subst` (the admissibility of substitution) occurs directly only in ∗2·03 and ∗2·08.

Per-theorem detail is in `dependency-comparison.csv`, including the citations each proof does not use (`cited_not_expanded`). The largest gaps are in ∗4·72, ∗4·78, ∗4·79, ∗5·16, ∗5·17 and ∗5·71, which the M1-R review stack addresses.

On the M1-R stack tip (#69, 3aa5f1b) the same comparison gives 84 / 65 / 15 / 25: the number of theorems with an unused citation falls from 42 to 25. On the S2 tip (#106, 51ac1cb) it is unchanged from `main`, because S2 adds comparisons as `example`s and leaves the theorem terms of ∗2 and ∗3 as they are, apart from ∗3·3 which is unchanged there too.

## Check on scripts/lean_refs.py

The textual scanner and the elaborated terms agree on 188 of 189 theorems. For ∗2·73 the scanner adds ∗2·02: the proof's local name `have lift := …` matches the helper `Rule.lift`, which uses ∗2·02. The elaborated term contains no such step. The scanner in draft #66 (local `let`/`have` names) returns the elaborated set for ∗2·73. No chapter table is affected, since the ∗2 report lists direct references.

## Limits

The citation graph is PM-MATS's, not a reading of the 1910 pages; differences here locate candidates for CL-008, they do not establish historical discrepancies. A citation "not used" can still be honoured by an equivalent step under another number. AI-assisted, pending review.

The graph across sections, ∗1 to ∗22 (CC-143), is in `graph/`. It has five layers and its own `README.md`.
