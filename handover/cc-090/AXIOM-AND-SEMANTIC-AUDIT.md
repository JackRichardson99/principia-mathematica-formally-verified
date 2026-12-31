# Axioms and semantic assumptions

24 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.

## 1. Lean

429 new declarations in 17 modules. Axiom reports, all recorded in
`VERIFIED-DECLARATIONS.csv` and compared in both directions by `check_cc012.py`:

| Axioms | Declarations |
|---|---|
| none | 126 |
| `propext` | 19 |
| `Quot.sound` | 3 |
| `propext`, `Quot.sound` | 86 |
| `propext`, `Classical.choice`, `Quot.sound` | 195 |

No `sorry`, `admit`, `native_decide` or declared axiom.

## 2. PM's axioms

∗12·1, ∗12·11 and comprehension are never Lean axioms. They are the parameter `Ax` of
`HTrace G Ax`, visible in each statement. `HTrace G None'` has none.

## 3. Hypotheses, and whether they can be met

| Hypothesis | Says | Realized |
|---|---|---|
| `WFC G` | the names have well-formed types | `GR_ok` |
| `Rich G` | unboundedly many names of every well-formed type | `GR_ok`, jointly |
| `Closed Predicative G Ax` | axioms typed and closed under change of names | every historical theory: `hist_closed` |
| `HSymm`, `HSubs` | ∗13·16, ∗13·101 in the theory | `strict_symm`, `expressions_subs` |
| fields of `Values` (CC-087) | an algebra with full quantifiers | `classicalValues` |

## 4. Derivability and validity

- `HTrace` and `DThm` mean **derivable**.
- Many positive results of ∗13 and ∗14 are obtained by `h_valid` or `d_valid`: true in
  every structure of the theory, hence derivable by the completeness theorem
  `complete`. The conclusion is derivability. The proof exhibits no derivation and is
  not PM's demonstration.
- The routes in `HistoricalRoutes.lean` and `Star14Routes.lean` compose derivations step
  by step, as do the earlier files on ∗13.
- `complete` uses `Classical.choice` and `Rich`. A reviewer who doubts it should
  regard the results that depend on it as valid only.
- `order_conservative` and `logic_conservative` are semantic. They give no procedure for
  rewriting derivations.

## 5. Single points of failure

| If this is wrong | These fall |
|---|---|
| `sat`, `r_sound` | all separations by models of the first kind |
| `Str.tru`, `s_sound` | non-derivability of extensionality and of the scope laws |
| `complete` | conservativity; most positive results of ∗14 |
| `Matrix`, `HMat`, `ERed` | what the results mean for PM |
