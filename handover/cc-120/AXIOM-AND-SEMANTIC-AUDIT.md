# Axioms and semantic assumptions

25 December 2026 · Claude (AI-assisted) · provisional, pending review by Codex.
Continues `handover/cc-090/AXIOM-AND-SEMANTIC-AUDIT.md`.

## 1. Lean

591 new declarations in 23 modules; all in `VERIFIED-DECLARATIONS.csv`.

| Axioms | Declarations |
|---|---|
| none | 170 |
| `propext` | 44 |
| `Quot.sound` | 1 |
| `propext`, `Quot.sound` | 80 |
| `propext`, `Classical.choice`, `Quot.sound` | 296 |

No `sorry`, `admit`, `native_decide` or declared axiom.

## 2. PM's axioms and the premisses of this work

Comprehension, ∗12·1 and ∗12·11 stand in the parameter `Ax` of each derivation. Premisses for a
single function are hypotheses of the theorem:

| Hypothesis | Says | Realized by |
|---|---|---|
| `WFC G`, `Rich G` | well-formed types; names enough of every type | `GR_ok`, jointly |
| `HSymm`, `HSubs` | ∗13·16; ∗13·101 | strict comprehension; ∗12·1 for expressions |
| `RedAt` | ∗12·1 or ∗12·11 at one function | `red_expressions`, `red_letter`, `red_matrix` |
| `Leib`, `Mem` | identical functions have the same arguments; "φ!x" is a predicative function of φ | `mem_strict_1`, `mem_strict_2`, `mem_expressions_1`, `mem_expressions_2` |
| all of these together | what ∗20 and ∗21 use | `premisses_1`, `premisses_2`, `premisses_2_strict` |
| `Supply G` (M2) | unboundedly many names of individuals | the contexts of the earlier controls |

The theories in question are consistent: each holds in a structure in which some formula fails.

## 3. Derivable or valid?

| Results | How the derivation is obtained |
|---|---|
| printed routes of ∗14, ∗20, ∗21 (`p14_…`, `p20_…`, `p21_…`, `route_…`) | step by step, without completeness |
| other proofs of ∗14 (`star14_…`) and ∗20, ∗21 (`g_…`, `m_…`) | mostly true in every structure, hence derivable, by `complete`. No derivation is exhibited |
| `xtrace_taut`, `xtrace_911` | step by step |
| `term_conservative`; all conservativity in M3 | by completeness; no translation of derivations |
| all "not derivable" | a structure in which the theory holds and the formula fails |

## 4. Single points of failure

| If this is wrong | These fall |
|---|---|
| `celim`, `elim` | what the results on classes and descriptions mean for PM |
| `complete` | conservativity; the second proofs of ∗14, ∗20, ∗21; not the printed routes |
| `gtrace_complete` | `term_conservative`; not `xtrace_taut` |
| `Str.tru`, `s_sound` | the negative results on scope |
| `Matrix`, `HMat`, `ERed` | what strict comprehension and ∗12·1 mean for PM |
