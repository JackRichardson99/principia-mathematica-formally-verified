# Review of soundness and of vacuous hypotheses (DU-020, DU-024)

Duet, 29 December 2026.

## 1. Verdict

**No unsoundness was found in the current files.** No finding is Critical or High. Status: COMPLETED-PROVISIONAL.

## 2. Rebuild

I compiled every Lean file of two heads in a fresh GitHub runner, with my own script and without the project's scripts.

| Head | Files compiled | Theorems | Declared axioms | `sorry` |
|---|---|---|---|---|
| `6c63e1f` (#226) | 183 of 183 | 6,796 | 0 | 0 |
| `b333df3` (#224) | 176 of 176 | 6,159 | 0 | 0 |
| together | 200 modules | 7,773 different names | 0 | 0 |

Every theorem depends on a subset of `propext`, `Classical.choice`, `Quot.sound`. There is one `opaque`, a value of the
metaprogram that reads dependencies, and no theorem of the calculi uses it.
Reproduce: workflow `duet-probes.yml` on branch `duet/lean-probes` (`578f37d`), run 52594399308. The full lists are
`lean/scan-6c63e1f.txt.gz` and `lean/scan-b333df3.txt.gz`.
I did not run the project's own test suite. Its checks are green on these heads.

This shows that the theorems follow from their definitions. It does not show that the definitions say what the book
says.

## 3. Points examined

**Empty domains.** ∗9·05–∗9·08 fail when there is no individual (`d05_empty`). The project assumes an individual, which
agrees with the existential import the authors accept. `s_sound` of M3 holds over an empty domain, but the derivations
need names, so the calculus never applies there. McGinnis reports the same for his ∗9 (`thm9_unsound_empty`).

**Function witnesses.** The first semantics (`evalF` with `Realizes`) covers six types only. This is the defect that
the project itself found on 22 December. The typed semantics repairs it. I found no use of the old semantics behind a
current claim.

**Substitution.** `act_agree` and `applyF_iff` state that substitution and evaluation commute, with capture excluded by
construction. I read the statements against ∗9 and ∗10 and found no missing condition.

**Vacuous hypotheses.** For every structure of assumptions in M3 (`Rich`, `Closed`, `HSymm`, `HSubs`, `RedAt`, `Cal`,
`BoolAt`, `Star23`, `Star23Free` and the others) there is a theorem that produces an instance. The axiom sets are
satisfied together (`all_consistent`, `theories_consistent`, `four_theories`). `Supply` is satisfied (`supply_met`).

**F-15 (Low to Medium).** Nine theorems remain in the files whose hypothesis `StepsHold` or `XStepsHold` is false. They are
true and say nothing: `TraceSoundness.sound_given_steps`, `XScope.xsound`, `Obs.instance_not_derivable`,
`Obs.contraction_instance_not_derivable`, `Restricted.uu_instance_not_derivable`,
`Restricted.eu_instance_not_derivable`, `Conservativity.semantic_conservativity`, `Conservativity.derives_tautology`,
`GenX.pm921_general_valid`. The project records this in
three documents. A reader of the Lean files does not see it, and names such as "not_derivable" and "sound" invite a wrong
use. The registry marks two of them. A one-line notice at each declaration is enough.

## 4. DU-024: ∗14 and its assumptions

∗14·01 and ∗14·02 are contextual definitions. In the Lean files a description is always eliminated through them (`elim`). No
description is a term, and no proposition of ∗14 receives existence or uniqueness as an unprinted hypothesis, so far as I
could find by reading the statements of all 47 propositions. In 276 small structures (`tools/star13_14_models.py`) the
propositions divide as follows according to what identity must satisfy.

| What the proposition needs of "=" as defined in ∗13·01 | Propositions of ∗14 |
|---|---|
| nothing | 121, 14, 142, 144, 18, 2, 201, 204, 21, 22, 23, 24, 241, 271, 272, 28, 31, 33, 34 |
| symmetry | 12, 13, 131, 145, 16, 202, 205, 27 |
| symmetry for some instances only | 17, 171 |
| full identity (∗13·101) | 122, 15, 203, 25, 26, 123, 124 |
| only: x = y . y = x .⊃. ψx ⊃ ψy | 32, 331, 332, **242** |

∗14·3 and the propositions which are definitions unfolded were not in the run. ∗14·3 speaks of propositions as apparent
variables, which the authors say they "cannot do legitimately" here (p. 194).

The last row corrects the project's tables at ∗14·242 (F-12, next document).

The implicit assumption that matters is not about descriptions. It is that identity is symmetrical. The authors prove it
at ∗13·16 and then do not cite it at the elimination rules. See `Fidelity/STANDARD-REVIEW.md`, DU-012.
