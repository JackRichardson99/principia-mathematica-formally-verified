# General quantifier extraction and the general ∗9·21 (CL-070, CL-071)

Status: experimental, AI-drafted, pending independent review by Codex. Nothing
here is a result about the unchanged calculus, and nothing here is proposed for
the authoritative calculus.

File: `Research/M2/GeneralExtraction.lean` (namespace `M2.SectionB.GenX`),
stacked on the extended branch (#136). It imports `General921X`, and through it
`ExtendedScope` (`XAtStep`, `XTrace`) and `Obstruction921` (the #135 test context).

## The result

`pm921_general` derives ∗9·21

    (x).φx ⊃ ψx :⊃: (x).φx .⊃. (x).ψx

in `XTrace` for **arbitrary admissible bodies** φ, ψ. The hypotheses are:

| Hypothesis | Meaning | Why it is needed |
|---|---|---|
| `Supply G` | every formula misses some individual name `z` with `G z = some .ind` | ∗9·1 and ∗9·13 are applied at a fresh name |
| `Ready G (mono921 u v)` | the formula is typed and closed | inherited by every step (`esteps_all`) |
| `Good (mono921 u v)`: `Adm` | no term-level quantifier in an atom | ∗2·1 (`pm21`) is postulated only for elementary formulas |
| `Good`: `NonVac` | every quantifier binds an occurrence | `generalize` (∗9·13) requires the name to occur; in particular ψ must contain x |
| `Good`: `IndOnly` | every quantifier ranges over individuals | the name supply is of individuals; ∗9 quantifies individuals |

`supplyO` proves `Supply` for the #135 context `ctxO`, so the hypotheses are
satisfiable. `goodB_ok` turns a Boolean check into `Good`, so each test case is
closed by evaluation.

Every declaration in the file is axiom-free except the semantic corollary
`pm921_general_valid`, which uses `propext`, `Classical.choice` and `Quot.sound`
through `xsound`. The CI step "Check general quantifier extraction and general
∗9·21 on the extended branch (CL-070, CL-071)" checks all 44 `#print axioms`
lines exactly.

## The six parts asked for in CL-070

1. **The extraction function.** `EStep` lists the only moves used: ∗9·01 and
   ∗9·02 under a negation, and ∗9·03–∗9·06 at a disjunction, each usable under
   `neg` and on either side of `disj`. `EStep.toX` shows every move is an
   `XAtStep`. No move interchanges two adjacent quantifiers: each takes one
   quantifier past one negation or one disjunction. (This is a remark about
   the moves used, not a proof that no interchange is derivable in `XTrace`.)
   `extract` pulls the **head** quantifier out of any formula with at least one
   quantifier: under `neg` it recurses and applies ∗9·01/∗9·02; at a
   disjunction it works on the left disjunct if that has quantifiers, and
   otherwise on the right; at a quantifier it stops.
2. **Termination.** `extract` is structural recursion on the formula. The
   whole ∗2·1 argument is induction on `qc`, the number of quantifiers.
   `estep_qc` shows that a move keeps `qc`, and `qc_apply` that substitution
   keeps it. The body under the extracted head has `qc` one smaller, which is
   the induction step.
3. **Well-formedness.** `estep_ready` and `esteps_all`: each move keeps typing
   in the binder context and scope; the shifted operand is typed one binder
   deeper (`weak_maps`, `weak_fits`).
4. **Variable relationships.**
   - Free names: shifting keeps `Occurs` (`kept weak_tracks`); opening at index 0
     with `free z` produces an occurrence of `z` whenever the body uses index 0
     (`occurs_apply`); closing a fresh name under a binder is inserting an
     outer binder (`close_fresh_under`).
   - Bound variables: `Uses k p` says index `k` occurs; `uses_apply` tracks it
     through any action, so `NonVac` is kept by every move (`estep_good`).
   - Capture: the only re-indexing is by `weak` (shift) and `under weak`
     (insert an outer binder); `shift_comm` and `insert_comm` show that opening
     and closing commute with both. These are the identities that make ∗9·1 and
     ∗9·13 land on exactly the extracted matrix, so no variable is captured.
   - Freshness: the instance name is chosen fresh for the whole formula;
     `close_open_fresh` (existing) then returns the original body.
5. **The `XTrace` construction.** `id_general`: ∗2·1 (`p ⊃ p`) at every
   admissible formula. Base case: `qc = 0`, so the formula is elementary and
   ∗2·1 is the primitive. Step: extract the head, lift the extraction to both
   sides of `p ⊃ p` (`ESteps.id`), and finish with `id_univ` or `id_exist`.
   `id_univ` is the ∗9·2 pattern one level up: from ∗2·1 at the fresh instance
   `W[z]`, ∗9·1 gives `(∃y)(∼W y ∨ W z)`, ∗9·13 generalizes `z`, and
   ∗9·01 and ∗9·08 fold the result to `(x)W x ⊃ (x)W x`. `id_exist` is the
   same with ∗9·02 and ∗9·07. The induction hypothesis is used once, at `W[z]`,
   which has fewer quantifiers.
6. **The general ∗9·21.** `chain921` extracts the three quantifiers of ∗9·21 in
   seven moves to `(x)(∃y)(∃w)[∼(φy ⊃ ψy) ∨ ∼φw ∨ ψx]`. `pm921_general`
   derives that prenex form: ∗2·1 at `φz ⊃ ψz` (step 5), ∗9·1 at `w`, ∗9·1 at
   `y`, ∗9·13 at `z`. The four identities above put the closed and opened
   bodies in exactly the shape the chain produces.

## Dependencies on the extended definitions

`id_general` and `pm921_general` use the extended moves only where the other
disjunct contains a quantifier. Where it is elementary, `ext03`–`ext06`
coincide with the original ∗9·03–∗9·06. In `chain921`:

| Move | Rule | Other operand | Order of extraction |
|---|---|---|---|
| 1, 2 | ∗9·01 (original) | n/a | |
| 3 | `ext04` | `(∃w)∼φw` | universal taken past an existential |
| 4 | `ext04` | `(∃y)∼(φy ⊃ ψy)` | universal taken past an existential |
| 5 | `ext05` | contains `(∃w)` and ψ | existential taken past an existential |
| 6 | `ext05` | `ψ`, any body | existential taken past ψ's quantifiers |
| 7 | `ext06` | `∼(φy ⊃ ψy)`, any body | existential taken past φ, ψ's quantifiers |

`extract`, used inside `id_general`, may apply any of `ext03`–`ext06` with a
quantified operand. CL-072 asks whether a restricted order suffices; this table
is its starting point. The original rules used are ∗2·1 (`pm21`), ∗9·1
(`pm91`), ∗9·13 (`generalize`), detachment, and ∗9·01, ∗9·02, ∗9·07, ∗9·08.

## Semantic validity and derivation are separate claims

`pm921_general` is a derivation in `XTrace`. `pm921_general_valid` is truth in
every model, and it follows only through `xsound`, which needs `XStepsHold`
(every extended move is an equivalence in the model). #135 already showed the
two come apart in the unchanged calculus: the formula is valid there, and the
#129 route to it is blocked.

## Test cases (CL-071)

All are `pm921_general supplyO (by rd) (goodB_ok rfl)` in the context `ctxO`,
with `A`, `B` the two binary relations of #135 and individuals 10, 11.

| Case | Theorem | φx | ψx |
|---|---|---|---|
| elementary, shared free variable | `t_elementary` | `A(x, 10)` | `B(x, 10)` |
| single quantified | `t_single` | `(∃w)A(x, w)` | `B(x, 11)` |
| nested universal | `t_nested_univ` | `(y)(w)[A(x, y) ∨ B(x, w)]` | `(y)B(x, y)` |
| nested existential | `t_nested_exist` | `(∃y)(∃w)[A(x, y) ∨ B(x, w)]` | `(∃y)(∃w)[B(x, w) ∨ A(y, x)]` |
| alternating | `t_alternating` | `(y)(∃w)[A(x, y) ∨ B(y, w)]` | `(∃y)(w)[B(x, y) ∨ A(w, x)]` |
| mixed connectives, lifting from the right | `t_mixed` | `∼A(x, 10) ∨ (y)B(x, y)` | `∼[(∃w)A(w, x) ∨ ∼B(x, 11)]` |
| repeated occurrences | `t_repeated` | `A(x, x) ∨ A(x, x)` | `B(x, x)` |
| the #135 counterexample | `t_obstruction` | `(∃w)A(x, w)` | `(∃w)B(x, w)` |
| four-quantifier contraction body | `t_contraction_body` | `(∃w)A(x, w) ∨ (y)(∃w)A(y, w)` | same |

The last row is ∗9·21 at the body that generalized contraction needs (CL-073),
not contraction itself.

## Limitations

- The result is about `XTrace`. It says nothing about the unchanged `Trace`;
  #135 and #137 remain the record there.
- Vacuous quantifiers are excluded by `NonVac`. In particular ψ must contain x.
  ∗9·13 in M2 cannot introduce a vacuous universal, so this hypothesis cannot
  be dropped without a separate rule.
- Only individual quantifiers are covered (`IndOnly`). Extending to other types
  needs a name supply for each type; nothing else in the argument is specific
  to individuals.
- `Supply` is a hypothesis about the context. It is proved for `ctxO`, not for
  every context.
- The induction on the number of quantifiers is a modern metatheoretic
  argument. It is not a claim about how Whitehead and Russell argued: on
  1910 p. 135 they explicitly prefer step-by-step extension to mathematical
  induction (see `GENERALIZED-PROPOSITIONAL-CALCULUS.md` and CL-077).

## Reproduction

    export PATH=$HOME/.elan/bin:$PATH
    mkdir -p .lake/build/lib/lean/Research/M2
    for m in Binding SectionB Soundness ExpandsSemantics ExistentialImport TraceSoundness Obstruction921 ExtendedScope General921X; do
      lake env lean -o .lake/build/lib/lean/Research/M2/$m.olean Research/M2/$m.lean
    done
    lake env lean Research/M2/GeneralExtraction.lean

Expected output: 44 `#print axioms` lines, 43 with "does not depend on any
axioms" and `pm921_general_valid` with `[propext, Classical.choice, Quot.sound]`,
no errors and no warnings.

## Correction (22 Dec 2026)

> **Correction, 22 Dec 2026.** Applied after review by Codex. The text above is kept unchanged as the record. See #143 (the defect and the audit), #144 (supported soundness) and #145 (#137's recovery).
>
> - **Vacuous original theorems:** `pm921_general_valid` is vacuous. It assumes `XStepsHold`, which holds only when the context has no model (#143).
> - **Unaffected syntactic results:** The axiom-free derivation `pm921_general` and the extraction lemmas are unaffected.
> - **The semantic counterexample:** Full `Trace` is unsound under `evalF`: `SupS.trace_unsound` (#144) derives a formula that is false in a model of `ctxO`.
> - **Recovered in the restricted sound calculi:** The conclusion of `pm921_general_valid` is proved unconditionally and directly as `ISound.pm921_valid` (#143), by semantics rather than through soundness.
> - **Still open in the original calculi:** Whether `pm921_general` lies in `XTraceS` in general is not shown. Soundness of the unrestricted `XTrace` cannot hold under `evalF`.
>
> Results recovered in `TraceS` or `XTraceS` hold only in those restricted sound calculi. They do not establish non-derivability in the original `Trace` or the unrestricted `XTrace`.
