import Research.M2.SuccessiveExtension
import Research.M2.AffineFree

/-
CL-107 · Prerequisites for ∗10, on the experimental calculi. Isolated from the
baseline: nothing here changes `Trace` or `Solution.lean`. No result relies
on the soundness of an unrestricted calculus. AI-drafted, pending review by
Codex.

* `liftA`: every Section A theorem holds in `GTrace` at admissible quantified
  instances.
* `liftC`: every Section A theorem derivable without ∗1·2 (CL-104: 119 of the
  188 schemata) holds already in `XTrace`, with no use of generalized ∗9·11.
* `pm101_general`: ∗10·1, (x).φx ⊃ φy, at every admissible body, in `XTrace`.
* `pm1012_general`: ∗10·12, (x).p ∨ φx . ⊃ . p ∨ (x).φx, in `XTrace`.
-/
namespace M2.SectionB.Star10
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911
open M2.TwoBinder

variable {G : Ctx}

/-! ## Section A at quantified instances -/

/-- Replace the variables of an elementary schema by formulas of Section B. -/
def tr (σ : Nat → F) : Principia.Formula → F
  | .var i => σ i
  | .neg p => .neg (tr σ p)
  | .disj p q => disj (tr σ p) (tr σ q)

structure Adm (G : Ctx) (σ : Nat → F) : Prop where
  ready : ∀ i, Ready G (σ i)
  good : ∀ i, Good (σ i)

theorem tr_ok {σ : Nat → F} (h : Adm G σ) : ∀ p, Ready G (tr σ p) ∧ Good (tr σ p)
  | .var i => ⟨h.ready i, h.good i⟩
  | .neg p => ⟨(tr_ok h p).1, good_neg (tr_ok h p).2⟩
  | .disj p q => ⟨ready_disj (tr_ok h p).1 (tr_ok h q).1, good_disj (tr_ok h p).2 (tr_ok h q).2⟩

/-- **Section A in the generalized calculus.** -/
theorem liftA (sup : Supply G) {σ : Nat → F} (h : Adm G σ) {p : Principia.Formula}
    (d : Principia.Derives p) : GTrace G (tr σ p) := by
  induction d with
  | taut p => exact con_allG sup (tr_ok h p).1 (tr_ok h p).2
  | add p q => exact .ofX (pm13_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2)
  | perm p q => exact .ofX (pm14_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2)
  | assoc p q r => exact .ofX (pm15_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2 (tr_ok h r).1 (tr_ok h r).2)
  | sum p q r => exact .ofX (pm16_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2 (tr_ok h r).1 (tr_ok h r).2)
  | mp _ _ ih jh => exact .detach jh ih

/-- **Section A without ∗1·2, in the extended calculus.** No generalized ∗9·11. -/
theorem liftC (sup : Supply G) {σ : Nat → F} (h : Adm G σ) {p : Principia.Formula}
    (d : Principia.NoTaut.DerivesC p) : XTrace G (tr σ p) := by
  induction d with
  | add p q => exact pm13_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2
  | perm p q => exact pm14_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2
  | assoc p q r => exact pm15_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2 (tr_ok h r).1 (tr_ok h r).2
  | sum p q r => exact pm16_general sup (tr_ok h p).1 (tr_ok h p).2 (tr_ok h q).1 (tr_ok h q).2 (tr_ok h r).1 (tr_ok h r).2
  | mp _ _ ih jh => exact .detach jh ih

/-- Example: ∗2·08 and ∗5·15 (which needs ∗1·2) at any admissible formulas. -/
theorem lift_2_08 (sup : Supply G) {σ : Nat → F} (h : Adm G σ) :
    XTrace G (tr σ (Principia.imp (.var 0) (.var 0))) :=
  liftC sup h (Principia.NoTaut.Search.free_2_08 _)

theorem lift_5_15 (sup : Supply G) {σ : Nat → F} (h : Adm G σ) :
    GTrace G (tr σ ((fun p q => Principia.Formula.disj (Principia.PM_4_01 p q)
      (Principia.PM_4_01 p (.neg q))) (.var 0) (.var 1))) :=
  liftA sup h (Principia.PM_5_15 _ _)

/-! ## The first propositions of ∗10, at every admissible body -/

/-- ∗10·1, `(x).φx . ⊃ . φy`, by the ∗9·2 route with ∗2·1 at a quantified
    instance (`pm21_general`). The printed-route version `pm92_derived`
    needed the instance to be elementary. -/
theorem pm101_general (sup : Supply G) {p : F} {y : Nat} (hy : G y = some .ind)
    (hp : BodyAt G .ind p) (gp : Good (every p)) :
    XTrace G (impliesF (every p) (instantiateF (free y) p)) := by
  let z := instantiateF (free y) p
  let m := disj (.neg p) (shift z)
  have rz : Ready G z := pm915_open hp (Has.var hy) True.intro
  have gz : Good z := good_open gp y
  have rm : BodyAt G .ind m :=
    ⟨⟨hp.1, apply_ty (weak_maps G emptyB .ind) rz.1⟩, ⟨hp.2, apply_scope (weak_fits 0) rz.2⟩⟩
  have line1 : XTrace G (disj (.neg z) z) := pm21_general sup rz gz
  have line2 := Trace.pm91 hy rm
  change Trace G .original (impliesF (instantiateF (free y) (disj (.neg p) (shift z)))
    (.bind exist .ind m)) at line2
  rw [pm92_matrix (free y) p] at line2
  have line3 : XTrace G (ex m) := .detach line1 (.base line2)
  exact of_steps (.step (.left (.base (.root .d01))) (.step .ext05 (.refl _))) line3

/-- ∗10·12, `(x).p ∨ φx . ⊃ : p . ∨ . (x).φx`, at every admissible operands. -/
theorem pm1012_general (sup : Supply G) {q u : F} (hU : Ready G (every (disj (shift q) u)))
    (gU : Good (every (disj (shift q) u))) :
    XTrace G (impliesF (every (disj (shift q) u)) (disj q (every u))) :=
  .context (.right .ext04) (pm21_general sup hU gU)

/-- ∗10·11 is `generalize`; ∗10·27, `(x).φx ⊃ ψx : ⊃ : (x).φx . ⊃ . (x).ψx`,
    is ∗9·21, which `pm921_general` gives at every admissible pair of bodies. -/
theorem pm1027_general (sup : Supply G) {u v : F} (hr : Ready G (mono921 u v)) (hg : Good (mono921 u v)) :
    XTrace G (mono921 u v) := pm921_general sup hr hg

/-! ## Where the current treatment stops -/

/-- `Good` admits only individual binders, so the generalized primitives,
    and with them `liftA`, do not reach a formula that quantifies over a
    function (∗10·5 onwards), although the language can write one.
    Correction, 23 Dec 2026 (CC-001): "∗10·5 onwards" is wrong. ∗10·5 binds
    only an individual (1910 p. 155); the first is ∗12·1 (p. 174). -/
theorem good_excludes_function_binders :
    ¬ Good (.bind univ (.arr .ind .prop) (.atom (app (bound 0) (free 3)))) := fun h => by
  have := h.ind.1
  cases this

end M2.SectionB.Star10

#print axioms M2.SectionB.Star10.tr_ok
#print axioms M2.SectionB.Star10.liftA
#print axioms M2.SectionB.Star10.liftC
#print axioms M2.SectionB.Star10.lift_2_08
#print axioms M2.SectionB.Star10.lift_5_15
#print axioms M2.SectionB.Star10.pm101_general
#print axioms M2.SectionB.Star10.pm1012_general
#print axioms M2.SectionB.Star10.pm1027_general
#print axioms M2.SectionB.Star10.good_excludes_function_binders
