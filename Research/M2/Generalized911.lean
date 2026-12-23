import Research.M2.RegressionGuards

/-
CL-090 to CL-093 · An experimental calculus with ∗9·11 at every admissible
body. Experimental, AI-drafted, pending review by Codex.

`GTrace` is `XTrace` with one more constructor, `g911`. The original `Trace`
and the extended `XTrace` are not changed: they are imported and embedded.
The only change to the trusted basis is that constructor; no Lean axiom is
added. Whether the unrestricted form has historical warrant is open (CL-097).
-/
namespace M2.SectionB.G911X
open T F Q Scope921 XScope GenX GenC GenP SupS
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

/-! ## CL-090 · The calculus -/

/-- The experimental calculus with generalized ∗9·11.

    `g911` is `φa ∨ φb . ⊃ . (∃x).φx` for a body `W` (the `φ`) that is
    * typed and scoped as the body of an individual binder (`BodyAt G .ind W`),
    * admissible as a quantified formula (`Good (ex W)`): no term-level
      quantifier in an atom, the bound variable occurs, individuals only,
    and for individual names `a ≠ b` of the context, neither occurring in `W`.
    `W` may contain any number of quantifiers of either kind. -/
inductive GTrace (G : Ctx) : F → Prop where
  | base {u : F} : Trace G .original u → GTrace G u
  | context {u w : F} : XAtStep u w → GTrace G w → GTrace G u
  | detach {u w : F} : GTrace G u → GTrace G (impliesF u w) → GTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → GTrace G u →
      GTrace G (generalizeF y k u)
  | g911 {W : F} {a b : Nat} : BodyAt G .ind W → Good (ex W) →
      G a = some .ind → G b = some .ind → a ≠ b → ¬ Occurs a W → ¬ Occurs b W →
      GTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W))

variable {G : Ctx}

/-- Embedding of the extended calculus (and so of the original `Trace`). -/
theorem GTrace.ofX {u : F} (d : XTrace G u) : GTrace G u := by
  induction d with
  | base d => exact .base d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih

theorem GTrace.ofTrace {u : F} (d : Trace G .original u) : GTrace G u := .base d

theorem of_stepsG {u w : F} (s : XSteps u w) (d : GTrace G w) : GTrace G u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

/-- The new primitive gives the obligation of #140–#142 at every admissible body. -/
theorem g911_obligation {W : F} (hW : BodyAt G .ind W) (gE : Good (ex W)) {a b : Nat}
    (ha : G a = some .ind) (hb : G b = some .ind) (ne : a ≠ b) (fa : ¬ Occurs a W) (fb : ¬ Occurs b W) :
    GTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W)) :=
  .g911 hW gE ha hb ne fa fb

/-! ## CL-092 · Contraction at every admissible formula, unconditionally in `GTrace`

The proofs are those of #140 (`con_univ`, `con_exist`, `con_general`) with
`XTrace` read as `GTrace`. The only use of `g911` is in `con_existG`; nothing
here uses contraction to obtain `g911`, so there is no circularity. -/

abbrev ConG (G : Ctx) (Z : F) := GTrace G (impliesF (disj Z Z) Z)

theorem con_univG {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W) (ih : ConG G (instantiateF (free z) W)) :
    ConG G (every W) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  let c2 := disj (.neg (disj (shift Wz) W)) (shift Wz)
  have hc2 : BodyAt G .ind c2 :=
    ⟨⟨⟨apply_ty (weak_maps G emptyB _) rz.1, hW.1⟩, apply_ty (weak_maps G emptyB _) rz.1⟩,
      ⟨apply_scope (weak_fits 0) rz.2, hW.2⟩, apply_scope (weak_fits 0) rz.2⟩
  have l2 := Trace.pm91 hz hc2
  change Trace G .original (impliesF (disj (.neg (disj (instantiateF (free z) (shift Wz)) Wz))
    (instantiateF (free z) (shift Wz))) (ex c2)) at l2
  rw [open_shift] at l2
  have l3 := GTrace.detach ih (.base l2)
  let c1 := ex (disj (.neg (disj (shift W) (insertOuter W))) (shift (shift Wz)))
  have hc1 : BodyAt G .ind c1 :=
    ⟨⟨⟨apply_ty (weak_maps G _ _) hW.1, apply_ty (maps_under (weak_maps G emptyB _) _) hW.1⟩,
        apply_ty (weak_maps G _ _) (apply_ty (weak_maps G emptyB _) rz.1)⟩,
      ⟨apply_scope (weak_fits 1) hW.2, apply_scope (fits_under (weak_fits 0)) hW.2⟩,
        apply_scope (weak_fits 1) (apply_scope (weak_fits 0) rz.2)⟩
  have l4 := Trace.pm91 hz hc1
  change Trace G .original (impliesF (ex (disj (.neg (disj (applyF (under (openA (free z))) (shift W))
      (applyF (under (openA (free z))) (insertOuter W))))
    (applyF (under (openA (free z))) (shift (shift Wz))))) (ex c1)) at l4
  rw [shift_comm, shift_comm, open_insert,
    show applyF (openA (free z)) (shift Wz) = Wz from open_shift _ _] at l4
  have l5 := GTrace.detach l3 (.base l4)
  have occ : Occurs z (ex c1) :=
    .inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open uses z)))
  have l6 := GTrace.generalize hz occ l5
  have e : abstractF z (ex c1) = ex (ex (matCon W)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (.neg (disj (applyF (under (under (closeA z))) (shift W))
        (applyF (under (under (closeA z))) (insertOuter W))))
      (applyF (under (under (closeA z))) (shift (shift Wz))))) = _
    rw [shift_comm, insert_comm, shift_comm, shift_comm, close_fresh_under fresh]
    show F.bind exist .ind (F.bind exist .ind (disj _ (shift (shift (abstractF z Wz))))) = _
    rw [close_open_fresh fresh]
  change GTrace G (every (abstractF z (ex c1))) at l6
  rw [e] at l6
  exact of_stepsG (chainCon W) l6

theorem con_existG {W : F} {a b : Nat} (hW : BodyAt G .ind W) (gE : Good (ex W))
    (ha : G a = some .ind) (hb : G b = some .ind) (ne : a ≠ b)
    (fa : ¬ Occurs a W) (fb : ¬ Occurs b W) : ConG G (ex W) := by
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have uses : GenX.Uses 0 W := gE.nonvac.1
  have l1 : GTrace G (impliesF (disj Wa Wb) (ex W)) := .g911 hW gE ha hb ne fa fb
  have fbWa : ¬ Occurs b Wa := fun o => fb ((kept (open_tracks ne) W).mp o)
  have occb : Occurs b (impliesF (disj Wa Wb) (ex W)) := .inl (.inr (occurs_open uses b))
  have l2 := GTrace.generalize hb occb l1
  have e2 : abstractF b (impliesF (disj Wa Wb) (ex W)) =
      impliesF (disj (shift Wa) W) (shift (ex W)) := by
    show disj (.neg (disj (applyF (closeA b) Wa) (abstractF b Wb))) (applyF (closeA b) (ex W)) = _
    rw [close_fresh0 fbWa, close_open_fresh fb, close_fresh0 (p := ex W) fb]
  change GTrace G (every (abstractF b (impliesF (disj Wa Wb) (ex W)))) at l2
  rw [e2] at l2
  have occa : Occurs a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) :=
    .inl (.inl ((kept (weak_tracks a) Wa).mpr (occurs_open uses a)))
  have l3 := GTrace.generalize ha occa l2
  have e3 : abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))) =
      every (matConE W) := by
    show F.bind univ .ind (disj (.neg (disj (applyF (under (closeA a)) (applyF weak Wa))
      (applyF (under (closeA a)) W))) (applyF (under (closeA a)) (applyF weak (ex W)))) = _
    rw [shift_comm, shift_comm, close_fresh_under fa, close_fresh0 (p := ex W) fa]
    show F.bind univ .ind (disj (.neg (disj (shift (abstractF a Wa)) _)) _) = _
    rw [close_open_fresh fa]
  change GTrace G (every (abstractF a (every (impliesF (disj (shift Wa) W) (shift (ex W)))))) at l3
  rw [e3] at l3
  exact of_stepsG (chainConE W) l3

/-- **Unconditional contraction in `GTrace`.** ∗1·2 at every admissible
    formula, given only a supply of fresh individual names. -/
theorem con_generalG (sup : Supply G) :
    ∀ n (Z : F), qc Z ≤ n → Ready G Z → Good Z → ConG G Z := by
  intro n
  induction n with
  | zero =>
    intro Z h0 hr hg
    exact .base (.pm12 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ n ih =>
    intro Z hn hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm12 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extract Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_all s hr hg
      refine of_stepsG (ESteps.con s) ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      cases q with
      | univ =>
        obtain ⟨z, hz, fresh⟩ := sup W
        have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
        have qz : qc (instantiateF (free z) W) ≤ n := by
          rw [qc_apply]
          have : qc W + 1 ≤ n + 1 := by
            have e : qc W + 1 = qc Z := qB
            rw [e]; exact hn
          exact Nat.le_of_succ_le_succ this
        exact con_univG hz fresh gB.nonvac.1 hW (ih _ qz rz (good_open gB z))
      | exist =>
        obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup W
        exact con_existG hW gB hx hy ne fx fy

theorem con_allG (sup : Supply G) {Z : F} (hr : Ready G Z) (hg : Good Z) : ConG G Z :=
  con_generalG sup _ Z (Nat.le_refl _) hr hg

/-- The relative result of #140, read in `GTrace`: its hypothesis is now met. -/
theorem relative_discharged {W : F} (hW : BodyAt G .ind W) (gE : Good (ex W)) :
    ∀ a b, G a = some .ind → G b = some .ind → a ≠ b → ¬ Occurs a W → ¬ Occurs b W →
      GTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W)) :=
  fun _ _ ha hb ne fa fb => .g911 hW gE ha hb ne fa fb

/-! ## CL-093 · Section A transport, unconditionally in `GTrace` -/

theorem transportG (sup : Supply G) {σ : Nat → F} (hr : ∀ i, Ready G (σ i)) (hg : ∀ i, Good (σ i))
    {A : Principia.Formula} (d : Principia.Derives A) : GTrace G (Transport.instA σ A) := by
  have R := Transport.ready_instA hr
  have Gd := Transport.good_instA hg
  induction d with
  | taut p => exact con_allG sup (R p) (Gd p)
  | add p q => exact .ofX (pm13_general sup (R p) (Gd p) (R q) (Gd q))
  | perm p q => exact .ofX (pm14_general sup (R p) (Gd p) (R q) (Gd q))
  | assoc p q r => exact .ofX (pm15_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r))
  | sum p q r => exact .ofX (pm16_general sup (R p) (Gd p) (R q) (Gd q) (R r) (Gd r))
  | mp _ _ ih jh => exact .detach jh ih

/-- The contraction-free transport of #146 is kept as an independent result;
    in `GTrace` it is a special case of the embedding. -/
theorem transportC_in_G (sup : Supply G) {σ : Nat → F} (hr : ∀ i, Ready G (σ i))
    (hg : ∀ i, Good (σ i)) {A : Principia.Formula} (d : Principia.NoTaut.DerivesC A) :
    GTrace G (Transport.instA σ A) :=
  .ofX (S911.transportC sup hr hg d)

/-- The derived rule ∗3·03 transports too: from `p` and `q`, `p . q`. -/
theorem transport_pm303 (sup : Supply G) {σ : Nat → F} (hr : ∀ i, Ready G (σ i))
    (hg : ∀ i, Good (σ i)) {p q : Principia.Formula} (hp : Principia.Derives p)
    (hq : Principia.Derives q) : GTrace G (Transport.instA σ (Principia.PM_3_01 p q)) :=
  transportG sup hr hg (Principia.PM_3_03 p q hp hq)

end M2.SectionB.G911X

#print axioms M2.SectionB.G911X.GTrace.ofX
#print axioms M2.SectionB.G911X.GTrace.ofTrace
#print axioms M2.SectionB.G911X.of_stepsG
#print axioms M2.SectionB.G911X.g911_obligation
#print axioms M2.SectionB.G911X.con_univG
#print axioms M2.SectionB.G911X.con_existG
#print axioms M2.SectionB.G911X.con_generalG
#print axioms M2.SectionB.G911X.con_allG
#print axioms M2.SectionB.G911X.relative_discharged
#print axioms M2.SectionB.G911X.transportG
#print axioms M2.SectionB.G911X.transportC_in_G
#print axioms M2.SectionB.G911X.transport_pm303
