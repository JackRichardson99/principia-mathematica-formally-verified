import Research.M2.GeneralExtraction

/-
CL-072 · A restricted extension: universal before existential.
Experimental, AI-drafted, pending review.

Note of 30 December 2026. `RTrace.toX` puts these derivations into `XTrace`. The older
inference from there to semantic soundness by `xsound` does not hold, because `xsound`
is vacuous (`Defect.xstepsHold_iff`). What is known of `XTrace` is `Typed.txsound`, in
the typed interpretation over an inhabited domain.
-/
namespace M2.SectionB.RX
open T F Q Scope921 XScope GenX

/-- `r` has a quantifier at its top level (not under another quantifier) that
    is universal once its negations are driven inward by ∗9·01, ∗9·02. -/
def topU : Bool → F → Bool
  | _, .atom _ => false
  | pol, .neg p => topU (!pol) p
  | pol, .disj p r => topU pol p || topU pol r
  | pol, .bind univ _ _ => pol
  | pol, .bind exist _ _ => !pol

/-- The restricted extension. A universal may be taken past any operand, as
    ∗9·07 and ∗9·08 already take it past an existential. An existential may be
    taken past an operand only if no universal of that operand is thereby
    placed inside it. -/
inductive RStep : F → F → Prop where
  | base {u w : F} : AtStep u w → RStep u w
  | ext03 {a : Ty} {p r : F} : RStep (disj (.bind univ a p) r) (.bind univ a (disj p (shift r)))
  | ext04 {a : Ty} {p r : F} : RStep (disj r (.bind univ a p)) (.bind univ a (disj (shift r) p))
  | ext05 {a : Ty} {p r : F} : topU true r = false →
      RStep (disj (.bind exist a p) r) (.bind exist a (disj p (shift r)))
  | ext06 {a : Ty} {p r : F} : topU true r = false →
      RStep (disj r (.bind exist a p)) (.bind exist a (disj (shift r) p))
  | negative {u w : F} : RStep u w → RStep (.neg u) (.neg w)
  | left {u w z : F} : RStep u w → RStep (disj u z) (disj w z)
  | right {u w z : F} : RStep u w → RStep (disj z u) (disj z w)
  | binder {u w : F} {q : Q} {k : Ty} : RStep u w → RStep (.bind q k u) (.bind q k w)

theorem RStep.toX {u w : F} (e : RStep u w) : XAtStep u w := by
  induction e with
  | base e => exact .base e
  | ext03 => exact .ext03
  | ext04 => exact .ext04
  | ext05 _ => exact .ext05
  | ext06 _ => exact .ext06
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | binder _ ih => exact .binder ih

inductive RSteps : F → F → Prop
  | refl (u : F) : RSteps u u
  | step {u w z : F} : RStep u w → RSteps w z → RSteps u z

theorem RSteps.toX {u w : F} (s : RSteps u w) : XSteps u w := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step e.toX ih

/-- The restricted derivations: the original `Trace`, closed under `RStep`. -/
inductive RTrace (G : Ctx) : F → Prop where
  | base {u : F} : Trace G .original u → RTrace G u
  | context {u w : F} : RStep u w → RTrace G w → RTrace G u
  | detach {u w : F} : RTrace G u → RTrace G (impliesF u w) → RTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → RTrace G u →
      RTrace G (generalizeF y k u)

theorem RTrace.toX {G : Ctx} {u : F} (d : RTrace G u) : XTrace G u := by
  induction d with
  | base d => exact .base d
  | context e _ ih => exact .context e.toX ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih

theorem of_rsteps {G : Ctx} {u w : F} (s : RSteps u w) (d : RTrace G w) : RTrace G u := by
  induction s with
  | refl => exact d
  | step e _ ih => exact .context e (ih d)

section Obstruction
open Obs

/-- The #136 chain leaves the restriction at its second step: inside the
    antecedent it takes `(∃r)ψ` past `(s)∼φ`. -/
theorem chainX_step2_outside :
    topU true (F.bind univ .ind (F.neg (A (bound 1) (bound 0)))) = true := rfl

/-- A chain inside the restriction. Prefix `(x″)(∃x′)(s′)(∃x)(∃s)(r)(∃r″)`;
    indices x″ 6, x′ 5, s′ 4, x 3, s 2, r 1, r″ 0. -/
abbrev MR : F := disj (.neg (disj (.neg (A (bound 3) (bound 2))) (B (bound 3) (bound 1))))
  (disj (.neg (A (bound 5) (bound 4))) (B (bound 6) (bound 0)))
abbrev PR : F := every (ex (every (ex (ex (every (ex MR))))))

/-- 18 restricted steps; every existential move has its side condition checked. -/
theorem chainR : RSteps mono PR :=
  (RSteps.step (.left (.negative (.binder (.left (.base (.root .d02))))))
  (RSteps.step (.left (.negative (.binder (.base (.root .d07)))))
  (RSteps.step (.left (.base (.root .d01)))
  (RSteps.step (.left (.binder (.base (.root .d01))))
  (RSteps.step (.left (.binder (.binder (.base (.root .d02)))))
  (RSteps.step (.right (.left (.base (.root .d01))))
  (RSteps.step (.right (.left (.binder (.base (.root .d02)))))
  (RSteps.step (.right .ext04)
  (RSteps.step .ext04
  (RSteps.step (.binder (.right (.ext05 rfl)))
  (RSteps.step (.binder (.ext06 rfl))
  (RSteps.step (.binder (.binder (.right .ext03)))
  (RSteps.step (.binder (.binder .ext04))
  (RSteps.step (.binder (.binder (.binder (.ext05 rfl))))
  (RSteps.step (.binder (.binder (.binder (.binder (.ext05 rfl)))))
  (RSteps.step (.binder (.binder (.binder (.binder (.binder .ext03)))))
  (RSteps.step (.binder (.binder (.binder (.binder (.binder (.binder (.right (.base (.root (.d06 (by pl)))))))))))
  (RSteps.step (.binder (.binder (.binder (.binder (.binder (.binder (.base (.root (.d06 (by pl))))))))))
  (RSteps.refl _)))))))))))))))))))

/-- Names a = 10, b = 11, c = 12. -/
abbrev Zr : F := disj (.neg (Af 10 11)) (Bf 10 12)
abbrev e0 : F := disj (.neg Zr) (disj (.neg (Af 10 11)) (B (free 10) (bound 0)))
abbrev e1 : F := every (ex (disj (.neg (disj (.neg (A (free 10) (bound 2))) (B (free 10) (bound 1))))
  (disj (.neg (Af 10 11)) (B (free 10) (bound 0)))))
abbrev e2 : F := ex (every (ex (disj (.neg (disj (.neg (A (bound 3) (bound 2))) (B (bound 3) (bound 1))))
  (disj (.neg (Af 10 11)) (B (free 10) (bound 0))))))
abbrev e3 : F := every (ex (ex (every (ex (disj (.neg (disj (.neg (A (bound 3) (bound 2))) (B (bound 3) (bound 1))))
  (disj (.neg (A (bound 5) (bound 4))) (B (free 10) (bound 0))))))))

/-- The prenex form, derived in the original `Trace` from ∗2·1 at an elementary
    instance: ∗9·1 four times and ∗9·13 three times. -/
theorem PR_traced : Trace ctxO .original PR := by
  have h10 : ctxO 10 = some .ind := rfl
  have h11 : ctxO 11 = some .ind := rfl
  have h12 : ctxO 12 = some .ind := rfl
  have b0 : BodyAt ctxO .ind e0 := by unfold BodyAt; rd
  have b1 : BodyAt ctxO .ind e1 := by unfold BodyAt; rd
  have b2 : BodyAt ctxO .ind e2 := by unfold BodyAt; rd
  have b3 : BodyAt ctxO .ind e3 := by unfold BodyAt; rd
  have rZ : Ready ctxO Zr := by unfold Ready; rd
  have one : Trace ctxO .original (disj (.neg Zr) Zr) := Trace.pm21 (by pl) rZ
  have two : Trace ctxO .original (ex e0) := Trace.detach one (Trace.pm91 h12 b0)
  have three : Trace ctxO .original (generalizeF 12 .ind (ex e0)) :=
    Trace.generalize h12 (.inl (.inr (.inr rfl))) two
  have four : Trace ctxO .original (ex e1) := Trace.detach three (Trace.pm91 h11 b1)
  have five : Trace ctxO .original (ex e2) := Trace.detach four (Trace.pm91 h10 b2)
  have six : Trace ctxO .original (generalizeF 11 .ind (ex e2)) :=
    Trace.generalize h11 (.inr (.inl (.inr rfl))) five
  have seven : Trace ctxO .original (ex e3) := Trace.detach six (Trace.pm91 h10 b3)
  have occ : Occurs 10 (ex e3) := .inr (.inr (.inl (.inr rfl)))
  exact Trace.generalize h10 occ seven

/-- **∗9·21 at the #135 bodies in the restricted extension.** -/
theorem pm921_obstruction_R : RTrace ctxO mono := of_rsteps chainR (.base PR_traced)

end Obstruction

/-! ## ∗2·1 at every admissible formula, inside the restriction

Head extraction can always respect the restriction: at a disjunction whose two
sides both have quantifiers, first bring both heads out; then a universal head
crosses freely, and an existential head crosses only an existential. -/

inductive EStepR : F → F → Prop where
  | d01 {a : Ty} {p : F} : EStepR (.neg (.bind univ a p)) (.bind exist a (.neg p))
  | d02 {a : Ty} {p : F} : EStepR (.neg (.bind exist a p)) (.bind univ a (.neg p))
  | e03 {a : Ty} {p r : F} : EStepR (disj (.bind univ a p) r) (.bind univ a (disj p (shift r)))
  | e04 {a : Ty} {p r : F} : EStepR (disj r (.bind univ a p)) (.bind univ a (disj (shift r) p))
  | e05 {a : Ty} {p r : F} : topU true r = false →
      EStepR (disj (.bind exist a p) r) (.bind exist a (disj p (shift r)))
  | e06 {a : Ty} {p r : F} : topU true r = false →
      EStepR (disj r (.bind exist a p)) (.bind exist a (disj (shift r) p))
  | negative {u w : F} : EStepR u w → EStepR (.neg u) (.neg w)
  | left {u w z : F} : EStepR u w → EStepR (disj u z) (disj w z)
  | right {u w z : F} : EStepR u w → EStepR (disj z u) (disj z w)

theorem EStepR.toE {u w : F} (e : EStepR u w) : EStep u w := by
  induction e with
  | d01 => exact .d01
  | d02 => exact .d02
  | e03 => exact .e03
  | e04 => exact .e04
  | e05 _ => exact .e05
  | e06 _ => exact .e06
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem EStepR.toR {u w : F} (e : EStepR u w) : RStep u w := by
  induction e with
  | d01 => exact .base (.root .d01)
  | d02 => exact .base (.root .d02)
  | e03 => exact .ext03
  | e04 => exact .ext04
  | e05 h => exact .ext05 h
  | e06 h => exact .ext06 h
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

inductive ERSteps : F → F → Prop where
  | refl (u : F) : ERSteps u u
  | step {u w z : F} : EStepR u w → ERSteps w z → ERSteps u z

theorem ERSteps.trans {u w z : F} (s : ERSteps u w) (t : ERSteps w z) : ERSteps u z := by
  induction s with
  | refl => exact t
  | step e _ ih => exact .step e (ih t)

theorem ERSteps.tail {u w z : F} (s : ERSteps u w) (e : EStepR w z) : ERSteps u z :=
  s.trans (.step e (.refl _))

theorem ERSteps.neg {u w : F} (s : ERSteps u w) : ERSteps (.neg u) (.neg w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.negative e) ih

theorem ERSteps.left {u w : F} (z : F) (s : ERSteps u w) : ERSteps (disj u z) (disj w z) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left e) ih

theorem ERSteps.right {u w : F} (z : F) (s : ERSteps u w) : ERSteps (disj z u) (disj z w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.right e) ih

theorem ERSteps.toE {u w : F} (s : ERSteps u w) : ESteps u w := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step e.toE ih

theorem ERSteps.id {u w : F} (s : ERSteps u w) : RSteps (impliesF u u) (impliesF w w) := by
  induction s with
  | refl => exact .refl _
  | step e _ ih => exact .step (.left (.negative e.toR)) (.step (.right e.toR) ih)

theorem topU_qc {p : F} (h : qc p = 0) (pol : Bool) : topU pol p = false := by
  induction p generalizing pol with
  | atom => rfl
  | neg _ ih => exact ih h _
  | disj _ _ ih jh =>
    show (topU pol _ || topU pol _) = false
    rw [ih (add_zero_left h), jh (add_zero_right h)]
    rfl
  | bind => exact Nat.noConfusion h

/-- Head extraction inside the restriction. -/
theorem extractR (Z : F) (h : 0 < qc Z) : ∃ q a W, ERSteps Z (.bind q a W) := by
  induction Z with
  | atom => exact absurd h (Nat.lt_irrefl 0)
  | neg p ih =>
    obtain ⟨q, a, W, s⟩ := ih h
    cases q with
    | univ => exact ⟨exist, a, .neg W, s.neg.tail .d01⟩
    | exist => exact ⟨univ, a, .neg W, s.neg.tail .d02⟩
  | disj p r ih jh =>
    cases Nat.eq_zero_or_pos (qc p) with
    | inl hp =>
      have hr : 0 < qc r := by
        have h' : 0 < qc p + qc r := h
        rw [hp, Nat.zero_add] at h'
        exact h'
      obtain ⟨q, a, W, s⟩ := jh hr
      cases q with
      | univ => exact ⟨univ, a, _, (s.right p).tail .e04⟩
      | exist => exact ⟨exist, a, _, (s.right p).tail (.e06 (topU_qc hp true))⟩
    | inr hp =>
      obtain ⟨q, a, W, s⟩ := ih hp
      cases Nat.eq_zero_or_pos (qc r) with
      | inl hr =>
        cases q with
        | univ => exact ⟨univ, a, _, (s.left r).tail .e03⟩
        | exist => exact ⟨exist, a, _, (s.left r).tail (.e05 (topU_qc hr true))⟩
      | inr hr =>
        obtain ⟨q', a', W', s'⟩ := jh hr
        have both := (s.left r).trans (s'.right (.bind q a W))
        cases q with
        | univ => exact ⟨univ, a, _, both.tail .e03⟩
        | exist =>
          cases q' with
          | univ => exact ⟨univ, a', _, both.tail .e04⟩
          | exist => exact ⟨exist, a, _, both.tail (.e05 rfl)⟩
  | bind q a p => exact ⟨q, a, p, .refl _⟩

variable {G : Ctx}

theorem id_univ_R {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W)
    (ih : RTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    RTrace G (impliesF (every W) (every W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift hW rz)
  change Trace G .original (impliesF (disj (.neg Wz) (instantiateF (free z) (shift Wz)))
    (ex (disj (.neg W) (shift Wz)))) at l2
  rw [open_shift] at l2
  have l3 := RTrace.detach ih (.base l2)
  have occ : Occurs z (ex (disj (.neg W) (shift Wz))) :=
    .inr ((kept (weak_tracks z) Wz).mpr (occurs_open uses z))
  have l4 := RTrace.generalize hz occ l3
  have e : abstractF z (ex (disj (.neg W) (shift Wz))) =
      ex (disj (insertOuter (.neg W)) (shift W)) := by
    show F.bind exist .ind (disj (.neg (applyF (under (closeA z)) W))
      (applyF (under (closeA z)) (applyF weak Wz))) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist .ind (disj _ (shift (abstractF z Wz))) = _
    rw [close_open_fresh fresh]
    rfl
  change RTrace G (every (abstractF z (ex (disj (.neg W) (shift Wz))))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d01))) (.context (.base (.root .d08)) l4)

theorem id_exist_R {W : F} {z : Nat} (hz : G z = some .ind) (fresh : ¬ Occurs z W)
    (uses : GenX.Uses 0 W) (hW : BodyAt G .ind W)
    (ih : RTrace G (impliesF (instantiateF (free z) W) (instantiateF (free z) W))) :
    RTrace G (impliesF (ex W) (ex W)) := by
  let Wz := instantiateF (free z) W
  have rz : Ready G Wz := pm915_open hW (Has.var hz) True.intro
  have l2 := Trace.pm91 hz (body_shift' hW rz)
  change Trace G .original (impliesF (disj (instantiateF (free z) (shift (.neg Wz))) Wz)
    (ex (disj (shift (.neg Wz)) W))) at l2
  rw [open_shift] at l2
  have l3 := RTrace.detach ih (.base l2)
  have occ : Occurs z (ex (disj (shift (.neg Wz)) W)) :=
    .inl ((kept (weak_tracks z) (.neg Wz)).mpr (occurs_open uses z))
  have l4 := RTrace.generalize hz occ l3
  have e : abstractF z (ex (disj (shift (.neg Wz)) W)) =
      ex (disj (shift (.neg W)) (insertOuter W)) := by
    show F.bind exist .ind (disj (applyF (under (closeA z)) (applyF weak (.neg Wz)))
      (applyF (under (closeA z)) W)) = _
    rw [close_fresh_under fresh, close_shift_under]
    show F.bind exist .ind (disj (shift (.neg (abstractF z Wz))) _) = _
    rw [close_open_fresh fresh]
  change RTrace G (every (abstractF z (ex (disj (shift (.neg Wz)) W)))) at l4
  rw [e] at l4
  exact .context (.left (.base (.root .d02))) (.context (.base (.root .d07)) l4)

/-- **∗2·1 at every admissible formula, in the restricted extension.** -/
theorem id_general_R (sup : Supply G) : ∀ n (Z : F), qc Z ≤ n → Ready G Z → Good Z →
    RTrace G (impliesF Z Z) := by
  intro n
  induction n with
  | zero =>
    intro Z h0 hr hg
    exact .base (.pm21 (plain_of (Nat.le_zero.mp h0) hg.adm) hr)
  | succ n ih =>
    intro Z hn hr hg
    cases Nat.eq_zero_or_pos (qc Z) with
    | inl h0 => exact .base (.pm21 (plain_of h0 hg.adm) hr)
    | inr hpos =>
      obtain ⟨q, a, W, s⟩ := extractR Z hpos
      obtain ⟨rB, gB, qB⟩ := esteps_all s.toE hr hg
      refine of_rsteps s.id ?_
      have ha : a = .ind := gB.ind.1
      subst ha
      obtain ⟨z, hz, fresh⟩ := sup W
      have hW : BodyAt G .ind W := ⟨rB.1, rB.2⟩
      have rz : Ready G (instantiateF (free z) W) := pm915_open hW (Has.var hz) True.intro
      have qz : qc (instantiateF (free z) W) ≤ n := by
        rw [qc_apply]
        have : qc W + 1 ≤ n + 1 := by
          have e : qc W + 1 = qc Z := qB
          rw [e]; exact hn
        exact Nat.le_of_succ_le_succ this
      have ihz := ih _ qz rz (good_open gB z)
      cases q with
      | univ => exact id_univ_R hz fresh gB.nonvac.1 hW ihz
      | exist => exact id_exist_R hz fresh gB.nonvac.1 hW ihz

/-! ## When the general route of `chain921` stays inside the restriction -/

theorem topU_apply (s : Action) (p : F) (pol : Bool) : topU pol (applyF s p) = topU pol p := by
  induction p generalizing s pol with
  | atom => rfl
  | neg _ ih => exact ih s _
  | disj _ _ ih jh =>
    show (topU pol _ || topU pol _) = (topU pol _ || topU pol _)
    rw [ih s pol, jh s pol]
  | bind q _ _ _ => cases q <;> rfl

/-- The seven moves of `chain921` are restricted moves whenever ψ has no
    quantifier and φ has no universal at its top level. -/
theorem chain921_R {u v : F} (hv : qc v = 0) (hu : topU true u = false) :
    RSteps (mono921 u v) (every (ex (ex (mat921 u v)))) := by
  have v1 := topU_qc hv true
  have v0 := topU_qc hv false
  refine .step (.right (.left (.base (.root .d01)))) <|
    .step (.left (.base (.root .d01))) <|
    .step (.right .ext04) <|
    .step .ext04 <|
    .step (.binder (.ext05 ?_)) <|
    .step (.binder (.binder (.right (.ext05 ?_)))) <|
    .step (.binder (.binder (.ext06 ?_))) <|
    .refl _
  · show (topU true (applyF weak (ex (.neg u))) || topU true v) = false
    rw [topU_apply, v1]; rfl
  · show topU true (applyF weak v) = false
    rw [topU_apply, v1]
  · show topU true (applyF (under weak) (.neg (impliesF u v))) = false
    rw [topU_apply]
    show (topU true u || topU false v) = false
    rw [hu, v0]; rfl

/-- The prenex form of ∗9·21, derived inside the restriction (only the original rules
    and ∗2·1 from `id_general_R`). -/
theorem prenex921_R (sup : Supply G) {u v : F} (hr : Ready G (mono921 u v))
    (hg : Good (mono921 u v)) : RTrace G (every (ex (ex (mat921 u v)))) := by
  have hu : BodyAt G .ind u := ⟨hr.1.2.1, hr.2.2.1⟩
  have hv : BodyAt G .ind v := ⟨hr.1.2.2, hr.2.2.2⟩
  have gu : Good (every u) := ⟨hg.adm.2.1, hg.nonvac.2.1, hg.ind.2.1⟩
  have gv : Good (every v) := ⟨hg.adm.2.2, hg.nonvac.2.2, hg.ind.2.2⟩
  obtain ⟨z, hz, fz⟩ := sup (mono921 u v)
  have fu : ¬ Occurs z u := fun o => fz (.inr (.inl o))
  have fv : ¬ Occurs z v := fun o => fz (.inr (.inr o))
  let uz := instantiateF (free z) u
  let vz := instantiateF (free z) v
  have ru : Ready G uz := pm915_open hu (Has.var hz) True.intro
  have rv : Ready G vz := pm915_open hv (Has.var hz) True.intro
  -- (1) ∗2·1 at the instance φz ⊃ ψz
  have l1 := id_general_R sup _ (impliesF uz vz) (Nat.le_refl _)
    ⟨⟨ru.1, rv.1⟩, ru.2, rv.2⟩ ⟨⟨(good_open gu z).adm, (good_open gv z).adm⟩,
      ⟨(good_open gu z).nonvac, (good_open gv z).nonvac⟩, ⟨(good_open gu z).ind, (good_open gv z).ind⟩⟩
  -- (2) ∗9·1 at the inner existential
  let Az := F.neg (impliesF uz vz)
  let b2 := disj (shift Az) (disj (.neg u) (shift vz))
  have rA : Ready G Az := ⟨⟨ru.1, rv.1⟩, ru.2, rv.2⟩
  have hb2 : BodyAt G .ind b2 :=
    ⟨⟨apply_ty (weak_maps G emptyB _) rA.1, hu.1, apply_ty (weak_maps G emptyB _) rv.1⟩,
      apply_scope (weak_fits 0) rA.2, hu.2, apply_scope (weak_fits 0) rv.2⟩
  have l2 := Trace.pm91 hz hb2
  change Trace G .original (impliesF (disj (instantiateF (free z) (shift Az))
    (disj (.neg uz) (instantiateF (free z) (shift vz)))) (ex b2)) at l2
  rw [open_shift, open_shift] at l2
  have l3 := RTrace.detach l1 (.base l2)
  -- (3) ∗9·1 at the outer existential
  let A := F.neg (impliesF u v)
  let b1 := ex (disj (shift A) (disj (insertOuter (.neg u)) (shift (shift vz))))
  have hb1 : BodyAt G .ind b1 :=
    ⟨⟨apply_ty (weak_maps G _ _) ⟨hu.1, hv.1⟩, apply_ty (maps_under (weak_maps G emptyB _) _) hu.1,
        apply_ty (weak_maps G _ _) (apply_ty (weak_maps G emptyB _) rv.1)⟩,
      apply_scope (weak_fits 1) ⟨hu.2, hv.2⟩, apply_scope (fits_under (weak_fits 0)) hu.2,
        apply_scope (weak_fits 1) (apply_scope (weak_fits 0) rv.2)⟩
  have l4 := Trace.pm91 hz hb1
  change Trace G .original (impliesF (ex (disj (applyF (under (openA (free z))) (shift A))
    (disj (applyF (under (openA (free z))) (insertOuter (.neg u)))
      (applyF (under (openA (free z))) (shift (shift vz)))))) (ex b1)) at l4
  rw [shift_comm, shift_comm, open_insert,
    show applyF (openA (free z)) (shift vz) = vz from open_shift _ _] at l4
  have l5 := RTrace.detach l3 (.base l4)
  -- (4) ∗9·13: generalize the instance name
  have occ : Occurs z (ex b1) :=
    .inr (.inr ((kept (weak_tracks z) _).mpr ((kept (weak_tracks z) _).mpr (occurs_open gv.nonvac.1 z))))
  have l6 := RTrace.generalize hz occ l5
  have e : abstractF z (ex b1) = ex (ex (mat921 u v)) := by
    show F.bind exist .ind (F.bind exist .ind (disj
      (applyF (under (under (closeA z))) (shift A))
      (disj (applyF (under (under (closeA z))) (insertOuter (.neg u)))
        (applyF (under (under (closeA z))) (shift (shift vz)))))) = _
    rw [shift_comm, shift_comm, shift_comm, insert_comm,
      close_fresh_under (p := A) (fun o => fz (.inl o)), close_fresh_under (p := .neg u) fu]
    show F.bind exist .ind (F.bind exist .ind (disj _ (disj _ (shift (shift (abstractF z vz)))))) = _
    rw [close_open_fresh fv]
  change RTrace G (every (abstractF z (ex b1))) at l6
  rw [e] at l6
  exact l6

/-- ∗9·21 in the restricted extension for those bodies, by the general route. -/
theorem pm921_R {u v : F} (sup : Supply G) (hr : Ready G (mono921 u v))
    (hg : Good (mono921 u v)) (hv : qc v = 0) (hu : topU true u = false) :
    RTrace G (mono921 u v) := by
  exact of_rsteps (chain921_R hv hu) (prenex921_R sup hr hg)

section Tests
open Obs

/-- Elementary bodies, inside the restriction by the general route. -/
theorem r_elementary : RTrace ctxO (mono921 (A (bound 0) (free 10)) (B (bound 0) (free 10))) :=
  pm921_R supplyO (by rd) (goodB_ok rfl) rfl rfl

/-- An existential φ and an elementary ψ. -/
theorem r_single : RTrace ctxO (mono921 (ex (A (bound 1) (bound 0))) (B (bound 0) (free 11))) :=
  pm921_R supplyO (by rd) (goodB_ok rfl) rfl rfl

/-- The general route leaves the restriction at the #135 bodies: ψ has a quantifier. -/
theorem r_obstruction_route_outside : qc Obs.v ≠ 0 := fun h => Nat.noConfusion h

end Tests

end M2.SectionB.RX
#print axioms M2.SectionB.RX.RStep.toX
#print axioms M2.SectionB.RX.RSteps.toX
#print axioms M2.SectionB.RX.RTrace.toX
#print axioms M2.SectionB.RX.of_rsteps
#print axioms M2.SectionB.RX.chainX_step2_outside
#print axioms M2.SectionB.RX.chainR
#print axioms M2.SectionB.RX.PR_traced
#print axioms M2.SectionB.RX.pm921_obstruction_R
#print axioms M2.SectionB.RX.extractR
#print axioms M2.SectionB.RX.id_general_R
#print axioms M2.SectionB.RX.topU_apply
#print axioms M2.SectionB.RX.chain921_R
#print axioms M2.SectionB.RX.prenex921_R
#print axioms M2.SectionB.RX.pm921_R
#print axioms M2.SectionB.RX.r_elementary
#print axioms M2.SectionB.RX.r_single
#print axioms M2.SectionB.RX.r_obstruction_route_outside
