import Research.M2.HistXExact

/-
CC-130, CC-135, second round · Generalized ∗9·11 without generalized ∗9·1.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

`Hist911` is `HistX` with ∗9·11 at every function, quantified or not, and ∗9·1 still at elementary
functions only. `not_hist911`: a theorem of it with two or more quantifiers that come out as ∃ has
the form φx ∨ φy .⊃. (∃z).φz, of ∗9·11 itself. So ∗9·21, ∗9·22, ∗9·3 and every instance of ∗9·1 at a
quantified function stay underivable: generalized ∗9·11 does not replace generalized ∗9·1.

The form is seen on the skeleton of ∼ and ∨, which no definition, no substitution and no
generalization changes. A theorem of that form cannot be the minor premiss of another, since s ∨ s is
never ∼(t ∨ t) ∨ t.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {p q r u v w a b : F} {x y z n : Nat} {k : Ty}

/-- `HistX` with ∗9·11 at every function in which the variable occurs. The names may be the same, and may
    occur in the function, which `GTrace` does not allow. -/
inductive Hist911 (G : Ctx) : F → Prop where
  | base {p : F} : HistX G p → Hist911 G p
  | pm911 {u : F} {x y : Nat} {k : Ty} : G x = some k → G y = some k → BodyAt G k u → GenX.Uses 0 u →
      Hist911 G (disj (at' x u) (at' y u) ⇒ .bind exist k u)
  | detach {u w : F} : Hist911 G u → Hist911 G (u ⇒ w) → Hist911 G w
  | context {u w : F} : XAtStep u w → Hist911 G w → Hist911 G u
  | unfoldDef {u w : F} : XAtStep u w → Ready G u → Hist911 G u → Hist911 G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → Hist911 G u → Hist911 G (generalizeF y k u)

/-! ## The skeleton -/

inductive Sk where
  | leaf | no (s : Sk) | or (s t : Sk)
def Sk.size : Sk → Nat
  | .leaf => 1
  | .no s => s.size + 1
  | .or s t => s.size + t.size + 1
/-- The formula without its quantifiers and with its atoms made equal. -/
def sk : F → Sk
  | .atom _ => .leaf
  | .neg p => .no (sk p)
  | .disj p r => .or (sk p) (sk r)
  | .bind _ _ p => sk p
theorem sk_apply (p : F) : ∀ s, sk (applyF s p) = sk p := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact fun s => congrArg Sk.no (ih s)
  | disj p r ih jh => exact fun s => by simp only [applyF, sk, ih, jh]
  | bind q k p ih => exact fun s => ih _
theorem sk_step (e : XAtStep u w) : sk u = sk w := by
  have base : ∀ {u w}, AtStep u w → sk u = sk w := fun e => by
    induction e with
    | root d => cases d <;> simp only [sk, sk_apply]
    | bothUniv | bothExist => simp only [sk, sk_apply]
    | negative _ ih | left _ ih | right _ ih | binder _ ih => simp only [sk, ih]
  induction e with
  | base e => exact base e
  | ext03 | ext04 | ext05 | ext06 => simp only [sk, sk_apply]
  | negative _ ih | left _ ih | right _ ih | binder _ ih => simp only [sk, ih]
/-- The form of ∗9·11. -/
def Shape (p : F) : Prop := ∃ s, sk p = .or (.no (.or s s)) s

/-! ## How the quantifiers are shared out in such a theorem -/

def IsOr (p : F) : Prop := ∃ a b, p = .disj a b
/-- Behind universal quantifiers, ∼χ ∨ ψ, where ψ has an ∃, and χ has at least two for each further one, and
    one more unless it is still a disjunction. -/
def Share : F → Prop
  | .disj (.neg p) r => 1 ≤ (cnt r).1 ∧ 2 * (cnt r).1 ≤ (cnt p).1 + 2 ∧ (2 * (cnt r).1 < (cnt p).1 + 2 ∨ IsOr p)
  | .bind .univ _ p => Share p
  | _ => False
theorem share_apply (p : F) : ∀ s, Share p → Share (applyF s p) := by
  induction p with
  | atom | neg => exact fun _ h => h.elim
  | disj p r _ _ =>
    intro s h
    cases p with
    | neg p =>
      simp only [applyF, Share, cnt_apply]
      refine ⟨h.1, h.2.1, h.2.2.imp_right ?_⟩
      rintro ⟨a, b, rfl⟩; exact ⟨_, _, rfl⟩
    | atom | disj | bind => exact h.elim
  | bind c k p ih =>
    intro s h
    cases c with
    | univ => exact ih _ h
    | exist => exact h.elim
theorem share_sink (h : Share p) : Share (sink univ k p) := by
  unfold sink
  split
  · next o =>
    match p, h with
    | .bind .univ _ p, h => exact h
    | .disj (.neg p) r, h =>
      have up := cnt_apply (openA (free 0))
      by_cases hp : GenX.Uses 0 (.neg p)
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hp, hr, ite_true]; exact h
        · simp only [go, hp, hr, ite_true, ite_false, Share, un, up, flipQ, (cnt_go p).1]
          exact ⟨h.1, by have := h.2.1; omega, .inl (by have := h.2.1; omega)⟩
      · simp only [go, hp, ite_false, un, applyF, Share, up, (cnt_go r).2]
        refine ⟨h.1, h.2.1, h.2.2.imp_right ?_⟩
        rintro ⟨a, b, rfl⟩; exact ⟨_, _, rfl⟩
  · exact share_apply p _ h

/-- **A theorem of `Hist911` has at most one ∃, or is of the form of ∗9·11.** -/
theorem hist911_form (d : Hist911 G p) : (cnt (inner p)).1 ≤ 1 ∨ (Shape p ∧ Share (inner p)) := by
  have cs : ∀ {q k} {p : F}, (cnt (sink q k p)).1 ≤ (cnt p).1 + (match q with | .univ => 0 | .exist => 1) := fun {q k p} => by
    unfold sink
    split
    · cases q with
      | univ => rw [(cnt_go p).2]; exact Nat.le_refl _
      | exist => rw [(cnt_go p).1]; exact Nat.le_refl _
    · rw [un, cnt_apply]; exact Nat.le_add_right _ _
  have ci : ∀ p, (cnt (inner p)).1 ≤ (cnt p).1 ∧ (cnt (inner p)).2 ≤ (cnt p).2 := fun p => by
    induction p with
    | atom => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | neg p ih => exact ⟨ih.2, ih.1⟩
    | disj p r ih jh => exact ⟨Nat.add_le_add ih.1 jh.1, Nat.add_le_add ih.2 jh.2⟩
    | bind c k p ih =>
      show (cnt (sink c k (inner p))).1 ≤ _ ∧ (cnt (sink c k (inner p))).2 ≤ _
      unfold sink
      split
      · cases c with
        | univ => rw [(cnt_go _).2]; exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
        | exist => rw [(cnt_go _).1]; exact ⟨Nat.succ_le_succ ih.1, ih.2⟩
      · rw [un, cnt_apply]
        cases c with
        | univ => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
        | exist => exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
  induction d with
  | base h => exact .inl (Nat.le_trans (ci _).1 (histX_cnt h))
  | @pm911 u x y k _ _ _ o =>
    refine .inr ⟨⟨sk u, by simp only [sk, sk_apply]⟩, ?_⟩
    simp only [inner, inner_apply, Share, cnt, cnt_apply, sink, (inner_uses u 0).mpr o, ite_true, (cnt_go _).1]
    exact ⟨by omega, by omega, .inr ⟨_, _, rfl⟩⟩
  | @detach u w _ _ ih jh =>
    rcases jh with h | ⟨⟨s, e⟩, h⟩
    · exact .inl (by simp only [inner, cnt] at h; omega)
    · simp only [sk, Sk.or.injEq, Sk.no.injEq] at e
      rcases ih with c | ⟨⟨t, e'⟩, _⟩
      · have h : 1 ≤ (cnt (inner w)).1 ∧ 2 * (cnt (inner w)).1 ≤ (cnt (inner u)).1 + 2 ∧ _ := h
        exact .inl (by omega)
      · rw [e.1] at e'
        simp only [Sk.or.injEq] at e'
        have := congrArg Sk.size (e'.1.symm.trans e'.2)
        simp only [Sk.size] at this; omega
  | context s _ ih =>
    refine ih.imp (fun h => by rw [inner_step s]; exact h) fun ⟨⟨t, e⟩, h⟩ => ⟨⟨t, (sk_step s).trans e⟩, by rw [inner_step s]; exact h⟩
  | unfoldDef s _ _ ih =>
    refine ih.imp (fun h => by rw [← inner_step s]; exact h) fun ⟨⟨t, e⟩, h⟩ => ⟨⟨t, (sk_step s).symm.trans e⟩, by rw [← inner_step s]; exact h⟩
  | @generalize u y k _ _ _ ih =>
    have e : inner (generalizeF y k u) = sink univ k (abstractF y (inner u)) := by show sink _ _ (inner _) = _; rw [inner_apply]
    rw [e]
    refine ih.imp (fun h => Nat.le_trans cs (by rw [cnt_apply]; exact h)) fun ⟨⟨t, e⟩, h⟩ => ⟨⟨t, (sk_apply u _).trans e⟩, share_sink (share_apply _ _ h)⟩

theorem cnt_inner (h : NonVac p) : cnt (inner p) = cnt p := by
  induction p with
  | atom => rfl
  | neg p ih => simp only [inner, cnt, ih h]
  | disj p r ih jh => simp only [inner, cnt, ih h.1, jh h.2]
  | bind c k p ih =>
    show cnt (sink c k (inner p)) = _
    simp only [sink, (inner_uses p 0).mpr h.1, ite_true]
    cases c with
    | univ => rw [(cnt_go _).2, ih h.2]; rfl
    | exist => rw [(cnt_go _).1, ih h.2]; rfl
/-- **Generalized ∗9·11 alone does not prove a formula with two ∃ that is not of its own form.** -/
theorem not_hist911 (h : NonVac p) (c : 1 < (cnt p).1) (s : ¬ Shape p) : ¬ Hist911 G p := fun d => by
  rcases hist911_form d with k | ⟨k, _⟩
  · rw [cnt_inner h] at k; omega
  · exact s k

/-! ## ∗9·21, ∗9·22, ∗9·3 and generalized ∗9·1 -/

/-- Refute the form of ∗9·11 by its sizes. -/
macro "no_shape" : tactic => `(tactic| (
  rintro ⟨s, h⟩
  simp only [sk, sk_apply, Sk.or.injEq, Sk.no.injEq, reduceCtorEq, and_false, false_and] at h
  try first
    | (obtain ⟨⟨h1, h2⟩, h3⟩ := h
       have h1 := congrArg Sk.size h1; have h2 := congrArg Sk.size h2; have h3 := congrArg Sk.size h3
       simp only [Sk.size] at h1 h2 h3
       omega)
    | (have h1 := congrArg Sk.size h.1; have h2 := congrArg Sk.size h.2
       simp only [Sk.size] at h1 h2
       omega)))

variable (hu : NonVac u) (hv : NonVac v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
include hu ou in
/-- **No instance of ∗9·1 at a quantified function comes from generalized ∗9·11.** -/
theorem not_91_911 (y : Nat) (h : 0 < GenX.qc u) : ¬ Hist911 G (at' y u ⇒ ex u) := by
  have := cnt_qc u
  refine not_hist911 ⟨nonvac_apply hu _, ou, hu⟩ (by simp only [cnt, cnt_apply]; omega) ?_
  rintro ⟨s, h⟩
  simp only [sk, sk_apply, Sk.or.injEq, Sk.no.injEq] at h
  have := congrArg Sk.size (h.1.symm.trans h.2)
  simp only [Sk.size] at this; omega
include hu hv ou ov in
theorem not_921_911 : ¬ Hist911 G (every (u ⇒ v) ⇒ every u ⇒ every v) := by
  refine not_hist911 ⟨⟨.inl ou, hu, hv⟩, ⟨ou, hu⟩, ov, hv⟩ (by simp only [cnt]; omega) ?_
  rintro ⟨s, h⟩
  simp only [sk, Sk.or.injEq, Sk.no.injEq] at h
  have h1 := congrArg Sk.size h.1.1; have h2 := congrArg Sk.size h.2
  simp only [Sk.size] at h1 h2; omega
include hu hv ou ov in
theorem not_922_911 : ¬ Hist911 G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  refine not_hist911 ⟨⟨.inl ou, hu, hv⟩, ⟨ou, hu⟩, ov, hv⟩ (by simp only [cnt]; omega) ?_
  rintro ⟨s, h⟩
  simp only [sk, Sk.or.injEq, Sk.no.injEq] at h
  have h1 := congrArg Sk.size h.1.1; have h2 := congrArg Sk.size h.2
  simp only [Sk.size] at h1 h2; omega
/-- ∗9·3 has the skeleton of ∗9·11, but for elementary φ its second half has no ∃. -/
theorem not_93_911 (ou : GenX.Uses 0 u) (l : Plain u) : ¬ Hist911 G (disj (every u) (every u) ⇒ every u) := fun d => by
  rcases hist911_form d with k | ⟨_, k⟩
  · simp only [inner, sink, (inner_uses u 0).mpr ou, ite_true, cnt, (cnt_go _).2] at k; omega
  · have k : 1 ≤ (cnt (inner (every u))).1 ∧ _ := k
    have := k.1
    simp only [inner, inner_plain l, sink, ou, ite_true, (cnt_go _).2, cnt_plain l] at this
    omega

/-- It does add something: `locked` is a theorem, with one ∃. -/
theorem hist911_locked : Hist911 Obs.ctxO locked ∧ ¬ HistX Obs.ctxO locked := by
  refine ⟨?_, histX_locked.2.2⟩
  have fine : Fine Obs.ctxO locked := ⟨by rd, goodB_ok rfl⟩
  have ⟨b, o⟩ := body_of fine
  obtain ⟨x, hx, _⟩ := supplyO (.atom (free 0))
  have f := b.at' hx
  refine .detach (.base (hist_histX (hist_complete supplyO id _ _ (Nat.le_refl _) (f.disj f) rfl fun V D _ s _ => .inl fun d _ => ?_))) (.pm911 hx hx b.body o)
  exact (Classical.em _).symm
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.sk_apply
#print axioms M2.SectionB.Hist.sk_step
#print axioms M2.SectionB.Hist.share_apply
#print axioms M2.SectionB.Hist.share_sink
#print axioms M2.SectionB.Hist.hist911_form
#print axioms M2.SectionB.Hist.cnt_inner
#print axioms M2.SectionB.Hist.not_hist911
#print axioms M2.SectionB.Hist.not_91_911
#print axioms M2.SectionB.Hist.not_921_911
#print axioms M2.SectionB.Hist.not_922_911
#print axioms M2.SectionB.Hist.not_93_911
#print axioms M2.SectionB.Hist.hist911_locked
