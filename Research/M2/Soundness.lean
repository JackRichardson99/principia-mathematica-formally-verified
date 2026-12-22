import Research.M2.SectionB
/-
CL-017 · An interpretation of SectionB.F and soundness of its assertion rules.

`evalF` reads atoms with the existing term evaluator (`TwoBinder.evaluate`),
negation and disjunction classically, and a binder of type `a` as ranging over the
values that realize `a` (`TwoBinder.Realizes`). The term evaluator itself quantifies
over individuals only. The domain α may be empty.

Results: an action lemma (`act_agree`, `applyF_iff`), the semantics of
generalization (`generalize_iff`), coincidence for names that do not occur
(`unused_iff`), and soundness of `Assert` (hyp, add, pm913) in every model of the
context and the hypotheses (`sound`). The control `pm913_needs_independence` shows
the conclusion of pm913 can fail when the hypotheses mention the generalized name.
Exact fragment: `SectionB.F` with `Assert`; no ∗9 primitive is interpreted here.
AI-drafted, pending review.
-/
namespace M2.Soundness
open M2 M2.SectionB M2.TwoBinder T
variable {α : Type}

def consV (v : Val α) (ρ : Nat → Val α) : Nat → Val α
  | 0 => v
  | n+1 => ρ n

def evalF (σ : Nat → Val α) : F → (Nat → Val α) → Prop
  | .atom t, ρ => accepts (evaluate σ ρ t)
  | .neg p, ρ => ¬ evalF σ p ρ
  | .disj p r, ρ => evalF σ p ρ ∨ evalF σ r ρ
  | .bind .univ a p, ρ => ∀ v, Realizes a v → evalF σ p (consV v ρ)
  | .bind .exist a p, ρ => ∃ v, Realizes a v ∧ evalF σ p (consV v ρ)

/-- `s` read in (σ', ρ') reproduces the environment (σ, ρ). -/
structure Reproduces (s : Action) (σ' ρ' σ ρ : Nat → Val α) : Prop where
  names : ∀ y, Agree (evaluate σ' ρ' (s.name y)) (σ y)
  indices : ∀ i, Agree (evaluate σ' ρ' (s.idx i)) (ρ i)

theorem Reproduces.under {s : Action} {σ' ρ' σ ρ ρ₁' ρ₁ : Nat → Val α}
    (h : Reproduces s σ' ρ' σ ρ) (e' : ∀ n, ρ₁' (n+1) = ρ' n) (e : ∀ n, ρ₁ (n+1) = ρ n)
    (z : Agree (ρ₁' 0) (ρ₁ 0)) : Reproduces (SectionB.under s) σ' ρ₁' σ ρ₁ where
  names y := (eval_ren σ' ρ' ρ₁' Nat.succ (s.name y) e').chain (h.names y)
  indices
    | 0 => z
    | i+1 => by
      have := (eval_ren σ' ρ' ρ₁' Nat.succ (s.idx i) e').chain (h.indices i)
      rw [e i]
      exact this

theorem act_agree {s : Action} {σ' ρ' σ ρ : Nat → Val α} (t : T)
    (h : Reproduces s σ' ρ' σ ρ) : Agree (evaluate σ' ρ' (act s t)) (evaluate σ ρ t) := by
  induction t generalizing s ρ' ρ with
  | free y => exact h.names y
  | bound i => exact h.indices i
  | app f u ih jh => exact Agree.apply (ih h) (jh h)
  | all a body ih =>
    cases a with
    | ind =>
      apply Agree.prop
      exact forall_congr' fun x => (ih (h.under (ρ₁' := consVal x ρ') (ρ₁ := consVal x ρ)
        (fun _ => rfl) (fun _ => rfl) (.same _))).read
    | prop => exact .same _
    | arr _ _ => exact .same _

theorem applyF_iff {s : Action} {σ' ρ' σ ρ : Nat → Val α} (u : F)
    (h : Reproduces s σ' ρ' σ ρ) : evalF σ' (applyF s u) ρ' ↔ evalF σ u ρ := by
  induction u generalizing s ρ' ρ with
  | atom t => exact (act_agree t h).read
  | neg p ih => exact not_congr (ih h)
  | disj p r ih jh => exact or_congr (ih h) (jh h)
  | bind q a p ih =>
    have step : ∀ v, evalF σ' (applyF (SectionB.under s) p) (consV v ρ') ↔ evalF σ p (consV v ρ) :=
      fun v => ih (h.under (fun _ => rfl) (fun _ => rfl) (.same _))
    cases q with
    | univ => exact forall_congr' fun v => imp_congr_right fun _ => step v
    | exist => exact exists_congr fun v => and_congr_right fun _ => step v

def update (σ : Nat → Val α) (x : Nat) (v : Val α) : Nat → Val α :=
  fun i => if i = x then v else σ i

theorem close_reproduces (σ ρ : Nat → Val α) (x : Nat) (v : Val α) :
    Reproduces (closeA x) σ (consV v ρ) (update σ x v) ρ where
  names y := by
    by_cases hy : y = x
    · subst hy
      show Agree (evaluate σ (consV v ρ) (if y = y then bound 0 else free y)) (if y = y then v else σ y)
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact .same _
    · show Agree (evaluate σ (consV v ρ) (if y = x then bound 0 else free y)) (if y = x then v else σ y)
      rw [ite_eq_right hy, ite_eq_right hy]
      exact .same _
  indices _ := .same _

/-- Generalization reads as quantification over updated assignments. -/
theorem generalize_iff (σ ρ : Nat → Val α) (x : Nat) (k : Ty) (u : F) :
    evalF σ (generalizeF x k u) ρ ↔ ∀ v, Realizes k v → evalF (update σ x v) u ρ :=
  forall_congr' fun v => imp_congr_right fun _ => applyF_iff u (close_reproduces σ ρ x v)

/-- Coincidence: a name that does not occur does not matter. -/
theorem unused_iff (σ : Nat → Val α) (x : Nat) (v : Val α) (u : F) (absent : ¬ Occurs x u) :
    ∀ ρ, evalF (update σ x v) u ρ ↔ evalF σ u ρ := by
  induction u with
  | atom t => exact fun ρ => (unused_value σ ρ x v t absent).read.symm
  | neg p ih => exact fun ρ => not_congr (ih absent ρ)
  | disj p r ih jh =>
    exact fun ρ => or_congr (ih (fun o => absent (Or.inl o)) ρ) (jh (fun o => absent (Or.inr o)) ρ)
  | bind q a p ih =>
    cases q with
    | univ => exact fun ρ => forall_congr' fun w => imp_congr_right fun _ => ih absent _
    | exist => exact fun ρ => exists_congr fun w => and_congr_right fun _ => ih absent _

/-- A model of the context in which every hypothesis holds. -/
def ModelOf (G : Ctx) (H : Hyp) (σ : Nat → Val α) : Prop :=
  Models G σ ∧ ∀ w, H w → ∀ ρ, evalF σ w ρ

theorem sound {G : Ctx} {H : Hyp} {u : F} (d : Assert G H u) :
    ∀ σ : Nat → Val α, ModelOf G H σ → ∀ ρ, evalF σ u ρ := by
  induction d with
  | hyp hu _ => exact fun σ m => m.2 _ hu
  | add _ _ ih => exact fun σ m ρ => Or.inr (ih σ m ρ)
  | @pm913 y k u hy _ indep _ ih =>
    intro σ m ρ
    apply (generalize_iff σ ρ y k u).mpr
    intro v hv
    apply ih
    refine ⟨fun i a e => ?_, fun w hw ρ' => (unused_iff σ y v w (indep w hw) ρ').mpr (m.2 w hw ρ')⟩
    by_cases hi : i = y
    · subst hi
      rw [hy] at e
      cases e
      show Realizes _ (if i = i then v else σ i)
      rw [ite_eq_left rfl]
      exact hv
    · show Realizes a (if i = y then v else σ i)
      rw [ite_eq_right hi]
      exact m.1 i a e

/-- Control: if the hypotheses mention the name, its generalization can fail. -/
theorem pm913_needs_independence :
    ∃ σ : Nat → Val α, (∀ ρ, evalF σ (F.atom (free 0)) ρ) ∧
      ¬ evalF σ (generalizeF 0 .prop (F.atom (free 0))) (fun _ => .invalid) := by
  refine ⟨fun _ => .truth True, fun _ => trivial, fun h => ?_⟩
  have := (generalize_iff _ _ 0 .prop _).mp h (.truth False) (.truth False)
  change accepts (if (0 : Nat) = 0 then (Val.truth False : Val α) else Val.truth True) at this
  rw [ite_eq_left rfl] at this
  exact this

end M2.Soundness

#print axioms M2.Soundness.act_agree
#print axioms M2.Soundness.applyF_iff
#print axioms M2.Soundness.generalize_iff
#print axioms M2.Soundness.unused_iff
#print axioms M2.Soundness.sound
#print axioms M2.Soundness.pm913_needs_independence
