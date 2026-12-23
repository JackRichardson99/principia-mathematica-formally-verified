import Research.M2.ContractionLift2

/-
CL-104 · A cut-free affine sequent calculus, embedded in Section A without ∗1·2.
Experimental, AI-drafted, pending review by Codex.

`ASeq Γ` is one-sided, cut-free classical affine multiplicative linear logic
over the elementary formulas: `∨` is par, `∼(p ∨ q)` is the tensor of `∼p` and
`∼q`, weakening is built into the axiom. `ASeq.sound` shows that every such
proof gives a derivation in `DerivesC`, the calculus without ∗1·2. So an
`ASeq` proof of a schema, checked by Lean, is a certificate that the schema is
free of ∗1·2.
-/
namespace Principia.NoTaut.Affine
open Principia Principia.Formula Principia.NoTaut

inductive ASeq : List Formula → Prop where
  | ax (x : Nat) (Γ : List Formula) : ASeq (neg (var x) :: var x :: Γ)
  | perm {l l' : List Formula} : ASeq l → l.Perm l' → ASeq l'
  | par {a b : Formula} {Γ : List Formula} : ASeq (a :: b :: Γ) → ASeq (disj a b :: Γ)
  | ten {a b : Formula} {Γ Δ : List Formula} : ASeq (neg a :: Γ) → ASeq (neg b :: Δ) →
      ASeq (neg (disj a b) :: (Γ ++ Δ))
  | dn {a : Formula} {Γ : List Formula} : ASeq (a :: Γ) → ASeq (neg (neg a) :: Γ)

/-- The formula a sequent stands for. The empty sequent never occurs. -/
def val : List Formula → Formula
  | [] => var 0
  | [a] => a
  | a :: b :: t => disj a (val (b :: t))

/-! ## Derived rules of `DerivesC` -/

theorem syl {a b c : Formula} (h : DerivesC (imp a b)) (k : DerivesC (imp b c)) : DerivesC (imp a c) :=
  .mp (.mp (Lift.D_PM_2_05 a b c) k) h

theorem orR {a b c : Formula} (h : DerivesC (imp b c)) : DerivesC (imp (disj a b) (disj a c)) :=
  .mp (.sum a b c) h

theorem orL {a b c : Formula} (h : DerivesC (imp a b)) : DerivesC (imp (disj a c) (disj b c)) :=
  syl (.perm a c) (syl (orR h) (.perm c b))

theorem refl (a : Formula) : DerivesC (imp a a) := Search.free_2_08 a

theorem wk (a r : Formula) : DerivesC (imp a (disj a r)) := syl (.add r a) (.perm r a)

/-- From `a ⊃ g` and `b ⊃ d`, `a ∨ b . ⊃ . g ∨ d`. -/
theorem both {a b g d : Formula} (h : DerivesC (imp a g)) (k : DerivesC (imp b d)) :
    DerivesC (imp (disj a b) (disj g d)) := syl (orL h) (orR k)

/-- `∼a, ∼b ⊢ ∼(a ∨ b)`, by ∗3·2 and transposition. -/
theorem tensor0 {a b : Formula} (h : DerivesC (neg a)) (k : DerivesC (neg b)) : DerivesC (neg (disj a b)) := by
  have c : DerivesC (PM_3_01 (neg a) (neg b)) := .mp (.mp (Search.free_3_2 _ _) h) k
  have e : DerivesC (imp (disj a b) (disj (neg (neg a)) (neg (neg b)))) :=
    both (Search.free_2_12 a) (Search.free_2_12 b)
  exact .mp (.mp (Search.free_2_16 _ _) e) c

theorem val_cons {a : Formula} {t : List Formula} (h : t ≠ []) : val (a :: t) = disj a (val t) := by
  cases t with
  | nil => exact absurd rfl h
  | cons b t => rfl

theorem perm_imp {l l' : List Formula} (p : l.Perm l') : DerivesC (imp (val l) (val l')) := by
  induction p with
  | nil => exact refl _
  | @cons x t t' p ih =>
    cases t with
    | nil => rw [p.symm.eq_nil]; exact refl _
    | cons b t =>
      have ne : t' ≠ [] := fun e => by rw [e] at p; exact List.cons_ne_nil _ _ (List.perm_nil.mp p)
      rw [val_cons (List.cons_ne_nil b t), val_cons ne]
      exact orR ih
  | @swap x y t =>
    cases t with
    | nil => exact .perm y x
    | cons b t => exact .assoc y x (val (b :: t))
  | trans _ _ ih jh => exact syl ih jh

/-- Disjunctive syllogism: `∼a . ⊃ : a ∨ b . ⊃ . b`. -/
theorem ds (a b : Formula) : DerivesC (imp (neg a) (imp (disj a b) b)) :=
  .mp (C_PM_2_04 _ _ _) (orL (Search.free_2_12 a))

theorem app_imp : ∀ {Γ Δ : List Formula}, Γ ≠ [] → Δ ≠ [] →
    DerivesC (imp (disj (val Γ) (val Δ)) (val (Γ ++ Δ)))
  | [], _, h, _ => absurd rfl h
  | [c], Δ, _, hΔ => by rw [show [c] ++ Δ = c :: Δ from rfl, val_cons hΔ]; exact refl _
  | c :: c' :: t, Δ, _, hΔ => by
    have ih := app_imp (Γ := c' :: t) (List.cons_ne_nil _ _) hΔ
    rw [show (c :: c' :: t) ++ Δ = c :: ((c' :: t) ++ Δ) from rfl,
      val_cons (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c' t) Δ)]
    exact syl (Lift.D_PM_2_32 c _ _) (orR ih)

theorem mp_imp {a b : Formula} (h : DerivesC a) (k : DerivesC (imp a b)) : DerivesC b := .mp k h

/-- **Every cut-free affine proof gives a derivation without ∗1·2.** -/
theorem ASeq.sound {l : List Formula} (d : ASeq l) : DerivesC (val l) := by
  induction d with
  | ax x Γ =>
    cases Γ with
    | nil => exact refl _
    | cons c Γ => exact wk (var x) (val (c :: Γ))
  | perm _ p ih => exact mp_imp ih (perm_imp p)
  | @par a b Γ _ ih =>
    cases Γ with
    | nil => exact ih
    | cons c Γ => exact mp_imp ih (Lift.D_PM_2_31 a b (val (c :: Γ)))
  | @dn a Γ _ ih =>
    cases Γ with
    | nil => exact mp_imp ih (Search.free_2_12 a)
    | cons c Γ => exact mp_imp ih (orL (Search.free_2_12 a))
  | @ten a b Γ Δ _ _ ih jh =>
    cases Γ with
    | nil =>
      cases Δ with
      | nil => exact tensor0 ih jh
      | cons e Δ =>
        -- ∼a and b ⊃ D give a ∨ b . ⊃ . D
        rw [List.nil_append, val_cons (List.cons_ne_nil e Δ)]
        rw [val_cons (List.cons_ne_nil e Δ)] at jh
        exact syl (.mp (ds a b) ih) jh
    | cons c Γ =>
      cases Δ with
      | nil =>
        rw [List.append_nil, val_cons (List.cons_ne_nil c Γ)]
        rw [val_cons (List.cons_ne_nil c Γ)] at ih
        exact syl (syl (.perm a b) (.mp (ds b a) jh)) ih
      | cons e Δ =>
        rw [val_cons (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil c Γ) _)]
        rw [val_cons (List.cons_ne_nil c Γ)] at ih
        rw [val_cons (List.cons_ne_nil e Δ)] at jh
        exact syl (both ih jh) (app_imp (List.cons_ne_nil _ _) (List.cons_ne_nil _ _))

end Principia.NoTaut.Affine

#print axioms Principia.NoTaut.Affine.perm_imp
#print axioms Principia.NoTaut.Affine.app_imp
#print axioms Principia.NoTaut.Affine.ASeq.sound
