import Research.M2.Binding
/-
CL-016 · Alpha-equivalence on the named syntax `N`.

`Alpha l m s t` reads `s` under the binder list `l` and `t` under `m` (nearest
binder first). A variable bound in both must point at the same binder; a
variable free in both must be the same name; a bound name never matches a free
one. Binders must carry the same type. The relation is defined by syntax alone;
`alpha_iff` shows it coincides with equality after `resolve`. Modern
metatheory, not a PM proposition.
-/
namespace M2
open T

/-- Position of the nearest binder named `y`. -/
def idx : List Nat → Nat → Option Nat
  | [], _ => none
  | z :: zs, y => if y = z then some 0 else (idx zs y).map Nat.succ

theorem env_idx (l : List Nat) (y : Nat) :
    env l y = match idx l y with
      | some i => bound i
      | none => free y := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    show extend (env zs) z y = _
    rw [extend, idx]
    by_cases h : y = z
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ih]
      cases idx zs y <;> rfl

inductive Alpha : List Nat → List Nat → N → N → Prop
  | var {l m y z} : idx l y = idx m z → (idx l y = none → y = z) →
      Alpha l m (.var y) (.var z)
  | ap {l m f g a b} : Alpha l m f g → Alpha l m a b → Alpha l m (.ap f a) (.ap g b)
  | quant {l m y z k s t} : Alpha (y :: l) (z :: m) s t →
      Alpha l m (.quant y k s) (.quant z k t)

theorem var_iff (l m : List Nat) (y z : Nat) :
    (idx l y = idx m z ∧ (idx l y = none → y = z)) ↔ env l y = env m z := by
  rw [env_idx, env_idx]
  cases hy : idx l y with
  | none =>
    cases hz : idx m z with
    | none =>
      exact ⟨fun h => congrArg free (h.2 rfl),
        fun h => ⟨rfl, fun _ => T.free.inj h⟩⟩
    | some j => exact ⟨(fun h => nomatch h.1), (fun h => T.noConfusion h)⟩
  | some i =>
    cases hz : idx m z with
    | none => exact ⟨(fun h => nomatch h.1), (fun h => T.noConfusion h)⟩
    | some j =>
      exact ⟨fun h => congrArg bound (Option.some.inj h.1),
        fun h => ⟨congrArg some (T.bound.inj h), fun e => nomatch e⟩⟩

theorem bound_or_free (l : List Nat) (y : Nat) :
    (∃ i, env l y = bound i) ∨ env l y = free y := by
  rw [env_idx]
  cases idx l y with
  | some i => exact .inl ⟨i, rfl⟩
  | none => exact .inr rfl

/-- The syntactic relation is exactly equality of resolved terms. -/
theorem alpha_iff (s t : N) (l m : List Nat) :
    Alpha l m s t ↔ resolve (env l) s = resolve (env m) t := by
  induction s generalizing t l m with
  | var y =>
    cases t with
    | var z =>
      refine ⟨(fun h => ?_), (fun h => ?_)⟩
      · cases h with
        | var p q => exact (var_iff l m y z).mp ⟨p, q⟩
      · have r := (var_iff l m y z).mpr h
        exact .var r.1 r.2
    | ap g b =>
      refine ⟨(fun h => nomatch h), (fun h => ?_)⟩
      rcases bound_or_free l y with ⟨i, e⟩ | e <;>
        (change env l y = _ at h; rw [e] at h; exact T.noConfusion h)
    | quant z k t =>
      refine ⟨(fun h => nomatch h), (fun h => ?_)⟩
      rcases bound_or_free l y with ⟨i, e⟩ | e <;>
        (change env l y = _ at h; rw [e] at h; exact T.noConfusion h)
  | ap f a ih jh =>
    cases t with
    | var z =>
      refine ⟨(fun h => nomatch h), (fun h => ?_)⟩
      rcases bound_or_free m z with ⟨i, e⟩ | e <;>
        (change _ = env m z at h; rw [e] at h; exact T.noConfusion h)
    | ap g b =>
      refine ⟨(fun h => ?_), (fun h => ?_)⟩
      · cases h with
        | ap p q => exact congrArg₂ app ((ih g l m).mp p) ((jh b l m).mp q)
      · injection h with p q
        exact .ap ((ih g l m).mpr p) ((jh b l m).mpr q)
    | quant z k t =>
      exact ⟨(fun h => nomatch h), (fun h => T.noConfusion h)⟩
  | quant y k s ih =>
    cases t with
    | var z =>
      refine ⟨(fun h => nomatch h), (fun h => ?_)⟩
      rcases bound_or_free m z with ⟨i, e⟩ | e <;>
        (change _ = env m z at h; rw [e] at h; exact T.noConfusion h)
    | ap g b => exact ⟨(fun h => nomatch h), (fun h => T.noConfusion h)⟩
    | quant z k' t =>
      refine ⟨(fun h => ?_), (fun h => ?_)⟩
      · cases h with
        | quant p => exact congrArg (all k) ((ih t (y :: l) (z :: m)).mp p)
      · injection h with p q
        cases p
        exact .quant ((ih t (y :: l) (z :: m)).mpr q)

/-- Closed-scope alpha-equivalence. -/
abbrev AlphaEq (s t : N) : Prop := Alpha [] [] s t

theorem alpha_refl (l : List Nat) (s : N) : Alpha l l s s :=
  (alpha_iff s s l l).mpr rfl

theorem alpha_symm {l m : List Nat} {s t : N} (h : Alpha l m s t) : Alpha m l t s :=
  (alpha_iff t s m l).mpr ((alpha_iff s t l m).mp h).symm

theorem alpha_trans {l m n : List Nat} {s t u : N}
    (h : Alpha l m s t) (k : Alpha m n t u) : Alpha l n s u :=
  (alpha_iff s u l n).mpr (((alpha_iff s t l m).mp h).trans ((alpha_iff t u m n).mp k))

/-- `namedSub` respects alpha-equivalence of the body and of the replacement. -/
theorem namedSub_alpha (scope : List Nat) (x : Nat) {v w s t : N}
    (hv : Alpha scope scope v w) (hs : Alpha scope scope s t) :
    Alpha scope scope (namedSub scope x v s) (namedSub scope x w t) := by
  apply (alpha_iff _ _ scope scope).mpr
  rw [named_indexed_agreement, named_indexed_agreement,
    (alpha_iff v w scope scope).mp hv, (alpha_iff s t scope scope).mp hs]

/-- Renaming a bound name gives an alpha-equivalent term. -/
example : AlphaEq (.quant 0 .ind (.ap (.var 0) (.var 7)))
    (.quant 1 .ind (.ap (.var 1) (.var 7))) := (alpha_iff _ _ [] []).mpr rfl

/-- Capture: renaming the binder onto a free name is not alpha-equivalent. -/
theorem capture_not_alpha : ¬ AlphaEq (.quant 0 .ind (.ap (.var 0) (.var 7)))
    (.quant 7 .ind (.ap (.var 7) (.var 7))) := fun h =>
  T.noConfusion (T.app.inj (T.all.inj ((alpha_iff _ _ [] []).mp h)).2).2

/-- A free name never matches a bound one. -/
theorem free_bound_not_alpha : ¬ AlphaEq (.quant 0 .ind (.var 3)) (.quant 3 .ind (.var 3)) :=
  fun h => T.noConfusion (T.all.inj ((alpha_iff _ _ [] []).mp h)).2

end M2

#print axioms M2.env_idx
#print axioms M2.var_iff
#print axioms M2.alpha_iff
#print axioms M2.alpha_refl
#print axioms M2.alpha_symm
#print axioms M2.alpha_trans
#print axioms M2.namedSub_alpha
#print axioms M2.capture_not_alpha
#print axioms M2.free_bound_not_alpha
