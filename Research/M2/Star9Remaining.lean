import Research.M2.Generalize9

/-
CL-153 · ∗9·2 and ∗9·21 at arbitrary type-correct names. Experimental status:
AI-drafted, pending review by Codex.

The CL-141 matrix recorded the higher name levels of ∗9·2 and ∗9·21 as "not
established", because neither entry was in the generality table. That was a
gap in the table, not in the proofs:

* ∗9·2 (`pm92_derived`) is already stated for any context, any name x of any
  type a and any body p whose instance is elementary; it is a schema in x and
  in p, at that restriction.
* ∗9·21 (`Scope921.traced`) is stated for any predicate names uF+1 and uG+1,
  equal or not, in any context that declares the individual name 0. Here it is
  moved to any individual name x and any predicate names f and g, equal or not,
  with no supply assumption (`pm921_any`), by the injective transfer of #162.
-/
namespace M2.SectionB.Star9Remaining
open T F Q Rename9 Scope921 Generalize9

/-- ∗9·2 as stated: arbitrary name, type and elementary instance. -/
example {G : Ctx} {x : Nat} {a : Ty} {p : F} (hx : G x = some a) (hp : BodyAt G a p)
    (plain : Plain (instantiateF (free x) p)) :
    Trace G .original (impliesF (.bind univ a p) (instantiateF (free x) p)) :=
  pm92_derived hx hp plain

/-- ∗9·21 with the predicates f and g written out:
    (x)(f x ⊃ g x) ⊃ ((x) f x ⊃ (x) g x). -/
abbrev target' (f g : Nat) : F :=
  impliesF (every (impliesF (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0)))))
    (impliesF (every (.atom (app (free f) (bound 0)))) (every (.atom (app (free g) (bound 0)))))

theorem target'_fixed (uF uG : Nat) : target uF uG = target' uF.succ uG.succ := rfl

/-- **∗9·21 at any names.** For any individual name x and predicate names f, g
    of a context, equal or not. -/
theorem pm921_any {G : Ctx} {x f g : Nat} (hx : G x = some .ind)
    (hf : G f = some (.arr .ind .prop)) (hg : G g = some (.arr .ind .prop)) :
    Trace G .original (target' f g) := by
  have xf : x ≠ f := fun e => by rw [e, hf] at hx; cases hx
  have xg : x ≠ g := fun e => by rw [e, hg] at hx; cases hx
  by_cases fg : f = g
  · subst fg
    have t := transfer4' (G := G) (names3 xf (show x ≠ x + f + f + 1 by omega)
        (show f ≠ x + f + f + 1 by omega)) (some_imp hx) (some_imp hf) none_imp none_imp
      (traced (G := ctx4 (some .ind) (some (.arr .ind .prop)) none none) 0 0 rfl rfl rfl)
    exact t
  · have t := transfer4' (G := G) (names3 xf xg fg) (some_imp hx) (some_imp hf) (some_imp hg) none_imp
      (traced (G := ctx4 (some .ind) (some (.arr .ind .prop)) (some (.arr .ind .prop)) none) 0 1 rfl rfl rfl)
    exact t

/-- The identified case written out: (x)(f x ⊃ f x) ⊃ ((x) f x ⊃ (x) f x). -/
theorem pm921_identified {G : Ctx} {x f : Nat} (hx : G x = some .ind)
    (hf : G f = some (.arr .ind .prop)) : Trace G .original (target' f f) :=
  pm921_any hx hf hf

end M2.SectionB.Star9Remaining

#print axioms M2.SectionB.Star9Remaining.target'_fixed
#print axioms M2.SectionB.Star9Remaining.pm921_any
#print axioms M2.SectionB.Star9Remaining.pm921_identified
