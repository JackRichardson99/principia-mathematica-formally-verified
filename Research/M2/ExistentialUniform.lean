import Research.M2.ExistentialImport

/-
CL-034 · Uniform and instance-specific existential import of ∗9·05–∗9·08.

`ExistentialImport` gives, at one environment, the exact condition under which
each of d05–d08 is an equivalence. Here the quantifier over environments and
operands is moved outside, so the condition becomes one about the binder types
alone:

* `d05_uniform`, `d06_uniform`: the step is an equivalence for every
  environment, every body and every elementary separate disjunct exactly when
  the existential's type is realized.
* `d07_uniform`, `d08_uniform`: exactly when the existential's type is
  realized or the universal's type is not.
* `d05_uniform_ind`: at type `ind` that is exactly a nonempty domain.
  `d05_uniform_prop`: at type `prop` it holds over every domain, the empty
  one included. `d05_never_uniform_fun`: at a function type with no
  realizing value it fails over every domain, nonempty ones included.
* `instance_not_uniform`: over the empty domain one instance of d05 is an
  equivalence while the uniform statement fails, so instance-level truth
  and uniform validity are different questions.

Four notions are kept apart: an empty domain (`α` empty), a type with no
realizing value (`¬ Witnessed a`), an unsatisfied body (a `p` true at no
value), and a quantifier with no admissible values (the binder ranging over an
unrealized type). Only the second matters for these steps. The uniform
theorems quantify over every body `p`, so an unsatisfied body never breaks a
step whose existential type is realized.

This is a statement about the modern semantics `Soundness.evalF`. It says
nothing about what Whitehead and Russell assumed. AI-drafted, pending review.
-/
namespace M2.ExistentialUniform
open M2 M2.SectionB M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport T F Q

variable {α : Type}

/-- The all-true environment used to force each condition. -/
def yes : Nat → Val α := fun _ => .truth True

theorem d05_uniform (a : Ty) :
    (∀ (σ ρ : Nat → Val α) (p r : F), Plain r →
      (evalF σ (disj (.bind exist a p) r) ρ ↔ evalF σ (.bind exist a (disj p (shift r))) ρ)) ↔
      Witnessed (α := α) a :=
  ⟨fun h => ((d05_exact yes yes a q0 q0 True.intro).mp (h yes yes q0 q0 True.intro)).resolve_right
      (fun n => n True.intro),
   fun w σ ρ p r hr => (d05_exact σ ρ a p r hr).mpr (.inl w)⟩

theorem d06_uniform (a : Ty) :
    (∀ (σ ρ : Nat → Val α) (p r : F), Plain r →
      (evalF σ (disj r (.bind exist a p)) ρ ↔ evalF σ (.bind exist a (disj (shift r) p)) ρ)) ↔
      Witnessed (α := α) a :=
  ⟨fun h => ((d06_exact yes yes a q0 q0 True.intro).mp (h yes yes q0 q0 True.intro)).resolve_right
      (fun n => n True.intro),
   fun w σ ρ p r hr => (d06_exact σ ρ a p r hr).mpr (.inl w)⟩

theorem d07_uniform (a b : Ty) :
    (∀ (σ ρ : Nat → Val α) (p r : F),
      (evalF σ (disj (.bind univ a p) (.bind exist b r)) ρ ↔
        evalF σ (.bind univ a (.bind exist b (disj (shift p) (insertOuter r)))) ρ)) ↔
      (Witnessed (α := α) b ∨ ¬ Witnessed (α := α) a) := by
  constructor
  · intro h
    rcases (d07_exact yes yes a b q0 q0).mp (h yes yes q0 q0) with w | n | n
    · exact .inl w
    · exact .inr n
    · exact absurd (fun _ _ => True.intro) n
  · intro c σ ρ p r
    rcases c with w | n
    · exact (d07_exact σ ρ a b p r).mpr (.inl w)
    · exact (d07_exact σ ρ a b p r).mpr (.inr (.inl n))

theorem d08_uniform (a b : Ty) :
    (∀ (σ ρ : Nat → Val α) (p r : F),
      (evalF σ (disj (.bind exist b r) (.bind univ a p)) ρ ↔
        evalF σ (.bind univ a (.bind exist b (disj (insertOuter r) (shift p)))) ρ)) ↔
      (Witnessed (α := α) b ∨ ¬ Witnessed (α := α) a) := by
  constructor
  · intro h
    rcases (d08_exact yes yes a b q0 q0).mp (h yes yes q0 q0) with w | n | n
    · exact .inl w
    · exact .inr n
    · exact absurd (fun _ _ => True.intro) n
  · intro c σ ρ p r
    rcases c with w | n
    · exact (d08_exact σ ρ a b p r).mpr (.inl w)
    · exact (d08_exact σ ρ a b p r).mpr (.inr (.inl n))

/-- Individuals: uniform validity of d05 is exactly a nonempty domain. -/
theorem d05_uniform_ind :
    (∀ (σ ρ : Nat → Val α) (p r : F), Plain r →
      (evalF σ (disj (.bind exist .ind p) r) ρ ↔ evalF σ (.bind exist .ind (disj p (shift r))) ρ)) ↔
      Nonempty α :=
  (d05_uniform .ind).trans
    ⟨fun ⟨_, hv⟩ => by cases hv with | obj x => exact ⟨x⟩, fun ⟨x⟩ => ⟨_, .obj x⟩⟩

/-- Propositions: d05 is uniformly valid over every domain, empty or not. -/
theorem d05_uniform_prop (σ ρ : Nat → Val α) (p r : F) (hr : Plain r) :
    evalF σ (disj (.bind exist .prop p) r) ρ ↔ evalF σ (.bind exist .prop (disj p (shift r))) ρ :=
  (d05_uniform .prop).mpr ⟨_, .truth True⟩ σ ρ p r hr

/-- A type with no realizing value: d05 fails uniformly over every domain. -/
theorem d05_never_uniform_fun :
    ¬ ∀ (σ ρ : Nat → Val α) (p r : F), Plain r →
      (evalF σ (disj (.bind exist (.arr .ind .ind) p) r) ρ ↔
        evalF σ (.bind exist (.arr .ind .ind) (disj p (shift r))) ρ) :=
  fun h => no_function α ((d05_uniform _).mp h)

/-- Over the empty domain one d05 instance holds although uniform validity fails. -/
theorem instance_not_uniform :
    (evalF noE (disj (.bind exist .ind q0) q0) yesE ↔
        evalF noE (.bind exist .ind (disj q0 (shift q0))) yesE) ∧
      ¬ ∀ (σ ρ : Nat → Val Empty) (p r : F), Plain r →
        (evalF σ (disj (.bind exist .ind p) r) ρ ↔ evalF σ (.bind exist .ind (disj p (shift r))) ρ) :=
  ⟨hypothesis_not_necessary.2, fun h => no_individual ((d05_uniform .ind).mp h)⟩

end M2.ExistentialUniform

#print axioms M2.ExistentialUniform.d05_uniform
#print axioms M2.ExistentialUniform.d06_uniform
#print axioms M2.ExistentialUniform.d07_uniform
#print axioms M2.ExistentialUniform.d08_uniform
#print axioms M2.ExistentialUniform.d05_uniform_ind
#print axioms M2.ExistentialUniform.d05_uniform_prop
#print axioms M2.ExistentialUniform.d05_never_uniform_fun
#print axioms M2.ExistentialUniform.instance_not_uniform
