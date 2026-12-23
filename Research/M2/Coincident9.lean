import Research.M2.RenameGen
import Research.M2.Generalize9

/-
CL-139 · The fourteen level-2 ∗9 entries with names allowed to coincide.
Experimental status: AI-drafted, pending review by Codex.

`Generalize9` proved fourteen entries only for distinct names, because
`Trace.rename` needs injectivity. Here each is proved for any type-correct
assignment of names, the coinciding ones included, by `Trace.rename_any`. The
one extra hypothesis is that the target context has an unbounded supply of
names of each type that the source derivation's context declares (`Supply`).

* `*_coincident`: the entry under `sub4 x p f r`, which sends 0, 1, 2, 3 to
  x, p, f, r with no distinctness assumed.
* `*_specializes`: when the names are distinct, the formula is exactly the one
  of the `*_general` theorem of `Generalize9` (the two maps agree on the names
  that occur, `agree4`).
* Independent controls: ∗9·22 with f and g identified is proved directly by
  `Scope922.traced_result 0 0`, without any renaming theorem, and it is the
  same formula (`direct922_same`). ∗9·4 with p and r identified is written out
  (`pm94_coincident_explicit`).
* `rich` is a context with the required supply, so the hypothesis can be met.
-/
namespace M2.SectionB.Coincident9
open T F Q Rename9 Scope921 RenameGen Generalize9

/-- Sends 0, 1, 2, 3 to x, p, f, r. Nothing is assumed about the four. -/
def sub4 (x p f r : Nat) : Nat → Nat
  | 0 => x | 1 => p | 2 => f | 3 => r | _ => x

/-- Transfer a four-name trace along any type-correct assignment. -/
theorem transferAny {a b c d : Option Ty} {G : Ctx} {x p f r : Nat}
    (supply : ∀ k, (a = some k ∨ b = some k ∨ c = some k ∨ d = some k) → Supply G k)
    (ta : ∀ k, a = some k → G x = some k) (tb : ∀ k, b = some k → G p = some k)
    (tc : ∀ k, c = some k → G f = some k) (td : ∀ k, d = some k → G r = some k)
    {m : Method} {u : F} (t : Trace (ctx4 a b c d) m u) :
    Trace G m (applyF (rn (sub4 x p f r)) u) := by
  apply Trace.rename_any _ t
  · intro n k e
    match n with
    | 0 => exact ta k e
    | 1 => exact tb k e
    | 2 => exact tc k e
    | 3 => exact td k e
    | _+4 => exact absurd e (by simp [ctx4])
  · intro n k e
    apply supply
    match n with
    | 0 => exact Or.inl e
    | 1 => exact Or.inr (Or.inl e)
    | 2 => exact Or.inr (Or.inr (Or.inl e))
    | 3 => exact Or.inr (Or.inr (Or.inr e))
    | _+4 => exact absurd e (by simp [ctx4])

/-- On a formula whose names are below 4, `sub4` and `pick4` rename alike. -/
theorem agree4 {u : F} (h : fMax u ≤ 4) (x p f r M : Nat) :
    applyF (rn (sub4 x p f r)) u = applyF (rn (pick4 x p f r M)) u := by
  apply rn_congr
  intro y hy
  have := Nat.lt_of_lt_of_le (occurs_lt hy) h
  match y, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _+4, h' => exact absurd h' (by omega)

variable {G : Ctx}

/-! ### ∗9·22 (x : ind; f, g : ind → prop) and ∗9·3 (x, b : ind; f : ind → prop) -/

section
variable (sx : Supply G .ind) (sf : Supply G (.arr .ind .prop))
include sx sf

/-- ∗9·22 for any names: f and g may be the same predicate. -/
theorem pm922_coincident {x f g : Nat}
    (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) (hg : G g = some (.arr .ind .prop)) :
    Trace G .original (applyF (rn (sub4 x f g x)) (Scope922.result 0 1)) :=
  transferAny (fun k h => by
      rcases h with h | h | h | h <;> cases h <;> assumption)
    (some_imp hx) (some_imp hf) (some_imp hg) none_imp
    (Scope922.traced_result (G := ctx4 (some .ind) (some (.arr .ind .prop)) (some (.arr .ind .prop)) none)
      0 1 rfl rfl rfl).2

/-- ∗9·3 for any names: the auxiliary individual b may be x itself. -/
theorem pm93_coincident {x f b : Nat}
    (hx : G x = some .ind) (hf : G f = some (.arr .ind .prop)) (hb : G b = some .ind) :
    Trace G .original (applyF (rn (sub4 x f b x)) Scope93.goal93) :=
  transferAny (fun k h => by
      rcases h with h | h | h | h <;> cases h <;> assumption)
    (some_imp hx) (some_imp hf) (some_imp hb) none_imp
    (Star93.pm93 (G := ctx4 (some .ind) (some (.arr .ind .prop)) (some .ind) none) rfl rfl rfl)
end

theorem pm922_specializes (x f g : Nat) :
    applyF (rn (sub4 x f g x)) (Scope922.result 0 1) =
      applyF (rn (pick4 x f g (fresh3 x f g) (M4 x f g (fresh3 x f g)))) (Scope922.result 0 1) := by
  apply rn_congr; intro y hy
  have := Nat.lt_of_lt_of_le (occurs_lt hy) (show fMax (Scope922.result 0 1) ≤ 3 by decide)
  match y, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _+3, h' => exact absurd h' (by omega)

theorem pm93_specializes (x f b : Nat) :
    applyF (rn (sub4 x f b x)) Scope93.goal93 =
      applyF (rn (pick4 x f b (fresh3 x f b) (M4 x f b (fresh3 x f b)))) Scope93.goal93 := by
  apply rn_congr; intro y hy
  have := Nat.lt_of_lt_of_le (occurs_lt hy) (show fMax Scope93.goal93 ≤ 3 by decide)
  match y, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _+3, h' => exact absurd h' (by omega)

/-- **Direct control for ∗9·22.** The same formula with f and g identified,
    proved by the fixed-name trace itself, without any renaming theorem. -/
theorem direct922 (hx : G 0 = some .ind) (hf : G 1 = some (.arr .ind .prop)) :
    Trace G .original (Scope922.result 0 0) :=
  (Scope922.traced_result 0 0 hf hf hx).2

theorem direct922_same : applyF (rn (sub4 0 1 1 0)) (Scope922.result 0 1) = Scope922.result 0 0 := rfl

/-! ### ∗9·4 to ∗9·521 (x : ind; p, r : prop; f : ind → prop) -/

section FourNames
variable (sx : Supply G .ind) (sp : Supply G .prop) (sf : Supply G (.arr .ind .prop))
  {x p f r : Nat}
  (hx : G x = some .ind) (hp : G p = some .prop) (hf : G f = some (.arr .ind .prop)) (hr : G r = some .prop)
include sx sp sf hx hp hf hr

private theorem tA {m : Method} {u : F} (t : Trace C4 m u) : Trace G m (applyF (rn (sub4 x p f r)) u) :=
  transferAny (fun k h => by rcases h with h | h | h | h <;> cases h <;> assumption)
    (some_imp hx) (some_imp hp) (some_imp hf) (some_imp hr) t

open Scope934 Scope94 in
theorem pm94_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF fixed other (boundP univ))) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).1
open Scope934 Scope94 in
theorem pm9401_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF fixed other (boundP exist))) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.1
open Scope934 Scope94 in
theorem pm941_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF fixed (boundP univ) other)) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.1
open Scope934 Scope94 in
theorem pm9411_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF fixed (boundP exist) other)) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.1
open Scope934 Scope94 in
theorem pm942_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF (boundP univ) fixed other)) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.2.1
open Scope934 Scope94 in
theorem pm9421_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (assocF (boundP exist) fixed other)) :=
  tA sx sp sf hx hp hf hr (assoc_routes rfl rfl rfl rfl).2.2.2.2.2
theorem pm95_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Scope95.target95 univ)) :=
  tA sx sp sf hx hp hf hr (Scope95.sum_routes rfl rfl rfl rfl).1
theorem pm9501_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Scope95.target95 exist)) :=
  tA sx sp sf hx hp hf hr (Scope95.sum_routes rfl rfl rfl rfl).2
theorem pm951_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Star951.target51 univ)) :=
  tA sx sp sf hx hp hf hr (Star951.routes51 rfl rfl rfl rfl).1
theorem pm9511_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Star951.target51 exist)) :=
  tA sx sp sf hx hp hf hr (Star951.routes51 rfl rfl rfl rfl).2
theorem pm952_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Star951.target52 univ)) :=
  tA sx sp sf hx hp hf hr (Star951.routes52 rfl rfl rfl rfl).1
theorem pm9521_coincident : Trace G .original (applyF (rn (sub4 x p f r)) (Star951.target52 exist)) :=
  tA sx sp sf hx hp hf hr (Star951.routes52 rfl rfl rfl rfl).2

omit hr in
/-- ∗9·4 with p and r the same name, written out:
    p ∨ (p ∨ (x).f x) ⊃ p ∨ (p ∨ (x).f x). -/
theorem pm94_coincident_explicit :
    Trace G .original
      (impliesF (disj (.atom (free p)) (disj (.atom (free p)) (.bind univ .ind (.atom (app (free f) (bound 0))))))
        (disj (.atom (free p)) (disj (.atom (free p)) (.bind univ .ind (.atom (app (free f) (bound 0))))))) := by
  have := pm94_coincident (r := p) sx sp sf hx hp hf hp
  exact this
end FourNames

open Scope934 Scope94 in
/-- Distinct names: the coincident formula is the `*_general` formula. -/
theorem four_specializes (x p f r : Nat) :
    applyF (rn (sub4 x p f r)) (assocF fixed other (boundP univ)) = applyF (ρ4 x p f r) (assocF fixed other (boundP univ)) ∧
    applyF (rn (sub4 x p f r)) (assocF fixed other (boundP exist)) = applyF (ρ4 x p f r) (assocF fixed other (boundP exist)) ∧
    applyF (rn (sub4 x p f r)) (assocF fixed (boundP univ) other) = applyF (ρ4 x p f r) (assocF fixed (boundP univ) other) ∧
    applyF (rn (sub4 x p f r)) (assocF fixed (boundP exist) other) = applyF (ρ4 x p f r) (assocF fixed (boundP exist) other) ∧
    applyF (rn (sub4 x p f r)) (assocF (boundP univ) fixed other) = applyF (ρ4 x p f r) (assocF (boundP univ) fixed other) ∧
    applyF (rn (sub4 x p f r)) (assocF (boundP exist) fixed other) = applyF (ρ4 x p f r) (assocF (boundP exist) fixed other) ∧
    applyF (rn (sub4 x p f r)) (Scope95.target95 univ) = applyF (ρ4 x p f r) (Scope95.target95 univ) ∧
    applyF (rn (sub4 x p f r)) (Scope95.target95 exist) = applyF (ρ4 x p f r) (Scope95.target95 exist) ∧
    applyF (rn (sub4 x p f r)) (Star951.target51 univ) = applyF (ρ4 x p f r) (Star951.target51 univ) ∧
    applyF (rn (sub4 x p f r)) (Star951.target51 exist) = applyF (ρ4 x p f r) (Star951.target51 exist) ∧
    applyF (rn (sub4 x p f r)) (Star951.target52 univ) = applyF (ρ4 x p f r) (Star951.target52 univ) ∧
    applyF (rn (sub4 x p f r)) (Star951.target52 exist) = applyF (ρ4 x p f r) (Star951.target52 exist) :=
  ⟨agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _,
   agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _,
   agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _,
   agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _, agree4 (by decide) _ _ _ _ _⟩

/-! ### The supply hypothesis can be met -/

/-- Every name has a type; the three types used repeat with period 3. -/
def rich : Ctx := fun n =>
  match n % 3 with
  | 0 => some .ind
  | 1 => some .prop
  | _ => some (.arr .ind .prop)

theorem rich_supply_ind : Supply rich .ind := fun n => ⟨3 * n, by omega, by simp [rich]⟩
theorem rich_supply_prop : Supply rich .prop := fun n => ⟨3 * n + 1, by omega, by simp [rich]⟩
theorem rich_supply_arr : Supply rich (.arr .ind .prop) := fun n =>
  ⟨3 * n + 2, by omega, by simp [rich]⟩

/-- ∗9·4 in `rich` with p and r both the name 1. -/
example : Trace rich .original
    (impliesF (disj (.atom (free 1)) (disj (.atom (free 1)) (.bind univ .ind (.atom (app (free 2) (bound 0))))))
      (disj (.atom (free 1)) (disj (.atom (free 1)) (.bind univ .ind (.atom (app (free 2) (bound 0))))))) :=
  pm94_coincident_explicit rich_supply_ind rich_supply_prop rich_supply_arr
    (x := 0) (p := 1) (f := 2) rfl rfl rfl

end M2.SectionB.Coincident9

#print axioms M2.SectionB.Coincident9.transferAny
#print axioms M2.SectionB.Coincident9.agree4
#print axioms M2.SectionB.Coincident9.pm922_coincident
#print axioms M2.SectionB.Coincident9.pm93_coincident
#print axioms M2.SectionB.Coincident9.pm922_specializes
#print axioms M2.SectionB.Coincident9.pm93_specializes
#print axioms M2.SectionB.Coincident9.direct922
#print axioms M2.SectionB.Coincident9.direct922_same
#print axioms M2.SectionB.Coincident9.pm94_coincident
#print axioms M2.SectionB.Coincident9.pm9401_coincident
#print axioms M2.SectionB.Coincident9.pm941_coincident
#print axioms M2.SectionB.Coincident9.pm9411_coincident
#print axioms M2.SectionB.Coincident9.pm942_coincident
#print axioms M2.SectionB.Coincident9.pm9421_coincident
#print axioms M2.SectionB.Coincident9.pm95_coincident
#print axioms M2.SectionB.Coincident9.pm9501_coincident
#print axioms M2.SectionB.Coincident9.pm951_coincident
#print axioms M2.SectionB.Coincident9.pm9511_coincident
#print axioms M2.SectionB.Coincident9.pm952_coincident
#print axioms M2.SectionB.Coincident9.pm9521_coincident
#print axioms M2.SectionB.Coincident9.pm94_coincident_explicit
#print axioms M2.SectionB.Coincident9.four_specializes
#print axioms M2.SectionB.Coincident9.rich_supply_ind
#print axioms M2.SectionB.Coincident9.rich_supply_prop
#print axioms M2.SectionB.Coincident9.rich_supply_arr
