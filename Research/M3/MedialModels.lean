import Research.M3.XTraceQuestion
/-
CC-087 · Why the obvious models do not separate `XTrace` from `GTrace`.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

The question is whether `XTrace` has ∗1·2, p ∨ p .⊃. p, at quantified p, when it is
assumed for elementary p only (`xtrace_forms`). `XTrace` identifies a formula with
its prenex forms. So the natural way to look for a separation is a many-valued
model: truth values with ∨ and ∼, where ∗9·01–∗9·08 hold as equations and p ∨ p may
be truer than p. (In Łukasiewicz's values all the scope laws hold and ∗1·2 fails;
but there it fails for elementary formulas too.)

`contract_all`: no such model works if its quantifiers are defined for *every*
assignment of values to the individuals and there are two individuals. If elementary
values obey ∗1·2, then all values built from them by quantifiers do. The reason:
two values a, b may be taken as the values of one function, whose (∃x) is then a
least upper bound that commutes with ∨; the scope laws give (a ⊃ b) or (b ⊃ a)
"for some x", and from it a ∨ b .⊃. (∃x).φx (`join`).

This does not show that `XTrace` = `GTrace`. The function used in `join` is defined
by cases on the individual, and `XTrace` has no formula for it. It shows that a
separating model must have quantifiers defined for some functions only. The
question stays open.
-/
namespace M3.InM2

/-- Truth values with quantifiers over D, subject to the laws of `XTrace`: ∗1·4, ∗1·5,
    ∗1·6, ∗1·1, ∗2·08, ∗9·1, ∗9·13 and the scope definitions ∗9·01–∗9·06. -/
structure Values (D : Type) where
  A : Type
  or : A → A → A
  neg : A → A
  T : A → Prop
  ex : (D → A) → A
  comm : ∀ a b, or a b = or b a
  assoc : ∀ a b c, or a (or b c) = or (or a b) c
  neg_neg : ∀ a, neg (neg a) = a
  refl : ∀ a, T (or (neg a) a)
  mp : ∀ {a b}, T a → T (or (neg a) b) → T b
  sum : ∀ {a b} c, T (or (neg a) b) → T (or (neg (or c a)) (or c b))
  inst : ∀ (p : D → A) (d : D), T (or (neg (p d)) (ex p))
  gen : ∀ (p : D → A), (∀ d, T (p d)) → T (neg (ex fun d => neg (p d)))
  scope_ex : ∀ (p : D → A) (r : A), or (ex p) r = ex fun d => or (p d) r
  scope_all : ∀ (p : D → A) (r : A), or (neg (ex fun d => neg (p d))) r = neg (ex fun d => neg (or (p d) r))

namespace Values
variable {D : Type} (V : Values D)

def all (p : D → V.A) : V.A := V.neg (V.ex fun d => V.neg (p d))
def le (a b : V.A) : Prop := V.T (V.or (V.neg a) b)
/-- ∗1·2 at a. -/
def Contracts (a : V.A) : Prop := V.le (V.or a a) a
/-- ∗1·2 at a and at ∼a. -/
def Both (a : V.A) : Prop := V.Contracts a ∧ V.Contracts (V.neg a)

variable {V} {a b c d : V.A} {p q : D → V.A}
theorem le_refl (a : V.A) : V.le a a := V.refl a
theorem le_trans (h : V.le a b) (k : V.le b c) : V.le a c := V.mp h (V.sum _ k)
theorem or_right (c : V.A) (h : V.le a b) : V.le (V.or c a) (V.or c b) := V.sum c h
theorem or_mono (h : V.le a b) (k : V.le c d) : V.le (V.or a c) (V.or b d) := by
  refine le_trans (or_right a k) ?_
  rw [V.comm a d, V.comm b d]; exact or_right d h
theorem neg_anti (h : V.le a b) : V.le (V.neg b) (V.neg a) := by
  show V.T (V.or (V.neg (V.neg b)) (V.neg a))
  rw [V.neg_neg, V.comm]; exact h
theorem ex_le (h : ∀ d, V.le (p d) c) : V.le (V.ex p) c := by
  have g := V.gen (fun d => V.or (V.neg (p d)) c) h
  rw [← V.scope_all (fun d => V.neg (p d)) c] at g
  have e : (fun d => V.neg (V.neg (p d))) = p := funext fun d => V.neg_neg _
  rwa [e] at g
theorem all_le (p : D → V.A) (d : D) : V.le (V.all p) (p d) := by
  have h := neg_anti (V.inst (fun d => V.neg (p d)) d)
  rwa [V.neg_neg] at h
theorem le_all (h : ∀ d, V.le c (p d)) : V.le c (V.all p) := by
  have g := V.gen (fun d => V.or (p d) (V.neg c)) fun d => by rw [V.comm]; exact h d
  rw [← V.scope_all p (V.neg c), V.comm] at g; exact g
/-- From a ∨ b and b ⊃ a to a ∨ a. -/
theorem cut (a b : V.A) : V.le (V.or (V.neg b) c) (V.or (V.neg (V.or a b)) (V.or a c)) := by
  show V.T (V.or (V.neg (V.or (V.neg b) c)) (V.or (V.neg (V.or a b)) (V.or a c)))
  -- (b ⊃ c) ⊃ (b ⊃ c), then ∗1·6 in the form b ≤ c or-ed
  have h : V.le b (V.or (V.neg (V.or (V.neg b) c)) c) := by
    show V.T (V.or (V.neg b) (V.or (V.neg (V.or (V.neg b) c)) c))
    have := V.refl (V.or (V.neg b) c)
    rw [V.assoc, V.comm (V.neg b), ← V.assoc]; exact this
  have k := or_right a h
  have e : V.or (V.neg (V.or a b)) (V.or a (V.or (V.neg (V.or (V.neg b) c)) c)) = V.or (V.neg (V.or (V.neg b) c)) (V.or (V.neg (V.or a b)) (V.or a c)) := by
    rw [V.assoc a, V.comm a (V.neg (V.or (V.neg b) c)), ← V.assoc _ a c, V.assoc, V.comm (V.neg (V.or a b)), ← V.assoc]
  have k : V.T (V.or (V.neg (V.or a b)) (V.or a (V.or (V.neg (V.or (V.neg b) c)) c))) := k
  rwa [e] at k

open Classical in
/-- **Two values that obey ∗1·2**: a ∨ b lies below whatever a and b lie below. -/
theorem join {x y : D} (ne : x ≠ y) (ha : V.Contracts a) (hb : V.Contracts b) (h : V.le a c) (k : V.le b c) : V.le (V.or a b) c := by
  let f : D → V.A := fun d => if d = x then a else b
  have fx : f x = a := ite_eq_left rfl
  have fy : f y = b := ite_eq_right fun e => ne e.symm
  have a1 : V.le a (V.ex f) := by have := V.inst f x; rwa [fx] at this
  have b1 : V.le b (V.ex f) := by have := V.inst f y; rwa [fy] at this
  have top : V.le (V.ex f) c := ex_le fun d => by
    by_cases e : d = x
    · show V.le (if d = x then a else b) c; rw [ite_eq_left e]; exact h
    · show V.le (if d = x then a else b) c; rw [ite_eq_right e]; exact k
  refine le_trans ?_ top
  -- (∃d) : (∃x).fx ⊃ f d
  have dr : V.T (V.ex fun d => V.or (f d) (V.neg (V.ex f))) := by rw [← V.scope_ex, V.comm]; exact V.refl _
  have goal : V.T (V.ex fun d => V.or (f d) (V.neg (V.or a b))) := by
    refine V.mp dr (ex_le fun d => le_trans ?_ (V.inst (fun d => V.or (f d) (V.neg (V.or a b))) d))
    have key : ∀ {u w : V.A}, V.Contracts u → V.le w (V.ex f) → V.le (V.or u (V.neg (V.ex f))) (V.or u (V.neg (V.or u w))) := by
      intro u w hu hw
      have h1 : V.le (V.or u (V.neg (V.ex f))) (V.or (V.neg w) u) := by rw [V.comm]; exact or_mono (neg_anti hw) (le_refl u)
      refine le_trans h1 (le_trans (cut u w) ?_)
      rw [V.comm u (V.neg _)]; exact or_right _ hu
    by_cases e : d = x
    · show V.le (V.or (if d = x then a else b) _) (V.or (if d = x then a else b) _)
      rw [ite_eq_left e]; exact key ha b1
    · show V.le (V.or (if d = x then a else b) _) (V.or (if d = x then a else b) _)
      rw [ite_eq_right e, V.comm a b]; exact key hb a1
  rw [← V.scope_ex, V.comm] at goal; exact goal

/-- ∗1·2 passes to (∃x).φx: the medial law holds. -/
theorem contract_ex {x y : D} (ne : x ≠ y) (h : ∀ d, V.Contracts (p d)) : V.Contracts (V.ex p) := by
  show V.le (V.or (V.ex p) (V.ex p)) (V.ex p)
  rw [V.scope_ex]
  refine ex_le fun d => ?_
  rw [V.comm, V.scope_ex]
  exact ex_le fun d' => join ne (h d') (h d) (V.inst p d') (V.inst p d)
theorem contract_all' (h : ∀ d, V.Contracts (p d)) : V.Contracts (V.all p) :=
  le_all fun d => le_trans (or_mono (all_le p d) (all_le p d)) (h d)

/-- What is built from values in P by the quantifiers. -/
inductive Built {D : Type} (V : Values D) (P : V.A → Prop) : V.A → Prop
  | base {a : V.A} : P a → Built V P a
  | ex {p : D → V.A} : (∀ d, Built V P (p d)) → Built V P (V.ex p)
  | all {p : D → V.A} : (∀ d, Built V P (p d)) → Built V P (V.all p)
/-- **No separation from full models.** If ∗1·2 holds at the elementary values it
    holds at every value obtained from them by quantifiers. -/
theorem contract_all {x y : D} (ne : x ≠ y) {P : V.A → Prop} (h : ∀ a, P a → V.Contracts a) {a : V.A} (b : Built V P a) : V.Contracts a := by
  induction b with
  | base k => exact h _ k
  | ex _ ih => exact contract_ex ne ih
  | all _ ih => exact contract_all' ih
end Values

open Classical in
/-- The hypotheses can be met: ordinary truth, over any domain with a member. -/
def classicalValues {D : Type} (d₀ : D) : Values D where
  A := Prop
  or := Or
  neg := Not
  T := id
  ex p := ∃ d, p d
  comm _ _ := propext or_comm
  assoc _ _ _ := propext or_assoc.symm
  neg_neg _ := propext Classical.not_not
  refl a := (Classical.em a).symm
  mp h k := k.elim (fun n => (n h).elim) id
  sum c h := by
    by_cases hc : c
    · exact .inr (.inl hc)
    · exact h.elim (fun n => .inl fun o => o.elim hc n) fun b => .inr (.inr b)
  inst p d := by
    by_cases h : p d
    · exact .inr ⟨d, h⟩
    · exact .inl h
  gen p h := fun ⟨d, n⟩ => n (h d)
  scope_ex p r := propext ⟨fun h => h.elim (fun ⟨d, k⟩ => ⟨d, .inl k⟩) fun k => ⟨d₀, .inr k⟩, fun ⟨d, h⟩ => h.elim (fun k => .inl ⟨d, k⟩) .inr⟩
  scope_all p r := propext ⟨fun h ⟨d, n⟩ => h.elim (fun k => k ⟨d, fun y => n (.inl y)⟩) fun k => n (.inr k), fun h => by
    by_cases hr : r
    · exact .inr hr
    · exact .inl fun ⟨d, n⟩ => h ⟨d, fun o => o.elim n hr⟩⟩
end M3.InM2

#print axioms M3.InM2.Values.le_refl
#print axioms M3.InM2.Values.le_trans
#print axioms M3.InM2.Values.or_right
#print axioms M3.InM2.Values.or_mono
#print axioms M3.InM2.Values.neg_anti
#print axioms M3.InM2.Values.ex_le
#print axioms M3.InM2.Values.all_le
#print axioms M3.InM2.Values.le_all
#print axioms M3.InM2.Values.cut
#print axioms M3.InM2.Values.join
#print axioms M3.InM2.Values.contract_ex
#print axioms M3.InM2.Values.contract_all'
#print axioms M3.InM2.Values.contract_all
