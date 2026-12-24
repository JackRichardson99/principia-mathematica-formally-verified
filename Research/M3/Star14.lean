import Research.M3.Descriptions
/-
CC-085, CC-086 · The propositions of ∗14, and what each asks for.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Every numbered proposition of ∗14 is stated here with explicit scopes (`DF`), for
conditions φ, ψ, χ of the historical calculus on a predicative type, and derived in
an *arbitrary* closed theory of `HTrace` from no more than is listed:

  nothing        ·1 ·101 ·11 ·111 ·112 ·113 ·121 ·14 ·142 ·144 ·18 ·2 ·201 ·204
                 ·21 ·22 ·23 ·24 ·241 ·271 ·272 ·28 ·31 ·33 ·34
  ∗13·16         ·12 ·13 ·131 ·145 ·16 ·202 ·205 ·27, and the first half of ·26
  ∗13·101        ·122 ·123 ·124 ·15 ·203 ·242 ·25 ·26 ·3 ·32 ·331 ·332
                 (at the conditions concerned, with ∗13·16 where so stated)
  ∗13·16 and that something predicative is true of b      ·17 ·171

`Star14Strength` shows that the second and third groups need what they are given.
Derivability is obtained here from truth in all structures of the theory by the
completeness theorem of `Structures` (`d_valid`); these are not PM's
demonstrations. Printed routes are followed in `Star14Routes`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy} {M : Str}

/-! ## 1. Abbreviations -/

/-- (ιx)(φx) = y  and  y = (ιx)(φx). -/
abbrev dEq (a : RTy) (φ : RF) (y : Nat) : DF := .scope a (.base φ) (.base (identT a (bound 0) (free y)))
abbrev eqD (a : RTy) (φ : RF) (y : Nat) : DF := .scope a (.base φ) (.base (identT a (free y) (bound 0)))
/-- (ιx)(φx) = (ιx)(ψx), the first having the larger scope. -/
abbrev dd (a : RTy) (φ ψ : RF) : DF := .scope a (.base φ) (.scope a (.base (lift1 ψ)) (.base (identT a (bound 1) (bound 0))))
/-- φx .≡ₓ. x = y,  φx .⊃ₓ. x = y,  φx .≡ₓ. ψx. -/
abbrev isN (a : RTy) (φ : RF) (y : Nat) : RF := .all a (.iff φ (identT a (bound 0) (free y)))
abbrev onlyN (a : RTy) (φ : RF) (y : Nat) : RF := .all a (.imp φ (identT a (bound 0) (free y)))
abbrev co (a : RTy) (φ ψ : RF) : RF := .all a (.iff φ ψ)
/-- φx . φy .⊃ₓ,ᵧ. x = y. -/
abbrev uniq (a : RTy) (φ : RF) : RF := .all a (.all a (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0))))
/-- The two loose variables of a formula exchanged. -/
def swapA : Action := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩
abbrev exch (p : RF) : RF := rapply swapA p
/-- (∃u,w) : φx .≡ₓ. x = u : ψx .≡ₓ. x = w : f(u,w). -/
abbrev pairEx (a b : RTy) (φ ψ f : RF) : RF := .ex a (.ex b (.conj (.conj (rshift (isThe a φ)) (lift1 (isThe b ψ))) f))
/-- The type of the predicative functions of an argument of type a. -/
abbrev P1 (a : RTy) : RTy := one a (order a + 1)

/-! ## 2. Reading them in a structure -/

theorem q_lift {r : RTy} {B : RCtx} {p : RF} (h : QTyped Predicative G (rpush r B) p) (a : RTy) : QTyped Predicative G (rpush r (rpush a B)) (lift1 p) :=
  qtyped_apply (rmaps_under (weak_rmaps a B) r) h
theorem q_shift {B : RCtx} {p : RF} (h : QTyped Predicative G B p) (a : RTy) : QTyped Predicative G (rpush a B) (rshift p) := qtyped_apply (weak_rmaps a B) h
theorem q_swap {p : RF} (h : QTyped Predicative G (rpush b (rpush a rnil)) p) : QTyped Predicative G (rpush a (rpush b rnil)) (exch p) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e⟩ h
theorem tru_swap (σ ρ : Nat → M.D) (u w : M.D) (p : RF) : M.tru σ (exch p) (scons u (scons w ρ)) ↔ M.tru σ p (scons w (scons u ρ)) :=
  tru_apply ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
theorem tru_all (σ ρ : Nat → M.D) (p : RF) : M.tru σ (.all a p) ρ ↔ ∀ v, M.S a v → M.tru σ p (scons v ρ) := .rfl
theorem tru_ex (σ ρ : Nat → M.D) (p : RF) : M.tru σ (.ex a p) ρ ↔ ∃ v, M.S a v ∧ M.tru σ p (scons v ρ) := .rfl
theorem tru_neg (σ ρ : Nat → M.D) (p : RF) : M.tru σ (.neg p) ρ ↔ ¬ M.tru σ p ρ := .rfl
theorem tru_disj (σ ρ : Nat → M.D) (p r : RF) : M.tru σ (.disj p r) ρ ↔ (M.tru σ p ρ ∨ M.tru σ r ρ) := .rfl
theorem d_base (σ ρ : Nat → M.D) (p : RF) : dtru M σ (.base p) ρ ↔ M.tru σ p ρ := .rfl
theorem d_neg (σ ρ : Nat → M.D) (d : DF) : dtru M σ (.neg d) ρ ↔ ¬ dtru M σ d ρ := .rfl
theorem d_disj (σ ρ : Nat → M.D) (d e : DF) : dtru M σ (.disj d e) ρ ↔ (dtru M σ d ρ ∨ dtru M σ e ρ) := .rfl
theorem d_all (σ ρ : Nat → M.D) (d : DF) : dtru M σ (.all a d) ρ ↔ ∀ v, M.S a v → dtru M σ d (scons v ρ) := .rfl
theorem d_ex (σ ρ : Nat → M.D) (d : DF) : dtru M σ (.ex a d) ρ ↔ ∃ v, M.S a v ∧ dtru M σ d (scons v ρ) := .rfl
theorem d_scope (σ ρ : Nat → M.D) (φ ψ : DF) : dtru M σ (.scope a φ ψ) ρ ↔ ∃ b, M.S a b ∧ (∀ x, M.S a x → (dtru M σ φ (scons x ρ) ↔ M.same a x b)) ∧ dtru M σ ψ (scons b ρ) := .rfl
theorem d_E (σ ρ : Nat → M.D) (φ : DF) : dtru M σ (.E a φ) ρ ↔ ∃ b, M.S a b ∧ ∀ x, M.S a x → (dtru M σ φ (scons x ρ) ↔ M.same a x b) := .rfl
theorem same_trans {u v w : M.D} (h : M.same a u v) (k : M.same a v w) : M.same a u w := fun φ s => k φ s ∘ h φ s
theorem tru_atom1 (σ ρ : Nat → M.D) (f u : T) : M.tru σ (.atom (app f u)) ρ ↔ M.tr (M.app (M.val σ ρ f) (M.val σ ρ u)) := .rfl
theorem v0 (σ ρ : Nat → M.D) (v : M.D) : M.val σ (scons v ρ) (bound 0) = v := rfl
theorem v1 (σ ρ : Nat → M.D) (v w : M.D) : M.val σ (scons w (scons v ρ)) (bound 1) = v := rfl
theorem vf (σ ρ : Nat → M.D) (y : Nat) : M.val σ ρ (free y) = σ y := rfl

macro "typ" : tactic => `(tactic| repeat' first
  | assumption | exact rfl | exact trivial | exact q_ident (by assumption) (by first | exact .var (by assumption) | exact .idx rfl) (by first | exact .var (by assumption) | exact .idx rfl)
  | exact q_lift (by assumption) _ | exact q_shift (by assumption) _ | exact q_shift (q_isThe (by assumption) (by assumption)) _ | exact q_lift (q_isThe (by assumption) (by assumption)) _ | exact qrat_ok (by assumption) (by assumption) | exact q_swap (by assumption)
  | refine And.intro ?_ ?_)
macro "sem" : tactic => `(tactic| simp only [↓d_imp, ↓d_iff, ↓d_conj, d_base, d_neg, d_disj, d_all, d_ex, d_scope, d_E, ↓tru_imp, ↓tru_iff, ↓tru_conj, tru_all, tru_ex, tru_neg, tru_disj,
  ↓tru_identT, tru_lift1, tru_shift, tru_open, tru_swap, tru_isThe, Str.the, v0, v1, vf])

/-- Formulas put for the letters of a propositional form. -/
def dsub (s : Nat → DF) : PF → DF
  | .v i => s i
  | .n p => .neg (dsub s p)
  | .d p r => .disj (dsub s p) (dsub s r)
theorem dsub_iff {s s' : Nat → DF} {σ ρ ρ' : Nat → M.D} (h : ∀ i, dtru M σ (s i) ρ ↔ dtru M σ (s' i) ρ') : ∀ P : PF, dtru M σ (dsub s P) ρ ↔ dtru M σ (dsub s' P) ρ'
  | .v i => h i
  | .n p => not_congr (dsub_iff h p)
  | .d p r => or_congr (dsub_iff h p) (dsub_iff h r)
theorem dsub_typed {B : RCtx} {s : Nat → DF} (h : ∀ i, DTyped G B (s i)) : ∀ P : PF, DTyped G B (dsub s P)
  | .v i => h i
  | .n p => dsub_typed h p
  | .d p r => ⟨dsub_typed h p, dsub_typed h r⟩

section
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ p : RF}
include rich cl

/-! ## 3. Those that ask for nothing -/

section None
include pa
/-- ∗14·1 and ∗14·101 (the same, the scope being the smallest): the definition, asserted. -/
theorem star14_1 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.iff (.scope a (.base φ) (.base ψ)) (.base (.ex a (.conj (isThe a φ) ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  sem; grind
theorem star14_11 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.iff (.E a (.base φ)) (.base (.ex a (isThe a φ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  sem; grind
/-- ∗14·111, ∗14·112, ∗14·113: two descriptions, and that either may be eliminated
    first. In f the description by φ is the variable 1, that by ψ the variable 0. -/
theorem star14_111 (hφ : QTyped Predicative G (rpush a rnil) φ) (pb : Predicative b) {ψ f : RF} (hψ : QTyped Predicative G (rpush b rnil) ψ) (hf : QTyped Predicative G (rpush b (rpush a rnil)) f) : DThm G Ax (.iff (.scope b (.base ψ) (.scope a (.base (lift1 φ)) (.base (exch f)))) (.base (pairEx a b φ ψ f))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  sem; grind
theorem star14_112 (hφ : QTyped Predicative G (rpush a rnil) φ) (pb : Predicative b) {ψ f : RF} (hψ : QTyped Predicative G (rpush b rnil) ψ) (hf : QTyped Predicative G (rpush b (rpush a rnil)) f) : DThm G Ax (.iff (.scope a (.base φ) (.scope b (.base (lift1 ψ)) (.base f))) (.base (pairEx a b φ ψ f))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  sem; grind
theorem star14_113 (hφ : QTyped Predicative G (rpush a rnil) φ) (pb : Predicative b) {ψ f : RF} (hψ : QTyped Predicative G (rpush b rnil) ψ) (hf : QTyped Predicative G (rpush b (rpush a rnil)) f) : DThm G Ax (.iff (.scope b (.base ψ) (.scope a (.base (lift1 φ)) (.base (exch f)))) (.scope a (.base φ) (.scope b (.base (lift1 ψ)) (.base f)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  sem; grind
theorem star14_121 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) {y : Nat} (hy : G y = some a) : DThm G Ax (.base (.imp (.conj (isN a φ x) (isN a φ y)) (ident' a x y))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx; have y' := m y _ hy
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
/-- ∗14·14. PM refers to ∗13·13; transitivity (∗13·17) is enough. -/
theorem star14_14 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) {y : Nat} (hy : G y = some a) : DThm G Ax (.imp (.conj (.base (ident' a x y)) (eqD a φ y)) (eqD a φ x)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx; have y' := m y _ hy
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_142 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) : DThm G Ax (.imp (.conj (eqD a φ x) (dd a φ ψ)) (eqD a ψ x)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_144 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) (hχ : QTyped Predicative G (rpush a rnil) χ) : DThm G Ax (.imp (.conj (dd a φ ψ) (dd a ψ χ)) (dd a φ χ)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_18 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.imp (.E a (.base φ)) (.imp (.base (.all a ψ)) (.scope a (.base φ) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_2 {x : Nat} (hx : G x = some a) : DThm G Ax (dEq a (identT a (bound 0) (free x)) x) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_201 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.imp (.E a (.base φ)) (.base (.ex a φ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
/-- ∗14·204. The printed proof goes through ∗14·202, which asks for more. -/
theorem star14_204 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.iff (.E a (.base φ)) (.ex a (.scope a (.base (lift1 φ)) (.base (identT a (bound 0) (bound 1)))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_21 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.imp (.scope a (.base φ) (.base ψ)) (.E a (.base φ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_22 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.iff (.E a (.base φ)) (.scope a (.base φ) (.base φ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_23 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.iff (.E a (.base (.conj φ ψ))) (.scope a (.base (.conj φ ψ)) (.base φ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
/-- ∗14·24: the larger scope, an equivalence. -/
theorem star14_24 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.iff (.E a (.base φ)) (.scope a (.base φ) (.all a (.iff (.base (lift1 φ)) (.base (identT a (bound 0) (bound 1))))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
/-- ∗14·241: the smaller scope. PM goes through ∗14·203 and ∗14·202; nothing is needed. -/
theorem star14_241 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.imp (.E a (.base φ)) (.all a (.iff (.base φ) (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0))))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_271 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.imp (.base (co a φ ψ)) (.iff (.E a (.base φ)) (.E a (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_272 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) (hχ : QTyped Predicative G (rpush a rnil) χ) : DThm G Ax (.imp (.base (co a φ ψ)) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_28 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.iff (.E a (.base φ)) (dd a φ φ)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_31 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.disj (.base (rshift p)) (.base χ))) (.disj (.base p) (.scope a (.base φ) (.base χ))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
theorem star14_33 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.imp (.base (rshift p)) (.base χ))) (.imp (.base p) (.scope a (.base φ) (.base χ))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; by_cases hp' : M.tru σ p ρ <;> grind
/-- ∗14·34: no hypothesis of existence. -/
theorem star14_34 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p) : DThm G Ax (.iff (.conj (.base p) (.scope a (.base φ) (.base χ))) (.scope a (.base φ) (.conj (.base (rshift p)) (.base χ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  sem; grind
end None

/-! ## 4. Those that ask for ∗13·16 -/

section Symmetry
include pa
variable (s : HSymm G Ax a)
include s
theorem star14_12 (hφ : QTyped Predicative G (rpush a rnil) φ) : DThm G Ax (.imp (.E a (.base φ)) (.base (uniq a φ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_13 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) : DThm G Ax (.iff (eqD a φ x) (dEq a φ x)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_131 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.iff (dd a φ ψ) (dd a ψ φ)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_145 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) : DThm G Ax (.imp (.conj (eqD a φ x) (eqD a ψ x)) (dd a φ ψ)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_202 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) : DThm G Ax (.conj (.iff (.base (isN a φ x)) (dEq a φ x)) (.conj (.iff (dEq a φ x) (.base (.all a (.iff φ (identT a (free x) (bound 0)))))) (.iff (.base (.all a (.iff φ (identT a (free x) (bound 0))))) (eqD a φ x)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_27 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.base (co a φ ψ)) (dd a φ ψ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_16 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) (hχ : QTyped Predicative G (rpush a rnil) χ) : DThm G Ax (.imp (dd a φ ψ) (.iff (.scope a (.base φ) (.base χ)) (.scope a (.base ψ) (.base χ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
theorem star14_205 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.iff (.scope a (.base φ) (.base ψ)) (.ex a (.conj (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0)))) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
/-- The first half of ∗14·26. -/
theorem star14_26a (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.base (.ex a (.conj φ ψ))) (.scope a (.base φ) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; grind
/-- **∗14·17.** PM uses ∗12·1, at the expression "x = b" (p. 188). What is needed
    is ∗13·16 and that *some* predicative function is true of b: without that both
    sides of "ψ!(ιx)(φx) ≡ ψ!b" might be false for every ψ though nothing has φ. -/
theorem star14_17 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) (e : HTrace G Ax (.ex (P1 a) (.atom (app (bound 0) (free x))))) :
    DThm G Ax (.iff (dEq a φ x) (.all (P1 a) (.iff (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))) (.base (.atom (app (bound 0) (free x))))))) := by
  have hP : Predicative (P1 a) := pred_one pa
  have at1 : QTyped Predicative G (rpush a (rpush (P1 a) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have at0 : QTyped Predicative G (rpush (P1 a) rnil) (.atom (app (bound 0) (free x))) := ⟨_, .ap (.idx rfl) (.var hx)⟩
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have e' := v _ e σ m ρ
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; simp only [tru_ex, tru_atom1, v0, v1, vf] at e' ⊢
  simp only [Str.same] at t r S ⊢
  grind
/-- ∗14·171, on the same terms. -/
theorem star14_171 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) (e : HTrace G Ax (.ex (P1 a) (.atom (app (bound 0) (free x))))) :
    DThm G Ax (.iff (dEq a φ x) (.all (P1 a) (.imp (.base (.atom (app (bound 0) (free x)))) (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0)))))))) := by
  have hP : Predicative (P1 a) := pred_one pa
  have at1 : QTyped Predicative G (rpush a (rpush (P1 a) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have at0 : QTyped Predicative G (rpush (P1 a) rnil) (.atom (app (bound 0) (free x))) := ⟨_, .ap (.idx rfl) (.var hx)⟩
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have e' := v _ e σ m ρ
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  sem; simp only [tru_ex, tru_atom1, v0, v1, vf] at e' ⊢
  constructor
  · rintro ⟨b, hb, h, k⟩ ψ hψ t; exact ⟨b, hb, h, S hb x' k ψ hψ t⟩
  · intro h
    obtain ⟨ψ, hψ, t⟩ := e'
    obtain ⟨b, hb, k, _⟩ := h ψ hψ t
    refine ⟨b, hb, k, S x' hb fun χ hχ u => ?_⟩
    obtain ⟨c, hc, kc, uc⟩ := h χ hχ u
    exact (k c hc).mp ((kc c hc).mpr (r c)) χ hχ uc
end Symmetry

/-! ## 5. Those that ask for ∗13·101 -/

section Substitution
include pa
variable (s : HSymm G Ax a)
include s
theorem star14_122 (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) (sφ : HSubs G Ax a φ) : DThm G Ax (.conj (.base (.iff (isN a φ x) (.conj (onlyN a φ x) (rat x φ)))) (.base (.iff (.conj (onlyN a φ x) (rat x φ)) (.conj (onlyN a φ x) (.ex a φ))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sφ v σ m ρ u w
  sem; grind
theorem star14_15 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) (sψ : HSubs G Ax a ψ) : DThm G Ax (.imp (dEq a φ x) (.iff (.scope a (.base φ) (.base ψ)) (.base (rat x ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sψ v σ m ρ u w
  sem; grind
theorem star14_203 (hφ : QTyped Predicative G (rpush a rnil) φ) (sφ : HSubs G Ax a φ) : DThm G Ax (.iff (.E a (.base φ)) (.base (.conj (.ex a φ) (uniq a φ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sφ v σ m ρ u w
  sem; grind
theorem star14_242 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) {x : Nat} (hx : G x = some a) (sψ : HSubs G Ax a ψ) : DThm G Ax (.imp (.base (isN a φ x)) (.iff (.base (rat x ψ)) (.scope a (.base φ) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sψ v σ m ρ u w
  sem; grind
theorem star14_25 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.base (.all a (.imp φ ψ))) (.scope a (.base φ) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sψ v σ m ρ u w
  sem; grind
theorem star14_26 (hφ : QTyped Predicative G (rpush a rnil) φ) (hψ : QTyped Predicative G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) : DThm G Ax (.imp (.E a (.base φ)) (.conj (.iff (.base (.ex a (.conj φ ψ))) (.scope a (.base φ) (.base ψ))) (.iff (.scope a (.base φ) (.base ψ)) (.base (.all a (.imp φ ψ)))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sψ v σ m ρ u w
  sem; grind
/-- ∗14·32, as printed an equivalence: the two readings of "∼χ(ιx)(φx)" agree
    *exactly* when there is such a term. If there is none, the first is false and the
    second true. -/
theorem star14_32 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) : DThm G Ax (.iff (.E a (.base φ)) (.iff (.scope a (.base φ) (.neg (.base χ))) (.neg (.scope a (.base φ) (.base χ))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  sem; grind
theorem star14_331 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p) (sχ : HSubs G Ax a χ) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.imp (.base χ) (.base (rshift p)))) (.imp (.scope a (.base φ) (.base χ)) (.base p)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  sem
  rintro ⟨b, hb, h⟩
  have h' : ∀ c, M.S a c → (∀ x, M.S a x → (M.tru σ φ (scons x ρ) ↔ M.same a x c)) → M.same a c b := fun c hc k => (h c hc).mp ((k c hc).mpr (r c))
  exact ⟨fun ⟨c, hc, k, q⟩ ⟨d, hd, kd, u⟩ => q (R hd hc (t (h' d hd kd) (S hc hb (h' c hc k))) u), fun q => ⟨b, hb, h, fun u => q ⟨b, hb, h, u⟩⟩⟩
theorem star14_332 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (hp : QTyped Predicative G rnil p) (sχ : HSubs G Ax a χ) : DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.iff (.base (rshift p)) (.base χ))) (.iff (.base p) (.scope a (.base φ) (.base χ))))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have t := @same_trans a M; have r := @same_refl a M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  sem; grind

/-- **∗14·3**, as a schema: for every truth-function f built by ∼ and ∨ from one
    place for the proposition about the description and any other propositions, the
    scope is indifferent if the description exists. PM's own ∗14·3 has propositions
    as apparent variables; there are none here, and the hypothesis that f is
    extensional becomes a proof by induction on f. -/
theorem star14_3 (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) {q : Nat → RF} (hq : ∀ i, QTyped Predicative G rnil (q i)) (P : PF) :
    DThm G Ax (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P))
      (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P))) := by
  have t1 := dsub_typed (G := G) (B := rpush a rnil) (s := fun | 0 => .base χ | i+1 => .base (rshift (q i))) (fun i => by cases i with | zero => exact hχ | succ i => exact q_shift (hq i) a) P
  have t2 := dsub_typed (G := G) (B := rnil) (s := fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) (fun i => by cases i with | zero => exact ⟨pa, hφ, hχ⟩ | succ i => exact hq i) P
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  rw [d_imp, d_iff, d_E]
  rintro ⟨b, hb, h⟩
  have same : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) → M.same a c b := fun c hc k => (h c hc).mp ((k c hc).mpr (same_refl c))
  have key : ∀ c, M.S a c → (∀ x, M.S a x → (dtru M σ (.base φ) (scons x ρ) ↔ M.same a x c)) →
      (dtru M σ (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P) (scons c ρ) ↔ dtru M σ (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P) ρ) := fun c hc k => dsub_iff (fun i => by
    cases i with
    | zero => exact ⟨fun t => ⟨c, hc, k, t⟩, fun ⟨d, hd, kd, t⟩ => R hd hc (same_trans (same d hd kd) (S hc hb (same c hc k))) t⟩
    | succ i => exact tru_shift _ _ _ _) P
  exact ⟨fun ⟨c, hc, k, t⟩ => (key c hc k).mp t, fun t => ⟨b, hb, h, (key b hb h).mpr t⟩⟩

/-! Two variables. -/

/-- φ(z,w) .≡. z = x . w = y  and  φ(z,w) .⊃. z = x . w = y, for all z, w. -/
abbrev isN2 (a b : RTy) (f : RF) (x y : Nat) : RF := .all a (.all b (.iff f (at2 a b x y)))
abbrev onlyN2 (a b : RTy) (f : RF) (x y : Nat) : RF := .all a (.all b (.imp f (at2 a b x y)))
section Two
variable (pb : Predicative b) (s' : HSymm G Ax b) {f : RF} (hf : QTyped Predicative G (rpush b (rpush a rnil)) f)
  (r1 : ∀ w, G w = some b → HSubs G Ax a (rat w f)) (r2 : ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) f))
include pb s' hf r1 r2
theorem star14_123 {x y : Nat} (hx : G x = some a) (hy : G y = some b) :
    DThm G Ax (.conj (.base (.iff (isN2 a b f x y) (.conj (onlyN2 a b f x y) (rat2 x y f)))) (.base (.iff (.conj (onlyN2 a b f x y) (rat2 x y f)) (.conj (onlyN2 a b f x y) (.ex a (.ex b f)))))) := by
  have q2 : QTyped Predicative G rnil (rat2 x y f) := qrat_ok hy (qtyped_apply (rmaps_under (open_maps hx) b) hf)
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have x' := m x _ hx; have y' := m y _ hy
  have ra := @same_refl a M; have rb := @same_refl b M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have S' := fun {u w} => @symm_sem G Ax b M rich pb s' v σ m ρ u w
  have R := fun {u u' w w'} => subs_two_sem (M := M) (u := u) (u' := u') (w := w) (w' := w') rich pa pb r1 r2 v m ρ
  have two : M.tru σ (rat2 x y f) ρ ↔ M.tru σ f (scons (σ y) (scons (σ x) ρ)) := by rw [← open_swap, tru_open, tru_open]
  rw [tru_open] at two
  sem; rw [two]
  have back : M.tru σ f (scons (σ y) (scons (σ x) ρ)) → ∀ z, M.S a z → ∀ w, M.S b w → M.same a z (σ x) ∧ M.same b w (σ y) → M.tru σ f (scons w (scons z ρ)) :=
    fun h z hz w hw e => R x' hz y' hw (S hz x' e.1) (S' hw y' e.2) h
  refine ⟨⟨fun h => ⟨fun z hz w hw => (h z hz w hw).1, (h _ x' _ y').2 ⟨ra _, rb _⟩⟩, fun h z hz w hw => ⟨h.1 z hz w hw, back h.2 z hz w hw⟩⟩, ?_⟩
  exact ⟨fun h => ⟨h.1, _, x', _, y', h.2⟩, fun ⟨h, z, hz, w, hw, k⟩ => ⟨h, have e := h z hz w hw k; R hz x' hw y' e.1 e.2 k⟩⟩
theorem star14_124 : DThm G Ax (.base (.iff (.ex a (.ex b (.all a (.all b (.iff (rapply (under (under weak)) (rapply (under (under weak)) f)) (.conj (identT a (bound 1) (bound 3)) (identT b (bound 0) (bound 2))))))))
    (.conj (.ex a (.ex b f)) (.all a (.all b (.all a (.all b (.imp (.conj (rshift (rshift f)) (rapply (under (under weak)) (rapply (under (under weak)) f)))
      (.conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0)))))))))))  := by
  have up : ∀ {B}, QTyped Predicative G (rpush b (rpush a B)) f → QTyped Predicative G (rpush b (rpush a (rpush b (rpush a B)))) (rapply (under (under weak)) (rapply (under (under weak)) f)) := fun {B} h => by
    have h1 := qtyped_apply (rmaps_under (rmaps_under (weak_rmaps a B) a) b) h
    exact qtyped_apply (rmaps_under (rmaps_under (weak_rmaps b (rpush a B)) a) b) h1
  have hf' := up hf
  have hs := q_shift (q_shift hf a) b
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have ra := @same_refl a M; have rb := @same_refl b M
  have ta := @same_trans a M; have tb := @same_trans b M
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have S' := fun {u w} => @symm_sem G Ax b M rich pb s' v σ m ρ u w
  have R := fun {u u' w w'} => subs_two_sem (M := M) (u := u) (u' := u') (w := w) (w' := w') rich pa pb r1 r2 v m ρ
  have far : ∀ u w u' w', M.tru σ (rapply (under (under weak)) (rapply (under (under weak)) f)) (scons w (scons u (scons w' (scons u' ρ)))) ↔ M.tru σ f (scons w (scons u ρ)) := fun u w u' w' =>
    (tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u) w)).trans (tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u) w))
  have v2 : ∀ (r : Nat → M.D) u w z, M.val σ (scons u (scons w (scons z r))) (bound 2) = z := fun _ _ _ _ => rfl
  have v3 : ∀ (r : Nat → M.D) u w z z', M.val σ (scons u (scons w (scons z (scons z' r)))) (bound 3) = z' := fun _ _ _ _ _ => rfl
  sem; simp only [far, v2, v3]
  constructor
  · rintro ⟨u, hu, w, hw, h⟩
    refine ⟨⟨u, hu, w, hw, (h u hu w hw).2 ⟨ra _, rb _⟩⟩, fun z hz z1 hz1 z2 hz2 z3 hz3 k => ?_⟩
    have k1 := (h z hz z1 hz1).1 k.1; have k2 := (h z2 hz2 z3 hz3).1 k.2
    exact ⟨ta k1.1 (S hz2 hu k2.1), tb k1.2 (S' hz3 hw k2.2)⟩
  · rintro ⟨⟨u, hu, w, hw, h⟩, k⟩
    exact ⟨u, hu, w, hw, fun z hz z1 hz1 => ⟨fun q => k z hz z1 hz1 u hu w hw ⟨q, h⟩, fun q => R hu hz hw hz1 (S hz hu q.1) (S' hz1 hw q.2) h⟩⟩
end Two
end Substitution
end
end M3

#print axioms M3.q_lift
#print axioms M3.q_shift
#print axioms M3.q_swap
#print axioms M3.tru_swap
#print axioms M3.tru_all
#print axioms M3.tru_ex
#print axioms M3.tru_neg
#print axioms M3.tru_disj
#print axioms M3.d_base
#print axioms M3.d_neg
#print axioms M3.d_disj
#print axioms M3.d_all
#print axioms M3.d_ex
#print axioms M3.d_scope
#print axioms M3.d_E
#print axioms M3.same_trans
#print axioms M3.tru_atom1
#print axioms M3.v0
#print axioms M3.v1
#print axioms M3.vf
#print axioms M3.dsub_iff
#print axioms M3.dsub_typed
#print axioms M3.star14_1
#print axioms M3.star14_11
#print axioms M3.star14_111
#print axioms M3.star14_112
#print axioms M3.star14_113
#print axioms M3.star14_121
#print axioms M3.star14_14
#print axioms M3.star14_142
#print axioms M3.star14_144
#print axioms M3.star14_18
#print axioms M3.star14_2
#print axioms M3.star14_201
#print axioms M3.star14_204
#print axioms M3.star14_21
#print axioms M3.star14_22
#print axioms M3.star14_23
#print axioms M3.star14_24
#print axioms M3.star14_241
#print axioms M3.star14_271
#print axioms M3.star14_272
#print axioms M3.star14_28
#print axioms M3.star14_31
#print axioms M3.star14_33
#print axioms M3.star14_34
#print axioms M3.star14_12
#print axioms M3.star14_13
#print axioms M3.star14_131
#print axioms M3.star14_145
#print axioms M3.star14_202
#print axioms M3.star14_27
#print axioms M3.star14_16
#print axioms M3.star14_205
#print axioms M3.star14_26a
#print axioms M3.star14_17
#print axioms M3.star14_171
#print axioms M3.star14_122
#print axioms M3.star14_15
#print axioms M3.star14_203
#print axioms M3.star14_242
#print axioms M3.star14_25
#print axioms M3.star14_26
#print axioms M3.star14_32
#print axioms M3.star14_331
#print axioms M3.star14_332
#print axioms M3.star14_3
#print axioms M3.star14_123
#print axioms M3.star14_124
