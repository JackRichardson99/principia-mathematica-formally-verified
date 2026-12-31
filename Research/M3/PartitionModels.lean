import Research.M3.Reducibility
/-
CC-033, CC-036, CC-037 · Models of restricted comprehension from partitions.
Experimental, AI-drafted, pending review by Codex.

Fix a family 𝒜 of sets of individuals. A function of level at most 1 must be
*invariant* under the partition cut out by finitely many members of 𝒜: it may
not tell apart two individuals that those members do not tell apart. Functions
of level 2 and more are unrestricted. Then every matrix of order at most 1
defines an invariant function, so restricted comprehension holds for one and for
two arguments, whatever 𝒜 is.

  𝒜 empty, two individuals          the model K of CC-023
  𝒜 the sets {1}, {2}, …, over ℕ     Ramsey's world (1925, p. 57 of the 1931 reprint)
  𝒜 all sets, over ℕ                 ∗12·1 true, ∗12·11 false

All statements are about these calculi and models, not about PM's own system.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {α : Type} {G : RCtx}

/-! ## 1. Invariant functions -/

/-- x and y lie in the same cell of the partition cut out by the sets in L. -/
def Cell (L : List (α → Prop)) (x y : α) : Prop := ∀ A ∈ L, (A x ↔ A y)
/-- The relation at an argument type: `Cell` for individuals, trivial otherwise. -/
def Near (R : α → α → Prop) : (a : Ty) → Dom α a → Dom α a → Prop
  | .ind => R
  | .prop => fun _ _ => True
  | .arr _ _ => fun _ _ => True
/-- Not distinguishing related arguments, in any place. -/
def Inv (R : α → α → Prop) : (k : Ty) → Dom α k → Prop
  | .ind, _ => True
  | .prop, _ => True
  | .arr a b, (f : Dom α a → Dom α b) => (∀ x y, Near R a x y → f x = f y) ∧
      ∀ x, Inv R b (f x)

theorem near_mono {R S : α → α → Prop} (h : ∀ x y, S x y → R x y) : ∀ (a : Ty) (x y : Dom α a), Near S a x y → Near R a x y
  | .ind, x, y, k => h x y k
  | .prop, _, _, _ => trivial
  | .arr _ _, _, _, _ => trivial
theorem inv_mono {R S : α → α → Prop} (h : ∀ x y, S x y → R x y) : ∀ (k : Ty) (v : Dom α k), Inv R k v → Inv S k v
  | .ind, _, _ => trivial
  | .prop, _, _ => trivial
  | .arr a b, _, i => ⟨fun x y n => i.1 x y (near_mono h a x y n), fun x => inv_mono h b _ (i.2 x)⟩
theorem inv_default (R : α → α → Prop) (x : α) : ∀ k, Inv R k (dom_default x k)
  | .ind => trivial
  | .prop => trivial
  | .arr _ b => ⟨fun _ _ _ => rfl, fun _ => inv_default R x b⟩
theorem cell_left {L M : List (α → Prop)} (x y : α) (h : Cell (L ++ M) x y) : Cell L x y := fun A a => h A (List.mem_append_left _ a)
theorem cell_right {L M : List (α → Prop)} (x y : α) (h : Cell (L ++ M) x y) : Cell M x y := fun A a => h A (List.mem_append_right _ a)
theorem near_refl (L : List (α → Prop)) : ∀ (a : Ty) (x : Dom α a), Near (Cell L) a x x
  | .ind, _ => fun _ _ => .rfl
  | .prop, _ => trivial
  | .arr _ _, _ => trivial

/-- The model. `g` says at which argument lists and levels functions must be
    invariant; the standard choice is `low`. -/
def Mon (𝒜 : (α → Prop) → Prop) (g : Args → Nat → Prop) : RPart α
  | .ind, _ => True
  | .pred as n, v => g as n → ∃ L, (∀ A ∈ L, 𝒜 A) ∧ Inv (Cell L) (eraseA as) v
abbrev low : Args → Nat → Prop := fun _ n => n ≤ 1

variable {𝒜 : (α → Prop) → Prop} {g : Args → Nat → Prop}

theorem mon_default (x : α) (a : RTy) : Mon 𝒜 g a (dom_default x (erase a)) := by
  cases a with
  | ind => trivial
  | pred as n => exact fun _ => ⟨[], fun _ h => (nomatch h), inv_default _ x _⟩

/-- **Non-vacuity.** Any value allowed at a name extends to an admissible
    assignment of the whole context. -/
theorem mon_assign (x : α) {y : Nat} {a : RTy} (hy : G y = some a) {v : Dom α (erase a)} (hv : Mon 𝒜 g a v) :
    ∃ σ : Nat → TV α, RMod (Mon 𝒜 g) G σ ∧ σ y = some ⟨erase a, v⟩ := by
  have base : RMod (Mon 𝒜 g) G fun i => match G i with | some a => some ⟨erase a, dom_default x _⟩ | none => none :=
    fun i b e => ⟨dom_default x _, mon_default x b, by simp [e]⟩
  exact ⟨_, rmod_update hv base hy, by simp [tupdate]⟩

/-! ## 2. Matrices of order at most 1 are invariant -/

def Same (R : α → α → Prop) : (a : RTy) → Dom α (erase a) → Dom α (erase a) → Prop
  | .ind, x, y => R x y
  | .pred as _, v, w => v = w ∧ Inv R (eraseA as) v
theorem same_near {R : α → α → Prop} : ∀ {a : RTy} {x y : Dom α (erase a)}, Same R a x y → Near R (erase a) x y
  | .ind, _, _, h => h
  | .pred .nil _, _, _, _ => trivial
  | .pred (.cons _ _) _, _, _, _ => trivial

/-- One finite list serves all names below a bound. -/
theorem cover (hg : ∀ as n, n ≤ 1 → g as n) {σ : Nat → TV α} (m : RMod (Mon 𝒜 g) G σ) :
    ∀ N, ∃ L, (∀ A ∈ L, 𝒜 A) ∧ ∀ i < N, ∀ a, G i = some a → order a ≤ 1 →
      ∃ v, σ i = some ⟨erase a, v⟩ ∧ Same (Cell L) a v v
  | 0 => ⟨[], fun _ h => (nomatch h), fun i h => absurd h (Nat.not_lt_zero i)⟩
  | N+1 => by
    obtain ⟨L, hL, k⟩ := cover hg m N
    have grow : ∀ M, (∀ A ∈ M, 𝒜 A) → (∀ a, G N = some a → order a ≤ 1 → ∃ v, σ N = some ⟨erase a, v⟩ ∧ Same (Cell M) a v v) →
        ∃ L, (∀ A ∈ L, 𝒜 A) ∧ ∀ i < N+1, ∀ a, G i = some a → order a ≤ 1 → ∃ v, σ i = some ⟨erase a, v⟩ ∧ Same (Cell L) a v v := by
      intro M hM new
      have lift : ∀ {R : α → α → Prop}, (∀ x y, Cell (L ++ M) x y → R x y) → ∀ a (v : Dom α (erase a)), Same R a v v → Same (Cell (L ++ M)) a v v := by
        intro R h a v s
        cases a with
        | ind => exact near_refl _ .ind v
        | pred as n => exact ⟨rfl, inv_mono h _ _ s.2⟩
      refine ⟨L ++ M, fun A h => (List.mem_append.mp h).elim (hL A) (hM A), fun i hi a e o => ?_⟩
      by_cases c : i = N
      · subst c; obtain ⟨v, h1, h2⟩ := new a e o; exact ⟨v, h1, lift cell_right a v h2⟩
      · obtain ⟨v, h1, h2⟩ := k i (by omega) a e o; exact ⟨v, h1, lift cell_left a v h2⟩
    cases e : G N with
    | none => exact grow [] (fun _ h => (nomatch h)) (fun a h => by rw [e] at h; cases h)
    | some a =>
      obtain ⟨v, s, hv⟩ := m N a e
      by_cases o : order a ≤ 1
      · cases a with
        | ind => exact grow [] (fun _ h => (nomatch h)) fun b h _ => by rw [e] at h; cases h; exact ⟨v, hv, near_refl _ .ind v⟩
        | pred as n =>
          obtain ⟨M, hM, i⟩ := s (hg as n o)
          exact grow M hM fun b h _ => by rw [e] at h; cases h; exact ⟨v, hv, rfl, i⟩
      · exact grow [] (fun _ h => (nomatch h)) fun b h k => by rw [e] at h; cases h; exact absurd k o

def Close (R : α → α → Prop) (B : RCtx) (ρ ρ' : Nat → TV α) : Prop := ∀ i a, B i = some a → order a ≤ 1 →
  ∃ v w, ρ i = some ⟨erase a, v⟩ ∧ ρ' i = some ⟨erase a, w⟩ ∧ Same R a v w

theorem inv_term {B : RCtx} {σ ρ ρ' : Nat → TV α} {L : List (α → Prop)} {N : Nat}
    (c : ∀ i < N, ∀ a, G i = some a → order a ≤ 1 → ∃ v, σ i = some ⟨erase a, v⟩ ∧ Same (Cell L) a v v)
    (r : Close (Cell L) B ρ ρ') {t : T} {a : RTy} (h : RHas G B t a) (n : topT t ≤ N) (o : ordT G B t ≤ 1) :
    ∃ v w, tev σ t ρ = some ⟨erase a, v⟩ ∧ tev σ t ρ' = some ⟨erase a, w⟩ ∧ Same (Cell L) a v w := by
  induction h with
  | @var y a e =>
    obtain ⟨v, hv, s⟩ := c y (by simp [topT] at n; omega) a e (by simpa [ordT, look, e] using o)
    exact ⟨v, v, hv, hv, s⟩
  | @idx i a e => exact r i a e (by simpa [ordT, look, e] using o)
  | @ap f u a s l hf hu ih jh =>
    obtain ⟨v, w, h1, h2, e, i⟩ := ih (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o)
    obtain ⟨x, y, k1, k2, j⟩ := jh (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o)
    subst e
    refine ⟨(v : Dom α (erase a) → Dom α (eraseA s)) x, (v : Dom α (erase a) → Dom α (eraseA s)) y, ?_, ?_,
      i.1 x y (same_near j), i.2 x⟩
    · show tapp (tev σ f ρ) (tev σ u ρ) = _
      rw [h1, k1]; exact tapp_same (a := erase a) (b := eraseA s) v x
    · show tapp (tev σ f ρ') (tev σ u ρ') = _
      rw [h2, k2]; exact tapp_same (a := erase a) (b := eraseA s) v y

theorem inv_form {S : RPart α} {σ : Nat → TV α} {L : List (α → Prop)} {N : Nat}
    (c : ∀ i < N, ∀ a, G i = some a → order a ≤ 1 → ∃ v, σ i = some ⟨erase a, v⟩ ∧ Same (Cell L) a v v) (p : RF) :
    ∀ {B : RCtx} {ρ ρ' : Nat → TV α}, WFC B → Close (Cell L) B ρ ρ' → RTyped G B p → top p ≤ N → ordF G B p ≤ 1 →
      (sat S σ p ρ ↔ sat S σ p ρ') := by
  induction p with
  | atom t =>
    rintro B ρ ρ' hB r ⟨l, h⟩ n o
    obtain ⟨v, w, h1, h2, e, _⟩ := inv_term c r h n o
    show taccepts (tev σ t ρ) ↔ taccepts (tev σ t ρ')
    rw [h1, h2, e]
  | neg _ ih => exact fun hB r h n o => not_congr (ih hB r h n o)
  | disj _ _ ih jh =>
    exact fun hB r h n o => or_congr (ih hB r h.1 (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o))
      (jh hB r h.2 (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o))
  | bind q a p ih =>
    intro B ρ ρ' hB r h n o
    have o1 : order a + 1 ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) o
    have e : a = .ind := order_zero h.1 (by omega)
    subst e
    have step : ∀ v : Dom α .ind, (sat S σ p (tcons (some ⟨.ind, v⟩) ρ) ↔ sat S σ p (tcons (some ⟨.ind, v⟩) ρ')) :=
      fun v => ih (wfc_push hB h.1) (fun i b e k => by
        cases i with
        | zero => cases e; exact ⟨v, v, rfl, rfl, near_refl _ .ind v⟩
        | succ j => exact r j b e k) h.2 n (Nat.le_trans (Nat.le_max_right _ _) o)
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (step v)
    | exist => exact exists_congr fun v => and_congr .rfl (step v)

/-! ## 3. Restricted comprehension holds in every such model -/

theorem val_app2 {a b : RTy} (f : Dom α (erase a) → Dom α (erase b) → Prop) (x : Dom α (erase a)) (y : Dom α (erase b)) :
    taccepts (tapp (tapp (some ⟨.arr (erase a) (.arr (erase b) .prop), f⟩) (some ⟨erase a, x⟩)) (some ⟨erase b, y⟩)) ↔ f x y := by
  rw [tapp_same (a := erase a) (b := .arr (erase b) .prop) f x]
  exact iff_of_eq (congrArg taccepts (tapp_same (a := erase b) (b := .prop) (f x) y))

variable {S : RPart α}

theorem comp2_sat {a b : RTy} {n : Nat} {p : RF} (σ ρ : Nat → TV α) :
    sat S σ (comp2 a b n p) ρ ↔ ∃ f : Dom α (erase a) → Dom α (erase b) → Prop, S (two a b n) f ∧
      ∀ x, S a x → ∀ y, S b y → (sat S σ p (tcons (some ⟨erase b, y⟩) (tcons (some ⟨erase a, x⟩) ρ)) ↔ f x y) := by
  refine exists_congr fun f => and_congr .rfl (forall_congr' fun x => imp_congr .rfl (forall_congr' fun y => imp_congr .rfl ?_))
  refine (iff_sat σ _ _ _).trans (iff_congr (sat_apply p (TRep.under (TRep.under ⟨fun _ => rfl, fun _ => rfl⟩ _) _)) ?_)
  exact val_app2 f x y

theorem red2_sat {a b : RTy} {y n : Nat} {σ : Nat → TV α} {φ : Dom α (erase a) → Dom α (erase b) → Prop}
    (e : σ y = some ⟨erase (two a b n), φ⟩) (ρ : Nat → TV α) :
    sat S σ (pm1211 a b y) ρ ↔ ∃ f : Dom α (erase a) → Dom α (erase b) → Prop,
      S (two a b (max (order a) (order b) + 1)) f ∧ ∀ x, S a x → ∀ z, S b z → (φ x z ↔ f x z) := by
  refine exists_congr fun f => and_congr .rfl (forall_congr' fun x => imp_congr .rfl (forall_congr' fun z => imp_congr .rfl ?_))
  refine (iff_sat σ _ _ _).trans (iff_congr ?_ (val_app2 f x z))
  show taccepts (tapp (tapp (σ y) _) _) ↔ _
  rw [e]; exact val_app2 φ x z

theorem mon_comp (hg : ∀ as n, n ≤ 1 → g as n) (h1 : ∀ a n, g (.cons a .nil) n → n ≤ 1) :
    ∀ u, Comp G u → Holds (Mon 𝒜 g) G u := by
  intro u hu σ m ρ
  cases hu with | @mk a n p h =>
  refine (comp_sat σ ρ).mpr ⟨fun x => sat _ σ p (tcons (some ⟨_, x⟩) ρ), fun hn => ?_, fun _ _ => .rfl⟩
  replace hn := h1 a n hn
  have lt := argument_below a .nil n h.wf
  have e : a = .ind := order_zero h.wf.1.1 (by omega)
  subst e
  obtain ⟨L, hL, c⟩ := cover hg m (top p)
  refine ⟨L, hL, fun x y r => propext (inv_form c p (wfc_push (a := .ind) wfc_nil trivial) (fun i b e _ => ?_) h.ty
    (Nat.le_refl _) (Nat.le_trans h.ord hn)), fun _ => trivial⟩
  cases i with
  | zero => cases e; exact ⟨x, y, rfl, rfl, r⟩
  | succ j => cases e

theorem mon_comp2 (hg : ∀ as n, n ≤ 1 → g as n) (h2 : ∀ a b n, g (.cons a (.cons b .nil)) n → n ≤ 1) :
    ∀ u, Comp2 G u → Holds (Mon 𝒜 g) G u := by
  intro u hu σ m ρ
  cases hu with | @mk a b n p h =>
  refine (comp2_sat σ ρ).mpr ⟨fun x y => sat _ σ p (tcons (some ⟨_, y⟩) (tcons (some ⟨_, x⟩) ρ)), fun hn => ?_, fun _ _ _ _ => .rfl⟩
  replace hn := h2 a b n hn
  have lt : max (order a) (max (order b) 0) < n := h.wf.2
  have e : a = .ind := order_zero h.wf.1.1 (by omega)
  have e' : b = .ind := order_zero h.wf.1.2.1 (by omega)
  subst e; subst e'
  obtain ⟨L, hL, c⟩ := cover hg m (top p)
  have key : ∀ x x' y y' : α, Cell L x x' → Cell L y y' →
      (sat (Mon 𝒜 g) σ p (tcons (some ⟨.ind, y⟩) (tcons (some ⟨.ind, x⟩) ρ)) ↔
        sat (Mon 𝒜 g) σ p (tcons (some ⟨.ind, y'⟩) (tcons (some ⟨.ind, x'⟩) ρ))) := fun x x' y y' r s =>
    inv_form c p (wfc_push (a := .ind) (wfc_push (a := .ind) wfc_nil trivial) trivial) (fun i b e _ => by
      match i, e with
      | 0, e => cases e; exact ⟨y, y', rfl, rfl, s⟩
      | 1, e => cases e; exact ⟨x, x', rfl, rfl, r⟩) h.ty (Nat.le_refl _) (Nat.le_trans h.ord hn)
  exact ⟨L, hL, fun x x' r => funext fun y => propext (key x x' y y r (near_refl L .ind y)),
    fun x => ⟨fun y y' s => propext (key x x y y' (near_refl L .ind x) s), fun _ => trivial⟩⟩

/-- **Theory A holds in every partition model.** -/
theorem mon_base : ∀ u, BC G u → Holds (Mon 𝒜 low) G u := fun u h =>
  h.elim (mon_comp (fun _ _ => id) (fun _ _ => id) u) (mon_comp2 (fun _ _ => id) (fun _ _ _ => id) u)

/-! ## 4. The two-individual model, in any context -/

def noSets : (Bool → Prop) → Prop := fun _ => False
abbrev K' : RPart Bool := Mon noSets low

theorem k_const {g} {f : Bool → Prop} (h : Mon noSets g (one .ind 1) f) (hg : g (.cons .ind .nil) 1) : f true = f false := by
  obtain ⟨L, hL, i⟩ := h hg
  exact i.1 true false fun A a => (hL A a).elim

/-- **Comprehension for one and two arguments does not give ∗12·1**, in any
    context and at every source order from 2 on. The earlier `comp_not_red` had
    one context, whose other names were all individuals, and unary comprehension. -/
theorem A_not_unary {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) : ¬ RTrace G (ThA G) (pm121 .ind y) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := noSets) (g := low) true hy (v := fun b : Bool => b = true) fun k => absurd k (by show ¬ n ≤ 1; omega)
  have h := r_sound (S := K') (fun u h => mon_base u (thA_iff.mp h)) d σ m (fun _ => none)
  obtain ⟨φ, _, e', f, hf, k⟩ := (red_sat m hy _).mp h
  rw [e] at e'
  have eφ := eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  subst eφ
  have a : f true := (k true trivial).mp rfl
  rw [k_const hf (Nat.le_refl 1)] at a
  cases (k false trivial).mpr a

/-- The same for ∗12·11. -/
theorem A_not_binary {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) : ¬ RTrace G (ThA G) (pm1211 .ind .ind y) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := noSets) (g := low) true hy (v := fun a _ : Bool => a = true) fun k => absurd k (by show ¬ n ≤ 1; omega)
  have h := r_sound (S := K') (fun u h => mon_base u (thA_iff.mp h)) d σ m (fun _ => none)
  obtain ⟨f, hf, k⟩ := (red2_sat e _).mp h
  obtain ⟨L, hL, i⟩ := hf (Nat.le_refl 1)
  have c : f true = f false := i.1 true false fun A a => (hL A a).elim
  have a : f true true := (k true trivial true trivial).mp rfl
  rw [c] at a
  cases (k false trivial true trivial).mpr a

/-! ## 5. Unary comprehension with ∗12·11 does not give ∗12·1

Functions of two individuals are invariant at every level, so ∗12·11 holds; but
then comprehension for two arguments fails, and it is what §7 of `Reducibility`
uses. -/

def lowOrPair : Args → Nat → Prop := fun as n => n ≤ 1 ∨ as = .cons .ind (.cons .ind .nil)

theorem pair_red2 (hG : WFC G) : ∀ u, Red2 G u → Holds (Mon noSets lowOrPair) G u := by
  rintro _ ⟨hy⟩ σ m ρ
  rename_i a b y n
  obtain ⟨φ, h, e⟩ := m _ _ hy
  refine (red2_sat e ρ).mpr ⟨φ, fun k => ?_, fun _ _ _ _ => .rfl⟩
  have w := hG _ _ hy
  rcases k with k | k
  · have ea : a = .ind := order_zero w.1.1 (by omega)
    have eb : b = .ind := order_zero w.1.2.1 (by omega)
    subst ea; subst eb; exact h (.inr rfl)
  · exact h (.inr k)

theorem binary_needs_comp2 {y n : Nat} (hG : WFC G) (hy : G y = some (one .ind n)) (hn : 2 ≤ n) :
    ¬ RTrace G (Or' (Comp G) (Red2 G)) (pm121 .ind y) := fun d => by
  have no : ¬ lowOrPair (.cons .ind .nil) n := fun h => h.elim (by omega) fun h => by cases h
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := noSets) (g := lowOrPair) true hy (v := fun b : Bool => b = true) fun k => absurd k no
  have h := r_sound (S := Mon noSets lowOrPair) (fun u h => h.elim
    (mon_comp (fun _ _ => .inl) (fun a n h => h.elim id fun h => by cases h) u) (pair_red2 hG u)) d σ m (fun _ => none)
  obtain ⟨φ, _, e', f, hf, k⟩ := (red_sat m hy _).mp h
  rw [e] at e'
  have eφ := eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  subst eφ
  have a : f true := (k true trivial).mp rfl
  rw [k_const hf (.inl (Nat.le_refl 1))] at a
  cases (k false trivial).mpr a

/-! ## 6. ∗12·1 does not give ∗12·11

Infinitely many individuals; every set of individuals has level 1, but a relation
of level 1 is a finite union of rectangles. Identity is not one. -/

def allSets : (Nat → Prop) → Prop := fun _ => True
abbrev Rect : RPart Nat := Mon allSets low

theorem rect_red (hG : WFC G) : ∀ u, Red G u → Holds Rect G u := by
  rintro _ ⟨hy⟩ σ m ρ
  rename_i a y n
  obtain ⟨φ, h, e⟩ := m _ _ hy
  refine (red_sat m hy ρ).mpr ⟨φ, h, e, φ, fun k => ?_, fun _ _ => .rfl⟩
  have ea : a = .ind := order_zero (hG _ _ hy).1.1 (by have : order a + 1 ≤ 1 := k; omega)
  subst ea
  exact ⟨[φ], fun _ _ => trivial, fun x y r => propext (r φ (.head _)), fun _ => trivial⟩

/-- Finitely many sets do not separate the natural numbers. -/
theorem pigeon : ∀ (L : List (Nat → Prop)) (P : Nat → Prop), (∀ N, ∃ n, N ≤ n ∧ P n) →
    ∃ P' : Nat → Prop, (∀ n, P' n → P n) ∧ (∀ N, ∃ n, N ≤ n ∧ P' n) ∧ ∀ A ∈ L, ∀ x y, P' x → P' y → (A x ↔ A y)
  | [], P, h => ⟨P, fun _ => id, h, fun _ h => (nomatch h)⟩
  | A :: L, P, h => by
    by_cases c : ∀ N, ∃ n, N ≤ n ∧ P n ∧ A n
    · obtain ⟨Q, h1, h2, h3⟩ := pigeon L (fun n => P n ∧ A n) c
      refine ⟨Q, fun n q => (h1 n q).1, h2, fun B hB x y hx hy => ?_⟩
      rcases List.mem_cons.mp hB with e | e
      · subst e; exact ⟨fun _ => (h1 y hy).2, fun _ => (h1 x hx).2⟩
      · exact h3 B e x y hx hy
    · obtain ⟨M, hM⟩ := Classical.not_forall.mp c
      obtain ⟨Q, h1, h2, h3⟩ := pigeon L (fun n => P n ∧ ¬ A n) fun N => by
        obtain ⟨n, hn, p⟩ := h (max N M)
        exact ⟨n, by omega, p, fun a => hM ⟨n, by omega, p, a⟩⟩
      refine ⟨Q, fun n q => (h1 n q).1, h2, fun B hB x y hx hy => ?_⟩
      rcases List.mem_cons.mp hB with e | e
      · subst e; exact ⟨fun a => absurd a (h1 x hx).2, fun a => absurd a (h1 y hy).2⟩
      · exact h3 B e x y hx hy
theorem two_in_a_cell (L : List (Nat → Prop)) : ∃ x y, x ≠ y ∧ Cell L x y := by
  obtain ⟨Q, _, h, k⟩ := pigeon L (fun _ => True) fun N => ⟨N, Nat.le_refl _, trivial⟩
  obtain ⟨x, _, hx⟩ := h 0
  obtain ⟨y, hy, hy'⟩ := h (x+1)
  exact ⟨x, y, by omega, fun A a => k A a x y hx hy'⟩

/-- **∗12·1 does not give ∗12·11**, even with comprehension for one and two
    arguments, in any well-formed context and at every source order from 2 on. -/
theorem B_not_binary {y n : Nat} (hG : WFC G) (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    ¬ RTrace G (ThB G) (pm1211 .ind .ind y) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := allSets) (g := low) (0 : Nat) hy (v := fun a b : Nat => a = b) fun k => absurd k (by show ¬ n ≤ 1; omega)
  have h := r_sound (S := Rect) (fun u h => by
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact mon_base u h
    · exact rect_red hG u h
    · cases h) d σ m (fun _ => none)
  obtain ⟨f, hf, k⟩ := (red2_sat e _).mp h
  obtain ⟨L, _, i⟩ := hf (Nat.le_refl 1)
  obtain ⟨x, z, ne, c⟩ := two_in_a_cell L
  have a : f x x := (k x trivial x trivial).mp rfl
  have s : f x = f z := i.1 x z c
  rw [s] at a
  exact ne ((k z trivial x trivial).mpr a).symm

/-! ## 7. Ramsey's world

Individuals 0, 1, 2, …; a function of level 1 depends on finitely many of the
predicates "is 1", "is 2", …. Any two individuals differ in some predicate, yet
no predicate belongs to 0 alone. F. P. Ramsey, "The Foundations of Mathematics"
(1925), as quoted in R. Wahl, *Russell* 31 (2011), p. 58. -/

def points : (Nat → Prop) → Prop := fun A => ∃ n, A = fun x => x = n + 1
abbrev Ram : RPart Nat := Mon points low

theorem points_miss : ∀ L : List (Nat → Prop), (∀ A ∈ L, points A) → ∃ N, ∀ m, N ≤ m → Cell L 0 (m+1)
  | [], _ => ⟨0, fun _ _ _ h => (nomatch h)⟩
  | A :: L, h => by
    obtain ⟨N, k⟩ := points_miss L fun B b => h B (.tail _ b)
    obtain ⟨n, e⟩ := h A (.head _)
    refine ⟨max N (n+1), fun m hm B hB => ?_⟩
    rcases List.mem_cons.mp hB with c | c
    · subst c; subst e; constructor <;> intro (h : _ = _) <;> omega
    · exact k m (by omega) B c

theorem ram_point (n : Nat) : Ram (one .ind 1) (fun x : Nat => x = n + 1) := fun _ =>
  ⟨[fun x => x = n + 1], fun A h => by simp only [List.mem_singleton] at h; exact ⟨n, h⟩,
    fun x y r => propext (r _ (.head _)), fun _ => trivial⟩
theorem ram_copoint (n : Nat) : Ram (one .ind 1) (fun x : Nat => ¬ x = n + 1) := fun _ =>
  ⟨[fun x => x = n + 1], fun A h => by simp only [List.mem_singleton] at h; exact ⟨n, h⟩,
    fun x y r => propext (not_congr (r _ (.head _))), fun _ => trivial⟩

/-- φ!x .⊃_φ. φ!a, PM's example of a second-order function of x (p. 171). -/
abbrev allPred (a : Nat) : RF := .all (one .ind 1) (.imp (.atom (app (bound 0) (bound 1))) (.atom (app (bound 0) (free a))))
theorem allPred_ok {a : Nat} (ha : G a = some .ind) : RTyped G (rpush .ind rnil) (allPred a) :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨1, .ap (.idx rfl) (.idx rfl)⟩, ⟨1, .ap (.idx rfl) (.var ha)⟩⟩
theorem allPred_order {a : Nat} (ha : G a = some .ind) : ordF G (rpush .ind rnil) (allPred a) = 2 := by
  simp [ordF, ordT, look, rpush, ha, order]

/-- **Reducibility can fail at a matrix of order 2 with no function variable.**
    This answers question 6 of CC-025; the model must be infinite here because it
    also separates all individuals (§8). -/
theorem order_two_not_reduced {a : Nat} (ha : G a = some .ind) : ¬ RTrace G (ThA G) (comp .ind 1 (allPred a)) := fun d => by
  obtain ⟨σ, m, e⟩ := mon_assign (𝒜 := points) (g := low) (0 : Nat) ha (v := (0 : Nat)) trivial
  have h := r_sound (S := Ram) (fun u h => mon_base u (thA_iff.mp h)) d σ m (fun _ => none)
  obtain ⟨f, hf, k⟩ := (comp_sat σ _).mp h
  obtain ⟨L, hL, i⟩ := hf (Nat.le_refl 1)
  obtain ⟨N, c⟩ := points_miss L hL
  let f' : Nat → Prop := f
  have at0 : f' 0 := (k (0 : Nat) trivial).mp fun φ _ => by
    refine (Classical.em _).symm.imp_right fun q => ?_
    show taccepts (tapp _ (σ a)); rw [e]; exact q
  have s : f' 0 = f' (N+1) := i.1 (0 : Nat) (N+1 : Nat) (c N (Nat.le_refl N))
  rw [s] at at0
  rcases (k (N+1 : Nat) trivial).mpr at0 (fun x : Nat => x = N + 1) (ram_point N) with q | q
  · exact q (show N + 1 = N + 1 from rfl)
  · have q : taccepts (tapp _ (σ a)) := q
    rw [e] at q
    exact absurd (show 0 = N + 1 from q) (by omega)
/-- At its own order it is represented. -/
theorem order_two_represented {a : Nat} (ha : G a = some .ind) : RTrace G (ThA G) (comp .ind 2 (allPred a)) :=
  .ax (.inl (.inl (.mk ⟨⟨⟨trivial, trivial⟩, by decide⟩, allPred_ok ha, by rw [allPred_order ha]; omega⟩)))

/-- In Ramsey's world individuals with the same predicates are equal. -/
theorem ram_separates {x y : Nat} (h : ∀ f : Nat → Prop, Ram (one .ind 1) f → f x → f y) : x = y := by
  cases x with
  | succ n => exact (h _ (ram_point n) rfl).symm
  | zero =>
    cases y with
    | zero => rfl
    | succ n => exact absurd rfl (h _ (ram_copoint n) (by omega))

/-! ## 8. When reducibility is automatic -/

/-- A family of sets that separates the members of a finite list, and is closed
    under ∼ and ∨, contains every set of members of the list. -/
theorem finite_separated {F : (α → Prop) → Prop} (l : List α) (all : ∀ x, x ∈ l) (n : ∀ A, F A → F fun x => ¬ A x)
    (d : ∀ A B, F A → F B → F fun x => A x ∨ B x) (z : F fun _ => False)
    (sep : ∀ x y, x ≠ y → ∃ A, F A ∧ A x ∧ ¬ A y) (P : α → Prop) : F P := by
  have c : ∀ A B, F A → F B → F fun x => A x ∧ B x := fun A B a b => by
    have := n _ (d _ _ (n _ a) (n _ b))
    have e : (fun x => ¬ (¬ A x ∨ ¬ B x)) = fun x => A x ∧ B x := funext fun x => propext (by
      by_cases h : A x <;> by_cases k : B x <;> simp [h, k])
    rwa [e] at this
  have single : ∀ x, ∀ l : List α, ∃ A, F A ∧ A x ∧ ∀ y ∈ l, y ≠ x → ¬ A y := by
    intro x l
    induction l with
    | nil => exact ⟨_, n _ z, id, fun _ h => (nomatch h)⟩
    | cons y l ih =>
      obtain ⟨A, a, ax, k⟩ := ih
      by_cases e : y = x
      · exact ⟨A, a, ax, fun w hw nw => (List.mem_cons.mp hw).elim (fun h => absurd (h.trans e) nw) fun h => k w h nw⟩
      · obtain ⟨B, b, bx, by'⟩ := sep x y (Ne.symm e)
        refine ⟨_, c A B a b, ⟨ax, bx⟩, fun w hw nw h => ?_⟩
        rcases List.mem_cons.mp hw with q | q
        · subst q; exact by' h.2
        · exact k w q nw h.1
  have point : ∀ x, F fun y => y = x := fun x => by
    obtain ⟨A, a, ax, k⟩ := single x l
    have e : A = fun y => y = x := funext fun y => propext ⟨fun h => Classical.byContradiction fun q => k y (all y) q h, fun h => h ▸ ax⟩
    exact e ▸ a
  have : ∀ l : List α, F fun x => x ∈ l ∧ P x := by
    intro l
    induction l with
    | nil => have e : (fun x : α => x ∈ ([] : List α) ∧ P x) = fun _ => False := funext fun x => by simp
             rw [e]; exact z
    | cons y l ih =>
      by_cases hy : P y
      · have e : (fun x => x ∈ y :: l ∧ P x) = fun x => x = y ∨ (x ∈ l ∧ P x) := funext fun x => propext (by
          simp only [List.mem_cons]; constructor
          · rintro ⟨h | h, p⟩
            · exact .inl h
            · exact .inr ⟨h, p⟩
          · rintro (h | h)
            · exact ⟨.inl h, h ▸ hy⟩
            · exact ⟨.inr h.1, h.2⟩)
        rw [e]; exact d _ _ (point y) ih
      · have e : (fun x => x ∈ y :: l ∧ P x) = fun x => x ∈ l ∧ P x := funext fun x => propext (by
          simp only [List.mem_cons]; constructor
          · rintro ⟨h | h, p⟩
            · exact absurd (h ▸ p) hy
            · exact ⟨h, p⟩
          · exact fun h => ⟨.inr h.1, h.2⟩)
        rw [e]; exact ih
  have e : P = fun x => x ∈ l ∧ P x := funext fun x => propext ⟨fun h => ⟨all x, h⟩, And.right⟩
  rw [e]; exact this l

/-- **Finitely many individuals, separated by predicates of level 1.** Then the
    predicates of level 1 are all sets, so ∗12·1 holds for individuals in every
    such model of comprehension. -/
theorem finite_automatic {S : RPart α} (l : List α) (all : ∀ x, x ∈ l) (hc : ∀ u, Comp G u → Holds S G u)
    (si : ∀ x : α, S .ind x) {p q : Nat} (hp : G p = some (one .ind 1)) (hq : G q = some (one .ind 1)) (ne : p ≠ q)
    {σ : Nat → TV α} (m : RMod S G σ)
    (sep : ∀ x y : α, x ≠ y → ∃ f : α → Prop, S (one .ind 1) f ∧ f x ∧ ¬ f y) (P : α → Prop) : S (one .ind 1) P := by
  have wf : WF (one .ind 1) := ⟨⟨trivial, trivial⟩, by decide⟩
  have use : ∀ (A B : α → Prop) (u : RF), S (one .ind 1) A → S (one .ind 1) B → RTyped G (rpush .ind rnil) u →
      ordF G (rpush .ind rnil) u ≤ 1 → S (one .ind 1) fun x => sat S (tupdate (tupdate σ p (some ⟨.arr .ind .prop, A⟩)) q
        (some ⟨.arr .ind .prop, B⟩)) u (tcons (some ⟨.ind, x⟩) fun _ => none) := fun A B u a b t o => by
    have m' := rmod_update (y := q) (a := one .ind 1) (v := B) b (rmod_update (y := p) (a := one .ind 1) (v := A) a m hp) hq
    obtain ⟨f, hf, k⟩ := (comp_sat _ _).mp (hc _ (.mk ⟨wf, t, o⟩) _ m' fun _ => none)
    have e : f = _ := funext fun x => propext (k x (si x)).symm
    exact e ▸ hf
  have tp : RTyped G (rpush .ind rnil) (.atom (app (free p) (bound 0))) := ⟨1, .ap (.var hp) (.idx rfl)⟩
  have tq : RTyped G (rpush .ind rnil) (.atom (app (free q) (bound 0))) := ⟨1, .ap (.var hq) (.idx rfl)⟩
  have op : ordF G (rpush .ind rnil) (.atom (app (free p) (bound 0))) ≤ 1 := by simp [ordF, ordT, look, hp, rpush, order]
  have oq : ordF G (rpush .ind rnil) (.atom (app (free q) (bound 0))) ≤ 1 := by simp [ordF, ordT, look, hq, rpush, order]
  have vp : ∀ (A B : α → Prop) x, sat S (tupdate (tupdate σ p (some ⟨.arr .ind .prop, A⟩)) q (some ⟨.arr .ind .prop, B⟩))
      (.atom (app (free p) (bound 0))) (tcons (some ⟨.ind, x⟩) fun _ => none) ↔ A x := fun A B x => by
    show taccepts (tapp (tupdate _ q _ p) _) ↔ _
    simp only [tupdate, ne, ite_false, ite_true]; exact val_app (a := .ind) A x
  have vq : ∀ (A B : α → Prop) x, sat S (tupdate (tupdate σ p (some ⟨.arr .ind .prop, A⟩)) q (some ⟨.arr .ind .prop, B⟩))
      (.atom (app (free q) (bound 0))) (tcons (some ⟨.ind, x⟩) fun _ => none) ↔ B x := fun A B x => by
    show taccepts (tapp (tupdate _ q _ q) _) ↔ _
    simp only [tupdate, ite_true]; exact val_app (a := .ind) B x
  have fN : ∀ A : α → Prop, S (one .ind 1) A → S (one .ind 1) fun x => ¬ A x := fun A a => by
    have := use A A (.neg (.atom (app (free p) (bound 0)))) a a tp op
    have e : (fun x => sat S _ (.neg (.atom (app (free p) (bound 0)))) (tcons (some ⟨.ind, x⟩) fun _ => none)) = fun x => ¬ A x :=
      funext fun x => propext (not_congr (vp A A x))
    exact e ▸ this
  have fD : ∀ A B : α → Prop, S (one .ind 1) A → S (one .ind 1) B → S (one .ind 1) fun x => A x ∨ B x := fun A B a b => by
    have := use A B (.disj (.atom (app (free p) (bound 0))) (.atom (app (free q) (bound 0)))) a b ⟨tp, tq⟩ (Nat.max_le.mpr ⟨op, oq⟩)
    have e : (fun x => sat S _ (.disj (.atom (app (free p) (bound 0))) (.atom (app (free q) (bound 0)))) (tcons (some ⟨.ind, x⟩) fun _ => none)) =
        fun x => A x ∨ B x := funext fun x => propext (or_congr (vp A B x) (vq A B x))
    exact e ▸ this
  refine finite_separated (F := fun A => S (one .ind 1) A) l all fN fD ?_ sep P
  obtain ⟨A, a, _⟩ := m p _ hp
  have h := fN _ (fD A _ a (fN A a))
  have e : (fun x => ¬ ((A : α → Prop) x ∨ ¬ (A : α → Prop) x)) = fun _ => False := funext fun x =>
    propext ⟨fun k => k (Classical.em _), False.elim⟩
  exact e ▸ h

/-- With a single individual nothing needs to be separated: ∗12·1 is automatic. -/
theorem singleton_automatic {S : RPart Unit} (hc : ∀ u, Comp G u → Holds S G u) (si : S .ind ()) {p q : Nat}
    (hp : G p = some (one .ind 1)) (hq : G q = some (one .ind 1)) (ne : p ≠ q) {σ : Nat → TV Unit} (m : RMod S G σ)
    (P : Unit → Prop) : S (one .ind 1) P :=
  finite_automatic [()] (fun _ => .head _) hc (fun _ => si) hp hq ne m (fun _ _ h => absurd rfl h) P

/-! ## 9. Certificates: each theory has a model over every well-formed context -/

/-- Theories A to D all hold with full domains, and none proves ∼(p ⊃ p). -/
theorem full_theory {u b : Bool} : ∀ w, Theory G u b w → Holds (Full (α := α)) G w := by
  rintro w (h | ⟨_, h⟩ | ⟨_, h⟩)
  · rcases h with h | h
    · exact full_impred w (comp_sub h)
    · cases h with
      | mk h => exact fun σ _ ρ => (comp2_sat σ ρ).mpr ⟨fun x y => sat Full σ _ (tcons (some ⟨_, y⟩) (tcons (some ⟨_, x⟩) ρ)),
          trivial, fun _ _ _ _ => .rfl⟩
  · exact full_red w h
  · cases h with
    | mk hy => intro σ m ρ; obtain ⟨φ, _, e⟩ := m _ _ hy; exact (red2_sat e ρ).mpr ⟨φ, trivial, fun _ _ _ _ => .rfl⟩
theorem full_model (x : α) : ∃ σ : Nat → TV α, RMod Full G σ :=
  ⟨fun i => match G i with | some a => some ⟨erase a, dom_default x _⟩ | none => none,
    fun i a h => ⟨dom_default x _, trivial, by simp [h]⟩⟩
theorem theories_consistent (u b : Bool) (p : RF) : ¬ RTrace G (Theory G u b) (.neg (.imp p p)) := fun d => by
  obtain ⟨σ, m⟩ := full_model (G := G) true
  exact r_sound full_theory d σ m (fun _ => none) (Classical.em _).symm

end M3

#print axioms M3.near_mono
#print axioms M3.inv_mono
#print axioms M3.inv_default
#print axioms M3.cell_left
#print axioms M3.cell_right
#print axioms M3.near_refl
#print axioms M3.mon_default
#print axioms M3.mon_assign
#print axioms M3.same_near
#print axioms M3.cover
#print axioms M3.inv_term
#print axioms M3.inv_form
#print axioms M3.val_app2
#print axioms M3.comp2_sat
#print axioms M3.red2_sat
#print axioms M3.mon_comp
#print axioms M3.mon_comp2
#print axioms M3.mon_base
#print axioms M3.k_const
#print axioms M3.A_not_unary
#print axioms M3.A_not_binary
#print axioms M3.pair_red2
#print axioms M3.binary_needs_comp2
#print axioms M3.rect_red
#print axioms M3.pigeon
#print axioms M3.two_in_a_cell
#print axioms M3.B_not_binary
#print axioms M3.points_miss
#print axioms M3.ram_point
#print axioms M3.ram_copoint
#print axioms M3.allPred_ok
#print axioms M3.allPred_order
#print axioms M3.order_two_not_reduced
#print axioms M3.order_two_represented
#print axioms M3.ram_separates
#print axioms M3.finite_separated
#print axioms M3.finite_automatic
#print axioms M3.singleton_automatic
#print axioms M3.full_theory
#print axioms M3.full_model
#print axioms M3.theories_consistent
