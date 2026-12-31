import Research.M3.Frames
/-
CC-072, CC-075, CC-077 · What the restriction of apparent variables does to strict
comprehension.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

In the strict reading only a matrix has a predicative witness. But a matrix may
name a *non-predicative* function g, and g may be coextensive with an expression
that is no matrix. With an idle argument of the type of functions the result is

  (∃F)(φ, x) : F!(φ, x) .≡. (∃χ).ψ!(χ, x)          (`launder`)

with F, φ, χ, ψ predicative. If "there is a g" can be said, this follows from
strict comprehension (`laundering`). In the historical calculus it cannot be said,
and the formula is not derivable, even with ∗12·1 at the function letters of every
arity (`launder_not_historical`). So:

* `strict_not_conservative` strict comprehension with all apparent variables is
   *not* conservative over its predicative fragment;
* here PM's restriction to predicative apparent variables is a real one, against
  "no loss of generality" (p. 173), unless reducibility for expressions is assumed
  (`launder_expressions`) or predicativity is read by order (`launder_order`).

The model: a function is admitted if, along points s = (s₀, s₁, …) and arguments
that vary admissibly with s, its values depend only on which of finitely many
members of s and constants are equal. This validates every matrix, of any order
(`eq_matrix`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Equality patterns -/

def Agree (K : Nat) (s t : Nat → Nat) : Prop := ∀ j < K, s j = t j
def Pat (C : List Nat) (K : Nat) (s t : Nat → Nat) : Prop := (∀ i < K, ∀ j < K, (s i = s j ↔ t i = t j)) ∧ ∀ i < K, ∀ c ∈ C, (s i = c ↔ t i = c)
def Small (A : (Nat → Nat) → Prop) : Prop := ∃ C K, ∀ s t, Pat C K s t → (A s ↔ A t)

theorem pat_mono {C D : List Nat} {K L : Nat} (h : ∀ c ∈ C, c ∈ D) (l : K ≤ L) {s t : Nat → Nat} (p : Pat D L s t) : Pat C K s t :=
  ⟨fun i hi j hj => p.1 i (by omega) j (by omega), fun i hi c hc => p.2 i (by omega) c (h c hc)⟩
theorem pat_agree {C : List Nat} {K : Nat} {s t : Nat → Nat} (h : Agree K s t) : Pat C K s t :=
  ⟨fun i hi j hj => by rw [h i hi, h j hj], fun i hi c _ => by rw [h i hi]⟩
theorem small_neg {A : (Nat → Nat) → Prop} (h : Small A) : Small fun s => ¬ A s := by
  obtain ⟨C, K, h⟩ := h; exact ⟨C, K, fun s t p => not_congr (h s t p)⟩
theorem small_disj {A B : (Nat → Nat) → Prop} (h : Small A) (k : Small B) : Small fun s => A s ∨ B s := by
  obtain ⟨C, K, h⟩ := h; obtain ⟨D, L, k⟩ := k
  exact ⟨C ++ D, max K L, fun s t p => or_congr (h s t (pat_mono (fun c m => List.mem_append_left _ m) (by omega) p)) (k s t (pat_mono (fun c m => List.mem_append_right _ m) (by omega) p))⟩
theorem small_iff {A B : (Nat → Nat) → Prop} (h : Small A) (e : ∀ s, A s ↔ B s) : Small B := (funext fun s => propext (e s) : A = B) ▸ h
theorem small_conj {A B : (Nat → Nat) → Prop} (h : Small A) (k : Small B) : Small fun s => A s ∧ B s := by
  obtain ⟨C, K, h⟩ := h; obtain ⟨D, L, k⟩ := k
  exact ⟨C ++ D, max K L, fun s t p => and_congr (h s t (pat_mono (fun c m => List.mem_append_left _ m) (by omega) p)) (k s t (pat_mono (fun c m => List.mem_append_right _ m) (by omega) p))⟩
theorem small_const (p : Prop) : Small fun _ => p := ⟨[], 0, fun _ _ _ => .rfl⟩
theorem small_below {A : Nat → (Nat → Nat) → Prop} (h : ∀ c, Small (A c)) : ∀ N, Small fun s => ∃ c < N, A c s
  | 0 => small_iff (small_const False) fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | N+1 => small_iff (small_disj (small_below h N) (h N)) fun s => ⟨fun h => h.elim (fun ⟨c, l, a⟩ => ⟨c, by omega, a⟩) fun a => ⟨N, by omega, a⟩,
      fun ⟨c, l, a⟩ => (Nat.lt_succ_iff_lt_or_eq.mp l).elim (fun l => .inl ⟨c, l, a⟩) fun e => .inr (e ▸ a)⟩

/-! ## 2. The model -/

/-- A constant or a coordinate. -/
def Coord (e : (Nat → Nat) → Nat) : Prop := (∃ c, e = fun _ => c) ∨ ∃ i, e = fun s => s i
/-- v depends on finitely many coordinates. -/
def Dep {X : Type} (v : (Nat → Nat) → X) : Prop := ∃ K, ∀ s t, Agree K s t → v s = v t

mutual
/-- Admissible variation of an object of type a. -/
def Vary : (a : RTy) → ((Nat → Nat) → Dom Nat (erase a)) → Prop
  | .ind, e => Coord e
  | .pred as _, v => VaryA as v
def VaryA : (as : Args) → ((Nat → Nat) → Dom Nat (eraseA as)) → Prop
  | .nil, v => Small v
  | .cons a r, v => Dep v ∧ ∀ e, Vary a e → VaryA r fun s => (v s : Dom Nat (erase a) → Dom Nat (eraseA r)) (e s)
end
/-- The objects that are admissible when kept constant. -/
def EqM : RPart Nat := fun a v => Vary a fun _ => v

theorem dep_a {as : Args} {v : (Nat → Nat) → Dom Nat (eraseA as)} (h : VaryA as v) : Dep v := by
  cases as with
  | nil => obtain ⟨C, K, h⟩ : Small v := h; exact ⟨K, fun s t a => propext (h s t (pat_agree a))⟩
  | cons a r => exact h.1
theorem dep_vary {a : RTy} {v : (Nat → Nat) → Dom Nat (erase a)} (h : Vary a v) : Dep v := by
  cases a with
  | ind =>
    rcases (show Coord v from h) with ⟨c, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun _ _ _ => rfl⟩
    · exact ⟨i+1, fun s t a => a i (by omega)⟩
  | pred as n => exact dep_a h
theorem dep_const {X : Type} (x : X) : Dep fun _ => x := ⟨0, fun _ _ _ => rfl⟩
theorem vary_defaultA : ∀ as, VaryA as fun _ => dom_default 0 (eraseA as)
  | .nil => small_const _
  | .cons _ r => ⟨dep_const _, fun _ _ => vary_defaultA r⟩
theorem eq_default (a : RTy) : EqM a (dom_default 0 (erase a)) := by
  cases a with | ind => exact .inl ⟨_, rfl⟩ | pred as n => exact vary_defaultA as

/-! ## 3. Every matrix has a value -/

structure Moves (B : RCtx) (ρ : (Nat → Nat) → Nat → TV Nat) : Prop where
  dep : Dep ρ
  at' : ∀ j a, B j = some a → ∃ e, Vary a e ∧ ∀ s, ρ s j = some ⟨erase a, e s⟩
theorem moves_push {B : RCtx} {ρ : (Nat → Nat) → Nat → TV Nat} (h : Moves B ρ) {a : RTy} {e : (Nat → Nat) → Dom Nat (erase a)} (he : Vary a e) :
    Moves (rpush a B) fun s => tcons (some ⟨erase a, e s⟩) (ρ s) where
  dep := by
    obtain ⟨K, h⟩ := h.dep; obtain ⟨L, k⟩ := dep_vary he
    exact ⟨max K L, fun s t a => by show tcons _ _ = tcons _ _; rw [h s t fun j l => a j (by omega), k s t fun j l => a j (by omega)]⟩
  at' j b q := by
    cases j with
    | zero => cases q; exact ⟨e, he, fun _ => rfl⟩
    | succ j => exact h.at' j b q
theorem moves_term {σ : Nat → TV Nat} (m : RMod EqM G σ) {B : RCtx} {ρ : (Nat → Nat) → Nat → TV Nat} (r : Moves B ρ) {t : T} {a : RTy} (h : RHas G B t a) :
    ∃ e, Vary a e ∧ ∀ s, tev σ t (ρ s) = some ⟨erase a, e s⟩ := by
  induction h with
  | var e => obtain ⟨v, s, hv⟩ := m _ _ e; exact ⟨fun _ => v, s, fun _ => hv⟩
  | idx e => exact r.at' _ _ e
  | @ap f u a q l _ _ ih jh =>
    obtain ⟨v, h1, h2⟩ := ih; obtain ⟨e, h3, h4⟩ := jh
    refine ⟨fun s => (v s : Dom Nat (erase a) → Dom Nat (eraseA q)) (e s), (show VaryA (.cons a q) v from h1).2 e h3, fun s => ?_⟩
    show tapp (tev σ f (ρ s)) (tev σ u (ρ s)) = _
    rw [h2, h4]; exact tapp_same (a := erase a) (b := eraseA q) (v s) (e s)
theorem moves_form {σ : Nat → TV Nat} (m : RMod EqM G σ) {B : RCtx} {ρ : (Nat → Nat) → Nat → TV Nat} (r : Moves B ρ) {p : RF} (mp : Matrix p) (h : RTyped G B p) :
    Small fun s => sat EqM σ p (ρ s) := by
  induction p with
  | atom t =>
    obtain ⟨l, h⟩ := h
    obtain ⟨e, h1, h2⟩ := moves_term m r h
    exact small_iff (show Small e from h1) fun s => by show _ ↔ taccepts (tev σ t (ρ s)); rw [h2]; exact .rfl
  | neg _ ih => exact small_neg (ih mp h)
  | disj _ _ ih jh => exact small_disj (ih mp.1 h.1) (jh mp.2 h.2)
  | bind => exact mp.elim
theorem moves_cur {A : (Nat → TV Nat) → Prop} : ∀ (as : Args) {B : RCtx} {ρ : (Nat → Nat) → Nat → TV Nat},
    (∀ {ρ}, Moves (pushN as B) ρ → Small fun s => A (ρ s)) → Moves B ρ → VaryA as fun s => cur as A (ρ s)
  | .nil, _, _, h, r => h r
  | .cons a q, B, ρ, h, r => ⟨by obtain ⟨K, k⟩ := r.dep; exact ⟨K, fun s t e => congrArg (cur (.cons a q) A) (k s t e)⟩,
      fun e he => moves_cur q (B := rpush a B) (ρ := fun s => tcons (some ⟨erase a, e s⟩) (ρ s)) h (moves_push r he)⟩
/-- **Matrices of any order**, with names of any order and type. -/
theorem eq_matrix {as : Args} {n : Nat} {p : RF} (t : RTyped G (pushN as rnil) p) (mp : Matrix p) : Holds EqM G (compN as n p) := fun σ m ρ =>
  (compN_sat σ ρ).mpr ⟨_, moves_cur as (B := rnil) (ρ := fun _ => ρ) (fun r => moves_form m r mp t) ⟨dep_const _, fun _ _ e => by cases e⟩, agr_cur _ _ _⟩
theorem eq_letters : ∀ u, RedN G u → Holds EqM G u := by
  rintro u ⟨hy⟩ σ m ρ
  obtain ⟨φ, s, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, s, coF_refl _ _⟩

/-! ## 4. A function that the model admits and whose projection it does not -/

/-- An admissible variation of classes, read at one further point. -/
theorem class_vary {X : (Nat → Nat) → Nat → Prop} (h : Vary (one .ind 1) X) :
    ∃ C K, ∀ s t y z, Pat C K s t → (∀ j < K, (s j = y ↔ t j = z)) → (∀ c ∈ C, (y = c ↔ z = c)) → (X s y ↔ X t z) := by
  obtain ⟨⟨K, dep⟩, h⟩ : VaryA (.cons .ind .nil) X := h
  obtain ⟨C, L, h⟩ : Small fun s => X s (s K) := h (fun s => s K) (.inr ⟨K, rfl⟩)
  refine ⟨C, K, fun s t y z p e1 e2 => ?_⟩
  let S : Nat → Nat := fun j => if j < K then s j else y
  let T : Nat → Nat := fun j => if j < K then t j else z
  have hs : X s = X S := dep _ _ fun j l => by simp [S, l]
  have ht : X t = X T := dep _ _ fun j l => by simp [T, l]
  have a := h S T ⟨fun i _ j _ => by
      by_cases a : i < K <;> by_cases b : j < K <;> simp only [S, T, a, b, ite_true, ite_false]
      · exact p.1 i a j b
      · exact e1 i a
      · exact ⟨fun h => ((e1 j b).mp h.symm).symm, fun h => ((e1 j b).mpr h.symm).symm⟩,
    fun i _ c hc => by
      by_cases a : i < K <;> simp only [S, T, a, ite_true, ite_false]
      · exact p.2 i a c hc
      · exact e2 c hc⟩
  have es : S K = y := by simp [S]
  have et : T K = z := by simp [T]
  have a : X S (S K) ↔ X T (T K) := a
  rw [es, et] at a
  rw [hs, ht]; exact a

theorem fresh_list (L : List Nat) : ∃ N, ∀ x ∈ L, x < N := by
  induction L with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a L ih =>
    obtain ⟨N, h⟩ := ih
    exact ⟨max N (a+1), fun x m => by cases m with | head => omega | tail _ m => have := h x m; omega⟩
theorem fresh_below (s : Nat → Nat) : ∀ K, ∃ N, ∀ j < K, s j < N
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | K+1 => by
    obtain ⟨N, h⟩ := fresh_below s K
    exact ⟨max N (s K + 1), fun j l => by
      by_cases e : j = K
      · subst e; omega
      · have := h j (by omega); omega⟩
/-- A list of length N misses one of 0, …, N. -/
theorem misses_one (L : List Nat) : ∃ y ≤ L.length, y ∉ L := by
  have : ∀ (n : Nat) (L : List Nat), (∀ y < n, y ∈ L) → n ≤ L.length := by
    intro n; induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro L h
      have a := ih (L.erase n) fun y l => (List.mem_erase_of_ne (by omega)).mpr (h y (by omega))
      have b := List.length_erase_of_mem (h n (by omega))
      have c : 0 < L.length := List.length_pos_of_mem (h n (by omega))
      omega
  refine Classical.byContradiction fun k => ?_
  have := this (L.length + 1) L fun y l => Classical.byContradiction fun m => k ⟨y, by omega, m⟩
  omega

/-- ψ!(χ, x): x is even and χ = {0, …, x}. -/
def Psi (X : Nat → Prop) (x : Nat) : Prop := x % 2 = 0 ∧ ∀ y, X y ↔ y ≤ x

theorem psi_small (X : (Nat → Nat) → Nat → Prop) (e : (Nat → Nat) → Nat) (hX : Vary (one .ind 1) X) (he : Coord e) : Small fun s => Psi (X s) (e s) := by
  obtain ⟨C, K, key⟩ := class_vary hX
  -- X s = {0, …, c}, for one c
  have one' : ∀ c, Small fun s => ∀ y, (X s y ↔ y ≤ c) := fun c => by
    refine ⟨C ++ List.range (c+1), K, fun s t p => ?_⟩
    have half : ∀ s t, Pat (C ++ List.range (c+1)) K s t → (∀ y, (X s y ↔ y ≤ c)) → ∀ z, (X t z ↔ z ≤ c) := by
      intro s t p h z
      have pC : Pat C K s t := pat_mono (fun _ m => List.mem_append_left _ m) (Nat.le_refl _) p
      -- a y that stands to s as z stands to t
      obtain ⟨y, e1, e2⟩ : ∃ y, (∀ j < K, (s j = y ↔ t j = z)) ∧ ∀ d ∈ C ++ List.range (c+1), (y = d ↔ z = d) := by
        by_cases a : ∃ i < K, t i = z
        · obtain ⟨i, l, rfl⟩ := a
          exact ⟨s i, fun j m => p.1 j m i l, fun d hd => p.2 i l d hd⟩
        by_cases b : z ∈ C ++ List.range (c+1)
        · exact ⟨z, fun j m => p.2 j m z b, fun _ _ => .rfl⟩
        obtain ⟨N, hN⟩ := fresh_list (C ++ List.range (c+1))
        obtain ⟨N', hN'⟩ := fresh_below s K
        refine ⟨max N N', fun j m => ⟨fun q => ?_, fun q => absurd ⟨j, m, q⟩ a⟩, fun d hd => ⟨fun q => ?_, fun q => absurd (q ▸ hd) b⟩⟩
        · have := hN' j m; omega
        · have := hN d hd; omega
      refine (key s t y z pC e1 fun d hd => e2 d (List.mem_append_left _ hd)).symm.trans ((h y).trans ?_)
      have r : ∀ {u v : Nat}, (∀ d ∈ C ++ List.range (c+1), (u = d ↔ v = d)) → u ≤ c → v ≤ c := fun {u v} q l => by
        have := (q u (List.mem_append_right _ (List.mem_range.mpr (by omega)))).mp rfl; omega
      exact ⟨r e2, r fun d hd => (e2 d hd).symm⟩
    exact ⟨half s t p, half t s ⟨fun i a j b => (p.1 i a j b).symm, fun i a c b => (p.2 i a c b).symm⟩⟩
  -- X s = {0, …, x} only for small x
  have bound' : ∀ s x, (∀ y, (X s y ↔ y ≤ x)) → x < C.length + K := fun s x h => by
    refine Classical.byContradiction fun l => ?_
    obtain ⟨y, ly, ny⟩ := misses_one (C ++ (List.range K).map s)
    simp only [List.length_append, List.length_map, List.length_range] at ly
    obtain ⟨N, hN⟩ := fresh_list (C ++ (List.range K).map s)
    have nz : ∀ j < K, s j < N := fun j m => hN _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr m, rfl⟩))
    have := key s s y (max N (x+1)) (pat_agree fun _ _ => rfl)
      (fun j m => ⟨fun q => absurd (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr m, q⟩)) ny, fun q => by have := nz j m; omega⟩)
      (fun c m => ⟨fun q => absurd (List.mem_append_left _ (q ▸ m)) ny, fun q => by have := hN c (List.mem_append_left _ m); omega⟩)
    have := (h _).mp (this.mp ((h y).mpr (by omega)))
    omega
  have eqs : ∀ c, Small fun s => e s = c := fun c => by
    rcases he with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · exact small_const _
    · exact ⟨[c], i+1, fun s t p => p.2 i (by omega) c (.head _)⟩
  refine small_iff (small_below (fun c => small_conj (small_conj (eqs c) (small_const (c % 2 = 0))) (one' c)) (C.length + K)) fun s => ?_
  constructor
  · rintro ⟨c, _, ⟨a, b⟩, d⟩
    have a : e s = c := a
    subst a; exact ⟨b, d⟩
  · exact fun h => ⟨e s, bound' s (e s) h.2, ⟨rfl, h.1⟩, h.2⟩
theorem psi_admitted : EqM (two (one .ind 1) .ind 2) Psi := by
  refine ⟨dep_const _, fun X hX => ⟨?_, fun e he => psi_small X e hX he⟩⟩
  obtain ⟨K, k⟩ := dep_vary hX
  exact ⟨K, fun s t a => congrArg Psi (k s t a)⟩
theorem initial_small (x : Nat) (e : (Nat → Nat) → Nat) (he : Coord e) : Small fun s => e s ≤ x := by
  rcases he with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · exact small_const _
  · refine ⟨List.range (x+1), i+1, fun s t p => ?_⟩
    show s i ≤ x ↔ t i ≤ x
    exact ⟨fun l => by have := (p.2 i (by omega) (s i) (List.mem_range.mpr (by omega))).mp rfl; omega, fun l => by have := (p.2 i (by omega) (t i) (List.mem_range.mpr (by omega))).mpr rfl; omega⟩
/-- Finite classes are admitted. -/
theorem initial_admitted (x : Nat) : EqM (one .ind 1) fun y : Nat => y ≤ x := ⟨dep_const _, fun e he => initial_small x e he⟩
/-- The even numbers are not. -/
theorem even_refused : ¬ Small fun s => s 0 % 2 = 0 := by
  rintro ⟨C, K, h⟩
  obtain ⟨N, hN⟩ := fresh_list C
  have := (h (fun _ => 2*N) (fun _ => 2*N+1) ⟨fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ c m => show 2*N = c ↔ 2*N+1 = c by have := hN c m; omega⟩).mp (by show 2*N % 2 = 0; omega)
  have : (2*N+1) % 2 = 0 := this
  omega

/-! ## 5. The formula -/

abbrev as2 : Args := .cons (one .ind 1) (.cons .ind .nil)
/-- (∃χ).ψ!(χ, x), with x the inner and φ the outer (idle) argument. -/
abbrev proj (z : Nat) : RF := .ex (one .ind 1) (.atom (app (app (free z) (bound 0)) (bound 1)))
abbrev launder (z : Nat) : RF := compN as2 2 (proj z)

variable {z : Nat} (hz : G z = some (two (one .ind 1) .ind 2))
include hz

theorem proj_typed (B : RCtx) (h : B 0 = some .ind) : RTyped G B (proj z) :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, 2, .ap (.ap (.var hz) (.idx rfl)) (.idx h)⟩
theorem proj_order (B : RCtx) (h : B 0 = some .ind) : ordF G B (proj z) ≤ 2 := by
  show max (1+1) (max (max (look G z) _) _) ≤ 2
  simp [ordT, look, hz, rpush, order, h]
/-- In the order reading it is an instance of comprehension. -/
theorem launder_order : HComp G (launder z) :=
  .mk (as := as2) ⟨⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial, trivial⟩, by decide⟩, proj_typed hz _ rfl, proj_order hz _ rfl⟩ ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial, trivial⟩ ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩
/-- With ∗12·11 for expressions likewise. -/
theorem launder_expressions : ERed G 2 (launder z) := by
  have h := launder_order hz
  exact .mk (as := as2) rfl ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial, trivial⟩ (proj_typed hz _ rfl) ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩

/-- **Not derivable in the historical calculus with strict comprehension**, even
    with reducibility at the function letters of all arities and orders. -/
theorem launder_not_historical : ¬ RTrace G (Or' (HMat G) (RedN G)) (launder z) := fun d => by
  obtain ⟨σ, m, e⟩ := fm_assign (d := 0) (S := EqM) eq_default hz psi_admitted
  obtain ⟨f, hf, c⟩ := (compN_sat (as := as2) σ _).mp (r_sound (S := EqM) (fun u h => h.elim (fun h => by cases h with | mk a _ b => exact eq_matrix a.ty b) (eq_letters u)) d σ m fun _ => none)
  have hf : VaryA as2 fun _ => f := hf
  have := (hf.2 (fun _ => fun y : Nat => y ≤ 0) (initial_admitted 0)).2 (fun s => s 0) (.inr ⟨0, rfl⟩)
  refine even_refused (small_iff (show Small _ from this) fun s => ?_)
  refine (c (fun y : Nat => y ≤ 0) (initial_admitted 0) (s 0) (.inl ⟨_, rfl⟩)).symm.trans ?_
  have step : ∀ X : Nat → Prop, taccepts (tapp (tapp (σ z) (some ⟨.arr .ind .prop, X⟩)) (some ⟨.ind, s 0⟩)) ↔ Psi X (s 0) := fun X => by
    rw [e, show tapp (some ⟨erase (two (one .ind 1) .ind 2), Psi⟩) (some ⟨.arr .ind .prop, X⟩) = some ⟨.arr .ind .prop, Psi X⟩ from tapp_same (a := .arr .ind .prop) (b := .arr .ind .prop) Psi X,
      show tapp (some ⟨.arr .ind .prop, Psi X⟩) (some ⟨.ind, s 0⟩) = some ⟨.prop, Psi X (s 0)⟩ from tapp_same (a := .ind) (b := .prop) (Psi X) (s 0)]
    exact .rfl
  show (∃ X : Nat → Prop, EqM (one .ind 1) X ∧ taccepts _) ↔ _
  exact ⟨fun ⟨X, _, h⟩ => ((step X).mp h).1, fun h => ⟨fun y => y ≤ s 0, initial_admitted _, (step _).mpr ⟨h, fun _ => .rfl⟩⟩⟩
omit hz

/-! ## 6. Derivable once non-predicative functions can be spoken of -/

theorem mat_closed (hG : WFC G) : Closed WF G (MatComp G) := by
  have ty : ∀ {as : Args} {n : Nat} {p : RF}, AdmissibleN G as n p → QOk WF G (compN as n p) := fun {as n p} h => by
    have x := undN_typed as (weak_rmaps (.pred as n) rnil) h.ty
    have y : RTyped G (pushN as (rpush (.pred as n) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
    exact qtyped_wf.mpr ⟨h.wf, allN_typed h.wf.1 ⟨⟨x, y⟩, y, x⟩⟩
  have re : ∀ {as : Args} {n : Nat} {p : RF} {r : Nat → Nat}, (∀ y a, G y = some a → G (r y) = some a) → AdmissibleN G as n p → AdmissibleN G as n (rapply (renA r) p) := fun hr h => by
    have w := wfc_pushN h.wf.1 wfc_nil
    have k := order_preserved hG w w (renA_maps hr _) h.ty
    exact ⟨h.wf, k.1, k.2 ▸ h.ord⟩
  constructor
  · rintro u (⟨h, _⟩ | ⟨h, _⟩) <;> exact ty h
  · rintro u (⟨h, m⟩ | ⟨h, l⟩) r hr
    · rw [ren_compN]; exact .ax (.matrix (re hr h) (matrix_apply m))
    · rw [ren_compN]; exact .ax (.higher (re hr h) l)

/-- **Strict comprehension proves it** when apparent variables of all types are
    allowed: take g of order 2 coextensive with (∃χ).ψ!(χ, x̂), then the matrix g(x)
    with φ idle. -/
theorem laundering (hG : WFC G) (rich : Rich G) (hz : G z = some (two (one .ind 1) .ind 2)) : RTrace G (MatComp G) (launder z) := by
  have ok : QOk WF G (launder z) := by
    exact qtyped_wf.mpr (qtyped_predicative.mp (ered_typed (as := as2) ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial, trivial⟩ (proj_typed hz _ rfl) ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩)).1
  refine (qtrace_wf hG).mp (complete (fun a h => rich a h) (mat_closed hG) ok fun M v σ m ρ => ?_)
  have w1 : WF (.pred (.cons .ind .nil) 2) := ⟨⟨trivial, trivial⟩, by decide⟩
  obtain ⟨g, g1, hg⟩ := rich _ w1 (z+1)
  obtain ⟨f, sf, h1⟩ := (tru_compN σ ρ).mp (v _ (.higher (as := .cons .ind .nil) (n := 2) ⟨w1, proj_typed hz _ rfl, proj_order hz _ rfl⟩ (Nat.le_refl _)) σ m ρ)
  have m' := mod_update m hg sf
  have ad : AdmissibleN G as2 2 (.atom (app (free g) (bound 0))) := by
    refine ⟨⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial, trivial⟩, by decide⟩, ⟨2, .ap (.var hg) (.idx rfl)⟩, ?_⟩
    show max (look G g) (look _ 0) ≤ 2
    simp [look, hg, pushN, rpush, order]
  obtain ⟨F, sF, h2⟩ := (tru_compN _ ρ).mp (v _ (.matrix (as := as2) ad trivial) _ m' ρ)
  refine (tru_compN σ ρ).mpr ⟨F, sF, fun φ s1 x s2 => ?_⟩
  refine Iff.trans ?_ (h2 φ s1 x s2)
  show _ ↔ M.tr (M.app (if g = g then f else σ g) x)
  simp only [ite_true]
  exact h1 x s2

/-- **CC-077, answer in the strict reading: not conservative.** The formula belongs
    to the historical fragment, follows from strict comprehension with all apparent
    variables, and not from strict comprehension within the fragment. -/
theorem strict_not_conservative (hG : WFC G) (rich : Rich G) (hz : G z = some (two (one .ind 1) .ind 2)) :
    PBound (launder z) ∧ RTrace G (MatComp G) (launder z) ∧ ¬ HTrace G (HMat G) (launder z) ∧ ¬ HTrace G (Or' (HMat G) (RedN G)) (launder z) := by
  refine ⟨hcomp_pbound (launder_order hz), laundering hG rich hz, fun d => ?_, fun d => ?_⟩
  · exact launder_not_historical hz (d.toR fun _ h => .ax (.inl h))
  · exact launder_not_historical hz (d.toR fun _ h => .ax h)

end M3

#print axioms M3.pat_mono
#print axioms M3.pat_agree
#print axioms M3.small_neg
#print axioms M3.small_disj
#print axioms M3.small_iff
#print axioms M3.small_conj
#print axioms M3.small_const
#print axioms M3.small_below
#print axioms M3.dep_a
#print axioms M3.dep_vary
#print axioms M3.dep_const
#print axioms M3.vary_defaultA
#print axioms M3.eq_default
#print axioms M3.moves_push
#print axioms M3.moves_term
#print axioms M3.moves_form
#print axioms M3.moves_cur
#print axioms M3.eq_matrix
#print axioms M3.eq_letters
#print axioms M3.class_vary
#print axioms M3.fresh_list
#print axioms M3.fresh_below
#print axioms M3.misses_one
#print axioms M3.psi_small
#print axioms M3.psi_admitted
#print axioms M3.initial_small
#print axioms M3.initial_admitted
#print axioms M3.even_refused
#print axioms M3.proj_typed
#print axioms M3.proj_order
#print axioms M3.launder_order
#print axioms M3.launder_expressions
#print axioms M3.launder_not_historical
#print axioms M3.mat_closed
#print axioms M3.laundering
#print axioms M3.strict_not_conservative
