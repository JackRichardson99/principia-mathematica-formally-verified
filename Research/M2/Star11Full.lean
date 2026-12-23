import Research.M2.MultiQuant
import Research.M2.Star11Boundary

/-
CC-019 · The propositions of ∗11, in printed order. Experimental, AI-drafted,
pending review by Codex. No primitive is added.

Statements were read from the Project Gutenberg transcription of the 1910
edition, pp. 157–168, not from page images.

By ∗11·01·03 (Df), (x, y) and (∃x, y) are nested individual quantifiers:
`A2 u` and `E2 u`. In a matrix u of two variables, x (outer) has index 1 and
y (inner) has index 0. φx is written `shift φ`, ψy is `ins ψ`, and a
proposition p without x and y is `s2 p`.

∗11·07, a primitive proposition in PM, is not used and not needed.

`XTrace` entries hold in `GTrace` too. An entry that uses a hypothesis twice is
stated once, for any calculus with the rules of `Kit`, given ∗1·2 at the one
formula concerned. `…G` is its instance in `GTrace` at every admissible matrix,
`…E` its instance in `XTrace` at quantifier-free matrices.
-/
namespace M2.SectionB.S11
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10 S10E Multi
open M2.TwoBinder
open M2.SectionB.S11B (inner at2 swap swapA pairA at_inner at2_swap)
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop} {p : F} {u v w t : F} {a b c d : F} {z y : Nat}

abbrev A2 (u : F) : F := every (every u)
abbrev E2 (u : F) : F := ex (ex u)
abbrev s2 (p : F) : F := shift (shift p)
abbrev ins (u : F) : F := insertOuter u
abbrev C (D : F → Prop) (p : F) : Prop := D (p ∨' p ⇒ p)

/-! ## Side conditions -/

/-- A typed admissible matrix of two individual variables. -/
structure P2 (G : Ctx) (u : F) : Prop where
  ty : Typed G (Bn 2) u
  sc : Scope 2 u
  good : Good u

/-- The same, with both variables occurring. -/
structure B2 (G : Ctx) (u : F) : Prop where
  p : P2 G u
  i : GenX.Uses 0 u
  o : GenX.Uses 1 u

theorem P2.neg (h : P2 G u) : P2 G (.neg u) := ⟨h.ty, h.sc, good_neg h.good⟩
theorem P2.disj (h : P2 G u) (k : P2 G v) : P2 G (.disj u v) :=
  ⟨⟨h.ty, k.ty⟩, ⟨h.sc, k.sc⟩, good_disj h.good k.good⟩
theorem P2.bn (h : P2 G u) (i : GenX.Uses 0 u) (o : GenX.Uses 1 u) : BN G 2 u :=
  ⟨h.ty, h.sc, h.good, fun k hk => by
    match k with
    | 0 => exact i
    | 1 => exact o
    | _+2 => omega⟩
theorem B2.bn (h : B2 G u) : BN G 2 u := h.p.bn h.i h.o

theorem Bn_some {n i : Nat} (h : i < n) : Bn n i = some .ind := by simp [Bn, h]
theorem Bn_none {n i : Nat} (h : n ≤ i) : Bn n i = none := by simp [Bn, Nat.not_lt.mpr h]

theorem body_ty (h : Body G a) : Typed G (Bn 1) a := by
  rw [← push_Bn, Bn_zero]; exact h.body.1
/-- φx, as a matrix of x and y. -/
theorem P2.out (h : Body G a) : P2 G (shift a) :=
  ⟨apply_ty (s := weak) (B := Bn 1) ⟨fun _ _ e => .var e, fun i c e => .idx (by
      simp only [Bn] at e ⊢
      by_cases q : i < 1
      · have : i + 1 < 2 := by omega
        simp [q] at e; simp [this, e]
      · simp [q] at e)⟩ (body_ty h),
    apply_scope (weak_fits 1) h.body.2,
    ⟨adm_apply h.good.adm plainAct_weak, nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩
/-- ψy, as a matrix of x and y. -/
theorem P2.inn (h : Body G a) : P2 G (ins a) :=
  ⟨apply_ty (s := under weak) (B := Bn 1) ⟨fun _ _ e => .var e, fun i c e => by
      simp only [Bn] at e
      by_cases q : i < 1
      · have : i = 0 := by omega
        subst this; simp at e; subst e; exact .idx (by simp [Bn])
      · simp [q] at e⟩ (body_ty h),
    apply_scope (fits_under (weak_fits 0)) h.body.2,
    ⟨adm_apply h.good.adm (plainAct_under plainAct_weak), nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩
/-- p, as a matrix of x and y in which neither occurs. -/
theorem P2.con (h : Fine G p) : P2 G (s2 p) := P2.out (Body.shift h)
theorem P2.swap (h : P2 G u) : P2 G (swap u) :=
  ⟨apply_ty (s := swapA) (B := Bn 2) ⟨fun _ _ e => .var e, fun i c e => by
      match i with
      | 0 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
      | 1 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
      | i+2 => rw [Bn_none (by omega)] at e; cases e⟩ h.ty,
    apply_scope (s := swapA) (n := 2) ⟨fun _ => trivial, fun i e => by
      match i with
      | 0 => exact Nat.one_lt_two
      | 1 => exact Nat.zero_lt_two
      | i+2 => omega⟩ h.sc,
    ⟨adm_apply h.good.adm ⟨fun _ => trivial, fun i => by
      match i with
      | 0 => trivial
      | 1 => trivial
      | _+2 => trivial⟩, nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩
/-- (y).φ(x, y) and (∃y).φ(x, y), as matrices of x. -/
theorem P2.bind (q : Q) (h : P2 G u) (i : GenX.Uses 0 u) : Body G (.bind q .ind u) :=
  ⟨⟨by show Typed G (push .ind (push .ind emptyB)) u; rw [← Bn_zero, push_Bn, push_Bn]; exact h.ty, h.sc⟩,
    ⟨h.good.adm, ⟨i, h.good.nonvac⟩, ⟨rfl, h.good.ind⟩⟩⟩
theorem P2.inner (h : P2 G u) (hz : G z = some .ind) : Body G (inner z u) := by
  have ty : Typed G (Bn 1) (applyF (topA 1 z) u) :=
    apply_ty (s := topA 1 z) (B := Bn 2) ⟨fun _ _ e => .var e, fun i c e => by
      match i with
      | 0 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
      | 1 => rw [Bn_some (by decide)] at e; cases e; exact .var hz
      | i+2 => rw [Bn_none (by omega)] at e; cases e⟩ h.ty
  have sc : Scope 1 (applyF (topA 1 z) u) := apply_scope (s := topA 1 z) (n := 2)
    ⟨fun _ => trivial, fun i e => by
      match i with
      | 0 => exact Nat.zero_lt_one
      | 1 => trivial
      | i+2 => omega⟩ h.sc
  have e : S11B.inner z u = applyF (topA 1 z) u := by
    show applyF (under (openA (free z))) u = _; rw [open_top, under_top]
  rw [e]
  refine ⟨⟨by rw [← push_Bn, Bn_zero] at ty; exact ty, sc⟩,
    ⟨adm_apply h.good.adm (plain_top 1 z), nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩
theorem P2.at (h : P2 G u) (hz : G z = some .ind) (hy : G y = some .ind) : Fine G (at2 z y u) := by
  have := (h.inner hz).at' hy; rwa [at_inner] at this

theorem pairA_plain {z y : Nat} : PlainAct (pairA z y) := ⟨fun _ => trivial, fun i => by
  match i with
  | 0 => trivial
  | 1 => trivial
  | _+2 => trivial⟩

theorem uses_out (h : GenX.Uses 0 a) : GenX.Uses 1 (shift a) := uses_apply h rfl
theorem uses_inn (h : GenX.Uses 0 a) : GenX.Uses 0 (ins a) := uses_apply h rfl
theorem uses_swap0 (h : GenX.Uses 1 u) : GenX.Uses 0 (swap u) := uses_apply h rfl
theorem uses_swap1 (h : GenX.Uses 0 u) : GenX.Uses 1 (swap u) := uses_apply h rfl
theorem uses_inner (h : GenX.Uses 0 u) : GenX.Uses 0 (inner z u) := uses_apply h rfl

theorem uses_neg {k : Nat} (h : GenX.Uses k u) : GenX.Uses k (.neg u) := h
theorem uses_l {k : Nat} (h : GenX.Uses k u) : GenX.Uses k (.disj u v) := .inl h
theorem uses_r {k : Nat} (h : GenX.Uses k v) : GenX.Uses k (.disj u v) := .inr h
theorem uses_bind {k : Nat} {q : Q} {j : Ty} (h : GenX.Uses (k+1) u) : GenX.Uses k (.bind q j u) := h

/-- Find an occurrence of a bound variable, by the form of the matrix. -/
syntax "uses2" : tactic
macro_rules
  | `(tactic| uses2) => `(tactic| first
      | assumption
      | exact B2.i (by assumption)
      | exact B2.o (by assumption)
      | ((with_reducible refine uses_neg ?_); uses2)
      | ((with_reducible refine uses_bind ?_); uses2)
      | ((with_reducible refine uses_l ?_); uses2)
      | ((with_reducible refine uses_r ?_); uses2)
      | ((with_reducible refine uses_out ?_); uses2)
      | ((with_reducible refine uses_inn ?_); uses2)
      | ((with_reducible refine uses_swap0 ?_); uses2)
      | ((with_reducible refine uses_swap1 ?_); uses2)
      | ((with_reducible refine uses_inner ?_); uses2))

/-- Discharge side conditions for matrices of two, one or no variables. -/
macro "fine2" : tactic => `(tactic|
  repeat' (first
    | assumption
    | exact B2.p (by assumption)
    | apply Fine.disj
    | apply Fine.neg
    | apply Fine.bind
    | apply Body.disj
    | apply Body.neg
    | exact P2.at (B2.p (by assumption)) (by assumption) (by assumption)
    | exact P2.inner (B2.p (by assumption)) (by assumption)
    | apply P2.out
    | apply P2.inn
    | apply P2.disj
    | apply P2.neg
    | apply P2.swap
    | apply P2.bind
    | apply Body.shift
    | apply Body.at'
    | uses2))

/-! ## Instances of compound matrices -/

theorem at_bind (z : Nat) (q : Q) (u : F) : at' z (.bind q .ind u) = .bind q .ind (inner z u) := rfl
theorem inner_neg (z : Nat) (u : F) : inner z (.neg u) = .neg (inner z u) := rfl
theorem inner_disj (z : Nat) (u v : F) : inner z (.disj u v) = .disj (inner z u) (inner z v) := rfl
theorem at2_neg (z y : Nat) (u : F) : at2 z y (.neg u) = .neg (at2 z y u) := rfl
theorem at2_disj (z y : Nat) (u v : F) : at2 z y (.disj u v) = .disj (at2 z y u) (at2 z y v) := rfl
theorem inner_out (z : Nat) (a : F) : inner z (shift a) = shift (at' z a) := by
  show applyF (under (openA (free z))) (applyF weak a) = applyF weak (applyF (openA (free z)) a)
  let k : Action := ⟨free, fun | 0 => free z | i+1 => bound (i+1)⟩
  rw [comp_formula (c := k) ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩ a,
    comp_formula (c := k) ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩ a]
theorem inner_inn (z : Nat) (a : F) : inner z (ins a) = a := by
  have : applyF (under (openA (free z))) (applyF (under weak) a) = applyF (allA 0 (fun _ => 0)) a :=
    comp_formula ⟨fun _ => rfl, fun i => by cases i <;> simp [allA] <;> rfl⟩ a
  exact this.trans (all_zero _ a)
theorem at2_out (z y : Nat) (a : F) : at2 z y (shift a) = at' z a := by
  rw [← at_inner, inner_out, at_shift]
theorem at2_inn (z y : Nat) (a : F) : at2 z y (ins a) = at' y a := by
  rw [← at_inner, inner_inn]
theorem swap_swap (u : F) : swap (swap u) = u := by
  have : applyF swapA (applyF swapA u) = applyF (allA 0 (fun _ => 0)) u :=
    comp_formula ⟨fun _ => rfl, fun i => by
      match i with
      | 0 => simp [allA, swapA, act]
      | 1 => simp [allA, swapA, act]
      | i+2 => simp [allA, swapA, act]⟩ u
  exact this.trans (all_zero _ u)

macro "inst2" : tactic => `(tactic| simp only [at_bind, at_neg, at_disj, at_shift, inner_neg, inner_disj,
  inner_out, inner_inn, at2_neg, at2_disj, at2_out, at2_inn, at2_swap, at_inner])

/-! ## Rules for two variables -/

section rules
variable (K : Kit G D) (sup : Supply G)
include K sup

/-- ∗10·27 or ∗10·28 used twice, as rules, for any pair of quantifiers. -/
theorem mono2 (q r : Q) (hu : B2 G u) (hv : B2 G v)
    (h : ∀ z y, G z = some .ind → G y = some .ind → D (at2 z y u ⇒ at2 z y v)) :
    D (.bind q .ind (.bind r .ind u) ⇒ .bind q .ind (.bind r .ind v)) := by
  have go : ∀ (r : Q) {a b : F}, Body G a → Body G b → GenX.Uses 0 a → GenX.Uses 0 b →
      (∀ y, G y = some .ind → D (at' y a ⇒ at' y b)) → D (.bind r .ind a ⇒ .bind r .ind b) := by
    intro r a b ha hb oa ob k
    cases r with
    | univ => exact monoAll K sup ha hb oa ob k
    | exist => exact monoEx K sup ha hb oa ob k
  refine go q (by fine2) (by fine2) hu.o hv.o fun z hz => ?_
  refine go r (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i) fun y hy => ?_
  rw [at_inner, at_inner]; exact h z y hz hy

/-- ∗10·271 or ∗10·281 used twice, as rules. -/
theorem cong2 (q r : Q) (hu : B2 G u) (hv : B2 G v)
    (h : ∀ z y, G z = some .ind → G y = some .ind → D (at2 z y u ⇔ at2 z y v)) :
    D (.bind q .ind (.bind r .ind u) ⇔ .bind q .ind (.bind r .ind v)) :=
  K.iff sup (by fine2) (by fine2)
    (mono2 K sup q r hu hv fun z y hz hy => K.fwd sup (hu.p.at hz hy) (hv.p.at hz hy) (h z y hz hy))
    (mono2 K sup q r hv hu fun z y hz hy => K.bwd sup (hu.p.at hz hy) (hv.p.at hz hy) (h z y hz hy))

/-- ∗11·11·3: from p ⊃ φ(z, w) to p ⊃ (x, y).φ(x, y). -/
theorem gen2 (hu : B2 G u) (h : ∀ z y, G z = some .ind → G y = some .ind → D (p ⇒ at2 z y u)) :
    D (p ⇒ A2 u) := by
  refine allI K sup hu.o fun z hz => ?_
  refine allI K sup (u := inner z u) (uses_inner hu.i) fun y hy => ?_
  rw [at_inner]; exact h z y hz hy

/-- ∗11·11·35: from φ(z, w) ⊃ p to (∃x, y).φ(x, y) ⊃ p. -/
theorem elim2 (hu : B2 G u) (h : ∀ z y, G z = some .ind → G y = some .ind → D (at2 z y u ⇒ p)) :
    D (E2 u ⇒ p) := by
  refine exElim K sup hu.o fun z hz => ?_
  refine exElim K sup (u := inner z u) (uses_inner hu.i) fun y hy => ?_
  rw [at_inner]; exact h z y hz hy

theorem spec2 (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) : D (A2 u ⇒ at2 z y u) :=
  K.ofX (S11B.pm111 sup (by fine2) hz hy)

theorem exI2 (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) : D (at2 z y u ⇒ E2 u) := by
  have b := hu.p.inner hz
  have s : D (at2 z y u ⇒ ex (inner z u)) := by have := K.exI hy b; rwa [at_inner] at this
  have e : D (ex (inner z u) ⇒ E2 u) := K.exI (u := ex u) hz (by fine2)
  exact K.syl sup (hu.p.at hz hy) (by fine2) (by fine2) s e

/-- ∗1·2 passes across an equivalence. -/
theorem con_eqv (ha : Fine G a) (hb : Fine G b) (h : D (a ⇔ b)) (k : C D b) : C D a :=
  K.syl sup (by fine) hb ha (K.syl sup (by fine) (by fine) hb
    (K.mono_disj sup ha ha hb hb (K.fwd sup ha hb h) (K.fwd sup ha hb h)) k) (K.bwd sup ha hb h)
end rules

section star11
variable (sup : Supply G)
include sup

/-! ## ∗11·1 to ∗11·27 -/

/-- ∗11·1, by ∗10·1 twice. -/
theorem pm111 (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) :
    XTrace G (A2 u ⇒ at2 z y u) := S11B.pm111 sup (by fine2) hz hy

/-- ∗11·11, as a rule: z and y are different and occur in neither matrix. -/
theorem pm1111 (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) (fz : ¬ Occurs z u)
    (fy : ¬ Occurs y u) (ne : y ≠ z) (h : XTrace G (at2 z y u)) : XTrace G (A2 u) := by
  refine pm1011 sup hz fz hu.o ?_
  have f : ¬ Occurs y (inner z u) := fun o => fy ((kept (tracks_under (open_tracks ne.symm)) u).mp o)
  refine pm1011 sup (u := inner z u) hy f (uses_inner hu.i) ?_
  rw [at_inner]; exact h

/-- ∗11·12, by ∗10·12, ∗10·11·27 and ∗10·12. -/
theorem pm1112 (hp : Fine G p) (hu : B2 G u) : XTrace G (A2 (s2 p ∨' u) ⇒ p ∨' A2 u) := by
  refine kitX.syl sup (q := every (shift p ∨' every u)) (by fine2) (by fine2) (by fine2) ?_
    (pm1012 sup hp (u := every u) (by fine2) (by uses2))
  refine monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1012 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·13 and ∗11·311, as a rule; both matrices are matrices of the same two
    types, instantiated at the same names. -/
theorem pm1113 (hu : B2 G u) (hv : B2 G v) (hz : G z = some .ind) (hy : G y = some .ind)
    (h : XTrace G (at2 z y u)) (k : XTrace G (at2 z y v)) : XTrace G (at2 z y (u & v)) :=
  kitX.conj sup (hu.p.at hz hy) (hv.p.at hz hy) h k

/-- ∗11·14, by ∗10·14 twice. -/
theorem pm1114 (hu : B2 G u) (hv : B2 G v) (hz : G z = some .ind) (hy : G y = some .ind) :
    XTrace G (A2 u & A2 v ⇒ at2 z y u & at2 z y v) := by
  refine kitX.syl sup (q := every (inner z u) & every (inner z v)) (by fine2) (by fine2) (by fine2)
    (pm1014 sup (u := every u) (v := every v) hz (by fine2) (by fine2) hu.o hv.o) ?_
  have := pm1014 sup hy (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)
  rwa [at_inner, at_inner] at this

/-- ∗11·2. (y, x).φ(x, y) is `A2 (swap u)`. ∗11·07 is not used. -/
theorem pm112 (hu : B2 G u) : XTrace G (A2 u ⇔ A2 (swap u)) := S11B.pm112 sup (by fine2) (by fine2)

/-- ∗11·22, by ∗10·252 twice. -/
theorem pm1122 (hu : B2 G u) : XTrace G (E2 u ⇔ .neg (A2 (.neg u))) := by
  have s1 : XTrace G (E2 u ⇔ .neg (every (.neg (ex u)))) := pm1001 sup (u := ex u) (by fine2) (by uses2)
  refine kitX.iff_trans sup (by fine2) (by fine2) (by fine2) s1 (kitX.cong_neg sup (by fine2) (by fine2) ?_)
  refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  exact pm10252 sup (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·23, by ∗11·22, ∗11·2 and Transp. -/
theorem pm1123 (hu : B2 G u) : XTrace G (E2 u ⇔ E2 (swap u)) := by
  have hs : B2 G (swap u) := ⟨by fine2, by uses2, by uses2⟩
  have hn : B2 G (.neg u) := ⟨by fine2, hu.i, hu.o⟩
  exact kitX.iff_trans sup (q := .neg (A2 (.neg u))) (by fine2) (by fine2) (by fine2) (pm1122 sup hu)
    (kitX.iff_trans sup (q := .neg (A2 (.neg (swap u)))) (by fine2) (by fine2) (by fine2)
      (kitX.cong_neg sup (by fine2) (by fine2) (pm112 sup hn))
      (kitX.iff_symm sup (by fine2) (by fine2) (pm1122 sup hs)))

/-- ∗11·25, by ∗11·22 and Transp. -/
theorem pm1125 (hu : B2 G u) : XTrace G (.neg (E2 u) ⇔ A2 (.neg u)) := by
  have hA : Fine G (A2 (.neg u)) := by fine2
  exact kitX.iff_trans sup (q := .neg (.neg (A2 (.neg u)))) (by fine2) (by fine2) hA
    (kitX.cong_neg sup (by fine2) (by fine2) (pm1122 sup hu))
    (kitX.iff_symm sup hA (by fine2) (kitX.pc sup hA hA hA hA (free_4_13 v0)))

/-- ¬(x, y).φ is (∃x, y).¬φ. -/
theorem negA2 (hu : B2 G u) : XTrace G (.neg (A2 u) ⇔ E2 (.neg u)) := by
  refine kitX.iff_trans sup (q := ex (.neg (every u))) (by fine2) (by fine2) (by fine2)
    (pm10253 sup (u := every u) (by fine2) (by uses2)) ?_
  exact congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz =>
    pm10253 sup (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·26, by ∗10·1·28 and ∗10·11·21. -/
theorem pm1126 (hu : B2 G u) : XTrace G (ex (every u) ⇒ every (ex (swap u))) :=
  S11B.pm1126 sup (by fine2) (by fine2)

/-! ### Prefixes of three or more variables -/

omit sup in
/-- Two actions that agree on names and on the first n indices agree on a
    formula with no other loose index. -/
theorem act_scoped {n : Nat} {f : F} (h : Scope n f) {s r : Action} (e : ∀ y, s.name y = r.name y)
    (k : ∀ i, i < n → s.idx i = r.idx i) : applyF s f = applyF r f := by
  have un {n : Nat} {s r : Action} (e : ∀ y, s.name y = r.name y) (k : ∀ i, i < n → s.idx i = r.idx i) :
      (∀ y, (under s).name y = (under r).name y) ∧ ∀ i, i < n + 1 → (under s).idx i = (under r).idx i :=
    ⟨fun y => congrArg liftT (e y), fun i hi => by
      cases i with
      | zero => rfl
      | succ j => exact congrArg liftT (k j (Nat.lt_of_succ_lt_succ hi))⟩
  have tm : ∀ (t : T) {n : Nat} {s r : Action}, Scoped n t → (∀ y, s.name y = r.name y) →
      (∀ i, i < n → s.idx i = r.idx i) → act s t = act r t := by
    intro t
    induction t with
    | free y => exact fun _ e _ => e y
    | bound i => exact fun h _ k => k i h
    | app _ _ ih jh => intro n s r h e k; show app _ _ = app _ _; rw [ih h.1 e k, jh h.2 e k]
    | all a _ ih => intro n s r h e k; exact congrArg (T.all a) (ih h (un e k).1 (un e k).2)
  induction f generalizing n s r with
  | atom t => exact congrArg F.atom (tm t h e k)
  | neg _ ih => exact congrArg F.neg (ih h e k)
  | disj _ _ ih jh => show F.disj _ _ = F.disj _ _; rw [ih h.1 e k, jh h.2 e k]
  | bind q a _ ih => exact congrArg (F.bind q a) (ih h (un e k).1 (un e k).2)

omit sup in
/-- Renaming of the variables of a matrix: index i becomes r i. -/
def renA (r : Nat → Nat) : Action := ⟨free, fun i => bound (r i)⟩

omit sup in
theorem all_ren {n m : Nat} {r : Nat → Nat} (hr : ∀ i, i < n → r i < m) (ys : Nat → Nat) (h : Scope n u) :
    applyF (allA m ys) (applyF (renA r) u) = applyF (allA n (fun i => ys (r i))) u := by
  let k : Action := ⟨free, fun i => act (allA m ys) (bound (r i))⟩
  rw [comp_formula (c := k) ⟨fun _ => rfl, fun _ => rfl⟩ u]
  exact act_scoped h (fun _ => rfl) fun i hi => by
    show (allA m ys).idx (r i) = _
    simp [allA, hi, hr i hi]

/-- **Reordering and identifying universal variables**, for any renaming r of
    the n variables among m. r may be a permutation (∗11·2, ∗11·21) or may
    identify variables, as in (x, y).φ(x, y) ⊃ (x).φ(x, x). -/
theorem allsRen {n m : Nat} {r : Nat → Nat} (hr : ∀ i, i < n → r i < m) (hu : BN G n u)
    (hv : BN G m (applyF (renA r) u)) : XTrace G (alls n u ⇒ alls m (applyF (renA r) u)) :=
  allsI kitX sup m hv hu.alls fun ys hy => by
    rw [all_ren hr ys hu.sc]; exact allsE kitX sup n (fun i => hy (r i)) hu

/-- **Reordering and separating existential variables**: the converse direction
    for identified variables, (∃x).φ(x, x) ⊃ (∃x, y).φ(x, y). -/
theorem exsRen {n m : Nat} {r : Nat → Nat} (hr : ∀ i, i < n → r i < m) (hu : BN G n u)
    (hv : BN G m (applyF (renA r) u)) : XTrace G (exs m (applyF (renA r) u) ⇒ exs n u) :=
  exsE kitX sup m hv hu.exs fun ys hy => by
    rw [all_ren hr ys hu.sc]; exact exsI kitX sup n (fun i => hy (r i)) hu

omit sup in
theorem ren_back {n : Nat} {r l : Nat → Nat} (h : Scope n u) (e : ∀ i, i < n → l (r i) = i) :
    applyF (renA l) (applyF (renA r) u) = u := by
  let k : Action := ⟨free, fun i => bound (l (r i))⟩
  refine (comp_formula (c := k) ⟨fun _ => rfl, fun _ => rfl⟩ u).trans ?_
  exact ((act_scoped (s := k) (r := allA 0 (fun _ => 0)) h (fun _ => rfl) fun i hi => by simp [k, allA, e i hi]).trans (all_zero _ u))

/-- A permutation r with inverse l gives an equivalence, for any number of
    like quantifiers. -/
theorem allsPerm {n : Nat} {r l : Nat → Nat} (hr : ∀ i, i < n → r i < n) (hl : ∀ i, i < n → l i < n)
    (e : ∀ i, i < n → l (r i) = i) (hu : BN G n u) (hv : BN G n (applyF (renA r) u)) :
    XTrace G (alls n u ⇔ alls n (applyF (renA r) u)) := by
  have back := allsRen sup hl hv (by rw [ren_back hu.sc e]; exact hu)
  rw [ren_back hu.sc e] at back
  exact kitX.iff sup hu.alls hv.alls (allsRen sup hr hu hv) back
theorem exsPerm {n : Nat} {r l : Nat → Nat} (hr : ∀ i, i < n → r i < n) (hl : ∀ i, i < n → l i < n)
    (e : ∀ i, i < n → l (r i) = i) (hu : BN G n u) (hv : BN G n (applyF (renA r) u)) :
    XTrace G (exs n u ⇔ exs n (applyF (renA r) u)) := by
  have back := exsRen sup hl hv (by rw [ren_back hu.sc e]; exact hu)
  rw [ren_back hu.sc e] at back
  exact kitX.iff sup hu.exs hv.exs back (exsRen sup hr hu hv)

omit sup in
/-- (x, y, z) → (y, z, x): with x, y, z at the indices 2, 1, 0, the variable x
    becomes innermost. -/
def rot : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 0 | i+3 => i+3
omit sup in
def rotB : Nat → Nat | 0 => 2 | 1 => 0 | 2 => 1 | i+3 => i+3
omit sup in
theorem rot_lt : ∀ i, i < 3 → rot i < 3 := by decide
omit sup in
theorem rotB_lt : ∀ i, i < 3 → rotB i < 3 := by decide
omit sup in
theorem rot_back : ∀ i, i < 3 → rotB (rot i) = i := by decide
omit sup in
theorem bn_rot (h : BN G 3 u) : BN G 3 (applyF (renA rot) u) where
  ty := apply_ty (s := renA rot) (B := Bn 3) ⟨fun _ _ e => .var e, fun i c e => by
    match i with
    | 0 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
    | 1 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
    | 2 => rw [Bn_some (by decide)] at e; cases e; exact .idx (Bn_some (by decide))
    | i+3 => rw [Bn_none (by omega)] at e; cases e⟩ h.ty
  sc := apply_scope (s := renA rot) (n := 3) ⟨fun _ => trivial, fun i e => rot_lt i e⟩ h.sc
  good := ⟨adm_apply h.good.adm ⟨fun _ => trivial, fun _ => trivial⟩, nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩
  us i hi := by
    match i with
    | 0 => exact uses_apply (h.us 2 (by decide)) rfl
    | 1 => exact uses_apply (h.us 0 (by decide)) rfl
    | 2 => exact uses_apply (h.us 1 (by decide)) rfl
    | _+3 => omega

/-- ∗11·21: (x, y, z).φ ≡ (y, z, x).φ. -/
theorem pm1121 (hu : BN G 3 u) :
    XTrace G (every (every (every u)) ⇔ every (every (every (applyF (renA rot) u)))) :=
  allsPerm sup rot_lt rotB_lt rot_back hu (bn_rot hu)
/-- ∗11·24: (∃x, y, z).φ ≡ (∃y, z, x).φ. -/
theorem pm1124 (hu : BN G 3 u) :
    XTrace G (ex (ex (ex u)) ⇔ ex (ex (ex (applyF (renA rot) u)))) :=
  exsPerm sup rot_lt rotB_lt rot_back hu (bn_rot hu)
/-- ∗11·27. By ∗11·03·04 the three printed forms are one formula here; what
    remains is ∗4·2. -/
theorem pm1127 (hu : BN G 3 u) : XTrace G (E2 (ex u) ⇔ ex (E2 u)) := kitX.iff_refl sup (hu.exs (n := 3))

/-! ## ∗11·3 to ∗11·39 -/

/-- ∗11·3, by ∗10·21 twice with ∗10·271. -/
theorem pm113 (hp : Fine G p) (hu : B2 G u) : XTrace G (p ⇒ A2 u ⇔ A2 (s2 p ⇒ u)) := by
  refine kitX.iff_symm sup (by fine2) (by fine2) ?_
  refine kitX.iff_trans sup (q := every (shift p ⇒ every u)) (by fine2) (by fine2) (by fine2) ?_
    (pm1021 sup hp (u := every u) (by fine2) (by uses2))
  refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1021 sup hp (hu.p.inner hz) (uses_inner hu.i)

theorem pm1131_conv (hu : B2 G u) (hv : B2 G v) : XTrace G (A2 u & A2 v ⇒ A2 (u & v)) := by
  refine kitX.syl sup (q := every (every u & every v)) (by fine2) (by fine2) (by fine2)
    (pm1022_conv sup (u := every u) (v := every v) (by fine2) (by fine2) (by uses2) (by uses2)) ?_
  refine monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  exact pm1022_conv sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

/-- ∗11·31 in `GTrace`, as printed: ∗10·22, then ∗10·22·271. -/
theorem pm1131_printed (hu : B2 G u) (hv : B2 G v) : GTrace G (A2 u & A2 v ⇔ A2 (u & v)) := by
  refine kitG.iff_symm sup (by fine2) (by fine2) ?_
  refine kitG.iff_trans sup (q := every (every u & every v)) (by fine2) (by fine2) (by fine2) ?_
    (pm1022 sup (u := every u) (v := every v) (by fine2) (by fine2) (by uses2) (by uses2))
  exact congB kitG sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz =>
    pm1022 sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

/-- ∗11·31, given ∗1·2 at ∼(x, y).φ.ψ. -/
theorem pm1131 (K : Kit G D) (hu : B2 G u) (hv : B2 G v) (n : C D (.neg (A2 (u & v)))) :
    D (A2 u & A2 v ⇔ A2 (u & v)) := by
  have hc : B2 G (u & v) := ⟨by fine2, by uses2, by uses2⟩
  refine K.iff sup (by fine2) (by fine2) (K.ofX (pm1131_conv sup hu hv)) ?_
  refine compC K sup (by fine2) (by fine2) (by fine2) n
    (mono2 K sup univ univ hc hu fun z y hz hy => ?_) (mono2 K sup univ univ hc hv fun z y hz hy => ?_)
  · have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup a b a a (free_3_26 v0 v1)
  · have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup a b a a (free_3_27 v0 v1)

/-- ∗11·32, by ∗10·27 twice. -/
theorem pm1132 (hu : B2 G u) (hv : B2 G v) : XTrace G (A2 (u ⇒ v) ⇒ A2 u ⇒ A2 v) := by
  refine kitX.syl sup (q := every (every u ⇒ every v)) (by fine2) (by fine2) (by fine2) ?_
    (pm1027 sup (u := every u) (v := every v) (by fine2) (by fine2) (by uses2) (by uses2))
  refine monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  exact pm1027 sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

/-- ∗11·34, by ∗10·27·28. -/
theorem pm1134 (hu : B2 G u) (hv : B2 G v) : XTrace G (A2 (u ⇒ v) ⇒ E2 u ⇒ E2 v) := by
  refine kitX.syl sup (q := every (ex u ⇒ ex v)) (by fine2) (by fine2) (by fine2) ?_
    (pm1028 sup (u := ex u) (v := ex v) (by fine2) (by fine2) (by uses2) (by uses2))
  refine monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  exact pm1028 sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

theorem eqvL (K : Kit G D) (hu : B2 G u) (hv : B2 G v) : D (A2 (u ⇔ v) ⇒ A2 (u ⇒ v)) :=
  mono2 K sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => by
    have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup (p := at2 z y u ⇒ at2 z y v) (q := at2 z y v ⇒ at2 z y u) (r := at2 z y u) (s := at2 z y u)
      (by fine) (by fine) a a (free_3_26 v0 v1)
theorem eqvR (K : Kit G D) (hu : B2 G u) (hv : B2 G v) : D (A2 (u ⇔ v) ⇒ A2 (v ⇒ u)) :=
  mono2 K sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => by
    have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup (p := at2 z y u ⇒ at2 z y v) (q := at2 z y v ⇒ at2 z y u) (r := at2 z y u) (s := at2 z y u)
      (by fine) (by fine) a a (free_3_27 v0 v1)

/-- ∗11·33, given ∗1·2 at ∼(x, y).φ ≡ ψ. -/
theorem pm1133 (K : Kit G D) (hu : B2 G u) (hv : B2 G v) (n : C D (.neg (A2 (u ⇔ v)))) :
    D (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) :=
  compC K sup (by fine2) (by fine2) (by fine2) n
    (K.syl sup (by fine2) (by fine2) (by fine2) (eqvL sup K hu hv) (K.ofX (pm1132 sup hu hv)))
    (K.syl sup (by fine2) (by fine2) (by fine2) (eqvR sup K hu hv) (K.ofX (pm1132 sup hv hu)))

/-- ∗11·341, given ∗1·2 at ∼(x, y).φ ≡ ψ. -/
theorem pm11341 (K : Kit G D) (hu : B2 G u) (hv : B2 G v) (n : C D (.neg (A2 (u ⇔ v)))) :
    D (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) :=
  compC K sup (by fine2) (by fine2) (by fine2) n
    (K.syl sup (by fine2) (by fine2) (by fine2) (eqvL sup K hu hv) (K.ofX (pm1134 sup hu hv)))
    (K.syl sup (by fine2) (by fine2) (by fine2) (eqvR sup K hu hv) (K.ofX (pm1134 sup hv hu)))

/-- ∗11·35, by ∗10·23 twice with ∗10·271. -/
theorem pm1135 (hp : Fine G p) (hu : B2 G u) : XTrace G (A2 (u ⇒ s2 p) ⇔ E2 u ⇒ p) := by
  refine kitX.iff_trans sup (q := every (ex u ⇒ shift p)) (by fine2) (by fine2) (by fine2) ?_
    (pm1023 sup hp (u := ex u) (by fine2) (by uses2))
  refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1023 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·36. Printed: ∗11·1 at ∼φ, then Transp. -/
theorem pm1136 (hu : B2 G u) (hz : G z = some .ind) (hy : G y = some .ind) :
    XTrace G (at2 z y u ⇒ E2 u) := by
  have hn : B2 G (.neg u) := ⟨by fine2, hu.i, hu.o⟩
  have f := hu.p.at hz hy
  have t : XTrace G (.neg (.neg (at2 z y u)) ⇒ .neg (A2 (.neg u))) :=
    kitX.transp sup (by fine2) (by fine2) (pm111 sup hn hz hy)
  exact kitX.syl sup f (by fine2) (by fine2) (kitX.pc sup f f f f (free_2_12 v0))
    (kitX.syl sup (by fine2) (by fine2) (by fine2) t (kitX.bwd sup (by fine2) (by fine2) (pm1122 sup hu)))

/-- The common pattern of ∗11·37 to ∗11·4: ∗11·31, then ∗11·11·32. -/
theorem twoHyp {f g k : F} (hf : B2 G f) (hg : B2 G g) (hk : B2 G k)
    (h : ∀ z y, G z = some .ind → G y = some .ind →
      XTrace G (at2 z y f & at2 z y g ⇒ at2 z y k)) : XTrace G (A2 f & A2 g ⇒ A2 k) :=
  kitX.syl sup (q := A2 (f & g)) (by fine2) (by fine2) (by fine2) (pm1131_conv sup hf hg)
    (mono2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ hk h)

/-- ∗11·37, by ∗11·31, Syll and ∗11·11·32. -/
theorem pm1137 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) :
    XTrace G (A2 (u ⇒ v) & A2 (v ⇒ w) ⇒ A2 (u ⇒ w)) :=
  twoHyp sup ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩
    fun _ _ hz hy => kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy) (free_3_33 v0 v1 v2)

/-- ∗11·371, with ∗4·22. -/
theorem pm11371 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) :
    XTrace G (A2 (u ⇔ v) & A2 (v ⇔ w) ⇒ A2 (u ⇔ w)) :=
  twoHyp sup ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩
    fun _ _ hz hy => kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy) (free_4_22 v0 v1 v2)

/-- ∗11·38, by Fact and ∗11·11·32. -/
theorem pm1138 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) :
    XTrace G (A2 (u ⇒ v) ⇒ A2 (u & w ⇒ v & w)) :=
  mono2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun _ _ hz hy =>
    kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy) (free_3_45 v0 v1 v2)

/-- ∗11·39, by ∗3·47 and ∗11·11·32. -/
theorem pm1139 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) (ht : B2 G t) :
    XTrace G (A2 (u ⇒ v) & A2 (w ⇒ t) ⇒ A2 (u & w ⇒ v & t)) :=
  twoHyp sup ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩
    fun _ _ hz hy => kitX.pc sup (hu.p.at hz hy) (hw.p.at hz hy) (hv.p.at hz hy) (ht.p.at hz hy) (free_3_47 v0 v1 v2 v3)

/-- ∗11·391 in `GTrace`, as printed: ∗4·76, ∗11·11·33, ∗11·31. -/
theorem pm11391G (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) :
    GTrace G (A2 (u ⇒ v) & A2 (u ⇒ w) ⇔ A2 (u ⇒ v & w)) := by
  refine kitG.iff_trans sup (q := A2 ((u ⇒ v) & (u ⇒ w))) (by fine2) (by fine2) (by fine2)
    (pm1131_printed sup (u := u ⇒ v) (v := u ⇒ w) ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩) ?_
  exact cong2 kitG sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun _ _ hz hy =>
    pcG sup (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy) (Principia.PM_4_76 v0 v1 v2)

/-! ## ∗11·4 to ∗11·47 -/

/-- ∗11·4, by ∗11·31, ∗4·38 and ∗11·11·32. -/
theorem pm114 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) (ht : B2 G t) :
    XTrace G (A2 (u ⇔ v) & A2 (w ⇔ t) ⇒ A2 (u & w ⇔ v & t)) :=
  twoHyp sup ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩
    fun _ _ hz hy => kitX.pc sup (hu.p.at hz hy) (hw.p.at hz hy) (hv.p.at hz hy) (ht.p.at hz hy) (free_4_38 v0 v1 v2 v3)

/-- ∗11·401. Printed: ∗11·4 with χ for θ, and Id; here ∗4·36 under the prefix. -/
theorem pm11401 (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) :
    XTrace G (A2 (u ⇔ v) ⇒ A2 (u & w ⇔ v & w)) :=
  mono2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun _ _ hz hy =>
    kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy) (free_4_36 v0 v1 v2)

/-- ∗11·41, given ∗1·2 at (∃x, y).φ ∨ ψ. -/
theorem pm1141 (K : Kit G D) (hu : B2 G u) (hv : B2 G v) (n : C D (E2 (u ∨' v))) :
    D (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) := by
  have hd : B2 G (u ∨' v) := ⟨by fine2, by uses2, by uses2⟩
  refine K.iff sup (by fine2) (by fine2) (caseC K sup (by fine2) (by fine2) (by fine2) n
    (mono2 K sup exist exist hu hd fun z y hz hy => ?_) (mono2 K sup exist exist hv hd fun z y hz hy => ?_)) ?_
  · have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup a b a a (free_2_2 v0 v1)
  · have a := hu.p.at hz hy; have b := hv.p.at hz hy
    exact K.pc sup a b a a (.add v0 v1)
  · exact elim2 K sup hd fun z y hz hy => K.mono_disj sup (hu.p.at hz hy) (hv.p.at hz hy) (by fine2) (by fine2)
      (exI2 K sup hu hz hy) (exI2 K sup hv hz hy)

/-- ∗11·42, by ∗10·5 twice. -/
theorem pm1142 (hu : B2 G u) (hv : B2 G v) : XTrace G (E2 (u & v) ⇒ E2 u & E2 v) := by
  refine kitX.syl sup (q := ex (ex u & ex v)) (by fine2) (by fine2) (by fine2) ?_
    (pm105 sup (u := ex u) (v := ex v) (by fine2) (by fine2) (by uses2) (by uses2))
  exact monoEx kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz =>
    pm105 sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

/-- ∗11·421. Printed: ∗11·42 at ∼φ, ∼ψ; here ∗10·41 twice. -/
theorem pm11421 (hu : B2 G u) (hv : B2 G v) : XTrace G (A2 u ∨' A2 v ⇒ A2 (u ∨' v)) := by
  refine kitX.syl sup (q := every (every u ∨' every v)) (by fine2) (by fine2) (by fine2)
    (pm1041 sup (u := every u) (v := every v) (by fine2) (by fine2) (by uses2) (by uses2)) ?_
  exact monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz =>
    pm1041 sup (hu.p.inner hz) (hv.p.inner hz) (uses_inner hu.i) (uses_inner hv.i)

/-- ∗11·43, by ∗10·34 twice with ∗10·281. -/
theorem pm1143 (hp : Fine G p) (hu : B2 G u) : XTrace G (E2 (u ⇒ s2 p) ⇔ A2 u ⇒ p) := by
  refine kitX.iff_trans sup (q := ex (every u ⇒ shift p)) (by fine2) (by fine2) (by fine2) ?_
    (pm1034 sup hp (u := every u) (by fine2) (by uses2))
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1034 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·44, by ∗10·2 twice with ∗10·271, and ∗4·31 for the order of p. -/
theorem pm1144 (hp : Fine G p) (hu : B2 G u) : XTrace G (A2 (u ∨' s2 p) ⇔ A2 u ∨' p) := by
  have hA : Fine G (A2 u) := by fine2
  refine kitX.iff_trans sup (q := A2 (s2 p ∨' u)) (by fine2) (by fine2) (by fine2) ?_
    (kitX.iff_trans sup (q := p ∨' A2 u) (by fine2) (by fine2) (by fine2) ?_
      (kitX.pc sup hp hA hA hA (free_4_31 v0 v1)))
  · refine cong2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => ?_
    have a := hu.p.at hz hy
    inst2
    exact kitX.pc sup a hp hp hp (free_4_31 v0 v1)
  · refine kitX.iff_trans sup (q := every (shift p ∨' every u)) (by fine2) (by fine2) (by fine2) ?_
      (pm102 sup hp (u := every u) (by fine2) (by uses2))
    refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
    inst2
    exact pm102 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·45, by ∗10·35 twice with ∗10·281. -/
theorem pm1145 (hp : Fine G p) (hu : B2 G u) : XTrace G (E2 (s2 p & u) ⇔ p & E2 u) := by
  refine kitX.iff_trans sup (q := ex (shift p & ex u)) (by fine2) (by fine2) (by fine2) ?_
    (pm1035 sup hp (u := ex u) (by fine2) (by uses2))
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1035 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·46, by ∗10·37 twice with ∗10·281. -/
theorem pm1146 (hp : Fine G p) (hu : B2 G u) : XTrace G (E2 (s2 p ⇒ u) ⇔ p ⇒ E2 u) := by
  refine kitX.iff_trans sup (q := ex (shift p ⇒ ex u)) (by fine2) (by fine2) (by fine2) ?_
    (pm1037 sup hp (u := ex u) (by fine2) (by uses2))
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1037 sup hp (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·47, given ∗1·2 at ∼(x, y).p.φ. -/
theorem pm1147 (K : Kit G D) (hp : Fine G p) (hu : B2 G u) (n : C D (.neg (A2 (s2 p & u)))) :
    D (A2 (s2 p & u) ⇔ p & A2 u) := by
  have hc : B2 G (s2 p & u) := ⟨by fine2, by uses2, by uses2⟩
  obtain ⟨x, hx, _⟩ := sup u
  refine K.iff sup (by fine2) (by fine2) (compC K sup (by fine2) hp (by fine2) n ?_ ?_) ?_
  · have s := spec2 K sup hc hx hx
    have a := hu.p.at hx hx
    simp only [at2_neg, at2_disj, at2_out, at_shift] at s
    exact K.syl sup (by fine2) (by fine) hp s (K.pc sup hp a hp hp (free_3_26 v0 v1))
  · refine mono2 K sup univ univ hc hu fun z y hz hy => ?_
    have a := hu.p.at hz hy
    inst2
    exact K.pc sup hp a hp hp (free_3_27 v0 v1)
  · refine gen2 K sup hc fun z y hz hy => ?_
    have a := hu.p.at hz hy
    inst2
    exact K.mono_conj sup hp (by fine2) hp a (K.id' sup hp) (spec2 K sup hu hz hy)

/-! ## ∗11·5 to ∗11·59 -/

/-- ∗11·5, first equivalence, by ∗10·253. -/
theorem pm115a (hu : B2 G u) : XTrace G (ex (.neg (every u)) ⇔ .neg (A2 u)) :=
  kitX.iff_symm sup (by fine2) (by fine2) (pm10253 sup (u := every u) (by fine2) (by uses2))
/-- ∗11·5, second equivalence, by ∗10·253 and ∗10·11·281. -/
theorem pm115b (hu : B2 G u) : XTrace G (.neg (A2 u) ⇔ E2 (.neg u)) := negA2 sup hu

/-- ∗11·51, by ∗10·252·253·271 and Transp. -/
theorem pm1151 (hu : B2 G u) : XTrace G (ex (every u) ⇔ .neg (every (ex (.neg u)))) := by
  refine kitX.iff_trans sup (q := .neg (every (.neg (every u)))) (by fine2) (by fine2) (by fine2)
    (pm1001 sup (u := every u) (by fine2) (by uses2)) (kitX.cong_neg sup (by fine2) (by fine2) ?_)
  exact congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz =>
    pm10253 sup (hu.p.inner hz) (uses_inner hu.i)

/-- ∗11·52, by ∗4·51·62, ∗11·11·33, Transp and ∗11·22. -/
theorem pm1152 (hu : B2 G u) (hv : B2 G v) : XTrace G (E2 (u & v) ⇔ .neg (A2 (u ⇒ .neg v))) := by
  refine kitX.iff_trans sup (q := .neg (A2 (.neg (u & v)))) (by fine2) (by fine2) (by fine2)
    (pm1122 sup ⟨by fine2, by uses2, by uses2⟩) (kitX.cong_neg sup (by fine2) (by fine2) ?_)
  exact cong2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun _ _ hz hy =>
    kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hu.p.at hz hy) (hu.p.at hz hy) (free_4_51 v0 v1)

/-- ∗11·521, by ∗11·52 at ∼ψ and Transp. -/
theorem pm11521 (hu : B2 G u) (hv : B2 G v) : XTrace G (.neg (E2 (u & .neg v)) ⇔ A2 (u ⇒ v)) := by
  refine kitX.iff_trans sup (q := A2 (.neg (u & .neg v))) (by fine2) (by fine2) (by fine2)
    (pm1125 sup ⟨by fine2, by uses2, by uses2⟩) ?_
  refine cong2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => ?_
  have a := hu.p.at hz hy; have b := hv.p.at hz hy
  exact kitX.iff_trans sup (q := at2 z y u ⇒ .neg (.neg (at2 z y v))) (by fine2) (by fine2) (by fine2)
    (kitX.pc sup a b.neg a a (free_4_51 v0 v1))
    (kitX.cong_disj sup a.neg (by fine) a.neg b (kitX.iff_refl sup a.neg)
      (kitX.iff_symm sup b (by fine) (kitX.pc sup b b b b (free_4_13 v0))))

/-- ∗11·53, by ∗10·21·271 and ∗10·23. -/
theorem pm1153 (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) :
    XTrace G (A2 (shift a ⇒ ins b) ⇔ ex a ⇒ every b) := by
  have hB : Fine G (every b) := by fine2
  refine kitX.iff_trans sup (q := every (a ⇒ shift (every b))) (by fine2) (by fine2) (by fine2) ?_
    (pm1023 sup hB ha oa)
  refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1021 sup (ha.at' hz) hb ob

theorem comm_ex (hp : Fine G p) (ha : Body G a) (oa : GenX.Uses 0 a) :
    XTrace G (ex (a & shift p) ⇔ ex a & p) := by
  have hE : Fine G (ex a) := by fine2
  have cc {f g : F} (hf : Fine G f) (hg : Fine G g) : XTrace G (f & g ⇔ g & f) :=
    kitX.pc sup hf hg hf hf (free_4_3 v0 v1)
  refine kitX.iff_trans sup (q := ex (shift p & a)) (by fine2) (by fine2) (by fine2) ?_
    (kitX.iff_trans sup (q := p & ex a) (by fine2) (by fine2) (by fine2) (pm1035 sup hp ha oa) (cc hp hE))
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact cc (ha.at' hz) hp

/-- ∗11·54, by ∗10·35, ∗10·11·281 and ∗10·35. -/
theorem pm1154 (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) :
    XTrace G (E2 (shift a & ins b) ⇔ ex a & ex b) := by
  have hB : Fine G (ex b) := by fine2
  refine kitX.iff_trans sup (q := ex (a & shift (ex b))) (by fine2) (by fine2) (by fine2) ?_
    (comm_ex sup hB ha oa)
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1035 sup (ha.at' hz) hb ob

/-- ∗11·55, by ∗10·35, ∗10·11 and ∗10·281. -/
theorem pm1155 (ha : Body G a) (oa : GenX.Uses 0 a) (hv : B2 G v) :
    XTrace G (E2 (shift a & v) ⇔ ex (a & ex v)) := by
  refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact pm1035 sup (ha.at' hz) (hv.p.inner hz) (uses_inner hv.i)

/-- ∗11·56, given ∗1·2 at ∼(x, y).φx.ψy. -/
theorem pm1156 (K : Kit G D) (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b)
    (n : C D (.neg (A2 (shift a & ins b)))) : D (every a & every b ⇔ A2 (shift a & ins b)) := by
  have hc : B2 G (shift a & ins b) := ⟨by fine2, by uses2, by uses2⟩
  have s {z y : Nat} (hz : G z = some .ind) (hy : G y = some .ind) : D (A2 (shift a & ins b) ⇒ at' z a & at' y b) := by
    have := spec2 K sup hc hz hy
    simpa only [at2_neg, at2_disj, at2_out, at2_inn] using this
  refine K.iff sup (by fine2) (by fine2) (gen2 K sup hc fun z y hz hy => ?_)
    (compC K sup (by fine2) (by fine2) (by fine2) n (allI K sup oa fun z hz => ?_) (allI K sup ob fun z hz => ?_))
  · inst2
    exact K.mono_conj sup (by fine2) (by fine2) (ha.at' hz) (hb.at' hy) (K.spec sup hz ha oa) (K.spec sup hy hb ob)
  · have x := ha.at' hz; have y := hb.at' hz
    exact K.syl sup (by fine2) (by fine) x (s hz hz) (K.pc sup x y x x (free_3_26 v0 v1))
  · have x := ha.at' hz; have y := hb.at' hz
    exact K.syl sup (by fine2) (by fine) y (s hz hz) (K.pc sup x y x x (free_3_27 v0 v1))

/-- ∗11·57, given ∗1·2 at ∼(x).φx. Printed: ∗11·56 and ∗4·24. As PM remarks,
    (x).φx and (y).φy are one proposition; here they are one formula. -/
theorem pm1157 (K : Kit G D) (ha : Body G a) (oa : GenX.Uses 0 a) (n : C D (.neg (every a))) :
    D (every a ⇔ A2 (shift a & ins a)) := by
  have hc : B2 G (shift a & ins a) := ⟨by fine2, by uses2, by uses2⟩
  have hA : Fine G (every a) := by fine2
  refine K.iff sup hA (by fine2) (gen2 K sup hc fun z y hz hy => ?_) (allI K sup oa fun z hz => ?_)
  · inst2
    exact compC K sup hA (ha.at' hz) (ha.at' hy) n (K.spec sup hz ha oa) (K.spec sup hy ha oa)
  · have s := spec2 K sup hc hz hz
    simp only [at2_neg, at2_disj, at2_out, at2_inn] at s
    have x := ha.at' hz
    exact K.syl sup (by fine2) (by fine) x s (K.pc sup x x x x (free_3_26 v0 v1))

/-- ∗11·58, given ∗1·2 at each ∼φz. Printed: ∗11·54 and ∗4·24. -/
theorem pm1158 (K : Kit G D) (ha : Body G a) (oa : GenX.Uses 0 a)
    (n : ∀ z, G z = some .ind → C D (.neg (at' z a))) : D (ex a ⇔ E2 (shift a & ins a)) := by
  have hc : B2 G (shift a & ins a) := ⟨by fine2, by uses2, by uses2⟩
  refine K.iff sup (by fine2) (by fine2) (exElim K sup oa fun z hz => ?_) (elim2 K sup hc fun z y hz hy => ?_)
  · have x := ha.at' hz
    have s := exI2 K sup hc hz hz
    simp only [at2_neg, at2_disj, at2_out, at2_inn] at s
    exact K.syl sup x (by fine) (by fine2) (compC K sup x x x (n z hz) (K.id' sup x) (K.id' sup x)) s
  · have x := ha.at' hz; have x' := ha.at' hy
    inst2
    exact K.syl sup (by fine) x (by fine2) (K.pc sup x x' x x (free_3_26 v0 v1)) (K.exI hz ha)

/-- ∗11·59, given ∗1·2 at ∼(x).φx ⊃ ψx and at each ∼φz. Printed: ∗11·57, ∗3·47,
    ∗11·32, ∗11·1 with y for x, ∗4·24 and ∗10·11·21. -/
theorem pm1159 (K : Kit G D) (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (_ob : GenX.Uses 0 b)
    (n : C D (.neg (every (a ⇒ b)))) (m : ∀ z, G z = some .ind → C D (.neg (at' z a))) :
    D (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) := by
  have hc : B2 G (shift a & ins a ⇒ shift b & ins b) := ⟨by fine2, by uses2, by uses2⟩
  have hi : Body G (a ⇒ b) := by fine2
  have oi : GenX.Uses 0 (a ⇒ b) := by uses2
  refine K.iff sup (by fine2) (by fine2) (gen2 K sup hc fun z y hz hy => ?_) (allI K sup oi fun z hz => ?_)
  · have x := ha.at' hz; have x' := ha.at' hy; have w := hb.at' hz; have w' := hb.at' hy
    inst2
    exact K.syl sup (by fine2) (by fine) (by fine)
      (compC K sup (by fine2) (hi.at' hz) (hi.at' hy) n (K.spec sup hz hi oi) (K.spec sup hy hi oi))
      (K.pc sup x x' w w' (free_3_47 v0 v1 v2 v3))
  · have x := ha.at' hz; have w := hb.at' hz
    have s := spec2 K sup hc hz hz
    simp only [at2_neg, at2_disj, at2_out, at2_inn] at s
    have dup := compC K sup x x x (m z hz) (K.id' sup x) (K.id' sup x)
    refine K.syl sup (by fine2) (by fine) (by fine) s ?_
    exact K.mono_disj sup (p := .neg (at' z a & at' z a)) (r := .neg (at' z a)) (by fine) (by fine) (by fine) w
      (K.transp sup x (by fine) dup) (K.pc sup w w w w (free_3_26 v0 v1))

/-! ## ∗11·6 to ∗11·71 -/

/-- ∗11·6, by ∗10·35, ∗11·23, ∗11·341 with Perm, and ∗10·35. χ is a function
    of x and ψ of y. -/
theorem pm116 (hu : B2 G u) (hc : Body G c) (oc : GenX.Uses 0 c) (hb : Body G b) (ob : GenX.Uses 0 b) :
    XTrace G (ex (ex (u & ins b) & c) ⇔ ex (ex (swap u & ins c) & b)) := by
  have hs : B2 G (swap u) := ⟨by fine2, by uses2, by uses2⟩
  have pull {f : F} {e : F} (hf : B2 G f) (he : Body G e) (oe : GenX.Uses 0 e) :
      XTrace G (ex (ex f & e) ⇔ E2 (f & shift e)) := by
    refine kitX.iff_symm sup (by fine2) (by fine2) ?_
    refine congB kitX sup exist (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
    inst2
    exact comm_ex sup (he.at' hz) (hf.p.inner hz) (uses_inner hf.i)
  have h1 := pull (f := u & ins b) ⟨by fine2, by uses2, by uses2⟩ hc oc
  have h3 := pull (f := swap u & ins c) ⟨by fine2, by uses2, by uses2⟩ hb ob
  have hL : B2 G ((u & ins b) & shift c) := ⟨by fine2, by uses2, by uses2⟩
  have hR : B2 G ((swap u & ins c) & shift b) := ⟨by fine2, by uses2, by uses2⟩
  have h2 : XTrace G (E2 (swap ((u & ins b) & shift c)) ⇔ E2 ((swap u & ins c) & shift b)) := by
    refine cong2 kitX sup exist exist ⟨by fine2, uses_swap0 hL.o, uses_swap1 hL.i⟩ hR fun z y hz hy => ?_
    have x := hu.p.at hy hz; have q := hb.at' hz; have r := hc.at' hy
    rw [at2_swap]
    inst2
    refine kitX.iff_trans sup (q := at2 y z u & (at' z b & at' y c)) (by fine) (by fine) (by fine)
      (kitX.pc sup x q r r (free_4_32 v0 v1 v2)) ?_
    refine kitX.iff_trans sup (q := at2 y z u & (at' y c & at' z b)) (by fine) (by fine) (by fine)
      (kitX.cong_conj sup x (by fine) x (by fine) (kitX.iff_refl sup x) (kitX.pc sup q r r r (free_4_3 v0 v1))) ?_
    exact kitX.iff_symm sup (by fine) (by fine) (kitX.pc sup x r q q (free_4_32 v0 v1 v2))
  have fs : Fine G (E2 (swap ((u & ins b) & shift c))) :=
    Fine.bind exist (P2.bind exist (hL.p.swap) (uses_swap0 hL.o)) (uses_swap1 hL.i)
  exact kitX.iff_trans sup (by fine2) (by fine2) (by fine2) h1
    (kitX.iff_trans sup (by fine2) fs (by fine2) (pm1123 sup hL)
      (kitX.iff_trans sup fs (by fine2) (by fine2) h2
        (kitX.iff_symm sup (by fine2) (by fine2) h3)))

/-- ∗11·61, by ∗11·26, ∗10·37 and ∗10·11·27. In the hypothesis y is the outer
    variable, so ψ(x, y) is `swap v` there. -/
theorem pm1161 (ha : Body G a) (oa : GenX.Uses 0 a) (hv : B2 G v) :
    XTrace G (ex (every (ins a ⇒ swap v)) ⇒ every (a ⇒ ex v)) := by
  have hm : B2 G (ins a ⇒ swap v) := ⟨by fine2, by uses2, by uses2⟩
  have s := pm1126 sup hm
  have e : swap (ins a ⇒ swap v) = (shift a ⇒ v) := by
    show F.disj (.neg (swap (ins a))) (swap (swap v)) = _
    rw [swap_swap]
    have : applyF swapA (applyF (under weak) a) = applyF weak a :=
      comp_formula ⟨fun _ => rfl, fun i => by
        match i with
        | 0 => rfl
        | _+1 => rfl⟩ a
    show F.disj (.neg (applyF swapA (applyF (under weak) a))) v = _
    rw [this]
  rw [e] at s
  refine kitX.syl sup (by fine2) (by fine2) (by fine2) s ?_
  refine monoAll kitX sup (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
  inst2
  exact kitX.fwd sup (by have := hv.p.inner hz; have := uses_inner (z := z) hv.i; have := ha.at' hz; fine2)
    (by have := hv.p.inner hz; have := uses_inner (z := z) hv.i; have := ha.at' hz; fine2)
    (pm1037 sup (ha.at' hz) (hv.p.inner hz) (uses_inner hv.i))

/-- ∗11·62, by ∗4·87, ∗11·11·33 and ∗10·21·11·271. -/
theorem pm1162 (ha : Body G a) (oa : GenX.Uses 0 a) (hv : B2 G v) (hw : B2 G w) :
    XTrace G (A2 (shift a & v ⇒ w) ⇔ every (a ⇒ every (v ⇒ w))) := by
  refine kitX.iff_trans sup (q := A2 (shift a ⇒ v ⇒ w)) (by fine2) (by fine2) (by fine2) ?_ ?_
  · refine cong2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => ?_
    have x := ha.at' hz; have q := hv.p.at hz hy; have r := hw.p.at hz hy
    inst2
    exact kitX.iff sup (by fine) (by fine) (kitX.pc sup x q r r (free_3_3 v0 v1 v2))
      (kitX.pc sup x q r r (free_3_31 v0 v1 v2))
  · refine congB kitX sup univ (by fine2) (by fine2) (by uses2) (by uses2) fun z hz => ?_
    inst2
    have i := uses_inner (z := z) hv.i
    exact pm1021 sup (ha.at' hz) (u := inner z v ⇒ inner z w) (by fine2) (by uses2)

/-- ∗11·63, by ∗2·21, ∗11·11, ∗11·32 and ∗11·25. -/
theorem pm1163 (hu : B2 G u) (hv : B2 G v) : XTrace G (.neg (E2 u) ⇒ A2 (u ⇒ v)) :=
  kitX.syl sup (q := A2 (.neg u)) (by fine2) (by fine2) (by fine2)
    (kitX.fwd sup (by fine2) (by fine2) (pm1125 sup hu))
    (mono2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun _ _ hz hy =>
      kitX.pc sup (hu.p.at hz hy) (hv.p.at hz hy) (hu.p.at hz hy) (hu.p.at hz hy) (free_2_21 v0 v1))

/-- ∗11·7, given ∗1·2 at (∃x, y).φ. Printed: ∗11·41, ∗11·23 and ∗4·25. -/
theorem pm117 (K : Kit G D) (hu : B2 G u) (n : C D (E2 u)) : D (E2 (u ∨' swap u) ⇔ E2 u) := by
  have hs : B2 G (swap u) := ⟨by fine2, by uses2, by uses2⟩
  have hd : B2 G (u ∨' swap u) := ⟨by fine2, by uses2, by uses2⟩
  refine K.iff sup (by fine2) (by fine2) (elim2 K sup hd fun z y hz hy => ?_)
    (mono2 K sup exist exist hu hd fun z y hz hy => ?_)
  · have x := hu.p.at hz hy; have x' := hu.p.at hy hz
    inst2
    exact caseC K sup (by fine2) x x' n (exI2 K sup hu hz hy) (exI2 K sup hu hy hz)
  · have x := hu.p.at hz hy; have x' := hu.p.at hy hz
    inst2
    exact K.pc sup x x' x x (free_2_2 v0 v1)

/-- ∗11·71, (3)–(4): (∃w).χw, (z, w).φz.χw ⊃ ψz.θw and φz give ψz. -/
theorem pm1171_half (ha : Body G a) (hc : Body G c) (hb : Body G b) (hd : Body G d)
    (oa : GenX.Uses 0 a) (oc : GenX.Uses 0 c) (_ob : GenX.Uses 0 b) (_od : GenX.Uses 0 d) :
    XTrace G (ex c ⇒ A2 (shift a & ins c ⇒ shift b & ins d) ⇒ every (a ⇒ b)) ∧
    XTrace G (ex a ⇒ A2 (shift a & ins c ⇒ shift b & ins d) ⇒ every (c ⇒ d)) := by
  have hR : B2 G (shift a & ins c ⇒ shift b & ins d) := ⟨by fine2, by uses2, by uses2⟩
  have fR : Fine G (A2 (shift a & ins c ⇒ shift b & ins d)) := by fine2
  have s {z y : Nat} (hz : G z = some .ind) (hy : G y = some .ind) :
      XTrace G (A2 (shift a & ins c ⇒ shift b & ins d) ⇒ at' z a & at' y c ⇒ at' z b & at' y d) := by
    have := spec2 kitX sup hR hz hy
    simpa only [at2_neg, at2_disj, at2_out, at2_inn] using this
  constructor
  · refine exElim kitX sup oc fun y hy => ?_
    have qc := hc.at' hy; have qd := hd.at' hy
    refine kitX.comm sup fR qc (by fine2) (kitX.exp sup fR qc (by fine2) ?_)
    refine allI kitX sup (by uses2) fun z hz => ?_
    have x := ha.at' hz; have b' := hb.at' hz
    refine kitX.imp sup fR qc (by fine2) (kitX.syl sup fR (by fine) (by fine) (s hz hy) ?_)
    -- (φz.χy ⊃ ψz.θy) ⊃ (χy ⊃ (φz ⊃ ψz))
    refine kitX.syl sup (q := at' z a & at' y c ⇒ at' z b) (by fine) (by fine) (by fine)
      (kitX.mono_disj sup (p := .neg (at' z a & at' y c)) (r := .neg (at' z a & at' y c)) (by fine) (by fine) (by fine) b'
        (kitX.id' sup (by fine)) (kitX.pc sup b' qd b' b' (free_3_26 v0 v1))) ?_
    exact kitX.syl sup (q := at' z a ⇒ at' y c ⇒ at' z b) (by fine) (by fine) (by fine)
      (kitX.pc sup x qc b' b' (free_3_3 v0 v1 v2)) (kitX.pc sup x qc b' b' (free_2_04 v0 v1 v2))
  · refine exElim kitX sup oa fun y hy => ?_
    have qa := ha.at' hy; have qb := hb.at' hy
    refine kitX.comm sup fR qa (by fine2) (kitX.exp sup fR qa (by fine2) ?_)
    refine allI kitX sup (by uses2) fun z hz => ?_
    have x := hc.at' hz; have d' := hd.at' hz
    refine kitX.imp sup fR qa (by fine2) (kitX.syl sup fR (by fine) (by fine) (s hy hz) ?_)
    refine kitX.syl sup (q := at' y a & at' z c ⇒ at' z d) (by fine) (by fine) (by fine)
      (kitX.mono_disj sup (p := .neg (at' y a & at' z c)) (r := .neg (at' y a & at' z c)) (by fine) (by fine) (by fine) d'
        (kitX.id' sup (by fine)) (kitX.pc sup qb d' d' d' (free_3_27 v0 v1))) ?_
    exact kitX.pc sup qa x d' d' (free_3_3 v0 v1 v2)

/-- ∗11·71, given ∗1·2 at ∼(z, w).φz.χw ⊃ ψz.θw. Printed: ∗10·1, ∗3·47, ∗11·11·3;
    ∗10·1·28·35, ∗10·11·21; ∗3·47, Comp. -/
theorem pm1171 (K : Kit G D) (ha : Body G a) (hc : Body G c) (hb : Body G b) (hd : Body G d)
    (oa : GenX.Uses 0 a) (oc : GenX.Uses 0 c) (ob : GenX.Uses 0 b) (od : GenX.Uses 0 d)
    (n : C D (.neg (A2 (shift a & ins c ⇒ shift b & ins d)))) :
    D (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) := by
  have hR : B2 G (shift a & ins c ⇒ shift b & ins d) := ⟨by fine2, by uses2, by uses2⟩
  have fR : Fine G (A2 (shift a & ins c ⇒ shift b & ins d)) := by fine2
  have fH : Fine G (ex a & ex c) := by fine2
  have fL : Fine G (every (a ⇒ b) & every (c ⇒ d)) := by fine2
  have l2 : D (every (a ⇒ b) & every (c ⇒ d) ⇒ A2 (shift a & ins c ⇒ shift b & ins d)) := by
    refine gen2 K sup hR fun z y hz hy => ?_
    have x := ha.at' hz; have q := hc.at' hy; have r := hb.at' hz; have s := hd.at' hy
    inst2
    refine K.syl sup fL (by fine) (by fine) (K.ofX (kitX.mono_conj sup (by fine2) (by fine2)
      (r := at' z a ⇒ at' z b) (s := at' y c ⇒ at' y d) (by fine) (by fine)
      (pm101 sup (u := a ⇒ b) hz (by fine) (by uses2)) (pm101 sup (u := c ⇒ d) hy (by fine) (by uses2)))) ?_
    exact K.pc sup x q r s (free_3_47 v0 v1 v2 v3)
  have ⟨h5, h6⟩ := pm1171_half sup ha hc hb hd oa oc ob od
  -- (7): H and R give both factors. R is used twice, H once.
  have dup : D (A2 (shift a & ins c ⇒ shift b & ins d) ⇒
      A2 (shift a & ins c ⇒ shift b & ins d) & A2 (shift a & ins c ⇒ shift b & ins d)) :=
    compC K sup fR fR fR n (K.id' sup fR) (K.id' sup fR)
  have l7 : D (ex a & ex c ⇒ A2 (shift a & ins c ⇒ shift b & ins d) ⇒ every (a ⇒ b) & every (c ⇒ d)) := by
    have e1 := K.ofX (kitX.syl sup fH (q := ex c & ex a) (by fine2) (by fine2)
      (kitX.pc sup (p := ex a) (q := ex c) (r := ex a) (s := ex a) (by fine2) (by fine2) (by fine2) (by fine2) (free_3_22 v0 v1))
      (kitX.mono_conj sup (by fine2) (by fine2) (by fine2) (by fine2) h5 h6))
    refine K.syl sup fH (by fine2) (by fine2) e1 ?_
    refine K.syl sup (by fine2) (q := A2 (shift a & ins c ⇒ shift b & ins d) & A2 (shift a & ins c ⇒ shift b & ins d) ⇒
      every (a ⇒ b) & every (c ⇒ d)) (by fine2) (by fine2)
      (K.pc sup fR fR (r := every (a ⇒ b)) (s := every (c ⇒ d)) (by fine2) (by fine2) (free_3_47 v0 v1 v2 v3)) ?_
    exact K.mono_disj sup (by fine2) fL fR.neg fL (K.transp sup fR (by fine2) dup) (K.id' sup fL)
  have pack : D ((every (a ⇒ b) & every (c ⇒ d) ⇒ A2 (shift a & ins c ⇒ shift b & ins d)) ⇒
      (A2 (shift a & ins c ⇒ shift b & ins d) ⇒ every (a ⇒ b) & every (c ⇒ d)) ⇒
      (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) :=
    K.pc sup (p := every (a ⇒ b) & every (c ⇒ d) ⇒ A2 (shift a & ins c ⇒ shift b & ins d))
      (q := A2 (shift a & ins c ⇒ shift b & ins d) ⇒ every (a ⇒ b) & every (c ⇒ d)) (r := ex a) (s := ex a)
      (by fine2) (by fine2) (by fine2) (by fine2) (free_3_2 v0 v1)
  exact K.syl sup fH (by fine2) (by fine2) l7 (K.mp l2 pack)

/-! ## The two instances of each entry that needs ∗1·2 -/

theorem conG (h : Fine G p) : C (GTrace G) p := con_generalG sup _ p (Nat.le_refl _) h.ready h.good

/-- ∗1·2 at ∼(x, y).φ in `XTrace`, for a quantifier-free φ. -/
theorem conNA (hu : B2 G u) (pl : Plain u) : C (XTrace G) (.neg (A2 u)) := by
  have hn : B2 G (.neg u) := ⟨by fine2, hu.i, hu.o⟩
  exact con_eqv kitX sup (by fine2) (by fine2) (negA2 sup hu) (con_ee sup hn.bn pl)

theorem pm1131E (hu : B2 G u) (hv : B2 G v) (lu : Plain u) (lv : Plain v) :
    XTrace G (A2 u & A2 v ⇔ A2 (u & v)) :=
  pm1131 sup kitX hu hv (conNA sup ⟨by fine2, by uses2, by uses2⟩ ⟨lu, lv⟩)
theorem pm1133G (hu : B2 G u) (hv : B2 G v) : GTrace G (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) :=
  pm1133 sup kitG hu hv (conG sup (by fine2))
theorem pm1133E (hu : B2 G u) (hv : B2 G v) (lu : Plain u) (lv : Plain v) :
    XTrace G (A2 (u ⇔ v) ⇒ (A2 u ⇔ A2 v)) :=
  pm1133 sup kitX hu hv (conNA sup ⟨by fine2, by uses2, by uses2⟩ ⟨⟨lu, lv⟩, ⟨lv, lu⟩⟩)
theorem pm11341G (hu : B2 G u) (hv : B2 G v) : GTrace G (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) :=
  pm11341 sup kitG hu hv (conG sup (by fine2))
theorem pm11341E (hu : B2 G u) (hv : B2 G v) (lu : Plain u) (lv : Plain v) :
    XTrace G (A2 (u ⇔ v) ⇒ (E2 u ⇔ E2 v)) :=
  pm11341 sup kitX hu hv (conNA sup ⟨by fine2, by uses2, by uses2⟩ ⟨⟨lu, lv⟩, ⟨lv, lu⟩⟩)
theorem pm11391E (hu : B2 G u) (hv : B2 G v) (hw : B2 G w) (lu : Plain u) (lv : Plain v) (lw : Plain w) :
    XTrace G (A2 (u ⇒ v) & A2 (u ⇒ w) ⇔ A2 (u ⇒ v & w)) := by
  refine kitX.iff_trans sup (q := A2 ((u ⇒ v) & (u ⇒ w))) (by fine2) (by fine2) (by fine2)
    (pm1131E sup (u := u ⇒ v) (v := u ⇒ w) ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ ⟨lu, lv⟩ ⟨lu, lw⟩) ?_
  refine cong2 kitX sup univ univ ⟨by fine2, by uses2, by uses2⟩ ⟨by fine2, by uses2, by uses2⟩ fun z y hz hy => ?_
  exact .base (pcP (hu.p.at hz hy) (hv.p.at hz hy) (hw.p.at hz hy) (hw.p.at hz hy)
    (plain_app pairA_plain lu) (plain_app pairA_plain lv) (plain_app pairA_plain lw) (plain_app pairA_plain lw)
    (Principia.PM_4_76 v0 v1 v2))
theorem pm1141G (hu : B2 G u) (hv : B2 G v) : GTrace G (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) :=
  pm1141 sup kitG hu hv (conG sup (by fine2))
theorem pm1141E (hu : B2 G u) (hv : B2 G v) (lu : Plain u) (lv : Plain v) :
    XTrace G (E2 u ∨' E2 v ⇔ E2 (u ∨' v)) :=
  pm1141 sup kitX hu hv (con_ee sup (hu.bn.disj hv.bn) ⟨lu, lv⟩)
theorem pm1147G (hp : Fine G p) (hu : B2 G u) : GTrace G (A2 (s2 p & u) ⇔ p & A2 u) :=
  pm1147 sup kitG hp hu (conG sup (by fine2))
theorem pm1147E (hp : Fine G p) (hu : B2 G u) (lp : Plain p) (lu : Plain u) :
    XTrace G (A2 (s2 p & u) ⇔ p & A2 u) :=
  pm1147 sup kitX hp hu (conNA sup ⟨by fine2, by uses2, by uses2⟩
    ⟨plain_app plainAct_weak (plain_app plainAct_weak lp), lu⟩)
theorem pm1156G (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) :
    GTrace G (every a & every b ⇔ A2 (shift a & ins b)) :=
  pm1156 sup kitG ha hb oa ob (conG sup (by fine2))
theorem pm1156E (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) :
    XTrace G (every a & every b ⇔ A2 (shift a & ins b)) :=
  pm1156 sup kitX ha hb oa ob (conNA sup ⟨by fine2, by uses2, by uses2⟩
    ⟨plain_app plainAct_weak la, plain_app (plainAct_under plainAct_weak) lb⟩)
theorem pm1157G (ha : Body G a) (oa : GenX.Uses 0 a) : GTrace G (every a ⇔ A2 (shift a & ins a)) :=
  pm1157 sup kitG ha oa (conG sup (by fine2))
theorem pm1157E (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : XTrace G (every a ⇔ A2 (shift a & ins a)) :=
  pm1157 sup kitX ha oa (con_one sup (Z := .neg (every a)) (qb (q := univ) la) (by fine2))
theorem pm1158G (ha : Body G a) (oa : GenX.Uses 0 a) : GTrace G (ex a ⇔ E2 (shift a & ins a)) :=
  pm1158 sup kitG ha oa fun _ hz => conG sup (ha.at' hz).neg
theorem pm1158E (ha : Body G a) (oa : GenX.Uses 0 a) (la : Plain a) : XTrace G (ex a ⇔ E2 (shift a & ins a)) :=
  pm1158 sup kitX ha oa fun z hz => .base (.pm12 (show Plain (.neg (at' z a)) from inst_plain la z) (ha.at' hz).neg.ready)
theorem pm1159G (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) :
    GTrace G (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) :=
  pm1159 sup kitG ha hb oa ob (conG sup (by fine2)) fun _ hz => conG sup (ha.at' hz).neg
theorem pm1159E (ha : Body G a) (hb : Body G b) (oa : GenX.Uses 0 a) (ob : GenX.Uses 0 b) (la : Plain a) (lb : Plain b) :
    XTrace G (every (a ⇒ b) ⇔ A2 (shift a & ins a ⇒ shift b & ins b)) :=
  pm1159 sup kitX ha hb oa ob
    (con_one sup (Z := .neg (every (a ⇒ b))) (qb (q := univ) (u := a ⇒ b) ⟨la, lb⟩) (by fine2))
    fun z hz => .base (.pm12 (show Plain (.neg (at' z a)) from inst_plain la z) (ha.at' hz).neg.ready)
theorem pm117G (hu : B2 G u) : GTrace G (E2 (u ∨' swap u) ⇔ E2 u) := pm117 sup kitG hu (conG sup (by fine2))
theorem pm117E (hu : B2 G u) (lu : Plain u) : XTrace G (E2 (u ∨' swap u) ⇔ E2 u) :=
  pm117 sup kitX hu (con_ee sup hu.bn lu)
theorem pm1171G (ha : Body G a) (hc : Body G c) (hb : Body G b) (hd : Body G d)
    (oa : GenX.Uses 0 a) (oc : GenX.Uses 0 c) (ob : GenX.Uses 0 b) (od : GenX.Uses 0 d) :
    GTrace G (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) :=
  pm1171 sup kitG ha hc hb hd oa oc ob od (conG sup (by fine2))
theorem pm1171E (ha : Body G a) (hc : Body G c) (hb : Body G b) (hd : Body G d)
    (oa : GenX.Uses 0 a) (oc : GenX.Uses 0 c) (ob : GenX.Uses 0 b) (od : GenX.Uses 0 d)
    (la : Plain a) (lc : Plain c) (lb : Plain b) (ld : Plain d) :
    XTrace G (ex a & ex c ⇒ (every (a ⇒ b) & every (c ⇒ d) ⇔ A2 (shift a & ins c ⇒ shift b & ins d))) :=
  pm1171 sup kitX ha hc hb hd oa oc ob od (conNA sup ⟨by fine2, by uses2, by uses2⟩
    ⟨⟨plain_app plainAct_weak la, plain_app (plainAct_under plainAct_weak) lc⟩,
      ⟨plain_app plainAct_weak lb, plain_app (plainAct_under plainAct_weak) ld⟩⟩)

/-! ## In `Trace` itself -/

omit sup in
/-- ∗11·36 in `Trace`, at a quantifier-free matrix: ∗9·1 twice, then ∗9·06
    twice, backwards. -/
theorem pm1136_trace (hu : B2 G u) (pl : Plain u) (hz : G z = some .ind) (hy : G y = some .ind) :
    Trace G .original (at2 z y u ⇒ E2 u) := by
  have f := hu.p.at hz hy
  have pf : Plain (at2 z y u) := plain_app pairA_plain pl
  have i : Trace G .original (at2 z y u ⇒ at2 z y u) := .pm21 pf f.ready
  have b := hu.p.inner hz
  have hn := f.neg
  have b1 : BodyAt G .ind (.disj (shift (.neg (at2 z y u))) (inner z u)) := ((Body.shift hn).disj b).body
  have s1 := Trace.pm91 (G := G) hy b1
  rw [show instantiateF (free y) (.disj (shift (.neg (at2 z y u))) (inner z u)) = (at2 z y u ⇒ at2 z y u) by
    show F.disj (at' y (shift (.neg (at2 z y u)))) (at' y (inner z u)) = _; rw [at_shift, at_inner]] at s1
  have t1 := Trace.detach i s1
  have b2 : BodyAt G .ind (ex (.disj (s2 (.neg (at2 z y u))) u)) := by
    have : Body G (ex (.disj (s2 (.neg (at2 z y u))) u)) := P2.bind exist ((P2.con hn).disj hu.p) (.inr hu.i)
    exact this.body
  have s2' := Trace.pm91 (G := G) hz b2
  rw [show instantiateF (free z) (ex (.disj (s2 (.neg (at2 z y u))) u)) =
      ex (.disj (shift (.neg (at2 z y u))) (inner z u)) by
    show ex (F.disj (inner z (s2 (.neg (at2 z y u)))) (inner z u)) = _; rw [inner_out, at_shift]] at s2'
  have t2 := Trace.detach t1 s2'
  have p1 : Plain (.neg (at2 z y u)) := pf
  exact .context (.root (.d06 p1)) (.context (.binder (.root (.d06 (plain_app plainAct_weak p1)))) t2)

omit sup in
/-- ∗11·1 in `Trace`, at a quantifier-free matrix. -/
theorem pm111_trace (hu : B2 G u) (pl : Plain u) (hz : G z = some .ind) (hy : G y = some .ind) :
    Trace G .original (A2 u ⇒ at2 z y u) := by
  have f := hu.p.at hz hy
  have pf : Plain (at2 z y u) := plain_app pairA_plain pl
  have i : Trace G .original (at2 z y u ⇒ at2 z y u) := .pm21 pf f.ready
  have b := hu.p.inner hz
  have b1 : BodyAt G .ind (.disj (.neg (inner z u)) (shift (at2 z y u))) := (b.neg.disj (Body.shift f)).body
  have s1 := Trace.pm91 (G := G) hy b1
  rw [show instantiateF (free y) (.disj (.neg (inner z u)) (shift (at2 z y u))) = (at2 z y u ⇒ at2 z y u) by
    show F.disj (.neg (at' y (inner z u))) (at' y (shift (at2 z y u))) = _; rw [at_shift, at_inner]] at s1
  have t1 := Trace.detach i s1
  have b2 : BodyAt G .ind (ex (.disj (.neg u) (s2 (at2 z y u)))) := by
    have : Body G (ex (.disj (.neg u) (s2 (at2 z y u)))) := P2.bind exist (hu.p.neg.disj (P2.con f)) (.inl hu.i)
    exact this.body
  have s2' := Trace.pm91 (G := G) hz b2
  rw [show instantiateF (free z) (ex (.disj (.neg u) (s2 (at2 z y u)))) =
      ex (.disj (.neg (inner z u)) (shift (at2 z y u))) by
    show ex (F.disj (.neg (inner z u)) (inner z (s2 (at2 z y u)))) = _; rw [inner_out, at_shift]] at s2'
  have t2 := Trace.detach t1 s2'
  exact .context (.left (.root .d01)) (.context (.root (.d05 pf))
    (.context (.binder (.left (.root .d01))) (.context (.binder (.root (.d05 (plain_app plainAct_weak pf)))) t2)))

end star11
end M2.SectionB.S11

#print axioms M2.SectionB.S11.P2.neg
#print axioms M2.SectionB.S11.P2.disj
#print axioms M2.SectionB.S11.P2.bn
#print axioms M2.SectionB.S11.B2.bn
#print axioms M2.SectionB.S11.Bn_some
#print axioms M2.SectionB.S11.Bn_none
#print axioms M2.SectionB.S11.body_ty
#print axioms M2.SectionB.S11.P2.out
#print axioms M2.SectionB.S11.P2.inn
#print axioms M2.SectionB.S11.P2.con
#print axioms M2.SectionB.S11.P2.swap
#print axioms M2.SectionB.S11.P2.bind
#print axioms M2.SectionB.S11.P2.inner
#print axioms M2.SectionB.S11.P2.at
#print axioms M2.SectionB.S11.pairA_plain
#print axioms M2.SectionB.S11.uses_out
#print axioms M2.SectionB.S11.uses_inn
#print axioms M2.SectionB.S11.uses_swap0
#print axioms M2.SectionB.S11.uses_swap1
#print axioms M2.SectionB.S11.uses_inner
#print axioms M2.SectionB.S11.uses_neg
#print axioms M2.SectionB.S11.uses_l
#print axioms M2.SectionB.S11.uses_r
#print axioms M2.SectionB.S11.uses_bind
#print axioms M2.SectionB.S11.at_bind
#print axioms M2.SectionB.S11.inner_neg
#print axioms M2.SectionB.S11.inner_disj
#print axioms M2.SectionB.S11.at2_neg
#print axioms M2.SectionB.S11.at2_disj
#print axioms M2.SectionB.S11.inner_out
#print axioms M2.SectionB.S11.inner_inn
#print axioms M2.SectionB.S11.at2_out
#print axioms M2.SectionB.S11.at2_inn
#print axioms M2.SectionB.S11.swap_swap
#print axioms M2.SectionB.S11.mono2
#print axioms M2.SectionB.S11.cong2
#print axioms M2.SectionB.S11.gen2
#print axioms M2.SectionB.S11.elim2
#print axioms M2.SectionB.S11.spec2
#print axioms M2.SectionB.S11.exI2
#print axioms M2.SectionB.S11.con_eqv
#print axioms M2.SectionB.S11.pm111
#print axioms M2.SectionB.S11.pm1111
#print axioms M2.SectionB.S11.pm1112
#print axioms M2.SectionB.S11.pm1113
#print axioms M2.SectionB.S11.pm1114
#print axioms M2.SectionB.S11.pm112
#print axioms M2.SectionB.S11.pm1122
#print axioms M2.SectionB.S11.pm1123
#print axioms M2.SectionB.S11.pm1125
#print axioms M2.SectionB.S11.negA2
#print axioms M2.SectionB.S11.pm1126
#print axioms M2.SectionB.S11.act_scoped
#print axioms M2.SectionB.S11.all_ren
#print axioms M2.SectionB.S11.allsRen
#print axioms M2.SectionB.S11.exsRen
#print axioms M2.SectionB.S11.ren_back
#print axioms M2.SectionB.S11.allsPerm
#print axioms M2.SectionB.S11.exsPerm
#print axioms M2.SectionB.S11.rot_lt
#print axioms M2.SectionB.S11.rotB_lt
#print axioms M2.SectionB.S11.rot_back
#print axioms M2.SectionB.S11.bn_rot
#print axioms M2.SectionB.S11.pm1121
#print axioms M2.SectionB.S11.pm1124
#print axioms M2.SectionB.S11.pm1127
#print axioms M2.SectionB.S11.pm113
#print axioms M2.SectionB.S11.pm1131_conv
#print axioms M2.SectionB.S11.pm1131_printed
#print axioms M2.SectionB.S11.pm1131
#print axioms M2.SectionB.S11.pm1132
#print axioms M2.SectionB.S11.pm1134
#print axioms M2.SectionB.S11.eqvL
#print axioms M2.SectionB.S11.eqvR
#print axioms M2.SectionB.S11.pm1133
#print axioms M2.SectionB.S11.pm11341
#print axioms M2.SectionB.S11.pm1135
#print axioms M2.SectionB.S11.pm1136
#print axioms M2.SectionB.S11.twoHyp
#print axioms M2.SectionB.S11.pm1137
#print axioms M2.SectionB.S11.pm11371
#print axioms M2.SectionB.S11.pm1138
#print axioms M2.SectionB.S11.pm1139
#print axioms M2.SectionB.S11.pm11391G
#print axioms M2.SectionB.S11.pm114
#print axioms M2.SectionB.S11.pm11401
#print axioms M2.SectionB.S11.pm1141
#print axioms M2.SectionB.S11.pm1142
#print axioms M2.SectionB.S11.pm11421
#print axioms M2.SectionB.S11.pm1143
#print axioms M2.SectionB.S11.pm1144
#print axioms M2.SectionB.S11.pm1145
#print axioms M2.SectionB.S11.pm1146
#print axioms M2.SectionB.S11.pm1147
#print axioms M2.SectionB.S11.pm115a
#print axioms M2.SectionB.S11.pm115b
#print axioms M2.SectionB.S11.pm1151
#print axioms M2.SectionB.S11.pm1152
#print axioms M2.SectionB.S11.pm11521
#print axioms M2.SectionB.S11.pm1153
#print axioms M2.SectionB.S11.comm_ex
#print axioms M2.SectionB.S11.pm1154
#print axioms M2.SectionB.S11.pm1155
#print axioms M2.SectionB.S11.pm1156
#print axioms M2.SectionB.S11.pm1157
#print axioms M2.SectionB.S11.pm1158
#print axioms M2.SectionB.S11.pm1159
#print axioms M2.SectionB.S11.pm116
#print axioms M2.SectionB.S11.pm1161
#print axioms M2.SectionB.S11.pm1162
#print axioms M2.SectionB.S11.pm1163
#print axioms M2.SectionB.S11.pm117
#print axioms M2.SectionB.S11.pm1171_half
#print axioms M2.SectionB.S11.pm1171
#print axioms M2.SectionB.S11.conG
#print axioms M2.SectionB.S11.conNA
#print axioms M2.SectionB.S11.pm1131E
#print axioms M2.SectionB.S11.pm1133G
#print axioms M2.SectionB.S11.pm1133E
#print axioms M2.SectionB.S11.pm11341G
#print axioms M2.SectionB.S11.pm11341E
#print axioms M2.SectionB.S11.pm11391E
#print axioms M2.SectionB.S11.pm1141G
#print axioms M2.SectionB.S11.pm1141E
#print axioms M2.SectionB.S11.pm1147G
#print axioms M2.SectionB.S11.pm1147E
#print axioms M2.SectionB.S11.pm1156G
#print axioms M2.SectionB.S11.pm1156E
#print axioms M2.SectionB.S11.pm1157G
#print axioms M2.SectionB.S11.pm1157E
#print axioms M2.SectionB.S11.pm1158G
#print axioms M2.SectionB.S11.pm1158E
#print axioms M2.SectionB.S11.pm1159G
#print axioms M2.SectionB.S11.pm1159E
#print axioms M2.SectionB.S11.pm117G
#print axioms M2.SectionB.S11.pm117E
#print axioms M2.SectionB.S11.pm1171G
#print axioms M2.SectionB.S11.pm1171E
#print axioms M2.SectionB.S11.pm1136_trace
#print axioms M2.SectionB.S11.pm111_trace
