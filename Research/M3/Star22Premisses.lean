import Research.M3.Star22
/-
CC-141, CC-142 · What ∗22 needs, as against what PM's route to it uses.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

In `Star22` the route to ∗22·33·34·35 is ∗20·3 at "x ∈ α . x ∈ β" and so on, hence ∗12·1 there.
These functions contain an apparent variable (the φ of ∗20·01). But whatever ψ may be, "x ∈ ẑ(ψz)"
is either ψ, when some predicative function has the extension of ψ, or else always false. So it is
enough that the predicative functions are closed under ∼ and ∧, which is `BoolAt`: comprehension at
two matrices, had from strict comprehension with *no* reducibility (`bool_strict`).

  `red_cap`, `red_cup`, `red_neg`   ∗12·1 at the functions of ∗22·02·03·04, from `BoolAt`
  `s22_33` … `s22_52`               ∗22·33·34·35·43·48·49·51·52 without ∗12·1, for any ψ, χ, θ
  `need_22_5`                       α ∩ α = α gives ∗12·1 at ψ back, so it is not free

These are ALTERNATIVE proofs: the first three are had from the completeness theorem, not from PM.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative
local notation "TY" => QTyped Predicative

/-- Predicative functions are closed under ∧ and ∼: ∗12·1 at "φ!x . θ!x" and "∼φ!x". -/
def BoolAt (G : RCtx) (Ax : RF → Prop) (as : Args) : Prop :=
  (∀ y z, G y = some (cl as) → G z = some (cl as) → RedAt G Ax as (.conj (lett as y) (lett as z))) ∧
  (∀ y, G y = some (cl as) → RedAt G Ax as (.neg (lett as y)))
/-- Strict comprehension gives it. No reducibility is used. -/
theorem bool_strict {as : Args} (pa : PredicativeA as) {r : RedMode} {ks : List Nat} : BoolAt G (Hist G .strict r ks) as := by
  have o : ∀ y, G y = some (cl as) → ordT G (pushN as rnil) (sp (lenA as) (free y)) ≤ maxOrder as + 1 := fun y hy =>
    sp_ord as (Nat.le_succ _) (by show look G y ≤ _; simp only [look, hy]; exact Nat.le_refl _)
  have w := predicativeA_wf _ pa
  constructor
  · intro y z hy hz
    exact red_matrix pa (ψ := .conj (lett as y) (lett as z)) ⟨⟨w, Nat.lt_succ_self _⟩, ⟨⟨_, sp_has as (.var hy)⟩, ⟨_, sp_has as (.var hz)⟩⟩, Nat.max_le.mpr ⟨o y hy, o z hz⟩⟩ ⟨trivial, trivial⟩
  · intro y hy
    exact red_matrix pa (ψ := .neg (lett as y)) ⟨⟨w, Nat.lt_succ_self _⟩, ⟨_, sp_has as (.var hy)⟩, o y hy⟩ trivial
section
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (bo : BoolAt G Ax as) {ψ χ θ η : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ) (hη : TY G (pushN as rnil) η)
theorem red_typed {p : RF} (pa : PredicativeA as) (h : TY G (pushN as rnil) p) : CTyped G rnil (.base (compN as (maxOrder as + 1) p)) := by
  have c := cv_typed (G := G) as rnil; have l := q_lN (as := as) h (cl as)
  exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
theorem tru_lett (as : Args) (σ ρ : Nat → M.D) (y : Nat) {l : List M.D} (h : M.Ls as l) : M.tru σ (lett as y) (pushL l ρ) ↔ M.tr (M.apL (σ y) l) :=
  ((agS_args as (σ y) ρ).mp ((agS_sp as (still_free σ ρ _ y)).mpr (co_refl _ _))) l h
include rich pa bo
/-- In a structure of the theory. -/
theorem bool_sem (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) :
    (∀ g h, M.S (cl as) g → M.S (cl as) h → ∃ k, M.S (cl as) k ∧ ∀ l, M.Ls as l → ((M.tr (M.apL g l) ∧ M.tr (M.apL h l)) ↔ M.tr (M.apL k l))) ∧
    (∀ g, M.S (cl as) g → ∃ k, M.S (cl as) k ∧ ∀ l, M.Ls as l → (¬ M.tr (M.apL g l) ↔ M.tr (M.apL k l))) := by
  have w := predicative_wf _ (cl_pred pa)
  obtain ⟨y, _, hy⟩ := rich (cl as) w 0
  obtain ⟨z, hz', hz⟩ := rich (cl as) w (y + 1)
  constructor
  · intro g h sg sh
    have m1 := mod_update m hy sg
    have m2 := mod_update m1 hz sh
    obtain ⟨k, sk, e⟩ := red_sem (bo.1 y z hy hz) v m2 σ
    refine ⟨k, sk, fun l hl => ?_⟩
    have e := (agS_args as k σ).mp e l hl
    rw [tru_conj, tru_lett as _ σ y hl, tru_lett as _ σ z hl] at e
    have n : y ≠ z := by omega
    simpa [n] using e
  · intro g sg
    have m1 := mod_update m hy sg
    obtain ⟨k, sk, e⟩ := red_sem (bo.2 y hy) v m1 σ
    refine ⟨k, sk, fun l hl => ?_⟩
    have e := (agS_args as k σ).mp e l hl
    have e : ¬ M.tru _ (lett as y) (pushL l σ) ↔ _ := e
    rw [tru_lett as _ σ y hl] at e
    simpa using e
/-- "x ∈ ẑ(ψz)" always has the extension of a predicative function. -/
theorem in_sem (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) (ψ : RF) :
    ∃ k, M.S (cl as) k ∧ ∀ l, M.Ls as l → (M.tru σ (inC as ψ) (pushL l ρ) ↔ M.tr (M.apL k l)) := by
  by_cases r : ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ
  · obtain ⟨g, sg, e⟩ := r
    exact ⟨g, sg, fun l hl => (in_iff hl ⟨g, sg, e⟩).trans ((agS_args as g ρ).mp e l hl)⟩
  · obtain ⟨y, _, hy⟩ := rich (cl as) (predicative_wf _ (cl_pred pa)) 0
    obtain ⟨c, d⟩ := bool_sem rich pa bo v m
    obtain ⟨g', sg', e'⟩ := d (σ y) (m y _ hy)
    obtain ⟨k, sk, e⟩ := c (σ y) g' (m y _ hy) sg'
    refine ⟨k, sk, fun l hl => ⟨fun t => ?_, fun t => ?_⟩⟩
    · obtain ⟨g, sg, a, _⟩ := (tru_in hl σ ρ ψ).mp t; exact (r ⟨g, sg, a⟩).elim
    · have q := (e l hl).mpr t; exact ((e' l hl).mpr q.2 q.1).elim
include cc
include hψ in
/-- **∗12·1 at "x ∼∈ α"**, for any α. -/
theorem red_neg : RedAt G Ax as (negM as ψ) := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) _)) rich cc (red_typed pa (ty_neg pa hψ)) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨g, sg, e⟩ := in_sem rich pa bo v m ρ ψ
  obtain ⟨k, sk, e'⟩ := (bool_sem rich pa bo v m).2 g sg
  exact ⟨k, sk, (agS_args as k ρ).mpr fun l hl => (not_congr (e l hl)).trans (e' l hl)⟩
include hψ hχ
/-- **∗12·1 at "x ∈ α . x ∈ β"**, for any α, β. -/
theorem red_cap : RedAt G Ax as (capM as ψ χ) := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) _)) rich cc (red_typed pa (ty_cap pa hψ hχ)) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨g, sg, e⟩ := in_sem rich pa bo v m ρ ψ
  obtain ⟨h, sh, f⟩ := in_sem rich pa bo v m ρ χ
  obtain ⟨k, sk, e'⟩ := (bool_sem rich pa bo v m).1 g h sg sh
  exact ⟨k, sk, (agS_args as k ρ).mpr fun l hl => (tru_conj _ _ _ _).trans ((and_congr (e l hl) (f l hl)).trans (e' l hl))⟩
/-- **∗12·1 at "x ∈ α .∨. x ∈ β"**, for any α, β. -/
theorem red_cup : RedAt G Ax as (cupM as ψ χ) := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) _)) rich cc (red_typed pa (ty_cup pa hψ hχ)) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨g, sg, e⟩ := in_sem rich pa bo v m ρ ψ
  obtain ⟨h, sh, f⟩ := in_sem rich pa bo v m ρ χ
  obtain ⟨c, d⟩ := bool_sem rich pa bo v m
  obtain ⟨g', sg', eg⟩ := d g sg
  obtain ⟨h', sh', eh⟩ := d h sh
  obtain ⟨u, su, eu⟩ := c g' h' sg' sh'
  obtain ⟨k, sk, ek⟩ := d u su
  refine ⟨k, sk, (agS_args as k ρ).mpr fun l hl => ?_⟩
  show (M.tru σ (inC as ψ) _ ∨ M.tru σ (inC as χ) _) ↔ _
  rw [e l hl, f l hl, ← ek l hl, ← eu l hl, ← eg l hl, ← eh l hl]
  by_cases a : M.tr (M.apL g l) <;> by_cases b : M.tr (M.apL h l) <;> simp [a, b]
variable (three : Three G Ax as) (mm : Leib G Ax as)
include three
/-- ∗22·33, ∗22·34 without ∗12·1. -/
theorem s22_33 : Pr G Ax (Coex as (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ))) := p22_33 pa three hψ hχ (red_cap rich cc pa bo hψ hχ)
theorem s22_34 : Pr G Ax (Coex as (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as χ))) := p22_34 pa three hψ hχ (red_cup rich cc pa bo hψ hχ)
omit hχ in
/-- ∗22·35 without ∗12·1. -/
theorem s22_35 : Pr G Ax (Coex as (inC as (negM as ψ)) (.neg (inC as ψ))) := p22_35 pa three hψ (red_neg rich cc pa bo hψ)
/-- ∗22·43. -/
theorem s22_43 : Pr G Ax (SubC as (capM as ψ χ) ψ) := p22_43 rich cc pa three hψ hχ (red_cap rich cc pa bo hψ hχ)
include hθ in
/-- ∗22·48. -/
theorem s22_48 : Pr G Ax (.imp (SubC as ψ χ) (SubC as (capM as ψ θ) (capM as χ θ))) := p22_48 rich cc pa three hψ hχ hθ (red_cap rich cc pa bo hψ hθ) (red_cap rich cc pa bo hχ hθ)
include hθ hη in
/-- ∗22·49. -/
theorem s22_49 : Pr G Ax (.imp (.conj (SubC as ψ χ) (SubC as θ η)) (SubC as (capM as ψ θ) (capM as χ η))) := p22_49 rich cc pa three hψ hχ hθ hη (red_cap rich cc pa bo hψ hθ) (red_cap rich cc pa bo hχ hη)
include mm
/-- **∗22·51 for any α, β, without ∗12·1**: both sides are products. -/
theorem s22_51 : Pr G Ax (Eq0 as (capM as ψ χ) (capM as χ ψ)) := p22_51 rich cc pa three mm hψ hχ (red_cap rich cc pa bo hψ hχ) (red_cap rich cc pa bo hχ hψ)
include hθ
/-- **∗22·52 for any α, β, γ, without ∗12·1.** -/
theorem s22_52 : Pr G Ax (Eq0 as (capM as (capM as ψ χ) θ) (capM as ψ (capM as χ θ))) :=
  have t1 := ty_cap (G := G) pa hψ hχ
  have t2 := ty_cap (G := G) pa hχ hθ
  p22_52 rich cc pa three mm hψ hχ hθ (red_cap rich cc pa bo hψ hχ) (red_cap rich cc pa bo hχ hθ) (red_cap rich cc pa bo t1 hθ) (red_cap rich cc pa bo hψ t2)
end

/-- **∗22·5 is not free**: α ∩ α = α gives back ∗12·1 at ψ, for whatever ψ. -/
theorem need_22_5 (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF} (hψ : TY G (pushN as rnil) ψ)
    (d : CThm G Ax (eqC as (capM as ψ ψ) ψ)) : RedAt G Ax as ψ := by
  refine c_valid (c := .base (compN as (maxOrder as + 1) ψ)) rich cc (red_typed pa hψ) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
  obtain ⟨_, _, _, h, sh, e, _⟩ := (sem_eqC as σ ρ _ _).mp (c_sound d (fun w a => v w (.ax a)) m ρ)
  exact ⟨h, sh, e⟩
/-- So, with strict comprehension, ∗22·5 at ψ is exactly ∗12·1 at ψ. -/
theorem s22_5_iff (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (bo : BoolAt G Ax as) (three : Three G Ax as) (mm : Leib G Ax as) {ψ : RF} (hψ : TY G (pushN as rnil) ψ) :
    CThm G Ax (eqC as (capM as ψ ψ) ψ) ↔ RedAt G Ax as ψ :=
  ⟨need_22_5 rich cc pa hψ, fun r => by
    show HTrace G Ax (cel _)
    rw [cel_eqC]
    exact qtrace_predicative.mp (p22_5 rich cc pa three mm hψ r (red_cap rich cc pa bo hψ hψ))⟩
/-- And it does fail: for a letter ψ of order 2 or more, with any comprehension treated here but
    reducibility for fewer arguments only (for classes, none). -/
theorem star22_5_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {y n : Nat}
    (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) : ¬ CThm G (Hist G c r ks) (eqC (inds (k+1)) (capM (inds (k+1)) (lettN (inds (k+1)) y) (lettN (inds (k+1)) y)) (lettN (inds (k+1)) y)) := fun d =>
  arity_survives hG rich l hy hn <| (red_lett _ _).mp <|
    need_22_5 rich (hist_closed hG _ _ _) (predicative_inds _).1 (show TY G _ (.atom _) from ⟨_, sp_has _ (.var hy)⟩) d
/-- **∗22·33·34·35·51 for classes, for any α and β, in strict comprehension alone** (ks = [] is allowed). -/
theorem star22_strict (hG : WFC G) (rich : Rich G) {a : RTy} (pa : Predicative a) {r : RedMode} {ks : List Nat} {ψ χ : RF} (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) :
    let Ax := Hist G .strict r ks
    HTrace G Ax (Coex (A1 a) (inC (A1 a) (capM (A1 a) ψ χ)) (.conj (inC (A1 a) ψ) (inC (A1 a) χ))) ∧
    HTrace G Ax (Coex (A1 a) (inC (A1 a) (cupM (A1 a) ψ χ)) (.disj (inC (A1 a) ψ) (inC (A1 a) χ))) ∧
    HTrace G Ax (Coex (A1 a) (inC (A1 a) (negM (A1 a) ψ)) (.neg (inC (A1 a) ψ))) ∧
    HTrace G Ax (Eq0 (A1 a) (capM (A1 a) ψ χ) (capM (A1 a) χ ψ)) := by
  intro Ax
  have cc : Closed Predicative G Ax := hist_closed hG _ _ _
  have p := pa1 pa
  have bo : BoolAt G Ax (A1 a) := bool_strict p
  have th : Three G Ax (A1 a) := three_1 rich cc pa
  have mm : Leib G Ax (A1 a) := leib_of_mem rich cc p (mem_strict_1 hG rich pa)
  exact ⟨qtrace_predicative.mp (s22_33 rich cc p bo hψ hχ th), qtrace_predicative.mp (s22_34 rich cc p bo hψ hχ th), qtrace_predicative.mp (s22_35 rich cc p bo hψ th),
    qtrace_predicative.mp (s22_51 rich cc p bo hψ hχ th mm)⟩
end M3

#print axioms M3.bool_strict
#print axioms M3.red_typed
#print axioms M3.tru_lett
#print axioms M3.bool_sem
#print axioms M3.in_sem
#print axioms M3.red_neg
#print axioms M3.red_cap
#print axioms M3.red_cup
#print axioms M3.s22_33
#print axioms M3.s22_34
#print axioms M3.s22_35
#print axioms M3.s22_43
#print axioms M3.s22_48
#print axioms M3.s22_49
#print axioms M3.s22_51
#print axioms M3.s22_52
#print axioms M3.need_22_5
#print axioms M3.s22_5_iff
#print axioms M3.star22_5_not_free
#print axioms M3.star22_strict
