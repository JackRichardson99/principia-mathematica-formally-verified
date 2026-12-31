import Research.M3.Star24
import Research.M3.Star23Premisses
/-
Assignment "∗24" · What ∗24 rests on. Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

  §1  `Cal`, the premisses of `Star24`, from ∗12·1 (`cal_1`, `cal_2`) or from strict comprehension without it (`cal_1_strict`, `cal_2_strict`)
  §2  a structure in which the propositions are read; what holds in every one is derivable (`by_read`)
  §3  16 propositions for which PM's route asks ∗12·1 at a letter hold without it. The proofs are ours and not PM's
  §4  the other 23 give ∗12·1 back at a letter, and fail where it fails (`star24_not_free`)
  §5  the symmetry of identity, used in ∗24·37

31 propositions have no `RdC` in `Star24` at all, so 47 of the 70 need no reducibility if comprehension is strict.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. The premisses of `Star24`, field by field -/

section Cals
variable (rich : Rich G) (cc : Closed Predicative G Ax)
/-- "(x) . x = x", and "(x, y) . x = x . y = y". -/
theorem id_1 {a : RTy} (rich : Rich G) (pa : Predicative a) : Pr G Ax (allN (A1 a) (idM (A1 a))) :=
  gen0 rich pa (u := identT a (bound 0) (bound 0)) fun y hy => by
    show Pr G Ax (rapply _ (identT a _ _)); rw [r_ident]; exact q_refl rich pa hy
theorem id_2 {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) : Pr G Ax (allN (A2 a b) (idM (A2 a b))) :=
  gen0 rich pa (u := .all b (.conj (identT a (bound 1) (bound 1)) (identT b (bound 0) (bound 0)))) fun x hx =>
    gen0 rich pb (u := rapply (under (openA (free x))) (.conj (identT a (bound 1) (bound 1)) (identT b (bound 0) (bound 0)))) fun y hy => by
      show Pr G Ax (.conj (rat y (rapply (under (openA (free x))) (identT a (bound 1) (bound 1)))) (rat y (rapply (under (openA (free x))) (identT b (bound 0) (bound 0)))))
      rw [r_ident, r_ident]
      show Pr G Ax (.conj (rapply _ (identT a _ _)) (rapply _ (identT b _ _)))
      rw [r_ident, r_ident]
      exact line [q_refl (Ax := Ax) rich pa hx, q_refl (Ax := Ax) rich pb hy]
include rich cc
/-- **From ∗12·1** at every function of these arguments. -/
theorem cal_of_red {as : Args} [P : PrA as] (three : Three G Ax as) (mm : Leib G Ax as) (id15 : Pr G Ax (allN as (idM as)))
    (re : ∀ ψ, TY G (pushN as rnil) ψ → RedAt G Ax as ψ) : Cal G Ax as where
  rich := rich
  cc := cc
  three := three
  mm := mm
  id15 := id15
  cap := fun α β => re _ (α ∩ᶜ β).ty
  cup := fun α β => re _ (α ∪ᶜ β).ty
  neg := fun α => re _ (−ᶜα).ty
  uni := re _ (𝐕 : Kls G as).ty
  hat := fun α => re _ α.hat.ty
  notF := fun α _ => re _ α.notF.ty
/-- **From comprehension**, with no ∗12·1: V is φ ∪ − φ, x̂(x ∈ α) is − − α, and ẑ(∼φz) is −ẑ(φz). -/
theorem cal_of_bool {as : Args} [P : PrA as] (three : Three G Ax as) (mm : Leib G Ax as) (id15 : Pr G Ax (allN as (idM as)))
    (bo : BoolAt G Ax as) : Cal G Ax as where
  rich := rich
  cc := cc
  three := three
  mm := mm
  id15 := id15
  cap := fun α β => red_cap rich cc P.pa bo α.ty β.ty
  cup := fun α β => red_cup rich cc P.pa bo α.ty β.ty
  neg := fun α => red_neg rich cc P.pa bo α.ty
  uni := by
    refine c_valid (c := .base (compN as (maxOrder as + 1) (idM as))) rich cc (red_typed P.pa (ty_idM P.pa)) fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
    obtain ⟨y, _, hy⟩ := rich (cl as) (predicative_wf _ (cl_pred P.pa)) 0
    obtain ⟨c, d⟩ := bool_sem rich P.pa bo v m
    obtain ⟨g, sg, eg⟩ := d (σ y) (m y _ hy)
    obtain ⟨u, su, eu⟩ := c (σ y) g (m y _ hy) sg
    obtain ⟨k, sk, ek⟩ := d u su
    have t := (allS_list as ρ).mp ((tru_allN as ρ).mp (s_sound (fun w a => v w (.ax a)) id15 σ m ρ))
    exact ⟨k, sk, (agS_args as k ρ).mpr fun l hl => ⟨fun _ => (ek l hl).mp fun q => by have q := (eu l hl).mpr q; exact (eg l hl).mpr q.2 q.1, fun _ => t l hl⟩⟩
  hat := fun α => red_of_neg rich cc P.pa α.hat.ty bo (red_neg rich cc P.pa bo α.ty)
  notF := fun α r => by
    refine red_of_neg rich cc P.pa α.notF.ty bo ?_
    exact red_congr rich cc P.pa (ψ := α.f) (χ := .neg (.neg α.f)) α.ty (fun M σ ρ => by show _ ↔ ¬ ¬ _; exact Classical.not_not.symm) r
end Cals

section Hist
variable (hG : WFC G) (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b)
theorem prA1 (pa : Predicative a) : PrA (A1 a) := ⟨pa1 pa⟩
theorem prA2 (pa : Predicative a) (pb : Predicative b) : PrA (A2 a b) := ⟨pa2 pa pb⟩
include hG rich pa
theorem cal_1 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : @Cal G (Hist G c .expressions ks) (A1 a) (prA1 pa) :=
  have e := env22_1 hG rich pa (c := c) k
  @cal_of_red _ _ rich (hist_closed hG _ _ _) _ (prA1 pa) e.1 e.2.1 (id_1 rich pa) e.2.2.1
theorem cal_1_strict {r : RedMode} {ks : List Nat} : @Cal G (Hist G .strict r ks) (A1 a) (prA1 pa) :=
  have cc := hist_closed (G := G) hG .strict r ks
  @cal_of_bool _ _ rich cc _ (prA1 pa) (three_1 rich cc pa) (leib_of_mem rich cc (pa1 pa) (mem_strict_1 hG rich pa)) (id_1 rich pa) (bool_strict (pa1 pa))
theorem cal_1_order {r : RedMode} {ks : List Nat} : @Cal G (Hist G .order r ks) (A1 a) (prA1 pa) :=
  have cc := hist_closed (G := G) hG .order r ks
  @cal_of_bool _ _ rich cc _ (prA1 pa) (three_1 rich cc pa)
    ((leib_of_mem rich (hist_closed hG _ _ _) (pa1 pa) (mem_strict_1 hG rich pa (r := r) (ks := ks))).mono fun _ h => .ax (h.imp hmat_order id)) (id_1 rich pa) (bool_order (pa1 pa))
include pb
theorem cal_2 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) : @Cal G (Hist G c .expressions ks) (A2 a b) (prA2 pa pb) :=
  have e := env22_2 hG rich pa pb (c := c) k k2
  have cc := hist_closed (G := G) hG c .expressions ks
  @cal_of_red _ _ rich cc _ (prA2 pa pb) e.1 e.2.1 (id_2 rich cc pa pb) e.2.2.1
theorem cal_2_strict {r : RedMode} {ks : List Nat} : @Cal G (Hist G .strict r ks) (A2 a b) (prA2 pa pb) :=
  have cc := hist_closed (G := G) hG .strict r ks
  @cal_of_bool _ _ rich cc _ (prA2 pa pb) (three_2 rich cc pa pb) (leib_of_mem rich cc (pa2 pa pb) (mem_strict_2 hG rich pa pb)) (id_2 rich cc pa pb) (bool_strict (pa2 pa pb))
end Hist
/-- ∗12·1 at expressions gives it at every letter; -/
theorem rdc_1 (hG : WFC G) (rich : Rich G) {a : RTy} (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (α : Kls G (A1 a)) :
    RdC (Hist G c .expressions ks) α := ⟨(env22_1 hG rich pa (c := c) k).2.2.1 _ α.ty⟩
/-- and ∗12·11 for relations. So all of `Star24` holds with these. -/
theorem rdc_2 (hG : WFC G) (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) (α : Kls G (A2 a b)) :
    RdC (Hist G c .expressions ks) α := ⟨(env22_2 hG rich pa pb (c := c) k k2).2.2.1 _ α.ty⟩

/-! ## 2. The propositions read in a structure -/

section Sem
variable {as : Args} [P : PrA as] [E : Cal G Ax as]
/-- x ∈ α, for the arguments l. -/
def Kls.at (M : Str) (σ ρ : Nat → M.D) (α : Kls G as) (l : List M.D) : Prop := M.tru σ ∊α (pushL l ρ)
/-- Some φ!ẑ determines α. -/
def Kls.red (M : Str) (σ ρ : Nat → M.D) (α : Kls G as) : Prop := ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ α.f) g ρ
/-- What is known of α, β … in a structure of the theory. -/
structure Read (G : RCtx) (Ax : RF → Prop) (as : Args) [PrA as] (M : Str) (σ ρ : Nat → M.D) : Prop where
  sub : ∀ α β : Kls G as, M.tru σ (α ⋐ β) ρ ↔ ∀ l, M.Ls as l → α.at M σ ρ l → β.at M σ ρ l
  eq : ∀ α β : Kls G as, M.tru σ (α ≐ β) ρ ↔ α.red M σ ρ ∧ β.red M σ ρ ∧ ∀ l, M.Ls as l → (α.at M σ ρ l ↔ β.at M σ ρ l)
  ex : ∀ α : Kls G as, M.tru σ (∃!ᶜ α) ρ ↔ ∃ l, M.Ls as l ∧ α.at M σ ρ l
  all : ∀ α : Kls G as, M.tru σ (allN as ∊α) ρ ↔ ∀ l, M.Ls as l → α.at M σ ρ l
  none : ∀ α : Kls G as, M.tru σ (allN as ∼ᶠ∊α) ρ ↔ ∀ l, M.Ls as l → ¬ α.at M σ ρ l
  allf : ∀ α : Kls G as, M.tru σ (allN as α.f) ρ ↔ α.red M σ ρ ∧ ∀ l, M.Ls as l → α.at M σ ρ l
  nonef : ∀ α : Kls G as, M.tru σ (allN as ∼ᶠα.f) ρ ↔ α.red M σ ρ ∧ ∀ l, M.Ls as l → ¬ α.at M σ ρ l
  cap : ∀ (α β : Kls G as) l, M.Ls as l → ((α ∩ᶜ β).at M σ ρ l ↔ α.at M σ ρ l ∧ β.at M σ ρ l)
  cup : ∀ (α β : Kls G as) l, M.Ls as l → ((α ∪ᶜ β).at M σ ρ l ↔ α.at M σ ρ l ∨ β.at M σ ρ l)
  neg : ∀ (α : Kls G as) l, M.Ls as l → ((−ᶜα).at M σ ρ l ↔ ¬ α.at M σ ρ l)
  uni : ∀ l, M.Ls as l → (𝐕 : Kls G as).at M σ ρ l
  nul : ∀ l, M.Ls as l → ¬ (𝚲 : Kls G as).at M σ ρ l
  rcap : ∀ α β : Kls G as, (α ∩ᶜ β).red M σ ρ
  rcup : ∀ α β : Kls G as, (α ∪ᶜ β).red M σ ρ
  rneg : ∀ α : Kls G as, (−ᶜα).red M σ ρ
  runi : (𝐕 : Kls G as).red M σ ρ
  rnul : (𝚲 : Kls G as).red M σ ρ
  /-- a function with no φ!ẑ has no members -/
  mem : ∀ (α : Kls G as) l, M.Ls as l → α.at M σ ρ l → α.red M σ ρ
  /-- there is something -/
  some : ∃ l, M.Ls as l
omit P in
theorem some_args : ∀ {as : Args}, PredicativeA as → Rich G → ∀ {σ : Nat → M.D}, M.Mod G σ → ∃ l, M.Ls as l
  | .nil, _, _, _, _ => ⟨[], trivial⟩
  | .cons a _, p, rich, σ, m => by
    obtain ⟨y, _, hy⟩ := rich a (predicative_wf _ p.1) 0
    obtain ⟨l, h⟩ := some_args p.2 rich m
    exact ⟨σ y :: l, m y _ hy, h⟩
theorem readIn (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) : Read G Ax as M σ ρ := by
  have so : ∀ {p}, Pr G Ax p → M.tru σ p ρ := fun d => s_sound (fun w a => v w (.ax a)) d σ m ρ
  have al : ∀ {p}, M.tru σ (allN as p) ρ ↔ ∀ l, M.Ls as l → M.tru σ p (pushL l ρ) := (tru_allN as ρ).trans (allS_list as ρ)
  have mem : ∀ (α : Kls G as) l, M.Ls as l → α.at M σ ρ l → α.red M σ ρ := fun α l hl t => by
    obtain ⟨g, sg, a, _⟩ := (tru_in hl σ ρ α.f).mp t; exact ⟨g, sg, a⟩
  have ab : ∀ (α : Kls G as), α.red M σ ρ → ∀ l, M.Ls as l → (α.at M σ ρ l ↔ M.tru σ α.f (pushL l ρ)) := fun α r l hl => in_iff hl r
  refine ⟨fun α β => al.trans ?_, fun α β => ?_, fun α => tru_exN as ρ, fun α => al, fun α => al, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mem, some_args P.pa E.rich m⟩
  · exact forall_congr' fun l => imp_congr .rfl (tru_imp _ _ _ _)
  · have e : M.tru σ (α ≐ β) ρ ↔ ctru M σ (eqC as α.f β.f) ρ := by rw [← cel_true, cel_eqC]; exact .rfl
    refine e.trans ((sem_eqC as σ ρ _ _).trans ⟨?_, ?_⟩)
    · rintro ⟨g, sg, a, h, sh, b, s⟩
      have a' := agS_coS a (same_co E.mm v m sg sh s)
      refine ⟨⟨g, sg, a⟩, ⟨h, sh, b⟩, fun l hl => ?_⟩
      exact ((ab α ⟨g, sg, a⟩ l hl).trans ((agS_args as h ρ).mp a' l hl)).trans ((ab β ⟨h, sh, b⟩ l hl).trans ((agS_args as h ρ).mp b l hl)).symm
    · rintro ⟨⟨g, sg, a⟩, rb, k⟩
      refine ⟨g, sg, a, g, sg, (agS_args as g ρ).mpr fun l hl => ?_, same_refl g⟩
      exact ((ab β rb l hl).symm.trans ((k l hl).symm.trans (ab α ⟨g, sg, a⟩ l hl))).trans ((agS_args as g ρ).mp a l hl)
  · intro α
    refine al.trans ⟨fun k => ?_, fun k l hl => (ab α k.1 l hl).mp (k.2 l hl)⟩
    obtain ⟨g, sg, a⟩ := red_sem E.uni v m ρ
    have r : α.red M σ ρ := ⟨g, sg, (agS_args as g ρ).mpr fun l hl => ⟨fun _ => ((agS_args as g ρ).mp a l hl).mp ((ab 𝐕 ⟨g, sg, a⟩ l hl).mp (al.mp (so p24_104) l hl)), fun _ => k l hl⟩⟩
    exact ⟨r, fun l hl => (ab α r l hl).mpr (k l hl)⟩
  · intro α
    refine al.trans ⟨fun k => ?_, fun k l hl t => k.2 l hl ((ab α k.1 l hl).mpr t)⟩
    obtain ⟨g, sg, a⟩ := red_sem (E.neg 𝐕) v m ρ
    have r : α.red M σ ρ := ⟨g, sg, (agS_args as g ρ).mpr fun l hl => ⟨fun t => (k l hl t).elim, fun t => ((al.mp (so p24_105) l hl) ((ab 𝚲 ⟨g, sg, a⟩ l hl).mpr (((agS_args as g ρ).mp a l hl).mpr t))).elim⟩⟩
    exact ⟨r, fun l hl t => k l hl ((ab α r l hl).mp t)⟩
  · intro α β l hl
    exact (ab _ (red_sem (E.cap α β) v m ρ) l hl).trans (tru_conj _ _ _ _)
  · intro α β l hl
    exact (ab _ (red_sem (E.cup α β) v m ρ) l hl)
  · intro α l hl
    exact (ab _ (red_sem (E.neg α) v m ρ) l hl)
  · exact al.mp (so p24_104)
  · exact al.mp (so p24_105)
  · exact fun α β => red_sem (E.cap α β) v m ρ
  · exact fun α β => red_sem (E.cup α β) v m ρ
  · exact fun α => red_sem (E.neg α) v m ρ
  · exact red_sem E.uni v m ρ
  · exact red_sem (E.neg 𝐕) v m ρ
/-- What holds in every structure is derivable. -/
theorem by_read (_ : Kls G as) {p : RF} (o : OK G p) (h : ∀ (M : Str) (σ ρ : Nat → M.D), Read G Ax as M σ ρ → M.tru σ p ρ) : Pr G Ax p :=
  qtrace_predicative.mpr (d_valid (d := .base p) E.rich E.cc o fun M v σ m ρ => h M σ ρ (readIn v m ρ))
/-- **∗12·1 at α is needed**, if in every structure the proposition derived gives α a φ!ẑ. -/
theorem need_of (α : Kls G as) {p : RF} (d : Pr G Ax p) (h : ∀ (M : Str) (σ ρ : Nat → M.D), Read G Ax as M σ ρ → M.tru σ p ρ → α.red M σ ρ) : RedAt G Ax as α.f :=
  c_valid (c := .base (compN as (maxOrder as + 1) α.f)) E.rich E.cc (red_typed P.pa α.ty) fun M v σ m ρ =>
    (tru_compN σ ρ).mpr (h M σ ρ (readIn v m ρ) (s_sound (fun w a => v w (.ax a)) d σ m ρ))
end Sem
end M3
/-- The parts of a reading, for `grind`. -/
macro "parts" R:ident : tactic => `(tactic| (
  have hs := ($R).some; have h1 := ($R).cap; have h2 := ($R).cup; have h3 := ($R).neg; have h4 := ($R).uni; have h5 := ($R).nul
  have r1 := ($R).rcap; have r2 := ($R).rcup; have r3 := ($R).rneg; have r4 := ($R).runi; have r5 := ($R).rnul; have h6 := ($R).mem
  clear $R))
/-- Read the proposition in a structure, then reason about members. -/
macro "rd" a:ident : tactic => `(tactic| (
  refine M3.by_read $a (by oks) fun M σ ρ R => ?_
  simp only [↓M3.tru_iff, ↓M3.tru_imp, ↓M3.tru_conj, M3.tru_neg, M3.tru_disj, (R).sub, (R).eq, (R).ex, (R).all, (R).allf, (R).nonef, (R).none]
  parts R
  grind))
macro "nd" a:ident d:ident : tactic => `(tactic| (
  refine M3.need_of $a $d fun M σ ρ R t => ?_
  simp only [↓M3.tru_iff, ↓M3.tru_imp, ↓M3.tru_conj, M3.tru_neg, M3.tru_disj, (R).sub, (R).eq, (R).ex, (R).all, (R).allf, (R).nonef, (R).none, iff_self, implies_true, and_true, true_and] at t
  parts R
  grind))
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q
variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "Pr" => QTrace Predicative

/-! ## 3. Sixteen whose route asks for ∗12·1 at a letter, and which hold without it -/

section Free
variable {as : Args} [P : PrA as] [E : Cal G Ax as]
theorem f24_102 (α : Kls G as) : Pr G Ax (allN as α.f ≡ᶠ α ≐ 𝐕) := by rd α
theorem f24_103 (α : Kls G as) : Pr G Ax (allN as ∼ᶠα.f ≡ᶠ α ≐ 𝚲) := by rd α
theorem f24_14 (α : Kls G as) : Pr G Ax (allN as ∊α ≡ᶠ α ≐ 𝐕) := by rd α
theorem f24_141 (α : Kls G as) : Pr G Ax (𝐕 ⋐ α ≡ᶠ 𝐕 ≐ α) := by rd α
theorem f24_17 (α : Kls G as) : Pr G Ax (α ≐ 𝐕 ≡ᶠ −ᶜα ≐ 𝚲) := by rd α
theorem f24_33 (α β : Kls G as) : Pr G Ax (α ≐ 𝐕 ⊃ᶠ α ∪ᶜ β ≐ 𝐕) := by rd α
theorem f24_34 (α β : Kls G as) : Pr G Ax (α ≐ 𝚲 ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := by rd α
theorem f24_38 (α β : Kls G as) : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ ∼ᶠ(α ≐ β) ⋎ (α ≐ 𝚲 ⋏ β ≐ 𝚲)) := by rd α
theorem f24_412 (α β γ : Kls G as) : Pr G Ax (β ⋐ α ⋏ γ ⋐ β ⊃ᶠ (α −ᶜ β) ∪ᶜ (β −ᶜ γ) ≐ α −ᶜ γ) := by rd α
theorem f24_42 (α β γ : Kls G as) : Pr G Ax (α ∩ᶜ β ⋐ γ ⋏ α −ᶜ β ⋐ γ ≡ᶠ α ⋐ γ) := by rd α
theorem f24_46 (α β γ : Kls G as) : Pr G Ax ((α ∩ᶜ γ) ∪ᶜ (β −ᶜ γ) ≐ 𝚲 ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := by rd α
theorem f24_49 (α β γ : Kls G as) : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (α ⋐ β ∪ᶜ γ ≡ᶠ α ⋐ γ)) := by rd α
theorem f24_495 (α β γ : Kls G as) : Pr G Ax (α ∩ᶜ γ ≐ 𝚲 ⊃ᶠ (α ∪ᶜ γ) −ᶜ (β ∪ᶜ γ) ≐ α −ᶜ β) := by rd α
theorem f24_57 (α β : Kls G as) : Pr G Ax (α ∩ᶜ β ≐ 𝚲 ⊃ᶠ (∃!ᶜ α ⊃ᶠ ∼ᶠ(α ≐ β))) := by rd α
theorem f24_571 (α β : Kls G as) : Pr G Ax (∃!ᶜ α ⋏ α ≐ β ⊃ᶠ ∃!ᶜ (α ∩ᶜ β)) := by rd α
theorem f24_62 (α β : Kls G as) : Pr G Ax (∼ᶠ∃!ᶜ β ⊃ᶠ α ∩ᶜ β ≐ 𝚲) := by rd α
end Free

/-! ## 4. The other 23 give ∗12·1 back at a letter -/

section Need
variable {as : Args} [P : PrA as] [E : Cal G Ax as] (α β γ : Kls G as)
theorem need_24_13 (d : Pr G Ax (α ≐ (𝚲 : Kls G as) ≡ᶠ α ⋐ (𝚲 : Kls G as))) : RedAt G Ax as α.f := by nd α d
theorem need_24_15 (d : Pr G Ax (allN as ∼ᶠ∊α ≡ᶠ α ≐ (𝚲 : Kls G as))) : RedAt G Ax as α.f := by nd α d
theorem need_24_24 (d : Pr G Ax (α ∪ᶜ (𝚲 : Kls G as) ≐ α)) : RedAt G Ax as α.f := by nd α d
theorem need_24_26 (d : Pr G Ax (α ∩ᶜ (𝐕 : Kls G as) ≐ α)) : RedAt G Ax as α.f := by nd α d
theorem need_24_313 (d : Pr G Ax (α ∩ᶜ β ≐ (𝚲 : Kls G as) ≡ᶠ α ≐ α −ᶜ β)) : RedAt G Ax as α.f := by nd α d
theorem need_24_32 (d : Pr G Ax (α ∪ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ≡ᶠ α ≐ (𝚲 : Kls G as) ⋏ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as))) : RedAt G Ax as α.f := by nd α d
theorem need_24_32' (d : Pr G Ax ((𝚲 : Kls G as) ∪ᶜ β ≐ (𝚲 : Kls G as) ≡ᶠ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⋏ β ≐ (𝚲 : Kls G as))) : RedAt G Ax as β.f := by nd β d
theorem need_24_35 (d : Pr G Ax ((𝐕 : Kls G as) ≐ (𝐕 : Kls G as) ⊃ᶠ (𝐕 : Kls G as) ∩ᶜ β ≐ β)) : RedAt G Ax as β.f := by nd β d
theorem need_24_36 (d : Pr G Ax ((𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ (𝚲 : Kls G as) ∪ᶜ β ≐ β)) : RedAt G Ax as β.f := by nd β d
theorem need_24_4 (d : Pr G Ax ((α ∩ᶜ β ≐ (𝚲 : Kls G as) ≡ᶠ (α ∪ᶜ β) −ᶜ α ≐ β) ⋏ ((α ∪ᶜ β) −ᶜ α ≐ β ≡ᶠ (α ∪ᶜ β) −ᶜ β ≐ α))) : RedAt G Ax as α.f := by nd α d
theorem need_24_4' (d : Pr G Ax ((α ∩ᶜ β ≐ (𝚲 : Kls G as) ≡ᶠ (α ∪ᶜ β) −ᶜ α ≐ β) ⋏ ((α ∪ᶜ β) −ᶜ α ≐ β ≡ᶠ (α ∪ᶜ β) −ᶜ β ≐ α))) : RedAt G Ax as β.f := by nd β d
theorem need_24_41 (d : Pr G Ax (α ≐ (α ∩ᶜ β) ∪ᶜ (α −ᶜ β))) : RedAt G Ax as α.f := by nd α d
theorem need_24_411 (d : Pr G Ax ((𝚲 : Kls G as) ⋐ α ⊃ᶠ α ≐ (𝚲 : Kls G as) ∪ᶜ (α −ᶜ (𝚲 : Kls G as)))) : RedAt G Ax as α.f := by nd α d
theorem need_24_47 (d : Pr G Ax (α ∩ᶜ β ≐ (𝚲 : Kls G as) ⋏ α ∪ᶜ β ≐ α ∪ᶜ β ≡ᶠ α ⋐ α ∪ᶜ β ⋏ β ≐ (α ∪ᶜ β) −ᶜ α)) : RedAt G Ax as β.f := by nd β d
theorem need_24_47' (d : Pr G Ax ((𝚲 : Kls G as) ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⋏ (𝚲 : Kls G as) ∪ᶜ (𝚲 : Kls G as) ≐ γ ≡ᶠ (𝚲 : Kls G as) ⋐ γ ⋏ (𝚲 : Kls G as) ≐ γ −ᶜ (𝚲 : Kls G as))) : RedAt G Ax as γ.f := by nd γ d
/-- ∗24·48 at V, Λ, ξ, ξ, Λ, Λ. By the symmetry of the proposition the same holds of ξ', η and η'. -/
theorem need_24_48 (ξ : Kls G as) (d : Pr G Ax (ξ ⋐ (𝐕 : Kls G as) ⋏ ξ ⋐ (𝐕 : Kls G as) ⋏ (𝚲 : Kls G as) ⋐ (𝚲 : Kls G as) ⋏ (𝚲 : Kls G as) ⋐ (𝚲 : Kls G as) ⋏ (𝐕 : Kls G as) ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ (ξ ∪ᶜ (𝚲 : Kls G as) ≐ ξ ∪ᶜ (𝚲 : Kls G as) ≡ᶠ ξ ≐ ξ ⋏ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as)))) : RedAt G Ax as ξ.f := by nd ξ d
theorem need_24_481 (d : Pr G Ax ((𝚲 : Kls G as) ∩ᶜ β ≐ (𝚲 : Kls G as) ⋏ (𝚲 : Kls G as) ∩ᶜ β ≐ (𝚲 : Kls G as) ⊃ᶠ ((𝚲 : Kls G as) ∪ᶜ β ≐ (𝚲 : Kls G as) ∪ᶜ β ≡ᶠ β ≐ β))) : RedAt G Ax as β.f := by nd β d
theorem need_24_482 (d : Pr G Ax (α ⋐ α ⋏ (𝚲 : Kls G as) ⋐ (𝚲 : Kls G as) ⋏ α ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ (α ∪ᶜ (𝚲 : Kls G as) ≐ α ∪ᶜ (𝚲 : Kls G as) ≡ᶠ α ≐ α ⋏ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as)))) : RedAt G Ax as α.f := by nd α d
theorem need_24_491 (d : Pr G Ax ((𝐕 : Kls G as) ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⋏ α ⋐ (𝐕 : Kls G as) ∪ᶜ (𝚲 : Kls G as) ⊃ᶠ α −ᶜ (𝐕 : Kls G as) ≐ α ∩ᶜ (𝚲 : Kls G as) ⋏ α −ᶜ (𝚲 : Kls G as) ≐ α ∩ᶜ (𝐕 : Kls G as) ⋏ α ≐ (α −ᶜ (𝐕 : Kls G as)) ∪ᶜ (α −ᶜ (𝚲 : Kls G as)))) : RedAt G Ax as α.f := by nd α d
theorem need_24_492 (d : Pr G Ax (β ⋐ (𝐕 : Kls G as) ⋏ (𝐕 : Kls G as) −ᶜ β ≐ (𝐕 : Kls G as) −ᶜ β ⊃ᶠ (𝐕 : Kls G as) −ᶜ ((𝐕 : Kls G as) −ᶜ β) ≐ β)) : RedAt G Ax as β.f := by nd β d
theorem need_24_493 (d : Pr G Ax ((𝚲 : Kls G as) ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ α ≐ (α −ᶜ (𝚲 : Kls G as)) ∪ᶜ (α −ᶜ (𝚲 : Kls G as)))) : RedAt G Ax as α.f := by nd α d
theorem need_24_494 (ξ : Kls G as) (d : Pr G Ax (ξ ⋐ (𝐕 : Kls G as) ⋏ (𝚲 : Kls G as) ⋐ (𝚲 : Kls G as) ⋏ (𝐕 : Kls G as) ∩ᶜ (𝚲 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ (ξ ∪ᶜ (𝚲 : Kls G as)) −ᶜ (𝐕 : Kls G as) ≐ (𝚲 : Kls G as) ⋏ (ξ ∪ᶜ (𝚲 : Kls G as)) −ᶜ (𝚲 : Kls G as) ≐ ξ)) : RedAt G Ax as ξ.f := by nd ξ d
theorem need_24_494' (η : Kls G as) (d : Pr G Ax ((𝚲 : Kls G as) ⋐ (𝚲 : Kls G as) ⋏ η ⋐ (𝐕 : Kls G as) ⋏ (𝚲 : Kls G as) ∩ᶜ (𝐕 : Kls G as) ≐ (𝚲 : Kls G as) ⊃ᶠ ((𝚲 : Kls G as) ∪ᶜ η) −ᶜ (𝚲 : Kls G as) ≐ η ⋏ ((𝚲 : Kls G as) ∪ᶜ η) −ᶜ (𝐕 : Kls G as) ≐ (𝚲 : Kls G as))) : RedAt G Ax as η.f := by nd η d
theorem need_24_51 (d : Pr G Ax (∼ᶠ∃!ᶜ α ≡ᶠ α ≐ (𝚲 : Kls G as))) : RedAt G Ax as α.f := by nd α d
theorem need_24_54 (d : Pr G Ax (∃!ᶜ α ≡ᶠ ∼ᶠ(α ≐ (𝚲 : Kls G as)))) : RedAt G Ax as α.f := by nd α d
theorem need_24_6 (d : Pr G Ax (α ⋐ α ⊃ᶠ (∼ᶠ(α ≐ α) ≡ᶠ ∃!ᶜ (α −ᶜ α)))) : RedAt G Ax as α.f := by
  refine need_of α d fun M σ ρ R t => ?_
  simp only [↓tru_iff, ↓tru_imp, tru_neg, R.sub, R.eq, R.ex] at t
  refine Classical.byContradiction fun n => ?_
  obtain ⟨l, hl, hm⟩ := (t fun _ _ x => x).mp fun k => n k.1
  exact n (R.mem α l hl ((R.cap _ _ l hl).mp hm).1)
theorem need_24_61 (d : Pr G Ax (∼ᶠ∃!ᶜ (𝚲 : Kls G as) ⊃ᶠ α ∪ᶜ (𝚲 : Kls G as) ≐ α)) : RedAt G Ax as α.f := by nd α d

instance : PrA (A1 .ind) := prA1 trivial
/-- The class x̂(y!x), for a function name y. -/
def klsAt (G : RCtx) {y n : Nat} (hy : G y = some (one .ind n)) : Kls G (A1 .ind) := ⟨lettN (A1 .ind) y, ⟨_, .ap (.var hy) (.idx rfl)⟩⟩
/-- **And they fail without it.** w is x̂(y!x), for a function name y of order 2 or more, of individuals. Whatever the comprehension,
    and with no reducibility for functions with arguments, none of the 23 is derivable with w for the letter in question
    (for the others mostly V, Λ, w or any class; but γ is α ∪ w in ∗24·47 at β, and V − w in ∗24·492). The order is that of the theorems `need_24_…` above. -/
theorem star24_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 0) {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) :
    let w : Kls G (A1 .ind) := klsAt G hy
    let V : Kls G (A1 .ind) := 𝐕
    let L : Kls G (A1 .ind) := 𝚲
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    N (w ≐ L ≡ᶠ w ⋐ L) ∧
    N ((allN (A1 .ind) ∼ᶠ∊w ≡ᶠ w ≐ L)) ∧
    N (w ∪ᶜ L ≐ w) ∧
    N (w ∩ᶜ V ≐ w) ∧
    (∀ β, N (w ∩ᶜ β ≐ L ≡ᶠ w ≐ w −ᶜ β)) ∧
    N (w ∪ᶜ L ≐ L ≡ᶠ w ≐ L ⋏ L ≐ L) ∧
    N (L ∪ᶜ w ≐ L ≡ᶠ L ≐ L ⋏ w ≐ L) ∧
    N (V ≐ V ⊃ᶠ V ∩ᶜ w ≐ w) ∧
    N (L ≐ L ⊃ᶠ L ∪ᶜ w ≐ w) ∧
    (∀ β, N (((w ∩ᶜ β ≐ L ≡ᶠ (w ∪ᶜ β) −ᶜ w ≐ β) ⋏ ((w ∪ᶜ β) −ᶜ w ≐ β ≡ᶠ (w ∪ᶜ β) −ᶜ β ≐ w)))) ∧
    (∀ α, N (((α ∩ᶜ w ≐ L ≡ᶠ (α ∪ᶜ w) −ᶜ α ≐ w) ⋏ ((α ∪ᶜ w) −ᶜ α ≐ w ≡ᶠ (α ∪ᶜ w) −ᶜ w ≐ α)))) ∧
    (∀ β, N ((w ≐ (w ∩ᶜ β) ∪ᶜ (w −ᶜ β)))) ∧
    N ((L ⋐ w ⊃ᶠ w ≐ L ∪ᶜ (w −ᶜ L))) ∧
    (∀ α, N ((α ∩ᶜ w ≐ L ⋏ α ∪ᶜ w ≐ α ∪ᶜ w ≡ᶠ α ⋐ α ∪ᶜ w ⋏ w ≐ (α ∪ᶜ w) −ᶜ α))) ∧
    N (L ∩ᶜ L ≐ L ⋏ L ∪ᶜ L ≐ w ≡ᶠ L ⋐ w ⋏ L ≐ w −ᶜ L) ∧
    N ((w ⋐ V ⋏ w ⋐ V ⋏ L ⋐ L ⋏ L ⋐ L ⋏ V ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L ≐ w ∪ᶜ L ≡ᶠ w ≐ w ⋏ L ≐ L))) ∧
    N ((L ∩ᶜ w ≐ L ⋏ L ∩ᶜ w ≐ L ⊃ᶠ (L ∪ᶜ w ≐ L ∪ᶜ w ≡ᶠ w ≐ w))) ∧
    N ((w ⋐ w ⋏ L ⋐ L ⋏ w ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L ≐ w ∪ᶜ L ≡ᶠ w ≐ w ⋏ L ≐ L))) ∧
    N ((V ∩ᶜ L ≐ L ⋏ w ⋐ V ∪ᶜ L ⊃ᶠ w −ᶜ V ≐ w ∩ᶜ L ⋏ w −ᶜ L ≐ w ∩ᶜ V ⋏ w ≐ (w −ᶜ V) ∪ᶜ (w −ᶜ L))) ∧
    N ((w ⋐ V ⋏ V −ᶜ w ≐ V −ᶜ w ⊃ᶠ V −ᶜ (V −ᶜ w) ≐ w)) ∧
    N ((L ∩ᶜ L ≐ L ⊃ᶠ w ≐ (w −ᶜ L) ∪ᶜ (w −ᶜ L))) ∧
    N ((w ⋐ V ⋏ L ⋐ L ⋏ V ∩ᶜ L ≐ L ⊃ᶠ (w ∪ᶜ L) −ᶜ V ≐ L ⋏ (w ∪ᶜ L) −ᶜ L ≐ w)) ∧
    N ((L ⋐ L ⋏ w ⋐ V ⋏ L ∩ᶜ V ≐ L ⊃ᶠ (L ∪ᶜ w) −ᶜ L ≐ w ⋏ (L ∪ᶜ w) −ᶜ V ≐ L)) ∧
    N (∼ᶠ∃!ᶜ w ≡ᶠ w ≐ L) ∧
    N ((∃!ᶜ w ≡ᶠ ∼ᶠ(w ≐ L))) ∧
    N ((w ⋐ w ⊃ᶠ (∼ᶠ(w ≐ w) ≡ᶠ ∃!ᶜ (w −ᶜ w)))) ∧
    N (∼ᶠ∃!ᶜ L ⊃ᶠ w ∪ᶜ L ≐ w) := by
  intro w V L N
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G (Hist G .order r ks) u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  haveI : Cal G (Hist G .order r ks) (A1 .ind) := cal_1_order (a := .ind) hG rich trivial
  have no : ¬ RedAt G (Hist G .order r ks) (A1 .ind) w.f := fun d => arity_survives (k := 0) hG rich l hy hn ((red_lett (A1 .ind) y).mp d)
  exact ⟨fun d => no (need_24_13 w (up d)),
    fun d => no (need_24_15 w (up d)),
    fun d => no (need_24_24 w (up d)),
    fun d => no (need_24_26 w (up d)),
    fun β d => no (need_24_313 w β (up d)),
    fun d => no (need_24_32 w (up d)),
    fun d => no (need_24_32' w (up d)),
    fun d => no (need_24_35 w (up d)),
    fun d => no (need_24_36 w (up d)),
    fun β d => no (need_24_4 w β (up d)),
    fun α d => no (need_24_4' α w (up d)),
    fun β d => no (need_24_41 w β (up d)),
    fun d => no (need_24_411 w (up d)),
    fun α d => no (need_24_47 α w (up d)),
    fun d => no (need_24_47' w (up d)),
    fun d => no (need_24_48 w (up d)),
    fun d => no (need_24_481 w (up d)),
    fun d => no (need_24_482 w (up d)),
    fun d => no (need_24_491 w (up d)),
    fun d => no (need_24_492 w (up d)),
    fun d => no (need_24_493 w (up d)),
    fun d => no (need_24_494 w (up d)),
    fun d => no (need_24_494' w (up d)),
    fun d => no (need_24_51 w (up d)),
    fun d => no (need_24_54 w (up d)),
    fun d => no (need_24_6 w (up d)),
    fun d => no (need_24_61 w (up d))⟩
end Need

/-! ## 5. ∗24·37, which uses ∗13·16 -/

/-- The symmetry of identity comes from strict comprehension; -/
theorem p24_37_strict (hG : WFC G) (rich : Rich G) {a : RTy} (pa : Predicative a) {r : RedMode} {ks : List Nat} :
    HSymm G (Hist G .strict r ks) a := strict_symm hG rich pa
/-- or from ∗12·1 at expressions. -/
theorem p24_37_red (hG : WFC G) (rich : Rich G) {a : RTy} (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) :
    HSymm G (Hist G c .expressions ks) a := expressions_symm hG rich pa k
end M3

#print axioms M3.id_1
#print axioms M3.id_2
#print axioms M3.cal_of_red
#print axioms M3.cal_of_bool
#print axioms M3.prA1
#print axioms M3.prA2
#print axioms M3.cal_1
#print axioms M3.cal_1_strict
#print axioms M3.cal_1_order
#print axioms M3.cal_2
#print axioms M3.cal_2_strict
#print axioms M3.rdc_1
#print axioms M3.rdc_2
#print axioms M3.some_args
#print axioms M3.readIn
#print axioms M3.by_read
#print axioms M3.need_of
#print axioms M3.f24_102
#print axioms M3.f24_103
#print axioms M3.f24_14
#print axioms M3.f24_141
#print axioms M3.f24_17
#print axioms M3.f24_33
#print axioms M3.f24_34
#print axioms M3.f24_38
#print axioms M3.f24_412
#print axioms M3.f24_42
#print axioms M3.f24_46
#print axioms M3.f24_49
#print axioms M3.f24_495
#print axioms M3.f24_57
#print axioms M3.f24_571
#print axioms M3.f24_62
#print axioms M3.need_24_13
#print axioms M3.need_24_15
#print axioms M3.need_24_24
#print axioms M3.need_24_26
#print axioms M3.need_24_313
#print axioms M3.need_24_32
#print axioms M3.need_24_32'
#print axioms M3.need_24_35
#print axioms M3.need_24_36
#print axioms M3.need_24_4
#print axioms M3.need_24_4'
#print axioms M3.need_24_41
#print axioms M3.need_24_411
#print axioms M3.need_24_47
#print axioms M3.need_24_47'
#print axioms M3.need_24_48
#print axioms M3.need_24_481
#print axioms M3.need_24_482
#print axioms M3.need_24_491
#print axioms M3.need_24_492
#print axioms M3.need_24_493
#print axioms M3.need_24_494
#print axioms M3.need_24_494'
#print axioms M3.need_24_51
#print axioms M3.need_24_54
#print axioms M3.need_24_6
#print axioms M3.need_24_61
#print axioms M3.star24_not_free
#print axioms M3.p24_37_strict
#print axioms M3.p24_37_red
