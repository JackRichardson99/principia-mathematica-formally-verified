import Research.M3.Classes
/-
CC-112, CC-113, CC-116 · The propositions of ∗20 and ∗21 on f{ẑ(ψz)} and on variable
classes, for any list of arguments.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM say that the propositions of ∗21 are "exactly analogous" to those of ∗20, with ∗12·11
for ∗12·1. Here each is proved once for an argument list `as`: [a] gives ∗20, [a, b] gives
∗21. `g_N` is ∗20·N and ∗21·N. ∗20·3 and the others in which "x ∈" occurs are in `Star20`
and `Star21`, since membership has one term or two.

The premisses are stated for each. Three kinds occur:

  `RedAt … as ψ`  (∃φ) . φ!x ≡ₓ ψx, that is, ∗12·1 (or ∗12·11) *at ψ and nowhere else*;
  `Leib as`       φ = θ .⊃. φ!x ≡ₓ θ!x, what is used of the identity of functions;
  `Mem as`        for given x, "φ!x" and "∼φ!x" are predicative functions *of φ*.

`Mem` gives `Leib`. It is a case of comprehension for matrices, so it is free if strict
comprehension is assumed, and otherwise a case of ∗12·1 for functions of functions
(`ClassPremisses`). `Star20Strength` shows that RedAt and Leib are needed where they are
used.

  nothing            ·1 ·11 ·111 ·6 ·61 ·62 ·63 ·631 ·632 ·633 ·64
  Leib               ·14 ·18 ·21 ·22 ·23 ·24 ·57 ·59
  RedAt ψ            ·12 ·13 ·151 ·16 ·17 ·2 ·41 ·58
  Leib and RedAt ψ   ·15 ·25 ·53 ·54
  Mem and RedAt ψ    ·19 ·191 ·71
  RedAt f            ·4 ·112 ·7 ·701 ·702 ·703 (·704 ·705): f, not ψ, is reduced

These are derivations from truth in all structures of the theory (`c_valid`), not PM's
demonstrations; for those see `Star20Printed`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}

/-! ## 1. Extensions -/

/-- P at all arguments. -/
def Str.allS (M : Str) : Args → ((Nat → M.D) → Prop) → (Nat → M.D) → Prop
  | .nil, P, ρ => P ρ
  | .cons a r, P, ρ => ∀ v, M.S a v → M.allS r P (scons v ρ)
theorem tru_allN {σ : Nat → M.D} {p : RF} : ∀ (as : Args) (ρ : Nat → M.D), M.tru σ (allN as p) ρ ↔ M.allS as (M.tru σ p) ρ
  | .nil, _ => .rfl
  | .cons _ r, _ => forall_congr' fun _ => imp_congr .rfl (tru_allN r _)
theorem allS_mono {P Q : (Nat → M.D) → Prop} (h : ∀ ρ, P ρ → Q ρ) : ∀ (as : Args) (ρ : Nat → M.D), M.allS as P ρ → M.allS as Q ρ
  | .nil, _, k => h _ k
  | .cons _ r, _, k => fun v s => allS_mono h r _ (k v s)
theorem allS_congr {P Q : (Nat → M.D) → Prop} (h : ∀ ρ, P ρ ↔ Q ρ) (as : Args) (ρ : Nat → M.D) : M.allS as P ρ ↔ M.allS as Q ρ :=
  ⟨allS_mono (fun ρ => (h ρ).mp) as ρ, allS_mono (fun ρ => (h ρ).mpr) as ρ⟩
theorem allS_all {P : (Nat → M.D) → Prop} (h : ∀ ρ, P ρ) : ∀ (as : Args) (ρ : Nat → M.D), M.allS as P ρ
  | .nil, _ => h _
  | .cons _ r, _ => fun _ _ => allS_all h r _
theorem ag_change {P Q : (Nat → M.D) → Prop} : ∀ {as : Args} {g : M.D} {ρ : Nat → M.D}, M.allS as (fun ρ => P ρ ↔ Q ρ) ρ → M.agS as P g ρ → M.agS as Q g ρ
  | .nil, _, _, h, k => h.symm.trans k
  | .cons _ _, _, _, h, k => fun v s => ag_change (h v s) (k v s)
theorem ag_two {P Q : (Nat → M.D) → Prop} : ∀ {as : Args} {g : M.D} {ρ : Nat → M.D}, M.agS as P g ρ → M.agS as Q g ρ → M.allS as (fun ρ => P ρ ↔ Q ρ) ρ
  | .nil, _, _, h, k => h.trans k.symm
  | .cons _ _, _, _, h, k => fun v s => ag_two (h v s) (k v s)
theorem ag_co {P : (Nat → M.D) → Prop} : ∀ {as : Args} {f g : M.D} {ρ : Nat → M.D}, M.agS as P f ρ → M.agS as P g ρ → M.coS as f g
  | .nil, _, _, _, h, k => h.symm.trans k
  | .cons _ _, _, _, _, h, k => fun v s => ag_co (h v s) (k v s)
theorem co_refl : ∀ (as : Args) (f : M.D), M.coS as f f
  | .nil, _ => .rfl
  | .cons _ r, _ => fun _ _ => co_refl r _
theorem co_symm : ∀ {as : Args} {f g : M.D}, M.coS as f g → M.coS as g f
  | .nil, _, _, h => h.symm
  | .cons _ _, _, _, h => fun v s => co_symm (h v s)
theorem co_trans : ∀ {as : Args} {f g h : M.D}, M.coS as f g → M.coS as g h → M.coS as f h
  | .nil, _, _, _, h, k => h.trans k
  | .cons _ _, _, _, _, h, k => fun v s => co_trans (h v s) (k v s)
theorem tru_co {σ : Nat → M.D} (as : Args) (ρ : Nat → M.D) (ψ χ : RF) : M.tru σ (allN as (.iff ψ χ)) ρ ↔ M.allS as (fun ρ => M.tru σ ψ ρ ↔ M.tru σ χ ρ) ρ :=
  (tru_allN as ρ).trans (allS_congr (fun ρ => tru_iff σ ρ ψ χ) as ρ)
/-- "φ!x .≡ₓ. ψx", φ the loose variable. -/
abbrev fitF (as : Args) (ψ : RF) : RF := allN as (.iff (cv as) (lN as ψ))
theorem tru_fit (as : Args) (σ ρ : Nat → M.D) (g : M.D) (ψ : RF) : M.tru σ (fitF as ψ) (scons g ρ) ↔ M.agS as (M.tru σ ψ) g ρ :=
  (allN_comm as _).trans (tru_agS as ⟨fun _ => rfl, fun _ => rfl⟩ (still_bound σ ρ (lenA as) g))

/-! ## 2. The premisses -/

/-- **∗12·1 or ∗12·11 at ψ.** -/
abbrev RedAt (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ : RF) : Prop := HTrace G Ax (compN as (maxOrder as + 1) ψ)
theorem red_sem {as : Args} {ψ : RF} (h : RedAt G Ax as ψ) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D) : ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ :=
  (tru_compN σ ρ).mp (v _ h σ m ρ)
/-- t applied to the arguments, two variables being between them and the place. -/
def sp2 : Nat → T → T
  | 0, t => t
  | k+1, t => sp2 k (app t (bound (k+2)))
/-- "(∃Φ)(φ) : φ!x .≡. Φ!φ" and "(∃Φ)(φ) : ∼φ!x .≡. Φ!φ", for all x (or x, y). -/
abbrev memF (b : Bool) (as : Args) : RF := allN as (.ex (P1 (cl as)) (.all (cl as) (.iff (sgn b (.atom (sp2 (lenA as) (bound 0)))) (.atom (app (bound 1) (bound 0))))))
abbrev Mem (G : RCtx) (Ax : RF → Prop) (as : Args) : Prop := ∀ b, HTrace G Ax (memF b as)

/-- Some Φ is true of φ as h φ is of the arguments that remain. -/
def Str.MemS (M : Str) (c : RTy) (b : Bool) : Args → (M.D → M.D) → Prop
  | .nil, h => ∃ F, M.S (P1 c) F ∧ ∀ g, M.S c g → ((if b then M.tr (h g) else ¬ M.tr (h g)) ↔ M.tr (M.app F g))
  | .cons a r, h => ∀ v, M.S a v → M.MemS c b r fun g => M.app (h g) v
theorem mem_read {σ : Nat → M.D} {c : RTy} (b : Bool) : ∀ (as : Args) (t : T) (ρ : Nat → M.D) (h : M.D → M.D), (∀ l : List M.D, l.length = lenA as → ∀ F g, M.val σ (scons g (scons F (pushL l ρ))) t = h g) →
    (M.tru σ (allN as (.ex (P1 c) (.all c (.iff (sgn b (.atom (sp2 (lenA as) t))) (.atom (app (bound 1) (bound 0))))))) ρ ↔ M.MemS c b as h)
  | .nil, t, ρ, h, e => exists_congr fun F => and_congr .rfl <| forall_congr' fun g => imp_congr .rfl <| (tru_iff _ _ _ _).trans <| iff_congr (by
      have := e [] rfl F g
      cases b
      · exact not_congr (Iff.of_eq (congrArg M.tr this))
      · exact Iff.of_eq (congrArg M.tr this)) .rfl
  | .cons a r, t, ρ, h, e => forall_congr' fun v => imp_congr .rfl <| mem_read b r (app t (bound (lenA r + 2))) (scons v ρ) _ fun l k F g => by
      have a1 := e (v :: l) (by show l.length + 1 = _; rw [k]; rfl) F g
      have a2 := pushL_at l (scons v ρ) 0
      rw [k] at a2
      show M.app (M.val σ (scons g (scons F (pushL l (scons v ρ)))) t) (pushL l (scons v ρ) (lenA r + 0)) = _
      rw [a2]; exact congrArg (M.app · v) a1
theorem mem_sem {as : Args} (h : Mem G Ax as) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (b : Bool) : M.MemS (cl as) b as id :=
  (mem_read b as (bound 0) σ id fun _ _ _ _ => rfl).mp (v _ (h b) σ m σ)
/-- What is used of `Mem`: functions with the same *extensional* properties have the same
    extension. -/
theorem mem_co {c : RTy} (as0 : Args) {f g : M.D} (hf : M.S c f) (hg : M.S c g) (K : ∀ F, M.S (P1 c) F → (∀ u w, M.S c u → M.S c w → M.coS as0 u w → (M.tr (M.app F u) ↔ M.tr (M.app F w))) → M.tr (M.app F f) → M.tr (M.app F g)) :
    ∀ (as : Args) (h : M.D → M.D), M.MemS c true as h → M.MemS c false as h → (∀ u w, M.S c u → M.S c w → M.coS as0 u w → M.coS as (h u) (h w)) → M.coS as (h f) (h g)
  | .nil, h, p, n, e => by
    obtain ⟨F, hF, p⟩ := p; obtain ⟨N, hN, n⟩ := n
    have p : ∀ g, M.S c g → (M.tr (h g) ↔ M.tr (M.app F g)) := p
    have n : ∀ g, M.S c g → (¬ M.tr (h g) ↔ M.tr (M.app N g)) := n
    have e : ∀ u w, M.S c u → M.S c w → M.coS as0 u w → (M.tr (h u) ↔ M.tr (h w)) := e
    refine ⟨fun t => (p g hg).mpr (K F hF (fun u w a b k => (p u a).symm.trans ((e u w a b k).trans (p w b))) ((p f hf).mp t)), fun t => ?_⟩
    refine Classical.byContradiction fun q => ?_
    exact (n g hg).mpr (K N hN (fun u w a b k => (n u a).symm.trans ((not_congr (e u w a b k)).trans (n w b))) ((n f hf).mp q)) t
  | .cons _ r, h, p, n, e => fun v s => mem_co as0 hf hg K r _ (p v s) (n v s) fun u w a b k => e u w a b k v s
/-- Something predicative is true of each function g. -/
theorem mem_none (rich : Rich G) {σ : Nat → M.D} (m : M.Mod G σ) {c : RTy} {g : M.D} (sg : M.S c g) (none : ∀ F, M.S (P1 c) F → ¬ M.tr (M.app F g)) :
    ∀ (cs : Args) (h : M.D → M.D), WFA cs → M.MemS c true cs h → M.MemS c false cs h → False
  | .nil, h, _, p, n => by
    obtain ⟨F, sF, p⟩ := p; obtain ⟨N, sN, n⟩ := n
    exact none N sN ((n g sg).mp fun t => none F sF ((p g sg).mp t))
  | .cons b r, h, w, p, n => by
    obtain ⟨y, _, hy⟩ := rich b w.1 0
    exact mem_none rich m sg none r _ w.2 (p _ (m y _ hy)) (n _ (m y _ hy))
/-- "φ = θ .⊃. φ!x ≡ₓ θ!x": identical functions have the same extension. -/
abbrev leibF (as : Args) : RF := .all (cl as) (.all (cl as) (.imp (identT (cl as) (bound 1) (bound 0)) (allN as (.iff (lN as (cv as)) (cv as)))))
abbrev Leib (G : RCtx) (Ax : RF → Prop) (as : Args) : Prop := HTrace G Ax (leibF as)
theorem tru_leib (as : Args) (σ ρ : Nat → M.D) : M.tru σ (leibF as) ρ ↔ ∀ f, M.S (cl as) f → ∀ g, M.S (cl as) g → M.same (cl as) f g → M.coS as f g :=
  forall_congr' fun f => imp_congr .rfl <| forall_congr' fun g => imp_congr .rfl <| (tru_imp _ _ _ _).trans <| imp_congr (tru_identT _ _ _ _) <|
    (tru_agS as (s := weak) ⟨fun _ => rfl, fun _ => rfl⟩ (still_bound σ (scons f ρ) (lenA as) g)).trans (agS_cv as σ ρ f g)
theorem mem_same {as : Args} (h : Mem G Ax as) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) {f g : M.D} (hf : M.S (cl as) f) (hg : M.S (cl as) g) (s : M.same (cl as) f g) : M.coS as f g :=
  mem_co as hf hg (fun F hF _ => s F hF) as id (mem_sem h v m true) (mem_sem h v m false) fun _ _ _ _ k => k
theorem same_co {as : Args} (h : Leib G Ax as) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) {f g : M.D} (hf : M.S (cl as) f) (hg : M.S (cl as) g) (s : M.same (cl as) f g) : M.coS as f g :=
  (tru_leib as σ σ).mp (v _ h σ m σ) f hf g hg s

/-! ## 3. Reading and typing -/

theorem sem_cl (as : Args) (σ ρ : Nat → M.D) (ψ : RF) (f : CF) : ctru M σ (.cls as (.base ψ) f) ρ ↔ ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ ∧ ctru M σ f (scons g ρ) := .rfl
theorem c_base (σ ρ : Nat → M.D) (p : RF) : ctru M σ (.base p) ρ ↔ M.tru σ p ρ := .rfl
theorem c_neg (σ ρ : Nat → M.D) (d : CF) : ctru M σ (.neg d) ρ ↔ ¬ ctru M σ d ρ := .rfl
theorem c_disj (σ ρ : Nat → M.D) (d e : CF) : ctru M σ (.disj d e) ρ ↔ (ctru M σ d ρ ∨ ctru M σ e ρ) := .rfl
theorem c_all (σ ρ : Nat → M.D) (a : RTy) (d : CF) : ctru M σ (.bind .univ a d) ρ ↔ ∀ v, M.S a v → ctru M σ d (scons v ρ) := .rfl
theorem c_ex (σ ρ : Nat → M.D) (a : RTy) (d : CF) : ctru M σ (.bind .exist a d) ρ ↔ ∃ v, M.S a v ∧ ctru M σ d (scons v ρ) := .rfl
theorem two_ways {p q : Prop} : ((p → q) ∧ (q → p)) ↔ (p ↔ q) := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
macro "csem" : tactic => `(tactic| simp only [↓c_imp, ↓c_iff, ↓c_conj, ↓sem_eqC, ↓sem_clv, sem_cl, c_neg, c_disj, c_all, c_ex, c_base, ↓tru_fit, tru_co, two_ways, agS_cv, agS_lN, tru_lift1, tru_shift, tru_atom1, ↓tru_identT, v0, v1, vf])

local notation "TY" => QTyped Predicative
theorem q_lN {as : Args} {B : RCtx} {p : RF} (h : TY G (pushN as B) p) (a : RTy) : TY G (pushN as (rpush a B)) (lN as p) := qtyped_apply (maps_undN as (weak_rmaps a B)) h
theorem q_fit {as : Args} {B : RCtx} {p : RF} (pa : PredicativeA as) (h : TY G (pushN as B) p) : TY G (rpush (cl as) B) (fitF as p) := allN_q pa ⟨⟨cv_typed as B, q_lN h _⟩, q_lN h _, cv_typed as B⟩
theorem q_co {as : Args} {B : RCtx} {p r : RF} (pa : PredicativeA as) (h : TY G (pushN as B) p) (k : TY G (pushN as B) r) : TY G B (allN as (.iff p r)) := allN_q pa ⟨⟨h, k⟩, k, h⟩
theorem t_eqC {as : Args} {B : RCtx} {p r : RF} (pa : PredicativeA as) (h : TY G (pushN as B) p) (k : TY G (pushN as B) r) : CTyped G B (eqC as p r) := ⟨pa, h, pa, q_lN k _, q_ident (cl_pred pa) (.idx rfl) (.idx rfl)⟩
theorem t_clv {as : Args} {B : RCtx} {f : CF} (pa : PredicativeA as) (h : CTyped G (rpush (cl as) B) f) : CTyped G (rpush (cl as) B) (clv as f) := ⟨pa, cv_typed as B, ctyped_apply (rmaps_under (weak_rmaps _ B) _) h⟩
theorem t_iff {B : RCtx} {d e : CF} (h : CTyped G B d) (k : CTyped G B e) : CTyped G B (.iff d e) := ⟨⟨h, k⟩, k, h⟩
theorem t_lift {c : RTy} {B : RCtx} {f : CF} (h : CTyped G (rpush c B) f) (a : RTy) : CTyped G (rpush c (rpush a B)) (capply (under weak) f) := ctyped_apply (rmaps_under (weak_rmaps a B) c) h

theorem leibF_typed {as : Args} (pa : PredicativeA as) : TY G rnil (leibF as) :=
  have q := cl_pred pa
  ⟨q, q, q_ident q (.idx rfl) (.idx rfl), q_co pa (q_lN (cv_typed as _) _) (cv_typed as _)⟩
/-- `Mem` gives `Leib`. -/
theorem leib_of_mem (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (h : Mem G Ax as) : Leib G Ax as :=
  d_valid (d := .base (leibF as)) rich cc (leibF_typed pa) fun _ v σ m ρ => (tru_leib as σ ρ).mpr fun _ hf _ hg => mem_same h v m hf hg

section
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {ψ χ φ : RF} {f g : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hφ : TY G (pushN as rnil) φ) (hf : TY G (rpush (cl as) rnil) f) (hg : TY G (rpush (cl as) rnil) g)
include rich cc pa

/-! ## 4. The propositions -/

section One
include hψ hf
/-- ∗20·1, ∗21·1. -/
theorem g_1 : CThm G Ax (.iff (.cls as (.base ψ) (.base f)) (.base (.ex (cl as) (.conj (fitF as ψ) f)))) := by
  refine c_valid rich cc (t_iff ⟨pa, hψ, hf⟩ ⟨cl_pred pa, q_fit pa hψ, hf⟩) fun M v σ m ρ => ?_
  rw [c_iff]
  exact exists_congr fun g => and_congr .rfl ((and_congr (tru_fit as σ ρ g ψ).symm .rfl).trans (tru_conj _ _ _ _).symm)
/-- ∗20·12, ∗21·12. -/
theorem g_12 (r : RedAt G Ax as ψ) : CThm G Ax (.ex (cl as) (.conj (.base (fitF as ψ)) (.iff (.cls as (.base (lN as ψ)) (.base (lift1 f))) (clv as (.base f))))) := by
  refine c_valid rich cc ⟨cl_pred pa, q_fit pa hψ, t_iff ⟨pa, q_lN hψ _, q_lift hf _⟩ (t_clv pa hf)⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  exact ⟨g, sg, k, exists_congr fun h => and_congr .rfl (and_congr ⟨fun l => ag_co k l, fun l => agS_coS k l⟩ .rfl)⟩
/-- ∗20·16, ∗21·16. -/
theorem g_16 (r : RedAt G Ax as ψ) : CThm G Ax (.ex (cl as) (.iff (.cls as (.base (lN as ψ)) (.base (lift1 f))) (clv as (.base f)))) := by
  refine c_valid rich cc ⟨cl_pred pa, t_iff ⟨pa, q_lN hψ _, q_lift hf _⟩ (t_clv pa hf)⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  exact ⟨g, sg, exists_congr fun h => and_congr .rfl (and_congr ⟨fun l => ag_co k l, fun l => agS_coS k l⟩ .rfl)⟩
/-- ∗20·17, ∗21·17. -/
theorem g_17 (r : RedAt G Ax as ψ) : CThm G Ax (.imp (allC as (.base f)) (.cls as (.base ψ) (.base f))) := by
  refine c_valid rich cc ⟨⟨cl_pred pa, t_clv pa hf⟩, pa, hψ, hf⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  intro h
  obtain ⟨u, su, l, t⟩ := h g sg
  exact ⟨u, su, agS_coS k l, t⟩
/-- ∗20·53, ∗21·53: β = α .⊃_β. φβ :≡. φα. -/
theorem g_53 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.iff (.all (cl as) (.imp (eqC as (cv as) (lN as ψ)) (clv as (.base f)))) (.cls as (.base ψ) (.base f))) := by
  refine c_valid rich cc (t_iff ⟨cl_pred pa, t_eqC pa (cv_typed as _) (q_lN hψ _), t_clv pa hf⟩ ⟨pa, hψ, hf⟩) fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  constructor
  · intro h
    obtain ⟨u, su, l, t⟩ := h g sg ⟨g, sg, co_refl _ _, g, sg, k, same_refl g⟩
    exact ⟨u, su, agS_coS k l, t⟩
  · rintro ⟨u, su, l, t⟩ w sw ⟨w', sw', c1, u', su', l', s⟩
    exact ⟨u, su, co_trans c1 (co_trans (E sw' su' s) (ag_co l' l)), t⟩
/-- ∗20·54, ∗21·54. -/
theorem g_54 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.iff (.ex (cl as) (.conj (eqC as (cv as) (lN as ψ)) (clv as (.base f)))) (.cls as (.base ψ) (.base f))) := by
  refine c_valid rich cc (t_iff ⟨cl_pred pa, t_eqC pa (cv_typed as _) (q_lN hψ _), t_clv pa hf⟩ ⟨pa, hψ, hf⟩) fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  constructor
  · rintro ⟨w, sw, ⟨w', sw', c1, u', su', l', s⟩, u, su, l, t⟩
    exact ⟨u, su, agS_coS l' (co_trans (co_symm (co_trans c1 (E sw' su' s))) l), t⟩
  · rintro ⟨u, su, l, t⟩
    exact ⟨g, sg, ⟨g, sg, co_refl _ _, g, sg, k, same_refl g⟩, u, su, ag_co k l, t⟩
end One

section Var
include hf
/-- ∗20·112 and ∗20·7, ∗21·112 and ∗21·7: ∗12·1 is taken at f, a function of functions; it is
    ∗12·1 for relations also. -/
theorem g_112 (r : RedAt G Ax (.cons (cl as) .nil) f) : CThm G Ax (.ex (P1 (cl as)) (.all (cl as) (.iff (clv as (.base (lift1 f))) (.cls as (.base (cv as)) (.base (.atom (app (bound 2) (bound 0)))))))) := by
  have pc := cl_pred pa
  refine c_valid rich cc ⟨pred_one pc, pc, t_iff (t_clv pa (q_lift hf _)) ⟨pa, cv_typed as _, _, .ap (.idx rfl) (.idx rfl)⟩⟩ fun M v σ m ρ => ?_
  have r : HTrace G Ax (comp (cl as) (order (cl as) + 1) f) := by rw [comp_one]; exact r
  obtain ⟨F, sF, k⟩ := v _ r σ m ρ
  have k : ∀ u, M.S (cl as) u → (M.tru σ f (scons u ρ) ↔ M.tr (M.app F u)) := fun u su => by have := (tru_iff _ _ _ _).mp (k u su); rwa [tru_lift1] at this
  csem
  exact ⟨F, sF, fun g _ => exists_congr fun h => ⟨fun ⟨a, b, c⟩ => ⟨a, b, (k h a).mp c⟩, fun ⟨a, b, c⟩ => ⟨a, b, (k h a).mpr c⟩⟩⟩
/-- ∗20·6, ∗21·6, the class having the smallest scope. -/
theorem g_6 : CThm G Ax (.iff (exC as (.base f)) (.neg (.all (cl as) (.neg (clv as (.base f)))))) := by
  have t := t_clv (f := .base f) pa hf
  refine c_valid rich cc (t_iff ⟨cl_pred pa, t⟩ ⟨cl_pred pa, t⟩) fun M v σ m ρ => ?_
  rw [c_iff]
  exact ⟨fun ⟨g, sg, k⟩ h => h g sg k, fun h => Classical.byContradiction fun n => h fun g sg k => n ⟨g, sg, k⟩⟩
/-- ∗20·61, ∗21·61: β is ẑ(θ!z), θ the name y. -/
theorem g_61 {y : Nat} (hy : G y = some (cl as)) : CThm G Ax (.imp (allC as (.base f)) (.cls as (.base (.atom (sp (lenA as) (free y)))) (.base f))) := by
  have t := t_clv (f := .base f) pa hf
  refine c_valid rich cc ⟨⟨cl_pred pa, t⟩, pa, ⟨_, sp_has as (.var hy)⟩, hf⟩ fun M v σ m ρ => ?_
  csem
  intro h
  obtain ⟨u, su, l, t⟩ := h _ (m y _ hy)
  exact ⟨u, su, (agS_sp as (still_free σ ρ _ y)).mpr l, t⟩
/-- ∗20·63, ∗21·63. -/
theorem g_63 {p : RF} (hp : TY G rnil p) : CThm G Ax (.imp (allC as (.base (.disj (rshift p) f))) (.disj (.base p) (allC as (.base f)))) := by
  have t := t_clv (f := .base f) pa hf
  have t' := t_clv (f := .base (.disj (rshift p) f)) pa ⟨q_shift hp _, hf⟩
  refine c_valid rich cc ⟨⟨cl_pred pa, t'⟩, hp, cl_pred pa, t⟩ fun M v σ m ρ => ?_
  csem
  intro h
  by_cases k : M.tru σ p ρ
  · exact .inl k
  · refine .inr fun g sg => ?_
    obtain ⟨u, su, l, t⟩ := h g sg
    exact ⟨u, su, l, t.resolve_left fun t => k ((tru_shift _ _ _ _).mp t)⟩
include hg
/-- ∗20·64, ∗21·64. -/
theorem g_64 {y : Nat} (hy : G y = some (cl as)) : CThm G Ax (.imp (.conj (allC as (.base f)) (allC as (.base g))) (.conj (.cls as (.base (.atom (sp (lenA as) (free y)))) (.base f)) (.cls as (.base (.atom (sp (lenA as) (free y)))) (.base g)))) := by
  have t := t_clv (f := .base f) pa hf; have t' := t_clv (f := .base g) pa hg
  have ty : TY G (pushN as rnil) (.atom (sp (lenA as) (free y))) := ⟨_, sp_has as (.var hy)⟩
  refine c_valid rich cc ⟨⟨⟨cl_pred pa, t⟩, cl_pred pa, t'⟩, ⟨pa, ty, hf⟩, pa, ty, hg⟩ fun M v σ m ρ => ?_
  csem
  rintro ⟨h, k⟩
  obtain ⟨u, su, l, t⟩ := h _ (m y _ hy); obtain ⟨u', su', l', t'⟩ := k _ (m y _ hy)
  exact ⟨⟨u, su, (agS_sp as (still_free σ ρ _ y)).mpr l, t⟩, u', su', (agS_sp as (still_free σ ρ _ y)).mpr l', t'⟩
/-- ∗20·111, ∗21·111. -/
theorem g_111 : CThm G Ax (.imp (.base (.all (cl as) (.iff f g))) (.all (cl as) (.iff (clv as (.base f)) (clv as (.base g))))) := by
  have t := t_clv (f := .base f) pa hf; have t' := t_clv (f := .base g) pa hg
  refine c_valid rich cc ⟨⟨cl_pred pa, ⟨hf, hg⟩, hg, hf⟩, cl_pred pa, t_iff t t'⟩ fun M v σ m ρ => ?_
  csem
  intro h g _
  exact exists_congr fun u => ⟨fun ⟨a, b, c⟩ => ⟨a, b, ((tru_iff _ _ _ _).mp (h u a)).mp c⟩, fun ⟨a, b, c⟩ => ⟨a, b, ((tru_iff _ _ _ _).mp (h u a)).mpr c⟩⟩
end Var

section Two
include hψ hχ
/-- ∗20·11, ∗21·11: f{ẑ(ψz)} depends on the extension of ψ only. -/
theorem g_11 (hf : TY G (rpush (cl as) rnil) f) : CThm G Ax (.imp (.base (allN as (.iff ψ χ))) (.iff (.cls as (.base ψ) (.base f)) (.cls as (.base χ) (.base f)))) := by
  refine c_valid rich cc ⟨q_co pa hψ hχ, t_iff ⟨pa, hψ, hf⟩ ⟨pa, hχ, hf⟩⟩ fun M v σ m ρ => ?_
  csem
  intro h
  exact exists_congr fun g => and_congr .rfl (and_congr ⟨ag_change h, ag_change (allS_mono (fun _ => Iff.symm) as ρ h)⟩ .rfl)
/-- ∗20·18, ∗21·18. -/
theorem g_18 (hf : TY G (rpush (cl as) rnil) f) (mm : Leib G Ax as) : CThm G Ax (.imp (eqC as ψ χ) (.iff (.cls as (.base ψ) (.base f)) (.cls as (.base χ) (.base f)))) := by
  refine c_valid rich cc ⟨t_eqC pa hψ hχ, t_iff ⟨pa, hψ, hf⟩ ⟨pa, hχ, hf⟩⟩ fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  rintro ⟨g, sg, k, h, sh, l, s⟩
  have e := E sg sh s
  exact exists_congr fun u => and_congr .rfl (and_congr ⟨fun q => agS_coS l (co_trans (co_symm e) (ag_co k q)), fun q => agS_coS k (co_trans e (ag_co l q))⟩ .rfl)
/-- ∗20·13, ∗21·13. -/
theorem g_13 (r : RedAt G Ax as ψ) : CThm G Ax (.imp (.base (allN as (.iff ψ χ))) (eqC as ψ χ)) := by
  refine c_valid rich cc ⟨q_co pa hψ hχ, t_eqC pa hψ hχ⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  exact fun h => ⟨g, sg, k, g, sg, ag_change h k, same_refl g⟩
/-- ∗20·14, ∗21·14. -/
theorem g_14 (mm : Leib G Ax as) : CThm G Ax (.imp (eqC as ψ χ) (.base (allN as (.iff ψ χ)))) := by
  refine c_valid rich cc ⟨t_eqC pa hψ hχ, q_co pa hψ hχ⟩ fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  exact fun ⟨g, sg, k, h, sh, l, s⟩ => ag_two (agS_coS k (E sg sh s)) l
/-- **∗20·15, ∗21·15**: identity of classes is sameness of extension. -/
theorem g_15 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.iff (.base (allN as (.iff ψ χ))) (eqC as ψ χ)) := by
  refine c_valid rich cc (t_iff (q_co pa hψ hχ) (t_eqC pa hψ hχ)) fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  exact ⟨fun h => ⟨g, sg, k, g, sg, ag_change h k, same_refl g⟩, fun ⟨g, sg, k, h, sh, l, s⟩ => ag_two (agS_coS k (E sg sh s)) l⟩
/-- "(F) : F!ẑ(ψz) .⊃. F!ẑ(χz)". -/
abbrev leibC (as : Args) (ψ χ : RF) : CF := .all (P1 (cl as)) (.imp (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0))))) (.cls as (.base (lN as χ)) (.base (.atom (app (bound 1) (bound 0))))))
omit rich cc in
theorem t_leib : CTyped G rnil (leibC as ψ χ) := by
  have a1 : TY G (rpush (cl as) (rpush (P1 (cl as)) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨pred_one (cl_pred pa), ⟨pa, q_lN hψ _, a1⟩, pa, q_lN hχ _, a1⟩
omit cc hψ hχ in
/-- What ∗20·19 comes to: whoever has F!ẑ(ψz) .⊃. F!ẑ(χz) for all F has ψ ≡ χ. -/
theorem leib_ext (mm : Mem G Ax as) (r : RedAt G Ax as ψ) (v : ∀ w, HTrace G Ax w → M.Valid G w) {σ : Nat → M.D} (m : M.Mod G σ) (ρ : Nat → M.D)
    (h : ∀ F, M.S (P1 (cl as)) F → (∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ ∧ M.tr (M.app F g)) → ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ χ) g ρ ∧ M.tr (M.app F g)) :
    ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ ∧ M.agS as (M.tru σ χ) g ρ := by
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have p := mem_sem mm v m true; have n := mem_sem mm v m false
  have ex : ∃ u, M.S (cl as) u ∧ M.agS as (M.tru σ χ) u ρ := Classical.byContradiction fun no => by
    have none : ∀ F, M.S (P1 (cl as)) F → ¬ M.tr (M.app F g) := fun F sF t => no (by obtain ⟨u, a, b, _⟩ := h F sF ⟨g, sg, k, t⟩; exact ⟨u, a, b⟩)
    exact mem_none rich m sg none as id (predicativeA_wf _ pa) p n
  obtain ⟨u, su, l⟩ := ex
  refine ⟨g, sg, k, agS_coS l (co_symm (mem_co as sg su (fun F sF e t => ?_) as id p n fun _ _ _ _ k => k))⟩
  obtain ⟨u', su', l', t⟩ := h F sF ⟨g, sg, k, t⟩
  exact (e u' u su' su (ag_co l' l)).mp t
/-- **∗20·19, ∗21·19**. PM use ∗20·112, that is, ∗12·1 for a function of functions. It is not
    needed: for F one takes "φ!x" and "∼φ!x", x being given. -/
theorem g_19 (r : RedAt G Ax as ψ) (mm : Mem G Ax as) : CThm G Ax (.iff (eqC as ψ χ) (leibC as ψ χ)) := by
  refine c_valid rich cc (t_iff (t_eqC pa hψ hχ) (t_leib pa hψ hχ)) fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as (leib_of_mem rich cc pa mm) v σ m u w
  have L := leib_ext (ψ := ψ) (χ := χ) rich pa mm r v m ρ
  csem
  constructor
  · rintro ⟨g, sg, k, h, sh, l, s⟩ F _ ⟨u, su, q, t⟩
    exact ⟨u, su, agS_coS l (co_trans (co_symm (E sg sh s)) (ag_co k q)), t⟩
  · intro h
    obtain ⟨g, sg, k, l⟩ := L h
    exact ⟨g, sg, k, g, sg, l, same_refl g⟩
/-- ∗20·191, ∗21·191. -/
theorem g_191 (r : RedAt G Ax as ψ) (mm : Mem G Ax as) : CThm G Ax (.iff (eqC as ψ χ) (.all (P1 (cl as)) (.iff (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0))))) (.cls as (.base (lN as χ)) (.base (.atom (app (bound 1) (bound 0)))))))) := by
  have t := t_leib (G := G) pa hψ hχ
  refine c_valid rich cc (t_iff (t_eqC pa hψ hχ) ⟨t.1, t_iff t.2.1 t.2.2⟩) fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as (leib_of_mem rich cc pa mm) v σ m u w
  have L := leib_ext (ψ := ψ) (χ := χ) rich pa mm r v m ρ
  csem
  constructor
  · rintro ⟨g, sg, k, h, sh, l, s⟩ F _
    have e := E sg sh s
    exact ⟨fun ⟨u, su, q, t⟩ => ⟨u, su, agS_coS l (co_trans (co_symm e) (ag_co k q)), t⟩, fun ⟨u, su, q, t⟩ => ⟨u, su, agS_coS k (co_trans e (ag_co l q)), t⟩⟩
  · intro h
    obtain ⟨g, sg, k, l⟩ := L fun F sF => (h F sF).mp
    exact ⟨g, sg, k, g, sg, l, same_refl g⟩
/-- ∗20·21, ∗21·21. -/
theorem g_21 (mm : Leib G Ax as) : CThm G Ax (.iff (eqC as ψ χ) (eqC as χ ψ)) := by
  refine c_valid rich cc (t_iff (t_eqC pa hψ hχ) (t_eqC pa hχ hψ)) fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  exact ⟨fun ⟨g, sg, k, h, sh, l, s⟩ => ⟨h, sh, l, h, sh, agS_coS k (E sg sh s), same_refl h⟩, fun ⟨g, sg, k, h, sh, l, s⟩ => ⟨h, sh, l, h, sh, agS_coS k (E sg sh s), same_refl h⟩⟩
/-- ∗20·25, ∗21·… (not printed for relations): α = ẑ(ψz) .≡_α. α = ẑ(χz) :≡. ẑ(ψz) = ẑ(χz). -/
theorem g_25 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.iff (.all (cl as) (.iff (eqC as (cv as) (lN as ψ)) (eqC as (cv as) (lN as χ)))) (eqC as ψ χ)) := by
  refine c_valid rich cc (t_iff ⟨cl_pred pa, t_iff (t_eqC pa (cv_typed as _) (q_lN hψ _)) (t_eqC pa (cv_typed as _) (q_lN hχ _))⟩ (t_eqC pa hψ hχ)) fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  constructor
  · intro h
    obtain ⟨u, su, c1, w, sw, l, s⟩ := (h g sg).mp ⟨g, sg, co_refl _ _, g, sg, k, same_refl g⟩
    exact ⟨u, su, agS_coS k c1, w, sw, l, s⟩
  · rintro ⟨g, sg, k, h, sh, l, s⟩ u _
    have e := E sg sh s
    exact ⟨fun ⟨w, sw, c1, w', sw', q, s'⟩ => ⟨w, sw, c1, w, sw, agS_coS l (co_trans (co_symm e) (co_trans (ag_co k q) (co_symm (E sw sw' s')))), same_refl w⟩,
      fun ⟨w, sw, c1, w', sw', q, s'⟩ => ⟨w, sw, c1, w, sw, agS_coS k (co_trans e (co_trans (ag_co l q) (co_symm (E sw sw' s')))), same_refl w⟩⟩
include hφ
/-- ∗20·22·23·24, ∗21·22·23·24. -/
theorem g_22 (mm : Leib G Ax as) : CThm G Ax (.conj (.imp (.conj (eqC as φ ψ) (eqC as ψ χ)) (eqC as φ χ)) (.conj (.imp (.conj (eqC as φ ψ) (eqC as φ χ)) (eqC as ψ χ)) (.imp (.conj (eqC as ψ φ) (eqC as χ φ)) (eqC as ψ χ)))) := by
  have t1 := t_eqC (G := G) pa hφ hψ; have t2 := t_eqC (G := G) pa hψ hχ; have t3 := t_eqC (G := G) pa hφ hχ
  refine c_valid rich cc ⟨⟨⟨t1, t2⟩, t3⟩, ⟨⟨t1, t3⟩, t2⟩, ⟨t_eqC pa hψ hφ, t_eqC pa hχ hφ⟩, t2⟩ fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨⟨g, sg, k, h, sh, l, s⟩, g', sg', k', h', sh', l', s'⟩ <;> have e := E sg sh s <;> have e' := E sg' sh' s'
  · exact ⟨g, sg, k, g, sg, agS_coS l' (co_symm (co_trans e (co_trans (ag_co l k') e'))), same_refl g⟩
  · exact ⟨h, sh, l, h, sh, agS_coS l' (co_trans (co_symm e') (co_trans (ag_co k' k) e)), same_refl h⟩
  · exact ⟨g, sg, k, g, sg, agS_coS k' (co_trans e' (co_trans (ag_co l' l) (co_symm e))), same_refl g⟩
end Two

section Alone
include hψ
/-- **∗20·2, ∗21·2**: ẑ(ψz) = ẑ(ψz) is ∗12·1 at ψ, no more and no less. -/
theorem g_2 : CThm G Ax (eqC as ψ ψ) ↔ RedAt G Ax as ψ := by
  constructor
  · intro d
    have o : CTyped G rnil (.base (compN as (maxOrder as + 1) ψ)) := by
      have c := cv_typed (G := G) as rnil; have l := q_lN (as := as) hψ (cl as)
      exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
    refine c_valid (c := .base (compN as (maxOrder as + 1) ψ)) rich cc o fun M v σ m ρ => (tru_compN σ ρ).mpr ?_
    obtain ⟨g, sg, k, _⟩ := (sem_eqC as σ ρ ψ ψ).mp ((cel_true σ ρ _).mp (v _ d σ m ρ))
    exact ⟨g, sg, k⟩
  · intro r
    refine c_valid rich cc (t_eqC pa hψ hψ) fun M v σ m ρ => ?_
    obtain ⟨g, sg, k⟩ := red_sem r v m ρ
    rw [sem_eqC]; exact ⟨g, sg, k, g, sg, k, same_refl g⟩
/-- ∗20·151, ∗21·151, and with it ∗20·41, ∗21·41 (ẑ(ψz) ∈ Cls) and "(∃α).ẑ(ψz) = α". -/
theorem g_151 (r : RedAt G Ax as ψ) : CThm G Ax (.ex (cl as) (eqC as (lN as ψ) (cv as))) := by
  refine c_valid rich cc ⟨cl_pred pa, t_eqC pa (q_lN hψ _) (cv_typed as _)⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  exact ⟨g, sg, g, sg, k, g, sg, co_refl _ _, same_refl g⟩
/-- "(∃φ) . α = ẑ(φ!z)", α the loose variable: the condition in the definition of Cls and Rel. -/
abbrev isCls (as : Args) : RF := cel (.ex (cl as) (.cls as (.base (cv as)) (.base (identT (cl as) (bound 2) (bound 0)))))
omit rich cc hψ in
theorem isCls_typed (B : RCtx) : TY G (rpush (cl as) B) (isCls as) :=
  cel_typed (c := .ex (cl as) (.cls as _ _)) ⟨cl_pred pa, pa, cv_typed as _, q_ident (cl_pred pa) (.idx rfl) (.idx rfl)⟩
/-- **∗20·4, ∗21·4**: ẑ(ψz) ∈ Cls .≡. (∃φ) . ẑ(ψz) = ẑ(φ!z). "Cls" is α̂{(∃φ).α = ẑ(φ!z)}, a class of
    classes; so there must be a predicative function with that extension, and ∗12·1 is
    taken at "(∃φ) . α = ẑ(φ!z)". -/
theorem g_4 (r : RedAt G Ax (.cons (cl as) .nil) (isCls as)) : CThm G Ax (.iff (cls2 as (isCls as) (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0)))))) (.ex (cl as) (eqC as (lN as ψ) (cv as)))) := by
  have pc := cl_pred pa
  have a1 : TY G (rpush (cl as) (rpush (cl as) (rpush (P1 (cl as)) rnil))) (.atom (app (bound 2) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have a2 : TY G (rpush (cl as) (rpush (P1 (cl as)) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  refine c_valid rich cc (t_iff ⟨pred_one pc, ⟨pc, t_iff (t_clv pa (q_lift (isCls_typed pa rnil) _)) ⟨pa, cv_typed as _, a1⟩⟩, pa, q_lN hψ _, a2⟩ ⟨pc, t_eqC pa (q_lN hψ _) (cv_typed as _)⟩) fun M v σ m ρ => ?_
  have r : HTrace G Ax (comp (cl as) (order (cl as) + 1) (isCls as)) := by rw [comp_one]; exact r
  obtain ⟨F, sF, k⟩ := v _ r σ m ρ
  have k : ∀ u, M.S (cl as) u → (M.tru σ (isCls as) (scons u ρ) ↔ M.tr (M.app F u)) := fun u su => by have := (tru_iff _ _ _ _).mp (k u su); rwa [tru_lift1] at this
  have all : ∀ u, M.S (cl as) u → M.tr (M.app F u) := fun u su => (k u su).mp ((cel_true _ _ _).mpr ⟨u, su, u, su, (agS_cv as σ _ u u).mpr (co_refl _ _), (tru_identT _ _ _ _).mpr (same_refl u)⟩)
  rw [c_iff]
  constructor
  · rintro ⟨_, _, h⟩
    obtain ⟨g, sg, l, _⟩ := ((c_conj _ _ _ _).mp h).2
    have l := (agS_lN as σ ρ _ g ψ).mp l
    exact ⟨g, sg, (sem_eqC as σ _ _ _).mpr ⟨g, sg, (agS_lN as σ ρ g g ψ).mpr l, g, sg, (agS_cv as σ ρ g g).mpr (co_refl _ _), same_refl g⟩⟩
  · rintro ⟨w, _, h⟩
    obtain ⟨g, sg, l, _⟩ := (sem_eqC as σ _ _ _).mp h
    have l := (agS_lN as σ ρ w g ψ).mp l
    refine ⟨F, sF, (c_conj _ _ _ _).mpr ⟨fun u _ => (c_iff _ _ _ _).mpr (exists_congr fun h => and_congr_right fun sh => ?_), g, sg, (agS_lN as σ ρ F g ψ).mpr l, all g sg⟩⟩
    exact ⟨fun h' => ⟨h'.1, all h sh⟩, fun h' => ⟨h'.1, (c_lift1 σ _ _ h (.base (lift1 (isCls as)))).mpr ((tru_lift1 _ _ _ _ _).mpr ((k h sh).mpr h'.2))⟩⟩
/-- ∗20·58, ∗21·58: ẑ(ψz) = (ια){α = ẑ(ψz)}. -/
theorem g_58 (r : RedAt G Ax as ψ) : CThm G Ax (.ex (cl as) (.conj (.all (cl as) (.iff (eqC as (cv as) (lN as (lN as ψ))) (eqC as (cv as) (lN as (cv as))))) (eqC as (lN as ψ) (cv as)))) := by
  have c0 := cv_typed (G := G) as rnil; have l0 := q_lN (as := as) hψ (cl as)
  have c1 := cv_typed (G := G) as (rpush (cl as) rnil)
  refine c_valid rich cc ⟨cl_pred pa, ⟨cl_pred pa, t_iff (t_eqC pa c1 (q_lN l0 _)) (t_eqC pa c1 (q_lN c0 _))⟩, t_eqC pa l0 c0⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  csem
  refine ⟨g, sg, fun u _ => exists_congr fun w => and_congr .rfl (and_congr .rfl (exists_congr fun w' => and_congr .rfl (and_congr ⟨ag_co k, agS_coS k⟩ .rfl))), g, sg, k, g, sg, co_refl _ _, same_refl g⟩
include hf hg
/-- ∗20·57, ∗21·57: ẑ(ψz) = (ια)(fα) .⊃: g{ẑ(ψz)} .≡. g{(ια)(fα)}. -/
theorem g_57 (mm : Leib G Ax as) : CThm G Ax (.imp (iotaC as (.base f) (eqC as (lN as ψ) (cv as))) (.iff (.cls as (.base ψ) (.base g)) (iotaC as (.base f) (clv as (.base g))))) := by
  have c0 := cv_typed (G := G) as rnil; have l0 := q_lN (as := as) hψ (cl as)
  have c1 := cv_typed (G := G) as (rpush (cl as) rnil)
  have i : ∀ {h : CF}, CTyped G (rpush (cl as) rnil) h → CTyped G rnil (iotaC as (.base f) h) := fun t =>
    ⟨cl_pred pa, ⟨cl_pred pa, t_iff (t_clv pa (q_lift hf _)) (t_eqC pa c1 (q_lN c0 _))⟩, t⟩
  refine c_valid rich cc ⟨i (t_eqC pa l0 c0), t_iff ⟨pa, hψ, hg⟩ (i (t_clv pa hg))⟩ fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  have lf : ∀ x y : M.D, ctru M σ (capply (under weak) (.base f)) (scons x (scons y ρ)) ↔ M.tru σ f (scons x ρ) := fun x y => c_lift1 σ ρ y x (.base f)
  csem
  simp only [lf]
  rintro ⟨b, sb, kb, u, su, q, w, sw, c1, s⟩
  have e := co_symm (co_trans c1 (co_symm (E su sw s)))   -- u ~ b
  constructor
  · rintro ⟨x, sx, k, t⟩
    exact ⟨b, sb, kb, x, sx, co_trans (co_symm e) (ag_co q k), t⟩
  · rintro ⟨b', sb', kb', x, sx, c, t⟩
    obtain ⟨y, sy, d1, z, sz, d2, s'⟩ := (kb b' sb').mp ((kb' b' sb').mpr ⟨b', sb', co_refl _ _, b', sb', co_refl _ _, same_refl _⟩)
    exact ⟨x, sx, agS_coS q (co_trans e (co_trans d2 (co_trans (co_symm (E sy sz s')) (co_trans (co_symm d1) c)))), t⟩
omit hg
/-- ∗20·59, ∗21·… : ẑ(ψz) = (ια)(fα) .≡. (ια)(fα) = ẑ(ψz). -/
theorem g_59 (mm : Leib G Ax as) : CThm G Ax (.iff (iotaC as (.base f) (eqC as (lN as ψ) (cv as))) (iotaC as (.base f) (eqC as (cv as) (lN as ψ)))) := by
  have c0 := cv_typed (G := G) as rnil; have l0 := q_lN (as := as) hψ (cl as)
  have c1 := cv_typed (G := G) as (rpush (cl as) rnil)
  have i : ∀ {h : CF}, CTyped G (rpush (cl as) rnil) h → CTyped G rnil (iotaC as (.base f) h) := fun t =>
    ⟨cl_pred pa, ⟨cl_pred pa, t_iff (t_clv pa (q_lift hf _)) (t_eqC pa c1 (q_lN c0 _))⟩, t⟩
  refine c_valid rich cc (t_iff (i (t_eqC pa l0 c0)) (i (t_eqC pa c0 l0))) fun M v σ m ρ => ?_
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  csem
  refine exists_congr fun b => and_congr .rfl (and_congr .rfl ⟨?_, ?_⟩)
  · rintro ⟨u, su, q, w, sw, c, s⟩; exact ⟨w, sw, c, w, sw, agS_coS q (E su sw s), same_refl w⟩
  · rintro ⟨u, su, c, w, sw, q, s⟩; exact ⟨w, sw, q, w, sw, co_trans c (E su sw s), same_refl w⟩
end Alone

/-- ∗20·701, ∗21·701: a variable class and a variable of any type b. ∗12·11 at f. -/
theorem g_701 {b : RTy} (qb : Predicative b) (hf : TY G (rpush b (rpush (cl as) rnil)) f) (r : RedAt G Ax (.cons (cl as) (.cons b .nil)) f) :
    CThm G Ax (.ex (cl (.cons (cl as) (.cons b .nil))) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 0)) (bound 1))))))))) := by
  have qa := cl_pred pa
  have a1 : TY G (pushN as (rpush b (rpush (cl as) (rpush (cl (.cons (cl as) (.cons b .nil))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have f1 : TY G (rpush (cl as) (rpush b (rpush (cl as) (rpush (cl (.cons (cl as) (.cons b .nil))) rnil)))) (rapply ⟨free, fun i => match i with | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+4)⟩ f) :=
    qtyped_apply ⟨fun _ _ e => .var e, fun i c e => by match i with | 0 => exact .idx e | 1 => exact .idx e | i+2 => cases e⟩ hf
  refine c_valid rich cc ⟨cl_pred ⟨qa, qb, trivial⟩, qa, qb, t_iff ⟨pa, a1, f1⟩ ⟨pa, a1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩⟩ fun M v σ m ρ => ?_
  obtain ⟨F, sF, k⟩ := (tru_compN (as := .cons (cl as) (.cons b .nil)) σ ρ).mp (v _ r σ m ρ)
  rw [c_ex]; refine ⟨F, sF, ?_⟩
  rw [c_all]; intro u _
  rw [c_all]; intro w sw
  rw [c_iff]
  exact exists_congr fun u' => and_congr_right fun su' => and_congr .rfl ((tru_apply ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | i+2 => rfl⟩).trans (k u' su' w sw))
/-- ∗20·702, ∗21·702: the variable of type b first. -/
theorem g_702 {b : RTy} (qb : Predicative b) (hf : TY G (rpush (cl as) (rpush b rnil)) f) (r : RedAt G Ax (.cons b (.cons (cl as) .nil)) f) :
    CThm G Ax (.ex (cl (.cons b (.cons (cl as) .nil))) (.all (cl as) (.all b (.iff
      (.cls as (.base (lN as (cv as))) (.base (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f)))
      (.cls as (.base (lN as (cv as))) (.base (.atom (app (app (bound 3) (bound 1)) (bound 0))))))))) := by
  have qa := cl_pred pa
  have a1 : TY G (pushN as (rpush b (rpush (cl as) (rpush (cl (.cons b (.cons (cl as) .nil))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have f1 : TY G (rpush (cl as) (rpush b (rpush (cl as) (rpush (cl (.cons b (.cons (cl as) .nil))) rnil)))) (rapply ⟨free, fun i => match i with | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩ f) :=
    qtyped_apply ⟨fun _ _ e => .var e, fun i c e => by match i with | 0 => exact .idx e | 1 => exact .idx e | i+2 => cases e⟩ hf
  refine c_valid rich cc ⟨cl_pred ⟨qb, qa, trivial⟩, qa, qb, t_iff ⟨pa, a1, f1⟩ ⟨pa, a1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩⟩ fun M v σ m ρ => ?_
  obtain ⟨F, sF, k⟩ := (tru_compN (as := .cons b (.cons (cl as) .nil)) σ ρ).mp (v _ r σ m ρ)
  rw [c_ex]; refine ⟨F, sF, ?_⟩
  rw [c_all]; intro u _
  rw [c_all]; intro w sw
  rw [c_iff]
  exact exists_congr fun u' => and_congr_right fun su' => and_congr .rfl ((tru_apply ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | i+2 => rfl⟩).trans (k w sw u' su'))
/-- ∗20·703, ∗21·703·704·705: two variable classes or relations, of any two kinds. ∗12·11 is taken at f. -/
theorem g_703 (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) (pb : PredicativeA bs) (r : RedAt G Ax (.cons (cl as) (.cons (cl bs) .nil)) f) :
    CThm G Ax (.ex (cl (.cons (cl as) (.cons (cl bs) .nil))) (.all (cl as) (.all (cl bs) (.iff
      (.cls as (.base (lN as (cv as))) (.cls bs (.base (rapply (undN (lenA bs) weak) (cv bs))) (.base (rapply (under (under ⟨free, fun i => bound (i+3)⟩)) f))))
      (.cls as (.base (lN as (cv as))) (.cls bs (.base (rapply (undN (lenA bs) weak) (cv bs))) (.base (.atom (app (app (bound 4) (bound 1)) (bound 0)))))))))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  have qq : Predicative (cl (.cons (cl as) (.cons (cl bs) .nil))) := cl_pred ⟨qa, qb, trivial⟩
  have a1 : TY G (pushN as (rpush (cl bs) (rpush (cl as) (rpush (cl (.cons (cl as) (.cons (cl bs) .nil))) rnil)))) (lN as (cv as)) := q_lN (cv_typed as _) _
  have b1 : TY G (pushN bs (rpush (cl as) (rpush (cl bs) (rpush (cl as) (rpush (cl (.cons (cl as) (.cons (cl bs) .nil))) rnil))))) (rapply (undN (lenA bs) weak) (cv bs)) := q_lN (as := bs) (cv_typed bs _) _
  have m0 : RMaps ⟨free, fun i => bound (i+3)⟩ G rnil (rpush (cl bs) (rpush (cl as) (rpush (cl (.cons (cl as) (.cons (cl bs) .nil))) rnil))) := ⟨fun _ _ e => .var e, fun _ _ e => by cases e⟩
  have f1 := qtyped_apply (rmaps_under (rmaps_under m0 (cl as)) (cl bs)) hf
  refine c_valid rich cc ⟨qq, qa, qb, t_iff ⟨pa, a1, pb, b1, f1⟩ ⟨pa, a1, pb, b1, _, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩⟩ fun M v σ m ρ => ?_
  obtain ⟨F, sF, k⟩ := (tru_compN (as := .cons (cl as) (.cons (cl bs) .nil)) σ ρ).mp (v _ r σ m ρ)
  rw [c_ex]
  refine ⟨F, sF, ?_⟩
  rw [c_all]; intro u su
  rw [c_all]; intro w sw
  rw [c_iff]
  refine exists_congr fun u' => ⟨?_, ?_⟩ <;> rintro ⟨su', cu, w', sw', cw, t⟩ <;> refine ⟨su', cu, w', sw', cw, ?_⟩
  · exact (k u' su' w' sw').mp ((tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u') w')).mp t)
  · exact (tru_apply (SRep.under (SRep.under ⟨fun _ => rfl, fun _ => rfl⟩ u') w')).mpr ((k u' su' w' sw').mpr t)
end

/-! ## 5. The meta-propositions -/

/-- ∗20·62, ∗21·62: generalization for variable classes. -/
theorem g_62 (rich : Rich G) {as : Args} (pa : PredicativeA as) {f : CF} (h : ∀ y, G y = some (cl as) → CThm G Ax (capply (openA (free y)) (clv as f))) : CThm G Ax (allC as f) := by
  refine qtrace_predicative.mp (gen0 rich (cl_pred pa) (u := cel (clv as f)) fun y hy => ?_)
  show QTrace _ _ _ (rapply (openA (free y)) (cel (clv as f)))
  rw [← cel_apply]; exact qtrace_predicative.mpr (h y hy)
/-- ∗20·631, ∗21·631: whether f{ẑ(ψz)} is significant depends only on the type of the class. -/
theorem g_631 {as : Args} {B : RCtx} {ψ χ f : CF} (h : CTyped G B (.cls as ψ f)) (k : CTyped G (pushN as B) χ) : CTyped G B (.cls as χ f) := ⟨h.1, k, h.2.2⟩
/-- ∗20·632, ∗21·632: and it is so if and only if f is a function of a predicative function. -/
theorem g_632 {as : Args} {B : RCtx} {ψ f : CF} (pa : PredicativeA as) (k : CTyped G (pushN as B) ψ) : CTyped G B (.cls as ψ f) ↔ CTyped G (rpush (cl as) B) f := ⟨fun h => h.2.2, fun h => ⟨pa, k, h⟩⟩
/-- ∗20·633, ∗21·633: exchange of two variable classes. -/
theorem g_633 (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {p : RF} (hp : TY G (rpush (cl bs) (rpush (cl as) rnil)) p) :
    HTrace G Ax (.all (cl as) (.all (cl bs) p)) ↔ HTrace G Ax (.all (cl bs) (.all (cl as) (exch p))) := by
  have qa := cl_pred pa; have qb := cl_pred pb
  constructor <;> intro d
  · exact d_valid (d := .base (.all (cl bs) (.all (cl as) (exch p)))) rich cc ⟨qb, qa, q_swap hp⟩ fun M v σ m ρ u su w sw => (tru_swap _ _ _ _ _).mpr (v _ d σ m ρ w sw u su)
  · exact d_valid (d := .base (.all (cl as) (.all (cl bs) p))) rich cc ⟨qa, qb, hp⟩ fun M v σ m ρ u su w sw => (tru_swap _ _ _ _ _).mp (v _ d σ m ρ w sw u su)
end M3

#print axioms M3.tru_allN
#print axioms M3.allS_mono
#print axioms M3.allS_congr
#print axioms M3.allS_all
#print axioms M3.ag_change
#print axioms M3.ag_two
#print axioms M3.ag_co
#print axioms M3.co_refl
#print axioms M3.co_symm
#print axioms M3.co_trans
#print axioms M3.tru_co
#print axioms M3.tru_fit
#print axioms M3.red_sem
#print axioms M3.mem_read
#print axioms M3.mem_sem
#print axioms M3.mem_co
#print axioms M3.mem_none
#print axioms M3.tru_leib
#print axioms M3.mem_same
#print axioms M3.same_co
#print axioms M3.sem_cl
#print axioms M3.c_base
#print axioms M3.c_neg
#print axioms M3.c_disj
#print axioms M3.c_all
#print axioms M3.c_ex
#print axioms M3.two_ways
#print axioms M3.q_lN
#print axioms M3.q_fit
#print axioms M3.q_co
#print axioms M3.t_eqC
#print axioms M3.t_clv
#print axioms M3.t_iff
#print axioms M3.t_lift
#print axioms M3.leibF_typed
#print axioms M3.leib_of_mem
#print axioms M3.g_1
#print axioms M3.g_12
#print axioms M3.g_16
#print axioms M3.g_17
#print axioms M3.g_53
#print axioms M3.g_54
#print axioms M3.g_112
#print axioms M3.g_6
#print axioms M3.g_61
#print axioms M3.g_63
#print axioms M3.g_64
#print axioms M3.g_111
#print axioms M3.g_11
#print axioms M3.g_18
#print axioms M3.g_13
#print axioms M3.g_14
#print axioms M3.g_15
#print axioms M3.t_leib
#print axioms M3.leib_ext
#print axioms M3.g_19
#print axioms M3.g_191
#print axioms M3.g_21
#print axioms M3.g_25
#print axioms M3.g_22
#print axioms M3.g_2
#print axioms M3.g_151
#print axioms M3.isCls_typed
#print axioms M3.g_4
#print axioms M3.g_58
#print axioms M3.g_57
#print axioms M3.g_59
#print axioms M3.g_701
#print axioms M3.g_702
#print axioms M3.g_703
#print axioms M3.g_62
#print axioms M3.g_631
#print axioms M3.g_632
#print axioms M3.g_633
