import Research.M3.ClassPremisses
import Research.M3.Star14Complete
/-
CC-112, CC-116 · Membership: ∗20·3 to ·56, ·8, ·81 and ∗21·3 to ·56.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

"x ∈ ẑ(ψz)" is by ∗20·01·02 (∃φ) : φ!z ≡_z ψz : φ!x, and "x{x̂ŷψ(x,y)}y" by ∗21·01·02 the
same with two arguments. `inC as ψ` is either, x (and y) being the variables of ψ; there
is no relation of membership.

What the premisses are (see `ClassTheorems`):

  RedAt ψ                 ·3 ·32 ·42 ·5
  RedAt ψ, RedAt χ, Leib  ·31 ·43
  RedAt α, Leib           ·33 (for a variable class α, Leib alone)
  RedAt φ, Leib           ·55 ·56
  nothing                 ·34; ∗13·16 for ·35
  those of ∗14·17 and ∗14·204   ·51 ·52
  RedAt (φx ∨ ∼φx)        ·8 ·81
  RedAt ψ and at "(∃φ) . α = ẑ(φ!z)"    ·41
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "TY" => QTyped Predicative

/-! ## 1. Reading by lists of arguments -/

/-- l is a list of arguments of the types as. -/
def Str.Ls (M : Str) : Args → List M.D → Prop
  | .nil, [] => True
  | .cons a r, v :: l => M.S a v ∧ M.Ls r l
  | _, _ => False
def Str.apL (M : Str) (f : M.D) (l : List M.D) : M.D := l.foldl M.app f
theorem ls_len : ∀ {as : Args} {l : List M.D}, M.Ls as l → l.length = lenA as
  | .nil, [], _ => rfl
  | .cons _ _, _ :: _, h => congrArg (· + 1) (ls_len h.2)
  | .nil, _ :: _, h => h.elim
  | .cons _ _, [], h => h.elim
theorem allS_list {P : (Nat → M.D) → Prop} : ∀ (as : Args) (ρ : Nat → M.D), M.allS as P ρ ↔ ∀ l, M.Ls as l → P (pushL l ρ)
  | .nil, ρ => ⟨fun h l => by match l with | [] => exact fun _ => h | _ :: _ => exact fun k => k.elim, fun h => h [] trivial⟩
  | .cons a r, ρ => ⟨fun h l => by match l with | [] => exact fun k => k.elim | v :: l => exact fun k => (allS_list r _).mp (h v k.1) l k.2, fun h v s => (allS_list r _).mpr fun l k => h (v :: l) ⟨s, k⟩⟩
theorem agS_args {P : (Nat → M.D) → Prop} : ∀ (as : Args) (g : M.D) (ρ : Nat → M.D), M.agS as P g ρ ↔ ∀ l, M.Ls as l → (P (pushL l ρ) ↔ M.tr (M.apL g l))
  | .nil, g, ρ => ⟨fun h l => by match l with | [] => exact fun _ => h | _ :: _ => exact fun k => k.elim, fun h => h [] trivial⟩
  | .cons a r, g, ρ => ⟨fun h l => by match l with | [] => exact fun k => k.elim | v :: l => exact fun k => (agS_args r _ _).mp (h v k.1) l k.2, fun h v s => (agS_args r _ _).mpr fun l k => h (v :: l) ⟨s, k⟩⟩

/-! ## 2. Membership -/

/-- t applied to the arguments, one variable being between. -/
def sp1 : Nat → T → T
  | 0, t => t
  | k+1, t => sp1 k (app t (bound (k+1)))
/-- ψ with k new variables next beyond the arguments. -/
def lNs (as : Args) : Nat → RF → RF
  | 0, ψ => ψ
  | k+1, ψ => lNs as k (lN as ψ)
/-- **"x ∈ ẑ(ψz)" and "x{x̂ŷψ(x,y)}y".** -/
abbrev inC (as : Args) (ψ : RF) : RF := cel (.cls as (.base (lNs as (lenA as) ψ)) (.base (.atom (sp1 (lenA as) (bound 0)))))
theorem star20_02 (a : RTy) (ψ : RF) : inC (A1 a) ψ = .ex (cl (A1 a)) (.conj (.all a (.iff (.atom (app (bound 1) (bound 0))) (lift1 (lift1 ψ)))) (.atom (app (bound 0) (bound 1)))) := rfl
theorem star21_02 (a b : RTy) (ψ : RF) : inC (A2 a b) ψ = .ex (cl (A2 a b)) (.conj (.all a (.all b (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0))) (lift2 (lift2 (lift2 ψ)))))) (.atom (app (app (bound 0) (bound 2)) (bound 1)))) := rfl

theorem agS_lNs (as : Args) (σ : Nat → M.D) (g : M.D) : ∀ (l : List M.D) (ψ : RF) (ρ : Nat → M.D), M.agS as (M.tru σ (lNs as l.length ψ)) g (pushL l ρ) ↔ M.agS as (M.tru σ ψ) g ρ
  | [], _, _ => .rfl
  | v :: l, ψ, ρ => (agS_lNs as σ g l (lN as ψ) (scons v ρ)).trans (agS_lN as σ ρ v g ψ)
theorem val_sp1 (σ : Nat → M.D) (g : M.D) : ∀ (l : List M.D) (ρ : Nat → M.D) (t : T), M.val σ (scons g (pushL l ρ)) (sp1 l.length t) = M.apL (M.val σ (scons g (pushL l ρ)) t) l
  | [], _, _ => rfl
  | v :: l, ρ, t => by
    refine (val_sp1 σ g l (scons v ρ) (app t (bound (l.length + 1)))).trans ?_
    have e : pushL l (scons v ρ) (l.length + 0) = v := pushL_at l (scons v ρ) 0
    show M.apL (M.app _ (pushL l (scons v ρ) (l.length + 0))) l = _
    rw [e]; rfl
theorem tru_in {as : Args} {l : List M.D} (h : M.Ls as l) (σ ρ : Nat → M.D) (ψ : RF) : M.tru σ (inC as ψ) (pushL l ρ) ↔ ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ ∧ M.tr (M.apL g l) := by
  refine (cel_true _ _ _).trans (exists_congr fun g => and_congr .rfl ?_)
  have a1 := agS_lNs as σ g l ψ ρ
  have a2 := val_sp1 σ g l ρ (bound 0)
  rw [ls_len h] at a1 a2
  exact and_congr a1 (Iff.of_eq (congrArg M.tr a2))
/-- With ∗12·1 at ψ, membership is ψ. -/
theorem in_iff {as : Args} {l : List M.D} (h : M.Ls as l) {σ ρ : Nat → M.D} {ψ : RF} (r : ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ) : M.tru σ (inC as ψ) (pushL l ρ) ↔ M.tru σ ψ (pushL l ρ) :=
  (tru_in h σ ρ ψ).trans ⟨fun ⟨g, _, k, t⟩ => ((agS_args as g ρ).mp k l h).mpr t, fun t => by obtain ⟨g, s, k⟩ := r; exact ⟨g, s, k, ((agS_args as g ρ).mp k l h).mp t⟩⟩
theorem in_all {as : Args} {σ ρ : Nat → M.D} {ψ : RF} (r : ∃ g, M.S (cl as) g ∧ M.agS as (M.tru σ ψ) g ρ) : M.allS as (fun ρ => M.tru σ (inC as ψ) ρ ↔ M.tru σ ψ ρ) ρ :=
  (allS_list as ρ).mpr fun _ h => in_iff h r

theorem lNs_typed (as : Args) : ∀ (bs : Args) {B : RCtx} {ψ : RF}, TY G (pushN as B) ψ → TY G (pushN as (pushN bs B)) (lNs as (lenA bs) ψ)
  | .nil, _, _, h => h
  | .cons b r, _, _, h => lNs_typed as r (q_lN h b)
theorem sp1_has {a : RTy} : ∀ (as : Args) {B : RCtx} {n : Nat} {t : T}, RHas G (rpush a (pushN as B)) t (.pred as n) → RHas G (rpush a (pushN as B)) (sp1 (lenA as) t) (.pred .nil n)
  | .nil, _, _, _, h => h
  | .cons b r, B, _, _, h => sp1_has r (B := rpush b B) (.ap h (.idx (pushN_at r (rpush b B) 0)))
theorem in_typed {as : Args} (pa : PredicativeA as) {B : RCtx} {ψ : RF} (h : TY G (pushN as B) ψ) : TY G (pushN as B) (inC as ψ) :=
  cel_typed (c := .cls as (.base _) (.base _)) ⟨pa, lNs_typed as as h, _, sp1_has as (.idx rfl)⟩

/-- (∃x, …) . p -/
def exN : Args → RF → RF
  | .nil, p => p
  | .cons a r, p => .ex a (exN r p)
theorem tru_exN {σ : Nat → M.D} {p : RF} : ∀ (as : Args) (ρ : Nat → M.D), M.tru σ (exN as p) ρ ↔ ∃ l, M.Ls as l ∧ M.tru σ p (pushL l ρ)
  | .nil, ρ => ⟨fun h => ⟨[], trivial, h⟩, fun ⟨l, h, k⟩ => by match l, h with | [], _ => exact k⟩
  | .cons a r, ρ => ⟨fun ⟨v, s, h⟩ => by obtain ⟨l, k, h⟩ := (tru_exN r _).mp h; exact ⟨v :: l, ⟨s, k⟩, h⟩, fun ⟨l, h, k⟩ => by match l, h with | v :: l, h => exact ⟨v, h.1, (tru_exN r _).mpr ⟨l, h.2, k⟩⟩⟩
theorem exN_typed : ∀ {as : Args} {B : RCtx} {p : RF}, PredicativeA as → TY G (pushN as B) p → TY G B (exN as p)
  | .nil, _, _, _, h => h
  | .cons _ _, _, _, pa, h => ⟨pa.1, exN_typed pa.2 h⟩

/-! ## 3. ∗20·3 to ·56, ∗21·3 to ·56 -/

section
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ χ : RF} (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ)
include rich cc pa hψ
/-- **∗20·3, ∗21·3**: x ∈ ẑ(ψz) .≡. ψx, for all x. -/
theorem m_3 (r : RedAt G Ax as ψ) : HTrace G Ax (allN as (.iff (inC as ψ) ψ)) := by
  have t := in_typed pa hψ
  exact d_valid (d := .base (allN as (.iff (inC as ψ) ψ))) rich cc (allN_q pa ⟨⟨t, hψ⟩, hψ, t⟩) fun M v σ m ρ =>
    (tru_co as ρ _ _).mpr (in_all (red_sem r v m ρ))
/-- What ∗20·3 needs, exactly: that ∗12·1 holds at ψ *if anything satisfies ψ*. -/
theorem m_3_iff : HTrace G Ax (allN as (.iff (inC as ψ) ψ)) ↔ HTrace G Ax (.imp (exN as ψ) (compN as (maxOrder as + 1) ψ)) := by
  have t := in_typed pa hψ
  have o : TY G rnil (compN as (maxOrder as + 1) ψ) := by
    have c := cv_typed (G := G) as rnil; have l := q_lN (as := as) hψ (cl as)
    exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
  constructor <;> intro d
  · refine d_valid (d := .base (.imp (exN as ψ) (compN as (maxOrder as + 1) ψ))) rich cc ⟨exN_typed pa hψ, o⟩ fun M v σ m ρ => (tru_imp _ _ _ _).mpr fun e => (tru_compN σ ρ).mpr ?_
    obtain ⟨l, h, e⟩ := (tru_exN as ρ).mp e
    have k := (allS_list as ρ).mp ((tru_co as ρ _ _).mp (v _ d σ m ρ)) l h
    obtain ⟨g, s, a, _⟩ := (tru_in h σ ρ ψ).mp (k.mpr e)
    exact ⟨g, s, a⟩
  · refine d_valid (d := .base (allN as (.iff (inC as ψ) ψ))) rich cc (allN_q pa ⟨⟨t, hψ⟩, hψ, t⟩) fun M v σ m ρ => (tru_co as ρ _ _).mpr ((allS_list as ρ).mpr fun l h => ?_)
    constructor
    · intro k; obtain ⟨g, _, a, t⟩ := (tru_in h σ ρ ψ).mp k
      exact ((agS_args as g ρ).mp a l h).mpr t
    · intro e
      exact (in_iff h ((tru_compN σ ρ).mp ((tru_imp _ _ _ _).mp (v _ d σ m ρ) ((tru_exN as ρ).mpr ⟨l, h, e⟩)))).mpr e
/-- **∗20·32 ·42, ∗21·32 ·42**: x̂{x ∈ ẑ(φz)} = ẑ(φz). -/
theorem m_32 (r : RedAt G Ax as ψ) : CThm G Ax (eqC as (inC as ψ) ψ) := by
  refine c_valid rich cc (t_eqC pa (in_typed pa hψ) hψ) fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  exact (sem_eqC as σ ρ _ _).mpr ⟨g, sg, ag_change (allS_mono (fun _ h => h.symm) as ρ (in_all ⟨g, sg, k⟩)) k, g, sg, k, same_refl g⟩
include hχ
/-- **∗20·31 ·43, ∗21·31 ·43**: classes with the same members are identical. -/
theorem m_31 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (mm : Leib G Ax as) : CThm G Ax (.iff (eqC as ψ χ) (.base (allN as (.iff (inC as ψ) (inC as χ))))) := by
  have t := in_typed pa hψ; have t' := in_typed pa hχ
  refine c_valid rich cc (t_iff (t_eqC pa hψ hχ) (allN_q pa ⟨⟨t, t'⟩, t', t⟩)) fun M v σ m ρ => ?_
  have e := (c_iff _ _ _ _).mp (c_sound (g_15 rich cc pa hψ hχ r mm) (fun w a => v w (.ax a)) m ρ)
  refine (c_iff _ _ _ _).mpr (e.symm.trans ?_)
  refine (tru_co as ρ _ _).trans (Iff.trans ?_ (tru_co as ρ _ _).symm)
  have i := (allS_list as ρ).mp (in_all (red_sem r v m ρ)); have j := (allS_list as ρ).mp (in_all (red_sem s v m ρ))
  rw [allS_list, allS_list]
  exact forall_congr' fun l => forall_congr' fun h => iff_congr (i l h).symm (j l h).symm
/-- **∗20·33, ∗21·33**: α = ẑ(φz) .≡: x ∈ α .≡ₓ. φx; α is ẑ(ψz), and only ψ is reduced. -/
theorem m_33 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.iff (eqC as ψ χ) (.base (allN as (.iff (inC as ψ) χ)))) := by
  have t := in_typed pa hψ
  refine c_valid rich cc (t_iff (t_eqC pa hψ hχ) (allN_q pa ⟨⟨t, hχ⟩, hχ, t⟩)) fun M v σ m ρ => ?_
  have e := (c_iff _ _ _ _).mp (c_sound (g_15 rich cc pa hψ hχ r mm) (fun w a => v w (.ax a)) m ρ)
  refine (c_iff _ _ _ _).mpr (e.symm.trans ?_)
  refine (tru_co as ρ _ _).trans (Iff.trans ?_ (tru_co as ρ _ _).symm)
  have i := (allS_list as ρ).mp (in_all (red_sem r v m ρ))
  rw [allS_list, allS_list]
  exact forall_congr' fun l => forall_congr' fun h => iff_congr (i l h).symm .rfl
omit hχ
/-- "(ια)(x ∈ α .≡ₓ. φx)" is the class of the φ's. ∗20·55, ∗21·55. -/
theorem m_55 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (iotaC as (.base (fitF as ψ)) (eqC as (lN as ψ) (cv as))) := by
  have c0 := cv_typed (G := G) as rnil; have l0 := q_lN (as := as) hψ (cl as)
  have c1 := cv_typed (G := G) as (rpush (cl as) rnil)
  refine c_valid rich cc ⟨cl_pred pa, ⟨cl_pred pa, t_iff (t_clv pa (q_lift (q_fit pa hψ) _)) (t_eqC pa c1 (q_lN c0 _))⟩, t_eqC pa l0 c0⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  have E := fun {u w} => @same_co G Ax M as mm v σ m u w
  have lf : ∀ x y : M.D, ctru M σ (capply (under weak) (.base (fitF as ψ))) (scons x (scons y ρ)) ↔ M.agS as (M.tru σ ψ) x ρ := fun x y => (c_lift1 σ ρ y x (.base (fitF as ψ))).trans (tru_fit as σ ρ x ψ)
  csem
  simp only [lf]
  refine ⟨g, sg, fun u su => ⟨?_, ?_⟩, g, sg, k, g, sg, co_refl _ _, same_refl g⟩
  · rintro ⟨w, sw, c, l⟩
    exact ⟨g, sg, co_trans c (ag_co l k), g, sg, co_refl _ _, same_refl g⟩
  · rintro ⟨w, sw, c, w', sw', c', s⟩
    exact ⟨w, sw, c, agS_coS k (co_trans c' (co_symm (E sw sw' s)))⟩
/-- ∗20·56, ∗21·56: E!(ια)(x ∈ α .≡ₓ. φx). -/
theorem m_56 (r : RedAt G Ax as ψ) (mm : Leib G Ax as) : CThm G Ax (.ex (cl as) (.all (cl as) (.iff (clv as (capply (under weak) (.base (fitF as ψ)))) (eqC as (cv as) (lN as (cv as)))))) := by
  have c0 := cv_typed (G := G) as rnil
  have c1 := cv_typed (G := G) as (rpush (cl as) rnil)
  refine c_valid rich cc ⟨cl_pred pa, ⟨cl_pred pa, t_iff (t_clv pa (q_lift (q_fit pa hψ) _)) (t_eqC pa c1 (q_lN c0 _))⟩⟩ fun M v σ m ρ => ?_
  obtain ⟨g, sg, h⟩ := c_sound (m_55 rich cc pa hψ r mm) (fun w a => v w (.ax a)) m ρ
  exact ⟨g, sg, ((c_conj _ _ _ _).mp h).1⟩
/-- ∗20·41, ∗21·41: ẑ(ψz) ∈ Cls. -/
theorem m_41 (r : RedAt G Ax as ψ) (s : RedAt G Ax (.cons (cl as) .nil) (isCls as)) : CThm G Ax (cls2 as (isCls as) (.cls as (.base (lN as ψ)) (.base (.atom (app (bound 1) (bound 0)))))) := by
  have pc := cl_pred pa
  have a1 : TY G (rpush (cl as) (rpush (cl as) (rpush (P1 (cl as)) rnil))) (.atom (app (bound 2) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have a2 : TY G (rpush (cl as) (rpush (P1 (cl as)) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  exact c_valid rich cc ⟨pred_one pc, ⟨pc, t_iff (t_clv pa (q_lift (isCls_typed pa rnil) _)) ⟨pa, cv_typed as _, a1⟩⟩, pa, q_lN hψ _, a2⟩ fun M v σ m ρ =>
    ((c_iff _ _ _ _).mp (c_sound (g_4 rich cc pa hψ s) (fun w a => v w (.ax a)) m ρ)).mpr (c_sound (g_151 rich cc pa hψ r) (fun w a => v w (.ax a)) m ρ)
end

/-! ## 4. Classes only: ∗20·34 ·35 ·5 ·51 ·52 ·8 ·81 -/

section Unary
theorem val_weak (σ ρ : Nat → M.D) (v : M.D) (t : T) : M.val σ (scons v ρ) (liftT t) = M.val σ ρ t := by
  rw [← act_weak']; exact val_act ⟨fun _ => rfl, fun _ => rfl⟩ t
theorem has_weak {B : RCtx} {t : T} {c : RTy} (h : RHas G B t c) (d : RTy) : RHas G (rpush d B) (liftT t) c := by
  rw [← act_weak']; exact rhas_act (weak_rmaps d B) h
theorem cl_P1 (a : RTy) : cl (A1 a) = P1 a := by
  show RTy.pred _ (max (order a) 0 + 1) = _; rw [Nat.max_eq_left (Nat.zero_le _)]
/-- "x ∈ ẑ(ψz)" for a term x. -/
abbrev mem1 (a : RTy) (ψ : RF) (t : T) : CF := .cls (A1 a) (.base ψ) (.base (.atom (app (bound 0) (liftT t))))
/-- "x ∈ α", α the loose variable. -/
abbrev memV (a : RTy) (t : T) : CF := mem1 a (cv (A1 a)) (liftT t)
variable {a : RTy}
theorem sem_mem1 {σ ρ : Nat → M.D} {ψ : RF} {t : T} (s : M.S a (M.val σ ρ t)) (r : ∃ g, M.S (cl (A1 a)) g ∧ M.agS (A1 a) (M.tru σ ψ) g ρ) : ctru M σ (mem1 a ψ t) ρ ↔ M.tru σ ψ (scons (M.val σ ρ t) ρ) := by
  have e : ∀ g, M.val σ (scons g ρ) (liftT t) = M.val σ ρ t := fun g => val_weak _ _ _ _
  constructor
  · rintro ⟨g, _, k, t⟩
    exact (k _ s).mpr (by rw [← e g]; exact t)
  · intro h; obtain ⟨g, sg, k⟩ := r
    exact ⟨g, sg, k, by show M.tr (M.app g (M.val σ (scons g ρ) _)); rw [e g]; exact (k _ s).mp h⟩
theorem sem_memV {σ ρ : Nat → M.D} {t : T} {g : M.D} (sg : M.S (cl (A1 a)) g) (s : M.S a (M.val σ ρ t)) : ctru M σ (memV a t) (scons g ρ) ↔ M.tr (M.app g (M.val σ ρ t)) := by
  have e : M.val σ (scons g ρ) (liftT t) = M.val σ ρ t := val_weak _ _ _ _
  refine (sem_mem1 (by rw [e]; exact s) ⟨g, sg, (agS_cv (A1 a) σ ρ g g).mpr (co_refl _ _)⟩).trans ?_
  show M.tr (M.app g (M.val σ (scons g ρ) (liftT t))) ↔ _
  rw [e]
variable (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {ψ φ : RF} (hψ : TY G (rpush a rnil) ψ) (hφ : TY G (rpush a rnil) φ)
theorem mem1_typed {B : RCtx} {t : T} (h : TY G (rpush a B) ψ) (k : RHas G B t a) (pa : Predicative a) : CTyped G B (mem1 a ψ t) :=
  ⟨pa1 pa, h, _, .ap (.idx rfl) (has_weak k _)⟩
theorem memV_typed {B : RCtx} {t : T} (k : RHas G B t a) (pa : Predicative a) : CTyped G (rpush (cl (A1 a)) B) (memV a t) :=
  mem1_typed (cv_typed (A1 a) B) (has_weak k _) pa
include rich cc pa
include hψ in
/-- ∗20·3 at a name. -/
theorem star20_3 {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) ψ) : CThm G Ax (.iff (mem1 a ψ (free x)) (.base (rat x ψ))) :=
  c_valid rich cc (t_iff (mem1_typed hψ (.var hx) pa) (qrat_ok hx hψ)) fun _ v σ m ρ =>
    (c_iff _ _ _ _).mpr ((sem_mem1 (m x a hx) (red_sem r v m ρ)).trans (tru_open σ ρ x ψ).symm)
/-- **∗20·34**: x = y .≡: x ∈ α .⊃_α. y ∈ α. Nothing is assumed. -/
theorem star20_34 {x y : Nat} (hx : G x = some a) (hy : G y = some a) : CThm G Ax (.iff (.base (ident' a x y)) (.all (cl (A1 a)) (.imp (memV a (free x)) (memV a (free y))))) := by
  refine c_valid rich cc (t_iff (q_ident pa (.var hx) (.var hy)) ⟨cl_pred (pa1 pa), memV_typed (.var hx) pa, memV_typed (.var hy) pa⟩) fun M v σ m ρ => ?_
  have sx : M.S a (M.val σ ρ (free x)) := m x a hx
  have sy : M.S a (M.val σ ρ (free y)) := m y a hy
  refine (c_iff _ _ _ _).mpr ((tru_identT _ _ _ _).trans ?_)
  show (∀ g, M.S (P1 a) g → _) ↔ _
  rw [← cl_P1]
  exact forall_congr' fun g => forall_congr' fun sg => ((c_imp _ _ _ _).trans (imp_congr (sem_memV sg sx) (sem_memV sg sy))).symm
/-- **∗20·35**: the same with ≡; for ⊃ this needs ∗13·16. -/
theorem star20_35 (sy : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) : CThm G Ax (.iff (.base (ident' a x y)) (.all (cl (A1 a)) (.iff (memV a (free x)) (memV a (free y))))) := by
  refine c_valid rich cc (t_iff (q_ident pa (.var hx) (.var hy)) ⟨cl_pred (pa1 pa), t_iff (memV_typed (.var hx) pa) (memV_typed (.var hy) pa)⟩) fun M v σ m ρ => ?_
  have S := @symm_sem G Ax a M rich pa sy v σ m ρ
  have sx : M.S a (M.val σ ρ (free x)) := m x a hx
  have sy : M.S a (M.val σ ρ (free y)) := m y a hy
  have rd := fun g sg => (c_iff σ (scons g ρ) _ _).trans (iff_congr (sem_memV (g := g) sg sx) (sem_memV sg sy))
  refine (c_iff _ _ _ _).mpr ((tru_identT _ _ _ _).trans ?_)
  have S := S sx sy
  revert S
  show ((∀ g, M.S (P1 a) g → _) → (∀ g, M.S (P1 a) g → _)) → ((∀ g, M.S (P1 a) g → _) ↔ _)
  rw [← cl_P1]
  exact fun S => ⟨fun h g sg => (rd g sg).mpr ⟨h g sg, S h g sg⟩, fun h g sg => ((rd g sg).mp (h g sg)).mp⟩
/-- That ∗13·16 is needed. -/
theorem star20_35_needs (h : ∀ x y, G x = some a → G y = some a → CThm G Ax (.iff (.base (ident' a x y)) (.all (cl (A1 a)) (.iff (memV a (free x)) (memV a (free y)))))) : HSymm G Ax a := fun {x y} hx hy => by
  refine d_valid (d := .base (.imp (ident' a x y) (ident' a y x))) rich cc ⟨q_ident pa (.var hx) (.var hy), q_ident pa (.var hy) (.var hx)⟩ fun M v σ m ρ => (tru_imp _ _ _ _).mpr fun e => (tru_identT _ _ _ _).mpr ?_
  have k := ((c_iff _ _ _ _).mp (c_sound (h x y hx hy) (fun w a => v w (.ax a)) m ρ)).mp e
  have sx : M.S a (M.val σ ρ (free x)) := m x a hx
  have sy : M.S a (M.val σ ρ (free y)) := m y a hy
  show ∀ g, M.S (P1 a) g → _
  rw [← cl_P1]
  exact fun g sg => (((c_iff σ (scons g ρ) _ _).trans (iff_congr (sem_memV (g := g) sg sx) (sem_memV sg sy))).mp (k g sg)).mpr
include hφ
include hψ in
/-- **∗20·5**: (ιx)(φx) ∈ ẑ(ψz) .≡. ψ(ιx)(φx), the description having the larger scope. -/
theorem star20_5 (r : RedAt G Ax (A1 a) ψ) : CThm G Ax (.iff (.scope a (.base φ) (mem1 a (lN (A1 a) ψ) (bound 0))) (.scope a (.base φ) (.base ψ))) := by
  refine c_valid rich cc (t_iff ⟨pa, hφ, mem1_typed (q_lN (as := A1 a) hψ a) (.idx rfl) pa⟩ ⟨pa, hφ, hψ⟩) fun M v σ m ρ => (c_iff _ _ _ _).mpr ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  refine exists_congr fun c => and_congr_right fun sc => and_congr .rfl ?_
  exact (sem_mem1 (ψ := lN (A1 a) ψ) (t := bound 0) sc ⟨g, sg, (agS_lN (A1 a) σ ρ c g ψ).mpr k⟩).trans (tru_lift1 _ _ _ _ _)
/-- "(ιx)(φx) ∈ α .≡_α. b ∈ α" for a term b. -/
abbrev sameClasses (a : RTy) (φ : RF) (t : T) : CF := .all (cl (A1 a)) (.iff (.scope a (.base (lift1 φ)) (.cls (A1 a) (.base (lN (A1 a) (cv (A1 a)))) (.base (.atom (app (bound 0) (bound 1)))))) (memV a t))
omit rich cc pa hφ in
theorem read51 {σ ρ : Nat → M.D} {t : T} (s : M.S a (M.val σ ρ t)) (S : ∀ {u w}, M.S a u → M.S a w → M.same a u w → M.same a w u) :
    (∃ F, M.S (cl (A1 a)) F ∧ M.tr (M.app F (M.val σ ρ t))) →
    (ctru M σ (sameClasses a φ t) ρ ↔ ∃ c, M.S a c ∧ (∀ x, M.S a x → (M.tru σ φ (scons x ρ) ↔ M.same a x c)) ∧ M.same a c (M.val σ ρ t)) := by
  rintro ⟨F, sF, tF⟩
  have rd : ∀ g, M.S (cl (A1 a)) g → (ctru M σ (.iff (.scope a (.base (lift1 φ)) (.cls (A1 a) (.base (lN (A1 a) (cv (A1 a)))) (.base (.atom (app (bound 0) (bound 1)))))) (memV a t)) (scons g ρ) ↔
      ((∃ c, M.S a c ∧ (∀ x, M.S a x → (M.tru σ φ (scons x ρ) ↔ M.same a x c)) ∧ M.tr (M.app g c)) ↔ M.tr (M.app g (M.val σ ρ t)))) := fun g sg => by
    refine (c_iff _ _ _ _).trans (iff_congr ?_ (sem_memV sg s))
    refine exists_congr fun c => and_congr_right fun sc => and_congr (forall_congr' fun x => imp_congr .rfl (iff_congr (tru_lift1 _ _ _ _ _) .rfl)) ?_
    refine (sem_mem1 (ψ := lN (A1 a) (cv (A1 a))) (t := bound 0) sc ⟨g, sg, (agS_lN (A1 a) σ _ c g _).mpr ((agS_cv (A1 a) σ ρ g g).mpr (co_refl _ _))⟩).trans ?_
    exact tru_lift1 _ _ _ _ _
  have eq : ∀ {u w}, M.same a u w → ∀ g, M.S (cl (A1 a)) g → M.tr (M.app g u) → M.tr (M.app g w) := by
    intro u w h; rw [cl_P1]; exact h
  constructor
  · intro h
    obtain ⟨c, sc, k, _⟩ := ((rd F sF).mp (h F sF)).mpr tF
    refine ⟨c, sc, k, ?_⟩
    show ∀ g, M.S (P1 a) g → _
    rw [← cl_P1]
    exact fun g sg t => ((rd g sg).mp (h g sg)).mp ⟨c, sc, k, t⟩
  · rintro ⟨c, sc, k, e⟩ g sg
    refine (rd g sg).mpr ⟨fun ⟨d, sd, k', t⟩ => ?_, fun t => ⟨c, sc, k, eq (S sc s e) g sg t⟩⟩
    exact eq e g sg (eq ((k d sd).mp ((k' d sd).mpr (same_refl d))) g sg t)
omit rich cc hφ in
theorem q_same {B : RCtx} {t : T} {φ : RF} (hφ : TY G (rpush a B) φ) (k : RHas G B t a) : CTyped G B (sameClasses a φ t) :=
  ⟨cl_pred (pa1 pa), t_iff ⟨pa, q_lift hφ _, mem1_typed (q_lN (as := A1 a) (cv_typed (A1 a) B) a) (.idx rfl) pa⟩ (memV_typed k pa)⟩
/-- **∗20·51**: (ιx)(φx) = b .≡: (ιx)(φx) ∈ α .≡_α. b ∈ α, with the premisses of ∗14·17. -/
theorem star20_51 (sy : HSymm G Ax a) {b : Nat} (hb : G b = some a) (e : HTrace G Ax (someP a b)) :
    CThm G Ax (.iff (.scope a (.base φ) (.base (identT a (bound 0) (free b)))) (sameClasses a φ (free b))) := by
  refine c_valid rich cc (t_iff ⟨pa, hφ, q_ident pa (.idx rfl) (.var hb)⟩ (q_same pa hφ (.var hb))) fun M v σ m ρ => (c_iff _ _ _ _).mpr ?_
  have x : ∃ F, M.S (P1 a) F ∧ M.tr (M.app F (σ b)) := v _ e σ m ρ
  rw [← cl_P1] at x
  refine Iff.trans ?_ (read51 (φ := φ) (t := free b) (m b a hb) (fun hu hw => symm_sem rich pa sy v m ρ hu hw) x).symm
  exact exists_congr fun c => and_congr .rfl (and_congr .rfl (tru_identT _ _ _ _))
/-- **∗20·52**: E!(ιx)(φx) .≡: (∃b) : (ιx)(φx) ∈ α .≡_α. b ∈ α. -/
theorem star20_52 (sy : HSymm G Ax a) (e : ∀ b, G b = some a → HTrace G Ax (someP a b)) :
    CThm G Ax (.iff (.E a (.base φ)) (.ex a (sameClasses a (lift1 φ) (bound 0)))) := by
  refine c_valid rich cc (t_iff ⟨pa, hφ⟩ ⟨pa, q_same pa (q_lift hφ _) (.idx rfl)⟩) fun M v σ m ρ => (c_iff _ _ _ _).mpr ?_
  obtain ⟨n, _, hn⟩ := rich a (predicative_wf _ pa) 0
  have x : ∀ b, M.S a b → ∃ F, M.S (cl (A1 a)) F ∧ M.tr (M.app F b) := fun b sb => by
    have := v _ (e n hn) _ (mod_update m hn sb) ρ
    rw [cl_P1]
    simpa [Str.tru, Str.val, scons] using this
  have rd := fun b sb => read51 (M := M) (φ := lift1 φ) (σ := σ) (ρ := scons b ρ) (t := bound 0) sb (fun hu hw => symm_sem rich pa sy v m ρ hu hw) (x b sb)
  constructor
  · rintro ⟨c, sc, k⟩
    exact ⟨c, sc, (rd c sc).mpr ⟨c, sc, fun x sx => (tru_lift1 _ _ _ _ _).trans (k x sx), same_refl c⟩⟩
  · rintro ⟨b, sb, h⟩
    obtain ⟨c, sc, k, _⟩ := (rd b sb).mp h
    exact ⟨c, sc, fun x sx => (tru_lift1 _ _ _ _ _).symm.trans (k x sx)⟩
include hψ
/-- ∗20·81: φa ∨ ∼φa . ψa ∨ ∼ψa .⊃. x̂(φx ∨ ∼φx) = x̂(ψx ∨ ∼ψx). As in PM the hypothesis is
    true whenever it has a meaning, and says only that a is an argument of φ and of ψ. -/
theorem star20_81 {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) :
    CThm G Ax (.imp (.base (.conj (rat x (.disj φ (.neg φ))) (rat x (.disj ψ (.neg ψ))))) (eqC (A1 a) (.disj φ (.neg φ)) (.disj ψ (.neg ψ)))) := by
  refine c_valid rich cc ⟨⟨qrat_ok hx (u := .disj φ (.neg φ)) ⟨hφ, hφ⟩, qrat_ok hx (u := .disj ψ (.neg ψ)) ⟨hψ, hψ⟩⟩, t_eqC (pa1 pa) (p := .disj φ (.neg φ)) (r := .disj ψ (.neg ψ)) ⟨hφ, hφ⟩ ⟨hψ, hψ⟩⟩ fun M v σ m ρ => (c_imp _ _ _ _).mpr fun _ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  exact (sem_eqC _ σ ρ _ _).mpr ⟨g, sg, k, g, sg, fun u su => ⟨fun _ => (k u su).mp (Classical.em _), fun _ => Classical.em _⟩, same_refl g⟩
omit hψ
/-- ∗20·8: φa ∨ ∼φa .⊃. x̂(φx ∨ ∼φx) = x̂(x = a .∨. x ≠ a). -/
theorem star20_8 {x : Nat} (hx : G x = some a) (r : RedAt G Ax (A1 a) (.disj φ (.neg φ))) :
    CThm G Ax (.imp (.base (rat x (.disj φ (.neg φ)))) (eqC (A1 a) (.disj φ (.neg φ)) (.disj (eqz a x) (.neg (eqz a x))))) := by
  have e : TY G (rpush a rnil) (eqz a x) := q_ident pa (.idx rfl) (.var hx)
  refine c_valid rich cc ⟨qrat_ok hx (u := .disj φ (.neg φ)) ⟨hφ, hφ⟩, t_eqC (pa1 pa) (p := .disj φ (.neg φ)) (r := .disj (eqz a x) (.neg (eqz a x))) ⟨hφ, hφ⟩ ⟨e, e⟩⟩ fun M v σ m ρ => (c_imp _ _ _ _).mpr fun _ => ?_
  obtain ⟨g, sg, k⟩ := red_sem r v m ρ
  exact (sem_eqC _ σ ρ _ _).mpr ⟨g, sg, k, g, sg, fun u su => ⟨fun _ => (k u su).mp (Classical.em _), fun _ => Classical.em _⟩, same_refl g⟩
end Unary
end M3

#print axioms M3.ls_len
#print axioms M3.allS_list
#print axioms M3.agS_args
#print axioms M3.star20_02
#print axioms M3.star21_02
#print axioms M3.agS_lNs
#print axioms M3.val_sp1
#print axioms M3.tru_in
#print axioms M3.in_iff
#print axioms M3.in_all
#print axioms M3.lNs_typed
#print axioms M3.sp1_has
#print axioms M3.in_typed
#print axioms M3.tru_exN
#print axioms M3.exN_typed
#print axioms M3.m_3
#print axioms M3.m_3_iff
#print axioms M3.m_32
#print axioms M3.m_31
#print axioms M3.m_33
#print axioms M3.m_55
#print axioms M3.m_56
#print axioms M3.m_41
#print axioms M3.val_weak
#print axioms M3.has_weak
#print axioms M3.cl_P1
#print axioms M3.sem_mem1
#print axioms M3.sem_memV
#print axioms M3.mem1_typed
#print axioms M3.memV_typed
#print axioms M3.star20_3
#print axioms M3.star20_34
#print axioms M3.star20_35
#print axioms M3.star20_35_needs
#print axioms M3.star20_5
#print axioms M3.read51
#print axioms M3.q_same
#print axioms M3.star20_51
#print axioms M3.star20_52
#print axioms M3.star20_81
#print axioms M3.star20_8
