import Research.M3.Star37Sub
/-
∗37 · Tools: classes and relations whose terms may themselves be classes.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

In R_∈, R‘‘‘κ, R⃗‘‘β the terms are classes. PM quote for these the propositions that were proved of terms (pp. 206, 209). What differs is only what "x = y", "x ∈ κ" and
"xRy" stand for, and by which operator a function takes a class for its argument (∗20·01·08, ∗21·08·081). `Kd` says which it is:

  `.tm a`  terms of type a         "x = y" is ∗13·01, "x ∈ κ" ∗20·02
  `.cs a`  classes of such terms   "α = β" is ∗13·01 by ∗20·01, "α ∈ κ" ∗20·08·081

  `eqv K` "x = y"      `eq1 K p q` κ = λ        `eq2 K L p q` R = S
  `isM K p` "x ∈ κ"   `isR K L p` "xRy", κ and R being those which p determines
  `op1 K`, `op2 K L`   the operators
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d s t u : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

inductive Kd : RTy → Type
  | tm (a : RTy) [Prd a] : Kd a
  | cs (a : RTy) [Prd a] : Kd (cl (A1 a))

/-- αKβ, α and β the loose variables, K the relation of classes to classes which p determines: ∗21·08·081. -/
def memVW (a b : RTy) (p : RF) : RF :=
  ClS (S2 id (A1 a) (A1 b)) (A2 (cl (A1 a)) (cl (A1 b))) p (ClS id (A1 a) (lN (A1 a) (lN (A1 a) (cv (A1 a)))) (Cl0 (A1 b) (lN (A1 b) (lN (A1 b) (cv (A1 b)))) (.atom (app (app (bound 2) (bound 1)) (bound 0)))))
/-- "x = y": x is the variable 0, y the variable 1. -/
def eqv : Kd s → RF
  | @Kd.tm a _ => identT a (bound 0) (bound 1)
  | @Kd.cs a _ => isV id (A1 a) (cv (A1 a))
def op1 : Kd s → RF → RF
  | @Kd.tm _ _ => id
  | @Kd.cs a _ => Sr (A1 a)
def op2 : Kd s → Kd t → RF → RF
  | @Kd.tm _ _, @Kd.tm _ _ => id
  | @Kd.cs a _, @Kd.tm _ _ => S1 (A1 a)
  | @Kd.tm _ _, @Kd.cs b _ => Sr (A1 b)
  | @Kd.cs a _, @Kd.cs b _ => S2 id (A1 a) (A1 b)
def isM : Kd s → RF → RF
  | @Kd.tm a _, p => inC (A1 a) p
  | @Kd.cs a _, p => .ex (cl (A1 (cl (A1 a)))) (.conj (lift1 (CoUp (A1 a) p)) (Cl0 (A1 a) (lN (A1 a) (cv (A1 a))) (.atom (app (bound 1) (bound 0)))))
def isR : Kd s → Kd t → RF → RF
  | @Kd.tm a _, @Kd.tm b _, p => inC (A2 a b) p
  | @Kd.cs a _, @Kd.tm b _, p => memVV (A1 a) b p
  | @Kd.tm a _, @Kd.cs b _, p => exch (memRV a (A1 b) p)
  | @Kd.cs a _, @Kd.cs b _, p => memVW a b p
/-- **∗20·01·08, ∗21·01·08** with ∗13·01. -/
def eq1 {s : RTy} (K : Kd s) (p q : RF) : RF := EqS (op1 K) (A1 s) p q
def eq2 {s t : RTy} (K : Kd s) (L : Kd t) (p q : RF) : RF := EqS (op2 K L) (A2 s t) p q
/-- "x = y" at names. -/
abbrev Eqn (K : Kd s) (x y : Nat) : RF := rat2 y x (eqv K)

/-- What is said of a class α does not depend on the function by which α is given. For terms it is ∗13·101. -/
def Exl (G : RCtx) (Ax : RF → Prop) (K : Kd s) (p : RF) : Prop := ∀ x y, G x = some s → G y = some s → Pr G Ax (Eqn K x y ⊃ᶠ (rat x p ⊃ᶠ rat y p))
def Exl2 (G : RCtx) (Ax : RF → Prop) (K : Kd s) (L : Kd t) (p : RF) : Prop :=
  (∀ x x' y, G x = some s → G x' = some s → G y = some t → Pr G Ax (Eqn K x x' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x' y p))) ∧
  (∀ x y y', G x = some s → G y = some t → G y' = some t → Pr G Ax (Eqn L y y' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x y' p)))

theorem Kd.prd (K : Kd s) : Prd s := by cases K <;> infer_instance

/-! ## 1. Types, and arguments put in -/

theorem ty_eqv (K : Kd s) (B : RCtx) : TY G (rpush s (rpush s B)) (eqv K) := by
  cases K with
  | tm a => exact q_ident Prd.pr (.idx rfl) (.idx rfl)
  | cs a => exact q_isV (law_id _) (cv_typed (A1 a) _)
theorem law1 (K : Kd s) : Law (op1 K) (A1 s) := by
  cases K with
  | tm a => exact law_id _
  | cs a => exact law_Sr1
theorem law2 (K : Kd s) (L : Kd t) : Law (op2 K L) (A2 s t) := by
  cases K <;> cases L
  · exact law_id _
  · exact law_Sr2 _
  · exact law_S1 PrA.pa _
  · exact law_S2 (law_id _) PrA.pa PrA.pa
theorem open_memVW {p : RF} (hp : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) p) [Prd a] [Prd b] (g h : Nat) : rat2 g h (memVW a b p) = MemK2 id (A1 a) (A1 b) p (lett (A1 a) g) (lett (A1 b) h) := by
  have L := law_S2 (law_id (A1 a)) (PrA.pa (as := A1 a)) (PrA.pa (as := A1 b))
  show rapply _ (rapply _ (ClS _ _ _ _)) = _
  rw [apply_ClS L, lN_fix hp _ (fun _ => rfl), apply_ClS L, lN_fix hp _ (fun _ => rfl), apply_ClS (law_id _), apply_lN, apply_lN, open_cv, apply_ClS (law_id _), apply_lN, open_lN, apply_Cl0, apply_lN, apply_lN, under_cv', apply_Cl0, apply_lN, apply_lN, open_cv]
  rfl
section Ty
variable [Prd s] [Prd t]
theorem ty_isM (K : Kd s) {p : RF} (h : TY G (rpush s rnil) p) : TY G (rpush s rnil) (isM K p) := by
  cases K with
  | tm a => exact in_typed (as := A1 _) PrA.pa h
  | cs a => exact ty_inKV (as := A1 a) ⟨p, h⟩
theorem ty_isR (K : Kd s) (L : Kd t) {p : RF} (h : TY G (pushN (A2 s t) rnil) p) : TY G (pushN (A2 s t) rnil) (isR K L p) := by
  cases K <;> cases L
  · exact in_typed (as := A2 _ _) PrA.pa h
  · exact q_swap (ty_memRV h)
  · exact ty_memVV h
  · exact q_ClS (law_S2 (law_id _) PrA.pa PrA.pa) PrA.pa (q_more2 h _) (q_ClS (law_id _) PrA.pa (q_lN (q_lN (cv_typed _ _) _) _) (q_Cl0 PrA.pa (q_lN (q_lN (cv_typed _ _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
end Ty

/-! ## 2. ∗13·15·16·17, ∗20·3, ∗21·3 -/

section Laws
variable [F0 : Red12 G Ax]
theorem lawful1 (K : Kd s) : Lawful G Ax (op1 K) (A1 s) := by
  cases K with
  | tm a => exact lawful_id G Ax PrA.pa
  | cs c => exact cong_Sr1 F0.rich F0.cc
theorem lawful2 (K : Kd s) (L : Kd t) : Lawful G Ax (op2 K L) (A2 s t) := by
  cases K <;> cases L
  · exact lawful_id G Ax PrA.pa
  · exact cong_Sr2 F0.rich F0.cc Prd.pr
  · exact cong_S1 F0.rich F0.cc PrA.pa Prd.pr
  · exact cong_S2 (lawful_id G Ax PrA.pa)
/-- x = y for classes, at names. -/
theorem Eqn_cs [Prd a] (x y : Nat) : Eqn (.cs a) x y = EqS id (A1 a) (lett (A1 a) x) (lett (A1 a) y) := by
  show rat x (rapply _ (EqS id (A1 a) (cv (A1 a)) (lN (A1 a) (cv (A1 a))))) = _
  rw [apply_EqS (law_id _), under_cv', apply_lN, open_cv]
  exact open_isV (law_id _) x _
variable {x y z x' y' : Nat}
theorem ok_Eqn (K : Kd s) (hx : G x = some s) (hy : G y = some s) : OK G (Eqn K x y) := qrat_ok hx (q_at (ty_eqv K _) hy)
theorem Eqn_co [Prd a] (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 a))) : Pr G Ax (Eqn (.cs a) x y ≡ᶠ Coex (A1 a) (lett (A1 a) x) (lett (A1 a) y)) := by
  rw [Eqn_cs]; exact eqS_co (Lid Ax) (q_lett hx) (q_lett hy) (red_predicative PrA.pa F0.rich F0.cc hx)
theorem Eqn_refl (K : Kd s) (hx : G x = some s) : Pr G Ax (Eqn K x x) := by
  cases K with
  | tm a => show Pr G Ax (rapply _ (rapply _ (identT s _ _))); rw [r_ident, r_ident]; exact q_refl F0.rich Prd.pr hx
  | cs a => exact iff_mp' F0.cc (coS_refl (Lid Ax) (q_lett hx)) (Eqn_co hx hx)
theorem Eqn_tm [Prd a] (x y : Nat) : Eqn (.tm a) x y = ident' a x y := by show rapply _ (rapply _ (identT a _ _)) = _; rw [r_ident, r_ident]; rfl
theorem Exl_tm [Prd a] {p : RF} (hp : TY G (rpush a rnil) p) : Exl G Ax (.tm a) p := fun x y hx hy => by rw [Eqn_tm]; exact qtrace_predicative.mpr (F0.subs Prd.pr hp hx hy)
theorem Eqn_symm (K : Kd s) (hx : G x = some s) (hy : G y = some s) : Pr G Ax (Eqn K x y ⊃ᶠ Eqn K y x) := by
  cases K with
  | tm a => rw [Eqn_tm, Eqn_tm]; exact qtrace_predicative.mpr (F0.symm Prd.pr hx hy)
  | cs a => exact by5 F0.cc [Eqn_co (Ax := Ax) hx hy, Eqn_co (Ax := Ax) hy hx, coS_sym (Lid Ax) (q_lett hx) (q_lett hy)]
theorem Eqn_trans (K : Kd s) (hx : G x = some s) (hy : G y = some s) (hz : G z = some s) : Pr G Ax (Eqn K x y ⊃ᶠ (Eqn K y z ⊃ᶠ Eqn K x z)) := by
  cases K with
  | tm a =>
    have t : TY G (rpush s rnil) (identT s (bound 0) (free z)) := q_ident Prd.pr (.idx rfl) (.var hz)
    have i := Exl_tm (Ax := Ax) t y x hy hx
    have e : ∀ w, rat w (identT s (bound 0) (free z)) = ident' s w z := fun w => by show rapply _ _ = _; rw [r_ident]; rfl
    rw [e, e, Eqn_tm] at i
    have j := Eqn_symm (Ax := Ax) (.tm s) hx hy
    rw [Eqn_tm, Eqn_tm] at j
    rw [Eqn_tm, Eqn_tm, Eqn_tm]
    exact by5 F0.cc [i, j]
  | cs a => exact by5 F0.cc [Eqn_co (Ax := Ax) hx hy, Eqn_co (Ax := Ax) hy hz, Eqn_co (Ax := Ax) hx hz, coS_tr (Lid Ax) (q_lett hx) (q_lett hy) (q_lett hz)]

/-! "x ∈ κ" and "xRy" by the operators -/
variable {p q : RF}
section M
variable [Prd s] [Prd t]
theorem r1 (K : Kd s) (hp : TY G (rpush s rnil) p) (hx : G x = some s) : Pr G Ax (rat x (isM K p) ≡ᶠ rat x (op1 K p)) := by
  cases K with
  | tm a => exact (f20_3 (Ax := Ax) (⟨p, hp⟩ : Kls G (A1 s))).at1 hx
  | cs a =>
    show Pr G Ax (rat x (inKV (as := A1 a) (G := G) ⟨p, hp⟩) ≡ᶠ rat x (Sr (A1 a) p))
    rw [open_inKV _ hx, open_Sr]
    exact qtrace_predicative.mpr (up3 F0.rich F0.cc PrA.pa (q_lett hx) hp (F0.red PrA.pa hp)).five
theorem r2 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat2 x y (isR K L p) ≡ᶠ rat2 x y (op2 K L p)) := by
  have d := F0.red PrA.pa hp
  cases K <;> cases L
  · exact (f20_3 (Ax := Ax) (⟨p, hp⟩ : Rl G s t)).at2 F0.cc hx hy
  · rename_i b _ _
    show Pr G Ax (rat y (rapply (under (openA (free x))) (exch (memRV s (A1 b) p))) ≡ᶠ rat y (rapply (under (openA (free x))) (Sr (A1 b) p)))
    rw [apply_Sr, open_Sr, show rat y (rapply (under (openA (free x))) (exch (memRV s (A1 b) p))) = rat x (rapply (under (openA (free y))) (memRV s (A1 b) p)) from by
      rw [show rapply (under (openA (free x))) (exch (memRV s (A1 b) p)) = rat x (memRV s (A1 b) p) from exch_at (a := cl (A1 b)) _ x]; exact open_swap y x _, open_memRV hp]
    exact g21_3r hp d (q_lett hy) hx
  · show Pr G Ax (rat2 x y (memVV _ _ p) ≡ᶠ rat2 x y (S1 _ p))
    rw [open_memVV hp, open_S1]
    exact g21_3 hp d (q_lett hx) hy
  · show Pr G Ax (rat2 x y (memVW _ _ p) ≡ᶠ rat2 x y (S2 id _ _ p))
    rw [open_memVW hp, open_S2 (law_id _)]
    exact g21_3b (Lid Ax) (q_lett hx) (q_lett hy) hp d
omit F0 in
theorem iff_rr {p : RF} (o : OK G p) : Pr G Ax (p ≡ᶠ p) := lin0 ⟨⟨o, o⟩, o, o⟩ (by prop)
/-- f{α} .≡. fα, if f does not depend on the function by which α is given. -/
theorem cl0_ext [Prd a] {f : RF} (hf : TY G (rpush (cl (A1 a)) rnil) f) (e : Exl G Ax (.cs a) f) (hx : G x = some (cl (A1 a))) : Pr G Ax (Cl0 (A1 a) (lett (A1 a) x) f ≡ᶠ rat x f) := by
  have o := qrat_ok hx hf
  refine iff_intro F0.cc (cl_E F0.rich PrA.pa o (q_lett hx) hf fun g hg => ?_) ?_
  · exact by5 F0.cc [e g x hg hx, Eqn_co (Ax := Ax) hg hx]
  · exact by5 F0.cc [cl_I (Ax := Ax) (PrA.pa (as := A1 a)) (q_lett hx) hf hx, coS_refl (Lid Ax) (q_lett hx)]
/-- f{α} is the same of equal classes. -/
theorem cl0_same [Prd a] {f : RF} (hf : TY G (rpush (cl (A1 a)) rnil) f) (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 a))) : Pr G Ax (Eqn (.cs a) x y ⊃ᶠ (Cl0 (A1 a) (lett (A1 a) x) f ⊃ᶠ Cl0 (A1 a) (lett (A1 a) y) f)) :=
  by5 F0.cc [p20_11 (Ax := Ax) F0.rich F0.cc (PrA.pa (as := A1 a)) (q_lett hx) (q_lett hy) hf, Eqn_co (Ax := Ax) hx hy]
theorem op1_ext (K : Kd s) (hp : TY G (rpush s rnil) p) (e : Exl G Ax K p) (hx : G x = some s) : Pr G Ax (rat x (op1 K p) ≡ᶠ rat x p) := by
  cases K with
  | tm _ => have o := qrat_ok hx hp; exact iff_rr o
  | cs a => show Pr G Ax (rat x (Sr (A1 a) p) ≡ᶠ _); rw [open_Sr]; exact cl0_ext hp e hx
theorem isM_ext (K : Kd s) (hp : TY G (rpush s rnil) p) : Exl G Ax K (isM K p) := by
  cases K with
  | tm _ => exact Exl_tm (ty_isM _ hp)
  | cs a =>
    intro x y hx hy
    have k := cl0_same (Ax := Ax) hp hx hy
    rw [← open_Sr, ← open_Sr] at k
    change Pr G Ax (_ ⊃ᶠ (rat x (op1 (.cs a) p) ⊃ᶠ rat y (op1 (.cs a) p))) at k
    exact by5 F0.cc [r1 (Ax := Ax) (.cs a) hp hx, r1 (Ax := Ax) (.cs a) hp hy, k]
/-- **∗20·3** for any kind: x ∈ x̂(px) .≡. px. -/
theorem isM_3 (K : Kd s) (hp : TY G (rpush s rnil) p) (e : Exl G Ax K p) (hx : G x = some s) : Pr G Ax (rat x (isM K p) ≡ᶠ rat x p) := iff_syll F0.cc (r1 K hp hx) (op1_ext K hp e hx)

theorem B2_at [Prd a] [Prd b] (hp : TY G (pushN (A2 (cl (A1 a)) (cl (A1 b))) rnil) p) (e : Exl2 G Ax (.cs a) (.cs b) p) (hx : G x = some (cl (A1 a))) (hy : G y = some (cl (A1 b))) :
    Pr G Ax (B2 id (A1 a) (A1 b) (lett (A1 a) x) (lett (A1 b) y) p ≡ᶠ rat2 x y p) := by
  have o := ok2 hp hx hy
  refine iff_intro F0.cc (B2_E (Lid Ax) (q_lett hx) (q_lett hy) hp o fun g h hg hh => ?_) ?_
  · have o1 := ok2 hp hg hh; have o2 := ok2 hp hx hh
    show Pr G Ax (Coex (A1 a) (lett (A1 a) g) (lett (A1 a) x) ⋏ Coex (A1 b) (lett (A1 b) h) (lett (A1 b) y) ⋏ rat2 g h p ⊃ᶠ _)
    exact by5 F0.cc [e.1 g x h hg hx hh, e.2 x h y hx hh hy, Eqn_co (Ax := Ax) hg hx, Eqn_co (Ax := Ax) hh hy]
  · have i : Pr G Ax (Coex (A1 a) (lett (A1 a) x) (lett (A1 a) x) ⋏ Coex (A1 b) (lett (A1 b) y) (lett (A1 b) y) ⋏ rat2 x y p ⊃ᶠ _) := B2_I (Ax := Ax) (Lid Ax) (q_lett hx) (q_lett hy) hp hx hy
    exact by5 F0.cc [i, (coS_refl (Lid Ax) (q_lett hx) : Pr G Ax (Coex (A1 a) (lett (A1 a) x) (lett (A1 a) x))), (coS_refl (Lid Ax) (q_lett hy) : Pr G Ax (Coex (A1 b) (lett (A1 b) y) (lett (A1 b) y)))]
theorem atS (x y : Nat) (p : RF) : rat2 x y (Sr (A1 b) p) = Cl0 (A1 b) (lett (A1 b) y) (atx x p) := by
  show rat y (rapply (under (openA (free x))) (Sr (A1 b) p)) = _; rw [apply_Sr, open_Sr]
theorem op2_ext (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : Exl2 G Ax K L p) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat2 x y (op2 K L p) ≡ᶠ rat2 x y p) := by
  cases K <;> cases L
  · have o := ok2 hp hx hy; exact iff_rr o
  · show Pr G Ax (rat2 x y (Sr _ p) ≡ᶠ _); rw [atS]; exact cl0_ext (q_at hp hx) (fun y y' hy hy' => e.2 x y y' hx hy hy') hy
  · show Pr G Ax (rat2 x y (S1 _ p) ≡ᶠ _); rw [open_S1, ← open_swap]
    exact cl0_ext (qtyped_apply (open_maps hy) hp) (fun x x' hx hx' => by rw [open_swap, open_swap]; exact e.1 x x' y hx hx' hy) hx
  · show Pr G Ax (rat2 x y (S2 id _ _ p) ≡ᶠ _); rw [open_S2 (law_id _)]; exact B2_at hp e hx hy
theorem Exl2_tm1 [Prd a] {t : RTy} (hp : TY G (pushN (A2 a t) rnil) p) : ∀ x x' y, G x = some a → G x' = some a → G y = some t → Pr G Ax (Eqn (.tm a) x x' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x' y p)) := fun _ _ y hx hx' hy => by
  rw [← open_swap, ← open_swap]; exact Exl_tm (qtyped_apply (open_maps hy) hp) _ _ hx hx'
theorem Exl2_tm2 [Prd b] {s : RTy} (hp : TY G (pushN (A2 s b) rnil) p) : ∀ x y y', G x = some s → G y = some b → G y' = some b → Pr G Ax (Eqn (.tm b) y y' ⊃ᶠ (rat2 x y p ⊃ᶠ rat2 x y' p)) := fun _ y y' hx hy hy' =>
  Exl_tm (q_at hp hx) y y' hy hy'
theorem op2_same (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) : Exl2 G Ax K L (op2 K L p) := by
  have t0 := (law2 K L).ty (G := G) (B := rnil) hp
  cases K <;> cases L
  · exact ⟨Exl2_tm1 t0, Exl2_tm2 t0⟩
  · refine ⟨Exl2_tm1 t0, fun x y y' hx hy hy' => ?_⟩
    show Pr G Ax (_ ⊃ᶠ (rat2 x y (Sr _ p) ⊃ᶠ rat2 x y' (Sr _ p))); rw [atS, atS]; exact cl0_same (q_at hp hx) hy hy'
  · refine ⟨fun x x' y hx hx' hy => ?_, Exl2_tm2 t0⟩
    show Pr G Ax (_ ⊃ᶠ (rat2 x y (S1 _ p) ⊃ᶠ rat2 x' y (S1 _ p))); rw [open_S1, open_S1]; exact cl0_same (qtyped_apply (open_maps hy) hp) hx hx'
  · refine ⟨fun x x' y hx hx' hy => ?_, fun x y y' hx hy hy' => ?_⟩
    · show Pr G Ax (_ ⊃ᶠ (rat2 x y (S2 id _ _ p) ⊃ᶠ rat2 x' y (S2 id _ _ p))); rw [open_S2 (law_id _), open_S2 (law_id _)]
      exact by5 F0.cc [B2_ext (Ax := Ax) (Lid Ax) (q_lett hx) (q_lett hx') (q_lett hy) (q_lett hy) hp, Eqn_co (Ax := Ax) hx hx', coS_refl (Lid Ax) (q_lett hy)]
    · show Pr G Ax (_ ⊃ᶠ (rat2 x y (S2 id _ _ p) ⊃ᶠ rat2 x y' (S2 id _ _ p))); rw [open_S2 (law_id _), open_S2 (law_id _)]
      exact by5 F0.cc [B2_ext (Ax := Ax) (Lid Ax) (q_lett hx) (q_lett hx) (q_lett hy) (q_lett hy') hp, Eqn_co (Ax := Ax) hy hy', coS_refl (Lid Ax) (q_lett hx)]
theorem isR_ext (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) : Exl2 G Ax K L (isR K L p) := by
  have e := op2_same (Ax := Ax) K L hp
  exact ⟨fun x x' y hx hx' hy => by5 F0.cc [e.1 x x' y hx hx' hy, r2 (Ax := Ax) K L hp hx hy, r2 (Ax := Ax) K L hp hx' hy], fun x y y' hx hy hy' => by5 F0.cc [e.2 x y y' hx hy hy', r2 (Ax := Ax) K L hp hx hy, r2 (Ax := Ax) K L hp hx hy']⟩
/-- **∗21·3** for any kinds: x{x̂ŷp(x,y)}y .≡. p(x,y). -/
theorem isR_3 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (e : Exl2 G Ax K L p) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (rat2 x y (isR K L p) ≡ᶠ rat2 x y p) := iff_syll F0.cc (r2 K L hp hx hy) (op2_ext K L hp e hx hy)

/-! ## 3. ∗20·43, ∗21·43 -/
theorem ok_eq1 (K : Kd s) (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) : OK G (eq1 K p q) := q_EqS (B := rnil) (law1 K) PrA.pa hp hq
theorem ok_eq2 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) : OK G (eq2 K L p q) := q_EqS (B := rnil) (law2 K L) PrA.pa hp hq
theorem eq1_43 (K : Kd s) (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) : Pr G Ax (eq1 K p q ≡ᶠ .all s (isM K p ≡ᶠ isM K q)) := by
  have k := eqS_co (Ax := Ax) (lawful1 K) hp hq (F0.red PrA.pa hp)
  have t1 := (law1 K).ty (G := G) (B := rnil) hp; have t2 := (law1 K).ty (G := G) (B := rnil) hq
  have t3 := ty_isM K hp; have t4 := ty_isM K hq
  exact iff_syll F0.cc k (all_iff F0.rich F0.cc Prd.pr (u := op1 K p ≡ᶠ op1 K q) ⟨⟨t1, t2⟩, t2, t1⟩ ⟨⟨t3, t4⟩, t4, t3⟩ fun x hx => by
    show Pr G Ax ((rat x (op1 K p) ≡ᶠ rat x (op1 K q)) ≡ᶠ (rat x (isM K p) ≡ᶠ rat x (isM K q)))
    exact by5 F0.cc [r1 (Ax := Ax) K hp hx, r1 (Ax := Ax) K hq hx])
theorem eq2_43 (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) : Pr G Ax (eq2 K L p q ≡ᶠ .all s (.all t (isR K L p ≡ᶠ isR K L q))) := by
  have k := eqS_co (Ax := Ax) (lawful2 K L) hp hq (F0.red PrA.pa hp)
  have t1 := (law2 K L).ty (G := G) (B := rnil) hp; have t2 := (law2 K L).ty (G := G) (B := rnil) hq
  have t3 := ty_isR K L hp; have t4 := ty_isR K L hq
  have t5 : TY G (rpush t (rpush s rnil)) (op2 K L p ≡ᶠ op2 K L q) := ⟨⟨t1, t2⟩, t2, t1⟩; have t6 : TY G (rpush t (rpush s rnil)) (isR K L p ≡ᶠ isR K L q) := ⟨⟨t3, t4⟩, t4, t3⟩
  exact iff_syll F0.cc k (all_iff F0.rich F0.cc Prd.pr (u := .all t (op2 K L p ≡ᶠ op2 K L q)) ⟨Prd.pr, ⟨t1, t2⟩, t2, t1⟩ ⟨Prd.pr, ⟨t3, t4⟩, t4, t3⟩ fun x hx =>
    all_iff F0.rich F0.cc Prd.pr (u := atx x (op2 K L p ≡ᶠ op2 K L q)) (w := atx x (isR K L p ≡ᶠ isR K L q)) (q_at t5 hx) (q_at t6 hx) fun y hy => by
      show Pr G Ax ((rat2 x y (op2 K L p) ≡ᶠ rat2 x y (op2 K L q)) ≡ᶠ (rat2 x y (isR K L p) ≡ᶠ rat2 x y (isR K L q)))
      exact by5 F0.cc [r2 (Ax := Ax) K L hp hx hy, r2 (Ax := Ax) K L hq hx hy])
/-- α = β at names: **∗10·11 . ∗20·43**, under a hypothesis; and back. -/
theorem eq1_I (K : Kd s) (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) {C : RF} (oC : OK G C) (k : ∀ x, G x = some s → Pr G Ax (C ⊃ᶠ (rat x (isM K p) ≡ᶠ rat x (isM K q)))) : Pr G Ax (C ⊃ᶠ eq1 K p q) := by
  have t3 := ty_isM K hp; have t4 := ty_isM K hq
  exact s_impT F0.cc (genC F0.rich Prd.pr oC (u := isM K p ≡ᶠ isM K q) ⟨⟨t3, t4⟩, t4, t3⟩ k) (s_iff2 F0.cc (eq1_43 K hp hq))
theorem eq1_E (K : Kd s) (hp : TY G (rpush s rnil) p) (hq : TY G (rpush s rnil) q) (hx : G x = some s) : Pr G Ax (eq1 K p q ⊃ᶠ (rat x (isM K p) ≡ᶠ rat x (isM K q))) := by
  have t3 := ty_isM K hp; have t4 := ty_isM K hq
  exact s_impT F0.cc (s_iff1 F0.cc (eq1_43 K hp hq)) (QTrace.inst (Ax := Ax) hx (u := isM K p ≡ᶠ isM K q) ⟨⟨t3, t4⟩, t4, t3⟩ Prd.pr)
theorem eq2_I (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) {C : RF} (oC : OK G C)
    (k : ∀ x y, G x = some s → G y = some t → Pr G Ax (C ⊃ᶠ (rat2 x y (isR K L p) ≡ᶠ rat2 x y (isR K L q)))) : Pr G Ax (C ⊃ᶠ eq2 K L p q) := by
  have t3 := ty_isR K L hp; have t4 := ty_isR K L hq
  exact s_impT F0.cc (genC2 F0.rich Prd.pr Prd.pr (u := isR K L p ≡ᶠ isR K L q) ⟨⟨t3, t4⟩, t4, t3⟩ oC k) (s_iff2 F0.cc (eq2_43 K L hp hq))
theorem eq2_E (K : Kd s) (L : Kd t) (hp : TY G (pushN (A2 s t) rnil) p) (hq : TY G (pushN (A2 s t) rnil) q) (hx : G x = some s) (hy : G y = some t) : Pr G Ax (eq2 K L p q ⊃ᶠ (rat2 x y (isR K L p) ≡ᶠ rat2 x y (isR K L q))) := by
  have t3 := ty_isR K L hp; have t4 := ty_isR K L hq
  exact s_impT F0.cc (s_iff1 F0.cc (eq2_43 K L hp hq)) (at_two (Ax := Ax) F0.cc Prd.pr Prd.pr (u := isR K L p ≡ᶠ isR K L q) ⟨⟨t3, t4⟩, t4, t3⟩ hx hy)
end M
end Laws
end M3

#print axioms M3.memVW
#print axioms M3.eqv
#print axioms M3.op1
#print axioms M3.op2
#print axioms M3.isM
#print axioms M3.isR
#print axioms M3.eq1
#print axioms M3.eq2
#print axioms M3.Eqn
#print axioms M3.Exl
#print axioms M3.Exl2
#print axioms M3.Kd.prd
#print axioms M3.ty_eqv
#print axioms M3.law1
#print axioms M3.law2
#print axioms M3.open_memVW
#print axioms M3.ty_isM
#print axioms M3.ty_isR
#print axioms M3.lawful1
#print axioms M3.lawful2
#print axioms M3.Eqn_cs
#print axioms M3.ok_Eqn
#print axioms M3.Eqn_co
#print axioms M3.Eqn_refl
#print axioms M3.Eqn_tm
#print axioms M3.Exl_tm
#print axioms M3.Eqn_symm
#print axioms M3.Eqn_trans
#print axioms M3.r1
#print axioms M3.r2
#print axioms M3.iff_rr
#print axioms M3.cl0_ext
#print axioms M3.cl0_same
#print axioms M3.op1_ext
#print axioms M3.isM_ext
#print axioms M3.isM_3
#print axioms M3.B2_at
#print axioms M3.atS
#print axioms M3.op2_ext
#print axioms M3.Exl2_tm1
#print axioms M3.Exl2_tm2
#print axioms M3.op2_same
#print axioms M3.isR_ext
#print axioms M3.isR_3
#print axioms M3.ok_eq1
#print axioms M3.ok_eq2
#print axioms M3.eq1_43
#print axioms M3.eq2_43
#print axioms M3.eq1_I
#print axioms M3.eq1_E
#print axioms M3.eq2_I
#print axioms M3.eq2_E
