import Research.M3.Star32
import Research.M3.Star31Premisses
/-
What ∗32 rests on. Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗32, without running Lean; nothing here is independently verified.

  §1  ∗12·1 and ∗12·11 at the functions of the definitions. "α = x̂(xRy)" and "A = R⃗" are of too high an order for comprehension by order, because "=" is ∗13·01,
      but they are equivalent to expressions of a lower order without "=". So comprehension by order gives R⃗, R⃖, sg and gs, if at R⃗ y is of no higher order
      than x, and at R⃖ x of no higher order than y. Without that ∗12·1 is asked at "xRy" as a function of one of them
  §2  the propositions with these premisses put in
  §3  what cannot be spared: ∗12·11 at R for ·14 ·15 ·16 ·2 ·201 ·21 ·211 ·22 ·221 ·23 ·231 ·24 ·241
  §4  the citations of ∗32 that are discharged by definition

Not settled: whether strict comprehension gives any of ∗32; whether ·132 ·133 ·25 ·251 need ∗12·11 at their letters; whether the conditions on orders can be spared.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·1 and ∗12·11 at the definitions -/

section From
variable {as bs : Args} [P : PrA as] [E : Cal G Ax as] [Q : PrA bs]
/-- A function χ made from ψ has a predicative equivalent if ψ has one and χ, made from g!, has one for every g. -/
theorem red_from {ψ χ : RF} (T : Nat → RF) (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN bs rnil) χ) (hT : ∀ g, G g = some (cl as) → TY G (pushN bs rnil) (T g)) (r : RedAt G Ax as ψ)
    (rT : ∀ g, G g = some (cl as) → RedAt G Ax bs (T g)) (e : ∀ g, G g = some (cl as) → Pr G Ax (.imp (Coex as (lett as g) ψ) (allN bs (.iff (T g) χ)))) : RedAt G Ax bs χ := by
  have t : TY G (rpush (cl bs) rnil) (allN bs (.iff (lN bs χ) (cv bs))) := q_co Q.pa (q_lN hχ _) (cv_typed bs _)
  have oC : OK G (.ex (cl bs) (allN bs (.iff (lN bs χ) (cv bs)))) := ⟨cl_pred Q.pa, t⟩
  refine qtrace_predicative.mp (red_some E.rich E.cc P.pa hψ r (C := .ex (cl bs) (allN bs (.iff (lN bs χ) (cv bs)))) oC fun g hg => ?_)
  have og := ok_same (G := G) P.pa (q_lett hg) hψ
  refine red_some E.rich E.cc Q.pa (hT g hg) (rT g hg) (C := .imp (Coex as (lett as g) ψ) (.ex (cl bs) (allN bs (.iff (lN bs χ) (cv bs))))) ⟨og, oC⟩ fun h hh => ?_
  have i := QTrace.exI (Ax := Ax) hh t (cl_pred Q.pa)
  have e0 : rat h (allN bs (.iff (lN bs χ) (cv bs))) = Coex bs χ (lett bs h) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN bs (.iff (rapply _ (lN bs χ)) (rapply _ (cv bs))) = _
    rw [open_cv, open_lN]
  rw [e0] at i
  have l := q_lett (G := G) hh; have t' := hT g hg
  have j := lines_two (Ax := Ax) E.rich E.cc Q.pa f0 (p := .iff (T g) χ) (q := .iff (lett bs h) (T g)) (r := .iff χ (lett bs h)) ⟨⟨t', hχ⟩, hχ, t'⟩ ⟨⟨l, t'⟩, t', l⟩ ⟨⟨hχ, l⟩, l, hχ⟩ (by tauto5)
  exact lin1 E.cc (e g hg) fun _ => lin1 E.cc i fun _ => lin1 E.cc j fun _ => lin0 (by sig) (by prop)
end From

section At
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)]
/-- It is enough to have ∗12·1 at g!(x̂,y) and ∗12·11 at "α = x̂{g!(x,y)}", g being a predicative function. -/
theorem arr11_of (h1 : ∀ g y, G g = some (cl (A2 a b)) → G y = some b → RedAt G Ax (A1 a) (rat y (lett (A2 a b) g)))
    (h2 : ∀ g, G g = some (cl (A2 a b)) → RedAt G Ax (Xs a b) (sectF a (lett (A2 a b) g))) : Arr11 G Ax a b where
  sec P r y hy := ⟨red_from (fun g => rat y (lett (A2 a b) g)) P.ty (P.sec y hy).ty (fun g hg => qtyped_apply (open_maps hy) (q_lett hg)) r.red (fun g hg => h1 g y hg hy) fun g hg => by
    have t := q_lett (G := G) hg
    exact (at_y (Ax := Ax) hy (p := .iff (lett (A2 a b) g) P.f) ⟨⟨t, P.ty⟩, P.ty, t⟩).2⟩
  rel P r := ⟨red_from (fun g => sectF a (lett (A2 a b) g)) P.ty (sect P).ty (fun g hg => ty_sectF (q_lett hg)) r.red h2 fun g hg => by
    have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1; have pc := cl_pred Pa.pa
    have t := q_lett (G := G) hg
    have tP := P.ty
    have t2 : TY G (pushN (A2 a b) rnil) (.iff (lett (A2 a b) g) P.f) := ⟨⟨t, tP⟩, tP, t⟩
    have s1 := ty_sectF (Pa := Pa) t; have s2 := (sect P).ty
    refine genC2 Ea.rich pc pb (u := .iff (sectF a (lett (A2 a b) g)) (sectF a P.f)) ⟨⟨s1, s2⟩, s2, s1⟩ ⟨pa, pb, t2⟩ fun h y hh hy => ?_
    show Pr G Ax (.imp _ (.iff (rat y (rapply (under (openA (free h))) (sectF a _))) (rat y (rapply (under (openA (free h))) (sectF a _)))))
    have e : ∀ p : RF, rat y (rapply (under (openA (free h))) (sectF a p)) = Cl0 (A1 a) (rat y p) (identT (cl (A1 a)) (free h) (bound 0)) := fun p => by
      show rat y (rapply (under (openA (free h))) (Cl0 _ _ _)) = _
      rw [apply_Cl0, r_ident]
      show rapply _ (Cl0 _ _ _) = _
      rw [apply_Cl0, r_ident]
      refine congrArg (fun w => Cl0 (A1 a) w (identT (cl (A1 a)) (free h) (bound 0))) ?_
      rw [rapply_then (s := rotA) (e := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩) (d := undN (lenA (A1 a)) (under (openA (free h)))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
      exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
    rw [e, e]
    have tf : TY G (rpush (cl (A1 a)) rnil) (identT (cl (A1 a)) (free h) (bound 0)) := q_ident pc (.var hh) (.idx rfl)
    exact s_impT Ea.cc (at_y (Ax := Ax) hy t2).2 (p20_11 (Ax := Ax) Ea.rich Ea.cc Pa.pa (qtyped_apply (open_maps hy) t) (P.sec y hy).ty tf)⟩
end At

/-! In "α = x̂(xRy)" and "A = R⃗", "=" has an apparent variable of an order higher than that of its terms (∗13·01), and so the two expressions are of too high an
order for comprehension by order. But they are equivalent to expressions of a lower order without "=", and that is enough. -/

section Law
variable {S : RF → RF} {cs : Args} [P : PrA cs] [E : Cal G Ax cs] (L : Lawful G Ax S cs) {q : RF} (hq : TY G (pushN cs rnil) q)
include L hq
/-- g = K, K being determined by q and g a name of a function, .≡. g!(…) .≡. q: ∗20·15 without ∗12·1 at q. -/
theorem ident_K {g : Nat} (hg : G g = some (cl cs)) : Pr G Ax (.iff (CoS S cs (lett cs g) q) (ClS S cs q (identT (cl cs) (free g) (bound 0)))) := by
  have rich := E.rich; have cc := E.cc; have pc := cl_pred P.pa
  have ts : TY G (rpush (cl cs) rnil) (identT (cl cs) (free g) (bound 0)) := q_ident pc (.var hg) (.idx rfl)
  have eh : ∀ h, rat h (identT (cl cs) (free g) (bound 0)) = ident' (cl cs) g h := fun h => by show rapply _ _ = _; rw [r_ident]; rfl
  have o1 := q_CoS (G := G) (B := rnil) L.toLaw P.pa (q_lett hg) hq
  have k1 : Pr G Ax (.imp (ClS S cs q (identT (cl cs) (free g) (bound 0))) (CoS S cs (lett cs g) q)) := exE rich pc o1 (u := .conj (fitS S cs q) _) ⟨q_fitS L.toLaw P.pa hq, ts⟩ fun h hh => by
    show Pr G Ax (.imp (.conj (rat h (fitS S cs q)) (rat h _)) _)
    rw [open_fitS L.toLaw, eh]
    exact lin1 cc (ident_co L hg hh) fun _ => lin1 cc (coS_tr L (q_lett hg) (q_lett hh) hq) fun _ => lin0 (by sig) (by prop)
  have j := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs q) (identT (cl cs) (free g) (bound 0))) ⟨q_fitS L.toLaw P.pa hq, ts⟩ pc
  have j : Pr G Ax (.imp (.conj (rat g (fitS S cs q)) (rat g _)) (ClS S cs q (identT (cl cs) (free g) (bound 0)))) := j
  rw [open_fitS L.toLaw, eh] at j
  exact lin1 cc k1 fun _ => lin1 cc j fun _ => lin1 cc (q_refl (Ax := Ax) rich pc hg) fun _ => lin0 (by sig) (by prop)
end Law

/-- α!x .≡ₓ. p(x,y), as a function of α and y. -/
def secL (a : RTy) (p : RF) : RF := allN (A1 a) (.iff (.atom (app (bound 2) (bound 0))) (rapply rotA p))
/-- [α] A!(α,y) .≡_{α,y}. α = x̂{p(x,y)}, as a function of A and R. -/
def sgL (a b : RTy) (p : RF) : RF := allN (Xs a b) (.iff (So a (.atom (app (app (bound 3) (bound 1)) (bound 0)))) (So a (sectF a p)))
section Low
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)]
omit Pa in
theorem sect_two (p : RF) (h y : Nat) : rat2 h y (sectF a p) = Cl0 (A1 a) (rat y p) (identT (cl (A1 a)) (free h) (bound 0)) := by
  show rat y (rapply (under (openA (free h))) (Cl0 _ _ _)) = _
  rw [apply_Cl0, r_ident]
  show rapply _ (Cl0 _ _ _) = _
  rw [apply_Cl0, r_ident]
  refine congrArg (fun w => Cl0 (A1 a) w (identT (cl (A1 a)) (free h) (bound 0))) ?_
  rw [rapply_then (s := rotA) (e := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩) (d := undN (lenA (A1 a)) (under (openA (free h)))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
omit Pa in
theorem secL_two (p : RF) (h y : Nat) : rat2 h y (secL a p) = Coex (A1 a) (lett (A1 a) h) (rat y p) := by
  show RF.all a (.iff (.atom _) (rapply (under (openA (free y))) (rapply (under (under (openA (free h)))) (rapply rotA p)))) = _
  rw [rapply_then (s := rotA) (e := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩) (d := under (under (openA (free h)))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  refine congrArg (fun w => RF.all a (.iff (lett (A1 a) h) w)) ?_
  exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
omit Pa Px in
theorem ty_secL {p : RF} (h : TY G (pushN (A2 a b) rnil) p) : TY G (pushN (Xs a b) rnil) (secL a p) := by
  have t : TY G (rpush a (pushN (Xs a b) rnil)) (.atom (app (bound 2) (bound 0))) := ⟨_, .ap (.idx (a := cl (A1 a)) rfl) (.idx rfl)⟩
  have t' : TY G (rpush a (pushN (Xs a b) rnil)) (rapply rotA p) := q_rot (d := b) (c := a) (B := rnil) h (cl (A1 a))
  exact ⟨P0.pa.1, ⟨t, t'⟩, t', t⟩
theorem secL_eq [Ea : Cal G Ax (A1 a)] {p : RF} (hp : TY G (pushN (A2 a b) rnil) p) : Pr G Ax (allN (Xs a b) (.iff (secL a p) (sectF a p))) := by
  have t1 := ty_secL hp; have t2 := ty_sectF (Pa := Pa) hp
  refine gen0 Ea.rich Px.pa.1 (u := .all b (.iff (secL a p) (sectF a p))) fun g hg => gen0 Ea.rich Px.pa.2.1 (u := rapply (under (openA (free g))) (.iff (secL a p) (sectF a p))) fun y hy => ?_
  show Pr G Ax (.iff (rat2 g y (secL a p)) (rat2 g y (sectF a p)))
  rw [secL_two, sect_two]
  exact ident_K (lawful_id G Ax Pa.pa) (qtyped_apply (open_maps hy) hp) hg
end Low

/-! The order of what is made by substitution. -/
section Ord
theorem ord_lift (B : RCtx) (e : RTy) : ∀ t : T, ordT G (rpush e B) (liftT t) = ordT G B t
  | .free _ => rfl
  | .bound _ => rfl
  | .app f u => by show max _ _ = max _ _; rw [ord_lift B e f, ord_lift B e u]
  | .all _ _ => rfl
theorem ord_act {n : Nat} {B D : RCtx} {s : Action} (h1 : ∀ z, look G z ≤ n → ordT G D (s.name z) ≤ n) (h2 : ∀ i, look B i ≤ n → ordT G D (s.idx i) ≤ n) : ∀ t : T, ordT G B t ≤ n → ordT G D (act s t) ≤ n
  | .free z, h => h1 z h
  | .bound i, h => h2 i h
  | .app f u, h => Nat.max_le.mpr ⟨ord_act h1 h2 f (Nat.max_le.mp h).1, ord_act h1 h2 u (Nat.max_le.mp h).2⟩
  | .all _ _, _ => Nat.zero_le _
/-- Substitution does not raise the order above n, if nothing that is put in has a greater one. -/
theorem ord_apply {n : Nat} : ∀ {p : RF} {B D : RCtx} {s : Action}, (∀ z, look G z ≤ n → ordT G D (s.name z) ≤ n) → (∀ i, look B i ≤ n → ordT G D (s.idx i) ≤ n) → ordF G B p ≤ n → ordF G D (rapply s p) ≤ n
  | .atom t, _, _, _, h1, h2, h => ord_act h1 h2 t h
  | .neg p, _, _, _, h1, h2, h => ord_apply (p := p) h1 h2 h
  | .disj p r, _, _, _, h1, h2, h => Nat.max_le.mpr ⟨ord_apply (p := p) h1 h2 (Nat.max_le.mp h).1, ord_apply (p := r) h1 h2 (Nat.max_le.mp h).2⟩
  | .bind _ e p, B, D, s, h1, h2, h => Nat.max_le.mpr ⟨(Nat.max_le.mp h).1, ord_apply (p := p) (B := rpush e B) (D := rpush e D) (s := under s)
      (fun z hz => by show ordT _ _ (liftT _) ≤ _; rw [ord_lift]; exact h1 z hz)
      (fun i hi => by
        cases i with
        | zero => exact hi
        | succ i => show ordT _ _ (liftT _) ≤ _; rw [ord_lift]; exact h2 i hi) (Nat.max_le.mp h).2⟩
end Ord

section Ord
/-- All the orders that occur are among those of these types. -/
macro "ords" : tactic => `(tactic| (repeat' (refine Nat.max_le.mpr ⟨?_, ?_⟩)))
theorem ord_secL {g : Nat} (hg : G g = some (cl (A2 a b))) : ordF G (pushN (Xs a b) rnil) (secL a (lett (A2 a b) g)) ≤ maxOrder (Xs a b) + 1 := by
  have ha : order a ≤ maxOrder (Xs a b) + 1 := by show order a ≤ max (max (order a) 0 + 1) (max (order b) 0) + 1; omega
  have hb : order b ≤ maxOrder (Xs a b) + 1 := by show order b ≤ max (max (order a) 0 + 1) (max (order b) 0) + 1; omega
  have hA : order (cl (A1 a)) ≤ maxOrder (Xs a b) + 1 := by show max (order a) 0 + 1 ≤ max (max (order a) 0 + 1) (max (order b) 0) + 1; omega
  have ha' : order a + 1 ≤ maxOrder (Xs a b) + 1 := by show order a + 1 ≤ max (max (order a) 0 + 1) (max (order b) 0) + 1; omega
  have hg' : look G g ≤ maxOrder (Xs a b) + 1 := by
    simp only [look, hg]; show max (order a) (max (order b) 0) + 1 ≤ max (max (order a) 0 + 1) (max (order b) 0) + 1; omega
  ords <;> first | exact ha | exact hb | exact hA | exact ha' | exact hg'
theorem ord_iff {B : RCtx} {n : Nat} {p q : RF} (h : ordF G B p ≤ n) (k : ordF G B q ≤ n) : ordF G B (.iff p q) ≤ n := by
  show max (max (ordF G B p) (ordF G B q)) (max (ordF G B q) (ordF G B p)) ≤ n; omega
theorem ord_ident {B : RCtx} {n : Nat} {e : RTy} {t u : T} (he : order (one e (order e + 1)) + 1 ≤ n) (h : ordT G B t ≤ n) (k : ordT G B u ≤ n) : ordF G B (identT e t u) ≤ n := by
  have e1 := ord_lift (G := G) B (one e (order e + 1)) t; have e2 := ord_lift (G := G) B (one e (order e + 1)) u
  show max (order (one e (order e + 1)) + 1) (max (max (order (one e (order e + 1))) (ordT G _ (liftT t))) (max (order (one e (order e + 1))) (ordT G _ (liftT u)))) ≤ n
  rw [e1, e2]; omega
/-- The order of [α] . p(α,y), and of "α = x̂{p(x,y)}". -/
theorem ord_rot {B : RCtx} {n : Nat} {p : RF} {e f g : RTy} (h : ordF G (rpush e (rpush f B)) p ≤ n) : ordF G (rpush f (rpush e (rpush g B))) (rapply rotA p) ≤ n :=
  ord_apply (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | 1, hi => exact hi | _+2, hi => exact hi) h
theorem ord_So {B : RCtx} {n : Nat} {p : RF} (h1 : order a + 1 ≤ n) (h2 : order (cl (A1 a)) + 1 ≤ n) (h : ordF G (pushN (Xs a b) B) p ≤ n) : ordF G (pushN (Xs a b) B) (So a p) ≤ n := by
  have h1' := Nat.le_of_succ_le h1; have h2' := Nat.le_of_succ_le h2
  refine Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, ord_iff (Nat.max_le.mpr ⟨h2', h1'⟩) (Nat.max_le.mpr ⟨h2', h1'⟩)⟩, ?_⟩⟩
  exact ord_rot (e := b) (f := cl (A1 a)) (g := cl (A1 a)) (B := B) h
theorem ord_sectF {B : RCtx} {n : Nat} {p : RF} (h1 : order a + 1 ≤ n) (h2 : order (cl (A1 a)) + 1 ≤ n) (h3 : order (one (cl (A1 a)) (order (cl (A1 a)) + 1)) + 1 ≤ n) (h : ordF G (pushN (A2 a b) B) p ≤ n) :
    ordF G (pushN (Xs a b) B) (sectF a p) ≤ n := by
  have h1' := Nat.le_of_succ_le h1; have h2' := Nat.le_of_succ_le h2
  refine Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, ord_iff (Nat.max_le.mpr ⟨h2', h1'⟩) ?_⟩, ord_ident h3 h2' h2'⟩⟩
  exact ord_apply (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | _+1, hi => exact hi) (ord_rot (e := b) (f := a) (g := cl (A1 a)) (B := B) h)
/-- The order of "xRy", R the loose variable; and of "yRx". -/
theorem ord_in {n : Nat} {B : RCtx} (h1 : order a + 1 ≤ n) (h2 : order b + 1 ≤ n) (h3 : order (cl (A2 a b)) + 1 ≤ n) : ordF G (pushN (A2 a b) (rpush (cl (A2 a b)) B)) (inC (A2 a b) (cv (A2 a b))) ≤ n := by
  have h1' := Nat.le_of_succ_le h1; have h2' := Nat.le_of_succ_le h2; have h3' := Nat.le_of_succ_le h3
  have t : max (max (order (cl (A2 a b))) (order a)) (order b) ≤ n := by omega
  exact Nat.max_le.mpr ⟨h3, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, ord_iff t t⟩⟩, t⟩⟩
theorem ord_sgL {p : RF} (h : ordF G (pushN (A2 a b) (rpush (cl (A2 c d)) (rpush (cl (Xs a b)) rnil))) p ≤ maxOrder (Ys a b c d) + 1) : ordF G (pushN (Ys a b c d) rnil) (sgL a b p) ≤ maxOrder (Ys a b c d) + 1 := by
  have k : order (cl (Xs a b)) ≤ maxOrder (Ys a b c d) := Nat.le_max_left _ _
  have e1 : order (cl (Xs a b)) = max (order (cl (A1 a))) (max (order b) 0) + 1 := rfl
  have e2 : order (cl (A1 a)) = max (order a) 0 + 1 := rfl
  have e3 : order (one (cl (A1 a)) (order (cl (A1 a)) + 1)) = order (cl (A1 a)) + 1 := rfl
  have h1 : order a + 1 ≤ maxOrder (Ys a b c d) + 1 := by omega
  have h2 : order (cl (A1 a)) + 1 ≤ maxOrder (Ys a b c d) + 1 := by omega
  have h3 : order b + 1 ≤ maxOrder (Ys a b c d) + 1 := by omega
  have t : max (max (order (cl (Xs a b))) (order (cl (A1 a)))) (order b) ≤ maxOrder (Ys a b c d) + 1 := by omega
  exact Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨h3, ord_iff (ord_So (B := rpush (cl (A2 c d)) (rpush (cl (Xs a b)) rnil)) h1 h2 t) (ord_So (B := rpush (cl (A2 c d)) (rpush (cl (Xs a b)) rnil)) h1 h2 (ord_sectF h1 h2 (by omega) h))⟩⟩
end Ord

/-! "A = R⃗" without "=" -/
section LowG
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d)
theorem ty_sgL : TY G (pushN (Ys a b c d) rnil) (sgL a b W.p) := by
  have L := LS a b
  have t : TY G (pushN (Xs a b) (rpush (cl (A2 c d)) (rpush (cl (Xs a b)) rnil))) (.atom (app (app (bound 3) (bound 1)) (bound 0))) := ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have t1 := L.ty t; have t2 := L.ty (ty_sectF (Pa := Pa) (q_more1 W.ty (rpush (cl (Xs a b)) rnil)))
  exact allN_q Px.pa ⟨⟨t1, t2⟩, t2, t1⟩
omit Px in
theorem sgL_two {g h : Nat} (hh : G h = some (cl (A2 c d))) : rat2 g h (sgL a b W.p) = CoS (So a) (Xs a b) (lett (Xs a b) g) (sect (W.obj (Kls.var (A2 c d) h hh))).f := by
  have L := LS a b
  show rapply (openA (free h)) (rapply (under (openA (free g))) (allN _ _)) = _
  rw [apply_allN, apply_allN]
  show allN _ (.iff (rapply _ (rapply _ (So a _))) (rapply _ (rapply _ (So a _)))) = _
  rw [L.sub, L.sub, L.sub, L.sub]
  have e : rapply (undN (lenA (Xs a b)) (openA (free h))) (rapply (undN (lenA (Xs a b)) (under (openA (free g)))) (sectF a W.p)) = (sect (W.obj (Kls.var (A2 c d) h hh))).f := by
    have e1 : rapply (undN (lenA (Xs a b)) (under (openA (free g)))) (sectF a W.p) = sectF a W.p := by
      show rapply (undN 2 _) _ = _
      rw [apply_sectF]
      exact congrArg (sectF a) (q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _+3, e => cases e) W.ty)
    rw [e1]
    show rapply (undN 2 _) _ = _
    rw [apply_sectF, W.op hh]; rfl
  rw [e]; rfl
theorem sgL_eq [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Cal G Ax (A2 c d)] : Pr G Ax (allN (Ys a b c d) (.iff (sgL a b W.p) (sgF a b W.p))) := by
  have t1 := ty_sgL W; have t2 := ty_sgF W
  refine gen0 Ea.rich (cl_pred Px.pa) (u := .all (cl (A2 c d)) (.iff (sgL a b W.p) (sgF a b W.p))) fun g hg => gen0 Ea.rich (cl_pred Pc.pa) (u := rapply (under (openA (free g))) (.iff (sgL a b W.p) (sgF a b W.p))) fun h hh => ?_
  show Pr G Ax (.iff (rat2 g h (sgL a b W.p)) (rat h (rapply (under (openA (free g))) (sgF a b W.p))))
  rw [sgL_two W hh, open_sgF, open_sgF2 W hh]
  exact ident_K (Lso (Ea := Ea)) (sect _).ty hg
end LowG

/-! What gives the premisses. -/
section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {m : CompMode} {r : RedMode} {ks : List Nat}
include hG rich in
/-- From comprehension by order, if y is of no higher order than x: "xRy" as a function of x has the order of y in it. -/
theorem arr11_order (e : order b ≤ order a) : letI := prA2 pa pb; letI := prA1 pa; Arr11 G (Hist G .order r ks) a b := by
  letI := prA2 pa pb; letI := prA1 pa
  letI Px : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks)
  refine arr11_of (fun g y hg hy => ?_) fun g hg => ?_
  · have t : TY G (pushN (A1 a) rnil) (rat y (lett (A2 a b) g)) := qtyped_apply (open_maps hy) (q_lett hg)
    refine .ax (.inl (hmat_order (.mk ⟨⟨predicativeA_wf _ (pa1 pa), Nat.lt_succ_self _⟩, (qtyped_predicative.mp t).1, ?_⟩ (pa1 pa) trivial)))
    have hy' : look G y = order b := by simp only [look, hy]
    have hg' : look G g = max (order a) (max (order b) 0) + 1 := by simp only [look, hg]; rfl
    show max (max (look G g) (order a)) (look G y) ≤ max (order a) 0 + 1
    rw [hy', hg']; omega
  · have hp := q_lett (G := G) hg
    have t := ty_secL hp
    have t' := qtyped_predicative.mp t
    exact red_ext t (ty_sectF (Pa := prA1 pa) hp) (.ax (.inl (.mk ⟨⟨predicativeA_wf _ Px.pa, Nat.lt_succ_self _⟩, t'.1, ord_secL hg⟩ Px.pa t'.2))) (secL_eq hp)
include hG rich in
/-- "A = R⃗" and "A = R⃖" as functions of A and R: from comprehension by order. -/
theorem sg11_order : letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pa; letI := prA1 pb; haveI := cal_2_order hG rich pa pb (r := r) (ks := ks)
    Sg11 (sgW G (Hist G .order r ks) a b) ∧ Sg11 (gsW G (Hist G .order r ks) a b) := by
  letI := prA2 pa pb; letI := prA2 pb pa; letI i1 := prA1 pa; letI i2 := prA1 pb
  letI Px : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI Pz : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  haveI := cal_2_order hG rich pa pb (r := r) (ks := ks)
  haveI := cal_1_order hG rich pa (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks)
  haveI := cal_1_order hG rich pb (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred (pa1 pb)) pa (r := r) (ks := ks)
  letI Py : PrA (Ys a b a b) := prA2 (cl_pred Px.pa) (cl_pred (pa2 pa pb)); letI Pw : PrA (Ys b a a b) := prA2 (cl_pred Pz.pa) (cl_pred (pa2 pa pb))
  haveI := cal_2_order hG rich (cl_pred Px.pa) (cl_pred (pa2 pa pb)) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pz.pa) (cl_pred (pa2 pa pb)) (r := r) (ks := ks)
  have o : ∀ {a' b' : RTy}, order a + 1 ≤ maxOrder (Ys a' b' a b) + 1 ∧ order b + 1 ≤ maxOrder (Ys a' b' a b) + 1 ∧ order (cl (A2 a b)) + 1 ≤ maxOrder (Ys a' b' a b) + 1 := fun {a' b'} => by
    have k : order (cl (A2 a b)) ≤ maxOrder (Ys a' b' a b) := Nat.le_trans (Nat.le_max_left _ 0) (Nat.le_max_right _ _)
    have e : order (cl (A2 a b)) = max (order a) (max (order b) 0) + 1 := rfl
    omega
  constructor
  · have t := ty_sgL (sgW G (Hist G .order r ks) a b); have t' := qtyped_predicative.mp t
    exact ⟨red_ext t (ty_sgF _) (.ax (.inl (.mk ⟨⟨predicativeA_wf _ Py.pa, Nat.lt_succ_self _⟩, t'.1, ord_sgL (ord_in o.1 o.2.1 o.2.2)⟩ Py.pa t'.2))) (sgL_eq _)⟩
  · have t := ty_sgL (gsW G (Hist G .order r ks) a b); have t' := qtyped_predicative.mp t
    refine ⟨red_ext t (ty_sgF _) (.ax (.inl (.mk ⟨⟨predicativeA_wf _ Pw.pa, Nat.lt_succ_self _⟩, t'.1, ord_sgL ?_⟩ Pw.pa t'.2))) (sgL_eq _)⟩
    exact ord_apply (p := inC (A2 a b) (cv (A2 a b))) (fun _ hz => hz) (fun i hi => by match i, hi with | 0, hi => exact hi | 1, hi => exact hi | _+2, hi => exact hi) (ord_in (B := rpush (cl (Xs b a)) rnil) o.1 o.2.1 o.2.2)
/-- From ∗12·1 and ∗12·11. -/
theorem arr11_red (k : 1 ∈ ks) (k2 : 2 ∈ ks) : letI := prA2 pa pb; letI := prA1 pa; Arr11 G (Hist G m .expressions ks) a b := by
  letI := prA2 pa pb; letI := prA1 pa
  exact ⟨fun P _ y hy => ⟨red_expressions (as := A1 a) (pa1 pa) (P.sec y hy).ty k⟩, fun P _ => ⟨red_expressions (as := Xs a b) (pa2 (cl_pred (pa1 pa)) pb) (sect P).ty k2⟩⟩
theorem sg11_red (k2 : 2 ∈ ks) [PrA (A2 a b)] [PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G (Hist G m .expressions ks) a b c d) : Sg11 W :=
  ⟨red_expressions (as := Ys a b c d) (pa2 (cl_pred Px.pa) (cl_pred Pc.pa)) (ty_sgF W) k2⟩
end In

/-! ## 2. The propositions with these premisses put in -/

/-- The propositions about R⃗ that have no letter for which ∗12·11 is asked. -/
structure FreeR (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A1 a)] [PrA (Xs a b)] [Cal G Ax (A2 a b)] : Prop where
  s1 : ∀ (R : Rl G a b) (α : Kls G (A1 a)) y (hy : G y = some b), Pr G Ax (ofR R α y ≡ᶠ α ≐ R.hat.sec y hy)
  s11 : ∀ (R : Rl G a b) y (hy : G y = some b), Pr G Ax (RrD R y (kIs (R.hat.sec y hy)))
  s12 : ∀ (R : Rl G a b) y, G y = some b → Pr G Ax (RefE R.hat y)
  s13 : ∀ (R : Rl G a b) y (hy : G y = some b), Pr G Ax (RrD R y (isK (R.hat.sec y hy)))
  s18 : ∀ (R : Rl G a b) x y, G x = some a → G y = some b → Pr G Ax (RrD R y (inAt a x) ≡ᶠ rat2 x y ∊R)
  s3 : ∀ (R S : Rl G a b) y (hy : G y = some b), Pr G Ax (SgY (sgW G Ax a b) (R ∩ᶜ S) y (isK (capY R.hat S.hat hy)))
  s32 : ∀ (R S : Rl G a b) y (hy : G y = some b), Pr G Ax (SgY (sgW G Ax a b) (R ∪ᶜ S) y (isK (cupY R.hat S.hat hy)))
  s34 : ∀ (R : Rl G a b) y (hy : G y = some b), Pr G Ax (SgY (sgW G Ax a b) (−ᶜR) y (isK (negY R.hat hy)))
  s4 : ∀ (R : Rl G a b) y, G y = some b → Pr G Ax (elim (EDs R y) ≡ᶠ .conj (.ex a (inRef R.hat y)) (uniq a (inRef R.hat y)))
  s41 : ∀ (R S : Rl G a b) y, G y = some b → Pr G Ax (elim (EDs S y) ⊃ᶠ (RefEq R.hat S.hat y ≡ᶠ elim (DD R y S y)))
  s42 : ∀ (R S : Rl G a b) y, G y = some b → Pr G Ax (RefEq R.hat S.hat y ⊃ᶠ (elim (EDs R y) ≡ᶠ elim (EDs S y)))
/-- Those about R⃖. -/
structure FreeL (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 b)] [PrA (Xs b a)] [Cal G Ax (A2 a b)] : Prop where
  s101 : ∀ (R : Rl G a b) (β : Kls G (A1 b)) x (hx : G x = some a), Pr G Ax (ofL R β x ≡ᶠ β ≐ R.cnv.sec x hx)
  s111 : ∀ (R : Rl G a b) x (hx : G x = some a), Pr G Ax (RlD R x (kIs (R.cnv.sec x hx)))
  s121 : ∀ (R : Rl G a b) x, G x = some a → Pr G Ax (RefE R.cnv x)
  s131 : ∀ (R : Rl G a b) x (hx : G x = some a), Pr G Ax (RlD R x (isK (R.cnv.sec x hx)))
  s181 : ∀ (R : Rl G a b) x y, G x = some a → G y = some b → Pr G Ax (RlD R x (inAt b y) ≡ᶠ rat2 x y ∊R)
  s31 : ∀ (R S : Rl G a b) x (hx : G x = some a), Pr G Ax (SgY (gsW G Ax a b) (R ∩ᶜ S) x (isK (capY R.cnv S.cnv hx)))
  s33 : ∀ (R S : Rl G a b) x (hx : G x = some a), Pr G Ax (SgY (gsW G Ax a b) (R ∪ᶜ S) x (isK (cupY R.cnv S.cnv hx)))
  s35 : ∀ (R : Rl G a b) x (hx : G x = some a), Pr G Ax (SgY (gsW G Ax a b) (−ᶜR) x (isK (negY R.cnv hx)))
/-- ·182 and ·19, which have both. -/
structure FreeB (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 a)] [PrA (A1 b)] : Prop where
  s182 : ∀ (R : Rl G a b) x y, G x = some a → G y = some b → Pr G Ax (RrD R y (inAt a x) ≡ᶠ RlD R x (inAt b y))
  s19 : ∀ (R S : Rl G a b) x y, G x = some a → G y = some b → Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ inRef S.hat y) ⋏ allN (A1 b) (inRef R.cnv x ⊃ᶠ inRef S.cnv x))
/-- The propositions whose route asks for ∗12·11 at a letter: those about R⃗ and sg, -/
structure LetR (G : RCtx) (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 a)] [PrA (Xs a b)] [Cal G Ax (A2 a b)] [Cal G Ax (A2 b a)] (R S : Rl G a b) (α : Kls G (A1 a)) (A : Rl G (cl (A1 a)) b) : Prop where
  s132 : ∀ y (hy : G y = some b), Pr G Ax ((ofR R α y ≡ᶠ RrD R y (kIs α)) ⋏ (RrD R y (kIs α) ≡ᶠ α ≐ R.hat.sec y hy))
  s14 : Pr G Ax (eqRef R.arr S.arr ≡ᶠ R ≐ S)
  s2 : Pr G Ax (isSg (sgW G Ax a b) A R ≡ᶠ eqRef A R.arr)
  s21 : Pr G Ax (SgD (sgW G Ax a b) R (visV (So a) (Xs a b) R.arr.f))
  s22 : Pr G Ax (SgE (sgW G Ax a b) R)
  s23 : Pr G Ax (SgD (sgW G Ax a b) R (isV (So a) (Xs a b) R.arr.f))
  s25 : Pr G Ax (isSg (sgW G Ax a b) A R ≡ᶠ SgD (sgW G Ax a b) R (visV (So a) (Xs a b) A.f))
  s241 : Pr G Ax (SgEq (gsW G Ax b a) R.cnv (sgW G Ax a b) R)
/-- those about R⃖ and gs, -/
structure LetL (G : RCtx) (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 b)] [PrA (Xs b a)] [Cal G Ax (A2 a b)] [Cal G Ax (A2 b a)] (R S : Rl G a b) (β : Kls G (A1 b)) (B : Rl G (cl (A1 b)) a) : Prop where
  s133 : ∀ x (hx : G x = some a), Pr G Ax ((ofL R β x ≡ᶠ RlD R x (kIs β)) ⋏ (RlD R x (kIs β) ≡ᶠ β ≐ R.cnv.sec x hx))
  s15 : Pr G Ax (eqRef R.arl S.arl ≡ᶠ R ≐ S)
  s201 : Pr G Ax (isSg (gsW G Ax a b) B R ≡ᶠ eqRef B R.arl)
  s211 : Pr G Ax (SgD (gsW G Ax a b) R (visV (So b) (Xs b a) R.arl.f))
  s221 : Pr G Ax (SgE (gsW G Ax a b) R)
  s231 : Pr G Ax (SgD (gsW G Ax a b) R (isV (So b) (Xs b a) R.arl.f))
  s251 : Pr G Ax (isSg (gsW G Ax a b) B R ≡ᶠ SgD (gsW G Ax a b) R (visV (So b) (Xs b a) B.f))
  s24 : Pr G Ax (SgEq (sgW G Ax b a) R.cnv (gsW G Ax a b) R)
/-- and ·16. -/
def LetB (G : RCtx) (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 a)] [PrA (A1 b)] (R S : Rl G a b) : Prop := Pr G Ax ((eqRef R.arr S.arr ≡ᶠ eqRef R.arl S.arl) ⋏ (eqRef R.arl S.arl ≡ᶠ R ≐ S))

section In
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b) {m : CompMode} {r : RedMode} {ks : List Nat}
theorem symm_order (hG : WFC G) (rich : Rich G) (pa : Predicative a) : HSymm G (Hist G .order r ks) a := fun hx hy => (strict_symm hG rich pa hx hy).mono fun _ h => .ax (h.imp hmat_order id)
include hG rich in
/-- **From comprehension by order, with no reducibility.** The propositions about R⃗, if y is of no higher order than x. The letters R, S, α, A of `LetR` stand for predicative functions. -/
theorem star32_orderR (e : order b ≤ order a) {f s g h : Nat} (hf : G f = some (cl (A2 a b))) (hs : G s = some (cl (A2 a b))) (hg : G g = some (cl (A1 a))) (hh : G h = some (cl (A2 (cl (A1 a)) b))) :
    letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pa; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb
    haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pa (r := r) (ks := ks)
    FreeR G (Hist G .order r ks) a b ∧ LetR G (Hist G .order r ks) (Kls.var (A2 a b) f hf) (Kls.var (A2 a b) s hs) (Kls.var (A1 a) g hg) (Kls.var (Xs a b) h hh) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI Px : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb
  letI Py : PrA (Ys a b a b) := prA2 (cl_pred Px.pa) (cl_pred (pa2 pa pb)); letI Pw : PrA (Ys a b b a) := prA2 (cl_pred Px.pa) (cl_pred (pa2 pb pa))
  haveI E0 := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI E1 := cal_2_order hG rich pb pa (r := r) (ks := ks)
  haveI Ea := cal_1_order hG rich pa (r := r) (ks := ks); haveI Ex := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred Px.pa) (cl_pred (pa2 pa pb)) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Px.pa) (cl_pred (pa2 pb pa)) (r := r) (ks := ks)
  haveI := (cnv11_order hG rich pa pb (r := r) (ks := ks)).toConv11; haveI := (cnv11_order hG rich pb pa (r := r) (ks := ks)).toConv11
  haveI := arr11_order hG rich pa pb (r := r) (ks := ks) e; haveI := (sg11_order hG rich pa pb (r := r) (ks := ks)).1; haveI := (sg11_order hG rich pb pa (r := r) (ks := ks)).2
  haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hf; haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hs; haveI := rdVar (Ax := Hist G .order r ks) Pa Ea hg; haveI := rdVar (Ax := Hist G .order r ks) Px Ex hh
  have sy : HSymm G (Hist G .order r ks) a := symm_order hG rich pa
  exact ⟨⟨fun R α y hy => p32_1 R α hy, fun R y hy => p32_11 R hy, fun R y hy => p32_12 R hy, fun R y hy => p32_13 R hy, fun R x y hx hy => p32_18 R hx hy, fun R S y hy => p32_3 R S hy, fun R S y hy => p32_32 R S hy, fun R y hy => p32_34 R hy,
      fun R y hy => p32_4 R hy sy fun hx hz => (subs_x_strict hG rich pa pb e R hy hx hz).mono fun _ h => .ax (h.imp hmat_order id), fun R S y hy => p32_41 R S hy sy, fun R S y hy => p32_42 R S hy⟩,
    ⟨fun y hy => p32_132 _ _ hy, p32_14 _ _, p32_2 _ _, p32_21 _, p32_22 _, p32_23 _, p32_25 _ _, p32_241 _⟩⟩
include hG rich in
/-- Those about R⃖, if x is of no higher order than y. -/
theorem star32_orderL (e : order a ≤ order b) {f s g h : Nat} (hf : G f = some (cl (A2 a b))) (hs : G s = some (cl (A2 a b))) (hg : G g = some (cl (A1 b))) (hh : G h = some (cl (A2 (cl (A1 b)) a))) :
    letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
    haveI := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI := cal_2_order hG rich pb pa (r := r) (ks := ks)
    FreeL G (Hist G .order r ks) a b ∧ LetL G (Hist G .order r ks) (Kls.var (A2 a b) f hf) (Kls.var (A2 a b) s hs) (Kls.var (A1 b) g hg) (Kls.var (Xs b a) h hh) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI Pz : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  letI Py : PrA (Ys b a b a) := prA2 (cl_pred Pz.pa) (cl_pred (pa2 pb pa)); letI Pw : PrA (Ys b a a b) := prA2 (cl_pred Pz.pa) (cl_pred (pa2 pa pb))
  haveI E0 := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI E1 := cal_2_order hG rich pb pa (r := r) (ks := ks)
  haveI Eb := cal_1_order hG rich pb (r := r) (ks := ks); haveI Ez := cal_2_order hG rich (cl_pred (pa1 pb)) pa (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred Pz.pa) (cl_pred (pa2 pb pa)) (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pz.pa) (cl_pred (pa2 pa pb)) (r := r) (ks := ks)
  haveI := (cnv11_order hG rich pa pb (r := r) (ks := ks)).toConv11
  haveI := arr11_order hG rich pb pa (r := r) (ks := ks) e; haveI := (sg11_order hG rich pa pb (r := r) (ks := ks)).2; haveI := (sg11_order hG rich pb pa (r := r) (ks := ks)).1
  haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hf; haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hs; haveI := rdVar (Ax := Hist G .order r ks) Pb Eb hg; haveI := rdVar (Ax := Hist G .order r ks) Pz Ez hh
  exact ⟨⟨fun R β x hx => p32_101 R β hx, fun R x hx => p32_111 R hx, fun R x hx => p32_121 R hx, fun R x hx => p32_131 R hx, fun R x y hx hy => p32_181 R hx hy, fun R S x hx => p32_31 R S hx, fun R S x hx => p32_33 R S hx, fun R x hx => p32_35 R hx⟩,
    ⟨fun x hx => p32_133 _ _ hx, p32_15 _ _, p32_201 _ _, p32_211 _, p32_221 _, p32_231 _, p32_251 _ _, p32_24 _⟩⟩
include hG rich in
/-- ·182 ·19, and ·16 for predicative R and S, if x and y are of the same order. -/
theorem star32_orderB (e : order a = order b) {f s : Nat} (hf : G f = some (cl (A2 a b))) (hs : G s = some (cl (A2 a b))) :
    letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pa; letI := prA1 pb
    FreeB G (Hist G .order r ks) a b ∧ LetB G (Hist G .order r ks) (Kls.var (A2 a b) f hf) (Kls.var (A2 a b) s hs) := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI Px : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI Pz : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  haveI E0 := cal_2_order hG rich pa pb (r := r) (ks := ks); haveI E1 := cal_2_order hG rich pb pa (r := r) (ks := ks)
  haveI Ea := cal_1_order hG rich pa (r := r) (ks := ks); haveI Ex := cal_2_order hG rich (cl_pred (pa1 pa)) pb (r := r) (ks := ks)
  haveI Eb := cal_1_order hG rich pb (r := r) (ks := ks); haveI Ez := cal_2_order hG rich (cl_pred (pa1 pb)) pa (r := r) (ks := ks)
  haveI := (cnv11_order hG rich pa pb (r := r) (ks := ks)).toConv11
  haveI := arr11_order hG rich pa pb (r := r) (ks := ks) (by omega); haveI := arr11_order hG rich pb pa (r := r) (ks := ks) (by omega)
  haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hf; haveI := rdVar (Ax := Hist G .order r ks) P0 E0 hs
  exact ⟨⟨fun R x y hx hy => p32_182 R hx hy, fun R S x y hx hy => p32_19 R S hx hy⟩, p32_16 _ _⟩
include hG rich in
/-- **From ∗12·1 and ∗12·11**: all 38, for any letters and any orders. -/
theorem star32_red (k : 1 ∈ ks) (k2 : 2 ∈ ks) (R S : Rl G a b) (α : Kls G (A1 a)) (β : Kls G (A1 b)) (A : Rl G (cl (A1 a)) b) (B : Rl G (cl (A1 b)) a) :
    letI := prA2 pa pb; letI := prA2 pb pa; letI := prA1 pa; letI := prA1 pb; letI : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
    haveI := cal_2 hG rich pa pb (c := m) k k2; haveI := cal_2 hG rich pb pa (c := m) k k2
    let H := Hist G m .expressions ks
    FreeR G H a b ∧ FreeL G H a b ∧ FreeB G H a b ∧ LetR G H R S α A ∧ LetL G H R S β B ∧ LetB G H R S := by
  letI P0 := prA2 pa pb; letI P1 := prA2 pb pa; letI Pa := prA1 pa; letI Pb := prA1 pb; letI Px : PrA (Xs a b) := prA2 (cl_pred (pa1 pa)) pb; letI Pz : PrA (Xs b a) := prA2 (cl_pred (pa1 pb)) pa
  letI Py : PrA (Ys a b a b) := prA2 (cl_pred Px.pa) (cl_pred (pa2 pa pb)); letI Pw : PrA (Ys a b b a) := prA2 (cl_pred Px.pa) (cl_pred (pa2 pb pa))
  letI Py' : PrA (Ys b a b a) := prA2 (cl_pred Pz.pa) (cl_pred (pa2 pb pa)); letI Pw' : PrA (Ys b a a b) := prA2 (cl_pred Pz.pa) (cl_pred (pa2 pa pb))
  haveI E0 := cal_2 hG rich pa pb (c := m) k k2; haveI E1 := cal_2 hG rich pb pa (c := m) k k2
  haveI Ea := cal_1 hG rich pa (c := m) k; haveI Ex := cal_2 hG rich (cl_pred (pa1 pa)) pb (c := m) k k2
  haveI Eb := cal_1 hG rich pb (c := m) k; haveI Ez := cal_2 hG rich (cl_pred (pa1 pb)) pa (c := m) k k2
  haveI := cal_2 hG rich (cl_pred Px.pa) (cl_pred (pa2 pa pb)) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Px.pa) (cl_pred (pa2 pb pa)) (c := m) k k2
  haveI := cal_2 hG rich (cl_pred Pz.pa) (cl_pred (pa2 pb pa)) (c := m) k k2; haveI := cal_2 hG rich (cl_pred Pz.pa) (cl_pred (pa2 pa pb)) (c := m) k k2
  haveI := (cnv11_red (G := G) (c := m) pa pb k2).toConv11; haveI := (cnv11_red (G := G) (c := m) pb pa k2).toConv11
  haveI := arr11_red (G := G) (m := m) pa pb k k2; haveI := arr11_red (G := G) (m := m) pb pa k k2
  haveI := sg11_red (m := m) k2 (sgW G (Hist G m .expressions ks) a b); haveI := sg11_red (m := m) k2 (gsW G (Hist G m .expressions ks) a b)
  haveI := sg11_red (m := m) k2 (sgW G (Hist G m .expressions ks) b a); haveI := sg11_red (m := m) k2 (gsW G (Hist G m .expressions ks) b a)
  haveI := rdc_2 hG rich pa pb (c := m) k k2 R; haveI := rdc_2 hG rich pa pb (c := m) k k2 S; haveI := rdc_1 hG rich pa (c := m) k α; haveI := rdc_1 hG rich pb (c := m) k β
  haveI := rdc_2 hG rich (cl_pred (pa1 pa)) pb (c := m) k k2 A; haveI := rdc_2 hG rich (cl_pred (pa1 pb)) pa (c := m) k k2 B
  have sy : HSymm G (Hist G m .expressions ks) a := expressions_symm hG rich pa k
  exact ⟨⟨fun R α y hy => p32_1 R α hy, fun R y hy => p32_11 R hy, fun R y hy => p32_12 R hy, fun R y hy => p32_13 R hy, fun R x y hx hy => p32_18 R hx hy, fun R S y hy => p32_3 R S hy, fun R S y hy => p32_32 R S hy, fun R y hy => p32_34 R hy,
      fun R y hy => p32_4 R hy sy ((subs2_red hG rich pa pb k R).1 _ hy), fun R S y hy => p32_41 R S hy sy, fun R S y hy => p32_42 R S hy⟩,
    ⟨fun R β x hx => p32_101 R β hx, fun R x hx => p32_111 R hx, fun R x hx => p32_121 R hx, fun R x hx => p32_131 R hx, fun R x y hx hy => p32_181 R hx hy, fun R S x hx => p32_31 R S hx, fun R S x hx => p32_33 R S hx, fun R x hx => p32_35 R hx⟩,
    ⟨fun R x y hx hy => p32_182 R hx hy, fun R S x y hx hy => p32_19 R S hx hy⟩,
    ⟨fun y hy => p32_132 _ _ hy, p32_14 _ _, p32_2 _ _, p32_21 _, p32_22 _, p32_23 _, p32_25 _ _, p32_241 _⟩,
    ⟨fun x hx => p32_133 _ _ hx, p32_15 _ _, p32_201 _ _, p32_211 _, p32_221 _, p32_231 _, p32_251 _ _, p32_24 _⟩, p32_16 _ _⟩
end In

/-! ## 3. Where ∗12·11 cannot be spared -/

section Need
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Conv11 G Ax a b] (R : Rl G a b)
/-- A function R with no φ!(x̂,ŷ) has "xRy" nowhere. -/
theorem no_phi_R : Pr G Ax (hasPhi R ⋎ allN (A2 a b) (∊R ≡ᶠ ∊(𝚲 : Rl G a b))) := by
  have k0 := no_phi (Ax := Ax) R R.cnv (𝚲 : Rl G a b).cnv fun M σ ρ rd => ⟨rd.red R, rd.red 𝚲, fun n l hl => iff_of_false (conv_null R rd n l hl) (conv_null 𝚲 rd (fun x y hx hy => rd.one.nul [x, y] ⟨hx, hy, trivial⟩) l hl)⟩
  have t := ty_cvP R; have t' := ty_cvP (𝚲 : Rl G a b)
  have k1 := k20_43 (Ax := Ax) R.cnv (𝚲 : Rl G a b).cnv
  have k2 : Pr G Ax (allN (A2 b a) (∊R.cnv ≡ᶠ ∊(𝚲 : Rl G a b).cnv) ≡ᶠ allN (A2 b a) (R.cv ≡ᶠ (𝚲 : Rl G a b).cv)) := lnE (fc (f31_11 R) (fc (f31_11 (𝚲 : Rl G a b)) f0)) (by oks) (by oks) (by tauto5)
  have k3 := conv_all (Ax := Ax) R (𝚲 : Rl G a b)
  have oP : OK G (hasPhi R ⋎ allN (A2 a b) (∊R ≡ᶠ ∊(𝚲 : Rl G a b))) := ⟨ok_hasPhi R, (pr_ok E0.cc k3).1.1⟩
  exact lin1 E0.cc k0 fun _ => lin1 E0.cc k1 fun _ => lin1 E0.cc k2 fun _ => lin1 E0.cc k3 fun _ => lin0 (by sig) (by prop)
/-- **∗32·14 with Λ̇ for S gives ∗12·11 at R back**, -/
theorem need_32_14 [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [K : Arr11 G Ax a b] (d : Pr G Ax (eqRef R.arr (𝚲 : Rl G a b).arr ≡ᶠ R ≐ 𝚲)) : RedAt G Ax (A2 a b) R.f := by
  have k : Pr G Ax (eqRef R.arr (𝚲 : Rl G a b).arr ≡ᶠ allN (A2 a b) (∊R ≡ᶠ ∊(𝚲 : Rl G a b))) := q14 R.hat (𝚲 : Rl G a b).hat
  exact red_of_phi R (lin1 E0.cc (no_phi_R R) fun _ => lin1 E0.cc k fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (phi_of_eq (Ax := Ax) R 𝚲) fun _ => lin0 (by sig) (by prop))
/-- and so do ·15 and ·16; -/
theorem need_32_15 [Pb : PrA (A1 b)] [Pz : PrA (Xs b a)] [Eb : Cal G Ax (A1 b)] [Ez : Cal G Ax (Xs b a)] [K : Arr11 G Ax b a] (d : Pr G Ax (eqRef R.arl (𝚲 : Rl G a b).arl ≡ᶠ R ≐ 𝚲)) : RedAt G Ax (A2 a b) R.f := by
  have k : Pr G Ax (eqRef R.arl (𝚲 : Rl G a b).arl ≡ᶠ allN (A2 b a) (R.cv ≡ᶠ (𝚲 : Rl G a b).cv)) := q14 R.cnv (𝚲 : Rl G a b).cnv
  exact red_of_phi R (lin1 E0.cc (no_phi_R R) fun _ => lin1 E0.cc k fun _ => lin1 E0.cc (conv_all (Ax := Ax) R (𝚲 : Rl G a b)) fun _ => lin1 E0.cc d fun _ => lin1 E0.cc (phi_of_eq (Ax := Ax) R 𝚲) fun _ => lin0 (by sig) (by prop))
end Need
section NeedSg
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d) (A : Rl G (cl (A1 a)) b) (R : Rl G c d)
  [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ec : Cal G Ax (A2 c d)] [w : Sg11 W] [Py : PrA (Ys a b c d)] [Ey : Cal G Ax (Ys a b c d)]
/-- **"A sg R" gives ∗12·11 at R back**, -/
theorem sg_needs : Pr G Ax (isSg W A R ⊃ᶠ hasPhi R) := by
  have k1 : Pr G Ax (isSg W A R ≡ᶠ B2 (So a) (Xs a b) (A2 c d) A.f R.f (SG W).f) := g21_3b (Lso (Ea := Ea)) A.ty R.ty (SG W).ty w.red
  have oP := ok_hasPhi R
  refine s_impT Ea.cc (s_iff1 Ea.cc k1) (B2_E (Lso (Ea := Ea)) A.ty R.ty (SG W).ty oP fun g h hg hh => ?_)
  have i := QTrace.exI (Ax := Ax) hh oP.2 (cl_pred Pc.pa)
  have e0 : rat h (allN (A2 c d) (.iff (lN (A2 c d) R.f) (cv (A2 c d)))) = Coex (A2 c d) R.f (lett (A2 c d) h) := by
    show rapply _ (allN _ _) = _
    rw [apply_allN]
    show allN _ (.iff (rapply _ (lN _ R.f)) (rapply _ (cv _))) = _
    rw [open_cv, open_lN]
  rw [e0] at i
  have i : Pr G Ax (.imp (Coex (A2 c d) R.f (lett (A2 c d) h)) (hasPhi R)) := i
  have l := q_lett (G := G) hh
  have j := lines_imp (Ax := Ax) Ec.rich Ec.cc Pc.pa f0 (p := .iff (lett (A2 c d) h) R.f) (q := .iff R.f (lett (A2 c d) h)) ⟨⟨l, R.ty⟩, R.ty, l⟩ ⟨⟨R.ty, l⟩, l, R.ty⟩ (by tauto5)
  have j : Pr G Ax (.imp (Coex (A2 c d) (lett (A2 c d) h) R.f) (Coex (A2 c d) R.f (lett (A2 c d) h))) := j
  have o1 := q_CoS (G := G) (B := rnil) (LS a b) Px.pa (q_lett hg) A.ty; have o2 := ok_at2 (G := G) (SG W).ty hg hh
  exact lin1 Ec.cc i fun _ => lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
/-- so does E! sgʻR, -/
theorem sgE_needs : Pr G Ax (SgE W R ⊃ᶠ hasPhi R) := by
  have hu := ty_sgV W R
  refine exE Ea.rich (cl_pred Px.pa) (ok_hasPhi R) (q_IsVS (LS a b) hu) fun g hg => ?_
  rw [open_IsVS (LS a b)]
  have i := IsCS_at (Lso (Ea := Ea)) hu (q_lett hg) hg
  rw [open_sgV] at i
  have i : Pr G Ax (.imp (IsCS (So a) (Xs a b) (sgV W R) (lett (Xs a b) g)) (.iff (isSg W (Kls.var (Xs a b) g hg) R) (CoS (So a) (Xs a b) (lett (Xs a b) g) (lett (Xs a b) g)))) := i
  exact lin1 Ea.cc i fun _ => lin1 Ea.cc (coS_refl (Lso (Ea := Ea)) (q_lett hg)) fun _ => lin1 Ea.cc (sg_needs W (Kls.var (Xs a b) g hg) R) fun _ => lin0 (by sig) (by prop)
/-- and with it whatever is said of sgʻR. -/
theorem sgD_needs {h : RF} (hh : TY G (rpush (cl (Xs a b)) rnil) h) : Pr G Ax (SgD W R h ⊃ᶠ hasPhi R) := s_impT Ea.cc (g14_21 (Lso (Ea := Ea)) (ty_sgV W R) hh) (sgE_needs W R)
/-- **∗32·2 (·201) with R⃗ for A**, R⃗ being the relation of the definition. -/
theorem need_32_2 [t : RdC Ax (sect (W.obj R))] (k : Pr G Ax (isSg W (sect (W.obj R)) R ≡ᶠ eqRef (sect (W.obj R)) (sect (W.obj R)))) : Pr G Ax (hasPhi R) := by
  have e : Pr G Ax (eqRef (sect (W.obj R)) (sect (W.obj R))) := eqS_refl (Lso (Ea := Ea)) (sect (W.obj R)).ty t.red
  exact lin1 Ea.cc k fun _ => lin1 Ea.cc e fun _ => lin1 Ea.cc (sg_needs W (sect (W.obj R)) R) fun _ => lin0 (by sig) (by prop)
/-- **∗32·24, ·241**: the second description. -/
theorem need_32_24 {c' d' : RTy} [Pc' : PrA (A2 c' d')] [Cal G Ax (A2 c' d')] (W' : Arr G Ax a b c' d') (R' : Rl G c' d') : Pr G Ax (SgEq W' R' W R ⊃ᶠ hasPhi R) := by
  have hu' := ty_sgV W' R'
  refine exE Ea.rich (cl_pred Px.pa) (ok_hasPhi R) (u := .conj (IsVS (So a) (Xs a b) (sgV W' R')) _) ⟨q_IsVS (LS a b) hu', ty_IotaEq1 (LS a b) (ty_sgV W R)⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (IsVS (So a) (Xs a b) (sgV W' R'))) (rat g (.ex _ _))) _)
  rw [open_IotaEq1 (LS a b)]
  have o := qrat_ok hg (q_IsVS (LS a b) hu')
  have k : Pr G Ax (IotaS (So a) (Xs a b) (sgV W R) (visV (So a) (Xs a b) (lett (Xs a b) g)) ⊃ᶠ hasPhi R) := sgD_needs W R (q_visV (LS a b) (q_lett hg))
  exact lin1 Ea.cc k fun _ => lin0 (by sig) (by prop)
end NeedSg
/-- **Thirteen of ∗32 have instances that need ∗12·11.** w is x̂ŷ y!(x,y), for a function name y of order 2 or more, of two individuals. Whatever the comprehension, and with ∗12·1 if it is
    wanted, none of these is derivable. In order: ∗32·14 ·15 ·16 with Λ̇ for S; ·2 ·201 with w⃗, w⃖ for A; ·21 ·211 and ·23 ·231 (whatever is said of sgʻw, gsʻw); ·22 ·221; ·24 ·241. -/
theorem star32_not_free (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} (l : ∀ i ∈ ks, i ≤ 1) {y n : Nat} (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    letI : PrA (A2 .ind .ind) := prA2 trivial trivial; letI : PrA (A1 .ind) := prA1 trivial; letI : PrA (Xs .ind .ind) := prA2 (cl_pred (pa1 (a := .ind) trivial)) trivial
    haveI := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)
    let w : Rl G .ind .ind := rlAt G hy
    let L : Rl G .ind .ind := 𝚲
    let N : RF → Prop := fun u => ¬ HTrace G (Hist G c r ks) u
    let sg := sgW G (Hist G .order r ks) .ind .ind
    let gs := gsW G (Hist G .order r ks) .ind .ind
    N (eqRef w.arr L.arr ≡ᶠ w ≐ L) ∧ N (eqRef w.arl L.arl ≡ᶠ w ≐ L) ∧ N ((eqRef w.arr L.arr ≡ᶠ eqRef w.arl L.arl) ⋏ (eqRef w.arl L.arl ≡ᶠ w ≐ L)) ∧
    N (isSg sg w.arr w ≡ᶠ eqRef w.arr w.arr) ∧ N (isSg gs w.arl w ≡ᶠ eqRef w.arl w.arl) ∧
    (∀ h, TY G (rpush (cl (Xs .ind .ind)) rnil) h → N (SgD sg w h) ∧ N (SgD gs w h)) ∧ N (SgE sg w) ∧ N (SgE gs w) ∧
    N (SgEq sg w.cnv gs w) ∧ N (SgEq gs w.cnv sg w) := by
  letI P0 : PrA (A2 .ind .ind) := prA2 trivial trivial; letI Pa : PrA (A1 .ind) := prA1 trivial; letI Px : PrA (Xs .ind .ind) := prA2 (cl_pred (pa1 (a := .ind) trivial)) trivial
  letI Py : PrA (Ys .ind .ind .ind .ind) := prA2 (cl_pred Px.pa) (cl_pred P0.pa)
  haveI E0 := cal_2_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)
  haveI := cal_1_order (a := .ind) hG rich trivial (r := r) (ks := ks); haveI := cal_2_order hG rich (cl_pred Pa.pa) (b := .ind) trivial (r := r) (ks := ks)
  haveI := cal_2_order hG rich (cl_pred Px.pa) (cl_pred P0.pa) (r := r) (ks := ks)
  haveI := (cnv11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)).toConv11
  haveI := arr11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks) (Nat.le_refl _)
  haveI := (sg11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)).1; haveI := (sg11_order (a := .ind) (b := .ind) hG rich trivial trivial (r := r) (ks := ks)).2
  intro w L N sg gs
  have up : ∀ {u}, HTrace G (Hist G c r ks) u → Pr G (Hist G .order r ks) u := fun d => qtrace_predicative.mpr <| d.mono fun w h => by
    rcases h with h | h
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (.inl (hmat_order h))
      | order => exact .ax (.inl h)
    · exact .ax (.inr h)
  have cc := hist_closed (G := G) hG .order r ks
  have no : ¬ RedAt G (Hist G .order r ks) (A2 .ind .ind) w.f := fun d => arity_survives (k := 1) hG rich l hy hn ((red_lett (A2 .ind .ind) y).mp d)
  have no' : ¬ Pr G (Hist G .order r ks) (hasPhi w) := fun d => no (red_of_phi w d)
  exact ⟨fun d => no (need_32_14 w (up d)), fun d => no (need_32_15 w (up d)), fun d => no (need_32_15 w (right_needs cc (up d))),
    fun d => no' (need_32_2 sg w (up d)), fun d => no' (need_32_2 gs w (up d)), fun h hh => ⟨fun d => no' (.mp (up d) (sgD_needs sg w hh)), fun d => no' (.mp (up d) (sgD_needs gs w hh))⟩,
    fun d => no' (.mp (up d) (sgE_needs sg w)), fun d => no' (.mp (up d) (sgE_needs gs w)), fun d => no' (.mp (up d) (need_32_24 gs w sg w.cnv)), fun d => no' (.mp (up d) (need_32_24 sg w gs w.cnv))⟩

/-! ## 4. Discharged by definition -/

section Discharged
variable [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 a)] [PrA (A1 b)] (R : Rl G a b) (α : Kls G (A1 a)) (y : Nat)
/-- ∗32·01 at ·1 and ∗32·02 at ·101: "αR⃗y" is α{α̂ŷ(α = x̂(xRy))}y by ∗21·08; -/
theorem dis32_1 (β : Kls G (A1 b)) (x : Nat) : ofR R α y = MemK (A1 a) b R.arr.f α.f y ∧ ofL R β x = MemK (A1 b) a R.arl.f β.f x := ⟨rfl, rfl⟩
omit [PrA (A2 b a)] [PrA (A1 b)] in
/-- ∗32·03 at ·2 and ∗32·04 at ·201; -/
theorem dis32_2 [PrA (Xs a b)] [Cal G Ax (A2 a b)] (A : Rl G (cl (A1 a)) b) : isSg (sgW G Ax a b) A R = MemK2 (So a) (Xs a b) (A2 a b) (SG (sgW G Ax a b)).f A.f R.f := rfl
omit [PrA (A1 a)] in
theorem dis32_201 [PrA (Xs b a)] [Cal G Ax (A2 a b)] (B : Rl G (cl (A1 b)) a) : isSg (gsW G Ax a b) B R = MemK2 (So b) (Xs b a) (A2 a b) (SG (gsW G Ax a b)).f B.f R.f := rfl
omit [PrA (A2 b a)] [PrA (A1 b)] in
omit [PrA (A2 a b)] in
/-- ∗30·01 with ∗20·072 and ∗14·02: the descriptions; -/
theorem dis32_11 (P : Rl G a b) (h : RF) : RefD P y h = .ex (cl (A1 a)) (.conj (IsVS id (A1 a) (refV P y)) h) ∧ RefE P y = .ex (cl (A1 a)) (IsVS id (A1 a) (refV P y)) := ⟨rfl, rfl⟩
omit [PrA (A2 b a)] [PrA (A1 b)] in
omit [PrA (A2 a b)] in
/-- ∗22·02 ·03 ·04 with R⃗ʻy and S⃗ʻy, each with the smallest scope; -/
theorem dis32_3 (P Q : Rl G a b) [PrA (Xs a b)] (hy : G y = some b) : (capY P Q hy).f = .conj (inRef P y) (inRef Q y) ∧ (cupY P Q hy).f = .disj (inRef P y) (inRef Q y) ∧ (negY P hy).f = .neg (inRef P y) := ⟨rfl, rfl, rfl⟩
omit [PrA (A2 b a)] [PrA (A1 b)] in
/-- the propositions of §5 of `Star32` are those of §2 to §4 at P = "xRy", and at P = "xRy as a function of y and x". -/
theorem dis32_P [PrA (A2 b a)] [PrA (A1 b)] : R.arr = sect R.hat ∧ R.arl = sect R.cnv ∧ R.hat.f = ∊R ∧ R.cnv.f = exch ∊R := ⟨rfl, rfl, rfl, rfl⟩
end Discharged
end M3

#print axioms M3.red_from
#print axioms M3.arr11_of
#print axioms M3.ident_K
#print axioms M3.sect_two
#print axioms M3.secL_two
#print axioms M3.ty_secL
#print axioms M3.secL_eq
#print axioms M3.ord_lift
#print axioms M3.ord_act
#print axioms M3.ord_apply
#print axioms M3.ord_secL
#print axioms M3.ord_iff
#print axioms M3.ord_ident
#print axioms M3.ord_rot
#print axioms M3.ord_So
#print axioms M3.ord_sectF
#print axioms M3.ord_in
#print axioms M3.ord_sgL
#print axioms M3.ty_sgL
#print axioms M3.sgL_two
#print axioms M3.sgL_eq
#print axioms M3.arr11_order
#print axioms M3.sg11_order
#print axioms M3.arr11_red
#print axioms M3.sg11_red
#print axioms M3.symm_order
#print axioms M3.star32_orderR
#print axioms M3.star32_orderL
#print axioms M3.star32_orderB
#print axioms M3.star32_red
#print axioms M3.no_phi_R
#print axioms M3.need_32_14
#print axioms M3.need_32_15
#print axioms M3.sg_needs
#print axioms M3.sgE_needs
#print axioms M3.sgD_needs
#print axioms M3.need_32_2
#print axioms M3.need_32_24
#print axioms M3.star32_not_free
#print axioms M3.dis32_1
#print axioms M3.dis32_2
#print axioms M3.dis32_201
#print axioms M3.dis32_11
#print axioms M3.dis32_3
#print axioms M3.dis32_P
