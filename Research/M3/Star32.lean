import Research.M3.Star32Kit
/-
∗32, referents and relata of a given term with respect to a given relation (pp. 255–259), in printed order from §5 on.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗32, without running Lean; nothing here is independently verified.

PM print demonstrations at ·14 ·19 ·24 ·3 ·41, "Similar proof" at ·15 ·241 and for ·31 to ·35, and references only at the other 26. What the print leaves
out is marked "uncited".

  `R.arr`   **∗32·01**: R⃗ = α̂ŷ{α = x̂(xRy)}       `R.arl`  **∗32·02**: R⃖ = β̂x̂{β = ŷ(xRy)}
  `sgW`     **∗32·03**: sg = ÂR̂(A = R⃗)          `gsW`    **∗32·04**: gs = ÂR̂(A = R⃖)
  `ofR R α y`   αR⃗y, by ∗21·08·081, F being a relation of classes to terms        `isSg W A R`   A sg R, or A gs R
  `RrD R y h`   [R⃗ʻy] . h(R⃗ʻy), by ∗30·01 and ∗20·072                             `SgD W R h`    [sgʻR] . h(sgʻR)
  `inRef P y`   x ∈ R⃗ʻy as a function of x, the scope being the smallest           `xDD a b u`    α(sgʻR)y as a function of α and y
  `SgY W R y h` [{sgʻR}ʻy] . h, by ∗30·01 again

R⃗ and R⃖ differ only in the function of two terms from which they are made: "xRy", and "xRy as a function of y and x". So `sect P` makes such a relation
of any function P, §2 to §4 are proved for any P, and §5 states each proposition for R⃗ (P = `R.hat`) or R⃖ (P = `R.cnv`). In the same way `SG W` is sg or gs.
There is no term "R⃗ʻy": only propositions with their scope. `ref_put` is ∗20·57 at R⃗ʻy, from the identity x̂(xRy) = R⃗ʻy or R⃗ʻy = x̂(xRy); `putK` is ∗21·57 at sgʻR.

Premisses, where a route asks for them: `Cal G Ax as` is what ∗22 to ∗25 rest on; `Arr11`, `Conv11`, `Sg11` are ∗12·1 and ∗12·11 at the functions that the
definitions put; `RdC Ax R` is ∗12·11 at the letter R.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Definitions -/

/-- "α = x̂{p(x,y)}" as a function of α and y, α being determined by the function that is its variable. -/
def sectF (a : RTy) (p : RF) : RF := Cl0 (A1 a) (rapply rotA p) (identT (cl (A1 a)) (bound 2) (bound 0))
/-- The arguments of R⃗: a class of terms of type a, and a term of type b. -/
abbrev Xs (a b : RTy) : Args := A2 (cl (A1 a)) b
/-- [α] . p(α,y), for such functions. -/
abbrev So (a : RTy) : RF → RF := S1 (A1 a)

section Sect
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)]
omit P0 in
theorem ty_sectF {B : RCtx} {p : RF} (h : TY G (pushN (A2 a b) B) p) : TY G (pushN (Xs a b) B) (sectF a p) :=
  q_Cl0 (as := A1 a) Pa.pa (q_rot h _) (q_ident (cl_pred Pa.pa) (.idx rfl) (.idx rfl))
omit P0 Pa in
theorem apply_sectF (s : Action) (p : RF) : rapply (undN 2 s) (sectF a p) = sectF a (rapply (undN 2 s) p) := by
  show rapply (under (under s)) (Cl0 _ _ _) = _
  rw [apply_Cl0]
  show Cl0 _ (rapply (under (under (under s))) _) _ = _
  rw [rot_under, r_ident]; rfl
/-- α̂ŷ[α = x̂{p(x,y)}], p being the function that determines P. -/
def sect (P : Rl G a b) : Rl G (cl (A1 a)) b := ⟨sectF a P.f, ty_sectF P.ty⟩
/-- x̂{p(x,y)}, y a name. -/
def Kls.sec (P : Rl G a b) (y : Nat) (hy : G y = some b) : Kls G (A1 a) := ⟨rat y P.f, qtyped_apply (open_maps hy) P.ty⟩
omit P0 Pa in
/-- At a class α given by ψ, and y a name: it is "α = x̂{p(x,y)}". -/
theorem sect_at (p ψ : RF) (y : Nat) : Cl0 (A1 a) ψ (rat y (sectF a p)) = EqS id (A1 a) ψ (rat y p) := by
  show Cl0 _ _ (rapply _ (Cl0 _ _ _)) = _
  rw [open_Cl0, r_ident]
  refine congrArg (fun w => Cl0 (A1 a) ψ (Cl0 (A1 a) w (identT (cl (A1 a)) (bound 1) (bound 0)))) ?_
  exact (rapply_then (e := ⟨free, fun | 0 => free y | 1 => bound 0 | i+2 => bound (i+2)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
    (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm
omit P0 Pa in
theorem open_So (g y : Nat) (p : RF) : rat2 g y (So a (sectF a p)) = EqS id (A1 a) (lett (A1 a) g) (rat y p) := by rw [open_S1, sect_at]

/-- **∗32·01**: R⃗ = α̂ŷ{α = x̂(xRy)}. -/
def Kls.arr (R : Rl G a b) : Rl G (cl (A1 a)) b := sect R.hat
end Sect
/-- **∗32·02**: R⃖ = β̂x̂{β = ŷ(xRy)}. -/
def Kls.arl [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 b)] (R : Rl G a b) : Rl G (cl (A1 b)) a := sect R.cnv

/-- What sg and gs do with a relation R: they make of it a function p of a term of type a and a term of type b. For sg this is "xRy", for gs it is "yRx". -/
structure Arr (G : RCtx) (Ax : RF → Prop) (a b c d : RTy) [PrA (A2 a b)] [PrA (A2 c d)] where
  /-- R being the loose variable -/
  p : RF
  ty : QTyped Predicative G (pushN (A2 a b) (rpush (cl (A2 c d)) rnil)) p
  obj : Rl G c d → Rl G a b
  op : ∀ {g : Nat} (hg : G g = some (cl (A2 c d))), rapply (undN 2 (openA (free g))) p = (obj (Kls.var (A2 c d) g hg)).f
  /-- ∗21·43, for gs with ∗11·2 -/
  iff : ∀ (R S : Rl G c d) [RdC Ax R] [RdC Ax S], QTrace Predicative G Ax (R ≐ S ≡ᶠ allN (A2 a b) ((obj R).f ≡ᶠ (obj S).f))
section Arr
variable [P0 : PrA (A2 a b)]
def wR [E0 : Cal G Ax (A2 a b)] : Arr G Ax a b a b where
  p := inC (A2 a b) (cv (A2 a b))
  ty := in_typed (as := A2 a b) P0.pa (cv_typed (A2 a b) _)
  obj R := R.hat
  op hg := by
    show rapply (undN (lenA (A2 a b)) (openA (free _))) _ = _
    rw [apply_inC, open_cv]; rfl
  iff R S := k20_43 R S
def wL [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] : Arr G Ax b a a b where
  p := exch (inC (A2 a b) (cv (A2 a b)))
  ty := qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ (in_typed (as := A2 a b) P0.pa (cv_typed (A2 a b) (rnil)))
  obj R := R.cnv
  op {g} hg := by
    show rapply (under (under (openA (free g)))) (exch _) = _
    rw [exch_under]
    have e : rapply (under (under (openA (free g)))) (inC (A2 a b) (cv (A2 a b))) = inC (A2 a b) (lett (A2 a b) g) := by
      show rapply (undN (lenA (A2 a b)) (openA (free g))) _ = _
      rw [apply_inC, open_cv]
    rw [e]; rfl
  iff R S := iff_syll E0.cc (k20_43 R S) (conv_all R S)
end Arr

/-- "A = α̂ŷ[α = x̂(xRy)]", A being determined by the function that is its variable, and R the next variable. -/
def sgF (a b : RTy) (p : RF) : RF := ClS (So a) (Xs a b) (sectF a p) (identT (cl (Xs a b)) (bound 2) (bound 0))
theorem q_more1 {e : RTy} {p : RF} (h : TY G (pushN (A2 a b) (rpush e rnil)) p) (B : RCtx) : TY G (pushN (A2 a b) (rpush e B)) p := by
  have k := qtyped_apply (s := ⟨free, bound⟩) (D := pushN (A2 a b) (rpush e B)) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | 2, e => exact .idx e | _+3, e => cases e⟩ h
  rwa [rapply_same p _ (fun _ => rfl) fun _ => rfl] at k
theorem q_more2 {e f : RTy} {p : RF} (h : TY G (pushN (A2 e f) rnil) p) (B : RCtx) : TY G (pushN (A2 e f) B) p := by
  have k := qtyped_apply (s := ⟨free, bound⟩) (D := pushN (A2 e f) B) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | _+2, e => cases e⟩ h
  rwa [rapply_same p _ (fun _ => rfl) fun _ => rfl] at k
/-- The arguments of sg: a relation of classes to terms, and a relation. -/
abbrev Ys (a b c d : RTy) : Args := A2 (cl (Xs a b)) (cl (A2 c d))
abbrev Sg (a b c d : RTy) : RF → RF := S2 (So a) (Xs a b) (A2 c d)
section Sg
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d)
theorem ty_sgF : TY G (pushN (Ys a b c d) rnil) (sgF a b W.p) :=
  q_ClS (law_S1 Pa.pa b) Px.pa (ty_sectF (q_more1 W.ty _)) (q_ident (cl_pred Px.pa) (.idx rfl) (.idx rfl))
/-- **∗32·03, ·04**: sg = ÂR̂(A = R⃗), gs = ÂR̂(A = R⃖). -/
def SG : Rl G (cl (Xs a b)) (cl (A2 c d)) := ⟨sgF a b W.p, ty_sgF W⟩
/-- "A sg R", by ∗21·08. -/
def isSg (A : Rl G (cl (A1 a)) b) (R : Rl G c d) : RF := MemK2 (So a) (Xs a b) (A2 c d) (SG W).f A.f R.f
end Sg

theorem by_iff (cc : Closed Predicative G Ax) {p q : RF} (h : Pr G Ax p) (k : Pr G Ax (.iff p q)) : Pr G Ax q := iff_mp' cc h (iff_comm' cc k)
theorem s_iff1 (cc : Closed Predicative G Ax) {p q : RF} (k : Pr G Ax (.iff p q)) : Pr G Ax (.imp p q) := lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- ∗12·1 at "xPy" as a function of x. -/
class Sec1 (Ax : RF → Prop) [PrA (A2 a b)] [PrA (A1 a)] (P : Rl G a b) : Prop where
  at_ : ∀ y (hy : G y = some b), RdC Ax (P.sec y hy)

/-! ## 2. αR⃗y and R⃗ʻy, for any function p of two terms -/

section One
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] (P Q R : Rl G a b) (α : Kls G (A1 a)) {y : Nat} (hy : G y = some b)
/-- "αR⃗y", by ∗21·08·081. -/
def isRef (P : Rl G a b) (α : Kls G (A1 a)) (y : Nat) : RF := MemK (A1 a) b (sect P).f α.f y
/-- "αR⃗y", α the loose variable. -/
def refV (P : Rl G a b) (y : Nat) : RF := memKV (A1 a) b (sect P).f y
omit P0 in
theorem ty_refV (hy : G y = some b) : TY G (rpush (cl (A1 a)) rnil) (refV P y) := ty_memKV (sect P).ty hy
omit Px in
omit P0 in
theorem open_refV (g y : Nat) : rat g (refV P y) = MemK (A1 a) b (sect P).f (lett (A1 a) g) y := (open_memKV _ g y).trans (open_memVV (sect P).ty g y)
/-- [R⃗ʻy] . h(R⃗ʻy), by **∗30·01** and ∗20·072. -/
def RefD (P : Rl G a b) (y : Nat) (h : RF) : RF := IotaS id (A1 a) (refV P y) h
/-- E! R⃗ʻy. -/
def RefE (P : Rl G a b) (y : Nat) : RF := ES id (A1 a) (refV P y)
variable [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)]
abbrev Lid (Ax : RF → Prop) [Pa : PrA (A1 a)] : Lawful G Ax id (A1 a) := lawful_id G Ax Pa.pa
omit P0 Ex in
theorem Lso : Lawful G Ax (So a) (Xs a b) := cong_S1 Ea.rich Ea.cc Pa.pa Px.pa.2.1
include hy
omit P0 in
/-- **∗21·3 . (∗32·01)**: αR⃗y .≡. α = x̂{p(x,y)}. -/
theorem q1 [d : RdC Ax (sect P)] : Pr G Ax (isRef P α y ≡ᶠ α ≐ P.sec y hy) := by
  have k := g21_3 (Ax := Ax) (sect P).ty d.red α.ty hy
  have e : Cl0 (A1 a) α.f (rat y (sect P).f) = (α ≐ P.sec y hy) := sect_at _ _ _
  rwa [e] at k
omit P0 in
/-- The same for every α. -/
theorem q1_all [d : RdC Ax (sect P)] : Pr G Ax (IsCS id (A1 a) (refV P y) (rat y P.f)) := by
  have t := q_isV (G := G) (law_id (A1 a)) (P.sec y hy).ty
  refine gen0 Ea.rich (cl_pred Pa.pa) (u := .iff (refV P y) (isV id (A1 a) (rat y P.f))) fun g hg => ?_
  show Pr G Ax (.iff (rat g (refV P y)) (rat g (isV id (A1 a) (rat y P.f))))
  rw [open_refV, open_isV (law_id _)]
  exact q1 P (Kls.var (A1 a) g hg) hy
variable [d : RdC Ax (sect P)] [s : Sec1 Ax P]
/-- x̂(xRy) = R⃗ʻy [∗30·3]. -/
theorem q11 : Pr G Ax (RefD P y (visV id (A1 a) (rat y P.f))) :=
  iff_mp' Ea.cc (q1_all P hy) (g30_3 (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red)
/-- E! R⃗ʻy [∗14·21]. -/
theorem q12 : Pr G Ax (RefE P y) := .mp (q11 P hy) (g14_21 (Lid Ax) (ty_refV P hy) (q_visV (law_id _) (P.sec y hy).ty))
/-- R⃗ʻy = x̂(xRy) [∗20·59]. -/
theorem q13 : Pr G Ax (RefD P y (isV id (A1 a) (rat y P.f))) := by_iff Ea.cc (q11 P hy) (g20_59 (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red)
/-- αR⃗y .≡_α. α = x̂(xRy), back from ∗32·13 by ∗20·59 and ∗30·3. -/
theorem q13_all : Pr G Ax (IsCS id (A1 a) (refV P y) (rat y P.f)) :=
  by_iff Ea.cc (iff_mp' Ea.cc (q13 P hy) (g20_59 (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red)) (g30_3 (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red)
/-- **∗20·57** at R⃗ʻy, from the identity ∗32·11 (∗32·13): h(R⃗ʻy) .≡. h{x̂(xRy)}. -/
theorem ref_put {h hL : RF} (hh : TY G (rpush (cl (A1 a)) rnil) h) (oL : OK G hL)
    (ext : ∀ g, G g = some (cl (A1 a)) → Pr G Ax (.imp (Coex (A1 a) (lett (A1 a) g) (rat y P.f)) (.iff (rat g h) hL))) : Pr G Ax (RefD P y h ≡ᶠ hL) :=
  .mp (by_iff Ea.cc (q11 P hy) (g30_3 (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red)) (iotaS_put (Lid Ax) (ty_refV P hy) (P.sec y hy).ty (s.at_ y hy).red hh oL ext)
/-- αR⃗y .≡. α = R⃗ʻy .≡. α = x̂(xRy) [∗32·1·13 . ∗20·57]. -/
theorem q132 [r : RdC Ax α] : Pr G Ax ((isRef P α y ≡ᶠ RefD P y (visV id (A1 a) α.f)) ⋏ (RefD P y (visV id (A1 a) α.f) ≡ᶠ α ≐ P.sec y hy)) := by
  have k1 := q1 (Ax := Ax) P α hy
  have k2 : Pr G Ax (RefD P y (visV id (A1 a) α.f) ≡ᶠ α ≐ P.sec y hy) := ref_put P hy (q_visV (law_id _) α.ty) (okE _ _) fun g hg => by
    rw [open_visV (law_id _)]; exact eqS_2 (Lid Ax) (q_lett hg) (P.sec y hy).ty α.ty r.red
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin0 (by sig) (by prop)
end One

/-! ### "x ∈ (ια)(fα)" -/

section In
variable [Pa : PrA (A1 a)] {u w ψ q : RF}
/-- x ∈ α, x a name and α the loose variable. -/
abbrev inAt (a : RTy) (x : Nat) : RF := rat x (inC (A1 a) (cv (A1 a)))
/-- x ∈ (ια)(fα) as a function of x, the scope being the smallest. -/
def xIn (a : RTy) (u : RF) : RF := .ex (cl (A1 a)) (.conj (IsVS id (A1 a) u) (exch (inC (A1 a) (cv (A1 a)))))
theorem ty_inAt {x : Nat} (hx : G x = some a) : TY G (rpush (cl (A1 a)) rnil) (inAt a x) := qtyped_apply (open_maps hx) (in_typed (as := A1 a) Pa.pa (cv_typed (A1 a) rnil))
omit Pa in
theorem open_inAt (g x : Nat) : rat g (inAt a x) = rat x (inC (A1 a) (lett (A1 a) g)) := by
  show rat g (rat x _) = _
  rw [open_swap]
  show rat x (rapply (undN (lenA (A1 a)) (openA (free g))) (inC (A1 a) (cv (A1 a)))) = _
  rw [apply_inC, open_cv]
theorem ty_xIn (hu : TY G (rpush (cl (A1 a)) rnil) u) : TY G (pushN (A1 a) rnil) (xIn a u) :=
  ⟨cl_pred Pa.pa, q_more (q_IsVS (law_id _) hu) _, q_swap (in_typed (as := A1 a) Pa.pa (cv_typed (A1 a) rnil))⟩
theorem open_xIn (hu : TY G (rpush (cl (A1 a)) rnil) u) (x : Nat) : rat x (xIn a u) = IotaS id (A1 a) u (inAt a x) := by
  have t := q_IsVS (G := G) (law_id (A1 a)) hu
  show RF.ex _ (.conj (rapply (under (openA (free x))) (IsVS id (A1 a) u)) (rapply (under (openA (free x))) (exch _))) = _
  rw [q_fix (fun _ => rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) t]
  refine congrArg (fun w => RF.ex (cl (A1 a)) (.conj (IsVS id (A1 a) u) w)) ?_
  exact (rapply_then (e := ⟨free, fun | 0 => free x | 1 => bound 0 | i+2 => bound (i+1)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
    (congrArg (fun s => rapply s _) (by
      show Action.mk _ _ = Action.mk _ _
      congr 1; funext i; match i with | 0 => rfl | 1 => rfl | _+2 => rfl))
end In

section In
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)] {u w ψ : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (q : Kls G (A1 a)) [d : RdC Ax q] (k : Pr G Ax (IsCS id (A1 a) u q.f))
include hu k
/-- **∗20·57** at "x ∈ …": x ∈ (ια)(fα) .≡. x ∈ β, if (ια)(fα) is β. -/
theorem put_x {x : Nat} (hx : G x = some a) : Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊q) :=
  .mp k (iotaS_put (Lid Ax) hu q.ty d.red (ty_inAt hx) (qrat_ok hx (tyM q)) fun g hg => by
    rw [open_inAt]
    have rg := rdVar (Ax := Ax) Pa Ea hg
    have i := QTrace.inst (Ax := Ax) hx (u := ∊(Kls.var (A1 a) g hg) ≡ᶠ ∊q) (by oks) Pa.pa.1
    have i : Pr G Ax (allN (A1 a) (∊(Kls.var (A1 a) g hg) ≡ᶠ ∊q) ⊃ᶠ (rat x ∊(Kls.var (A1 a) g hg) ≡ᶠ rat x ∊q)) := i
    have e : Pr G Ax (Coex (A1 a) (lett (A1 a) g) q.f ≡ᶠ Kls.var (A1 a) g hg ≐ q) := k20_15 (Kls.var (A1 a) g hg) q
    show Pr G Ax (.imp (Coex (A1 a) (lett (A1 a) g) q.f) (rat x ∊(Kls.var (A1 a) g hg) ≡ᶠ rat x ∊q))
    exact lin1 Ea.cc e fun _ => lin1 Ea.cc (k20_43 (Ax := Ax) (Kls.var (A1 a) g hg) q) fun _ => lin1 Ea.cc i fun _ => lin0 (by sig) (by prop))
theorem put_xall : TY G (pushN (A1 a) rnil) (xIn a u ≡ᶠ ∊q) ∧ Pr G Ax (allN (A1 a) (xIn a u ≡ᶠ ∊q)) := by
  have t := ty_xIn hu; have t' := tyM q
  have t2 : TY G (rpush a rnil) (xIn a u ≡ᶠ ∊q) := ⟨⟨t, t'⟩, t', t⟩
  refine ⟨t2, gen0 Ea.rich Pa.pa.1 (u := xIn a u ≡ᶠ ∊q) fun x hx => ?_⟩
  show Pr G Ax (rat x (xIn a u) ≡ᶠ rat x ∊q)
  rw [open_xIn hu]
  exact put_x hu q k hx
/-- **∗20·33** with (ια)(fα) for its α, by ∗20·57: (ια)(fα) = x̂(ψx) .≡: x ∈ (ια)(fα) .≡ₓ. ψx. -/
theorem put_33 (hψ : TY G (pushN (A1 a) rnil) ψ) : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) ψ) ≡ᶠ allN (A1 a) (xIn a u ≡ᶠ ψ)) := by
  have k1 := putS_eq (Lid Ax) hu q.ty d.red k hψ
  have k2 : Pr G Ax (EqS id (A1 a) q.f ψ ≡ᶠ allN (A1 a) (∊q ≡ᶠ ψ)) := p20_33 (Ax := Ax) Ea.rich Ea.cc Pa.pa q.ty hψ (k20_3 q) d.red (leib_subs Ea.rich Ea.cc Pa.pa q.ty Ea.mm)
  have t := ty_xIn hu; have t' := tyM q
  have k3 : Pr G Ax (allN (A1 a) (∊q ≡ᶠ ψ) ≡ᶠ allN (A1 a) (xIn a u ≡ᶠ ψ)) := lnE (fc (put_xall hu q k) f0) (by oks) (by oks) (by tauto5)
  exact iff_syll Ea.cc k1 (iff_syll Ea.cc k2 k3)
end In

section One
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (P Q R : Rl G a b) {y : Nat} (hy : G y = some b)
/-- "x ∈ R⃗ʻy" as a function of x. -/
abbrev inRef (P : Rl G a b) (y : Nat) : RF := xIn a (refV P y)
omit Ea Ex in
include hy in
omit P0 in
theorem ty_inRef : TY G (pushN (A1 a) rnil) (inRef P y) := ty_xIn (ty_refV P hy)
include hy
/-- x ∈ R⃗ʻy .≡. xRy [∗32·13 . ∗20·33], for every x. -/
theorem q18 [d : RdC Ax (sect P)] [s : Sec1 Ax P] : TY G (pushN (A1 a) rnil) (inRef P y ≡ᶠ rat y P.f) ∧ Pr G Ax (allN (A1 a) (inRef P y ≡ᶠ rat y P.f)) := by
  haveI := s.at_ y hy
  have t := ty_inRef P hy; have t' := (P.sec y hy).ty
  refine ⟨⟨⟨t, t'⟩, t', t⟩, ?_⟩
  have k := put_33 (ty_refV P hy) (P.sec y hy) (q13_all (Ax := Ax) P hy) (P.sec y hy).ty -- ∗20·33, by ∗20·57
  exact by_iff Ea.cc (q13 P hy) k -- ∗32·13
theorem q18_at [d : RdC Ax (sect P)] [s : Sec1 Ax P] {x : Nat} (hx : G x = some a) : Pr G Ax (RefD P y (inAt a x) ≡ᶠ rat2 x y P.f) := by
  have k := q18 (Ax := Ax) P hy
  have i := QTrace.inst (Ax := Ax) hx (u := inRef P y ≡ᶠ rat y P.f) k.1 Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (inRef P y ≡ᶠ rat y P.f) ⊃ᶠ (rat x (inRef P y) ≡ᶠ rat x (rat y P.f))) := i
  rw [open_xIn (ty_refV P hy), open_swap] at i
  exact .mp k.2 i
omit Ex Px in
/-- What holds of every x and y holds of every x. -/
theorem at_y {p : RF} (h : TY G (pushN (A2 a b) rnil) p) : TY G (pushN (A1 a) rnil) (rat y p) ∧ Pr G Ax (allN (A2 a b) p ⊃ᶠ allN (A1 a) (rat y p)) := by
  have t : TY G (rpush a rnil) (rat y p) := qtyped_apply (open_maps hy) h
  exact ⟨t, genC Ea.rich P0.pa.1 ⟨P0.pa.1, P0.pa.2.1, h⟩ t fun x hx => by show Pr G Ax (.imp _ (rat x (rat y p))); rw [open_swap]; exact at_two (Ax := Ax) Ea.cc P0.pa.1 P0.pa.2.1 h hx hy⟩
omit Px Ex in
theorem at_yf {p : RF} (h : TY G (pushN (A2 a b) rnil) p ∧ Pr G Ax (allN (A2 a b) p)) : TY G (pushN (A1 a) rnil) (rat y p) ∧ Pr G Ax (allN (A1 a) (rat y p)) :=
  ⟨(at_y (Ax := Ax) hy h.1).1, .mp h.2 (at_y hy h.1).2⟩
/-- xRy .⊃ₓ. xSy :⊃: R⃗ʻy ⊂ S⃗ʻy, p. 258: ∗32·18 under the quantifier. -/
theorem q19 [RdC Ax (sect P)] [Sec1 Ax P] [RdC Ax (sect Q)] [Sec1 Ax Q] : Pr G Ax (allN (A1 a) (rat y P.f ⊃ᶠ rat y Q.f) ⊃ᶠ allN (A1 a) (inRef P y ⊃ᶠ inRef Q y)) :=
  lnI (fc (q18 P hy) (fc (q18 Q hy) f0)) (p := rat y P.f ⊃ᶠ rat y Q.f) (q := inRef P y ⊃ᶠ inRef Q y) ⟨(P.sec y hy).ty, (Q.sec y hy).ty⟩ ⟨ty_inRef P hy, ty_inRef Q hy⟩ (by tauto5)
end One

/-! ### R⃗ = S⃗ -/
section Eq
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (P Q : Rl G a b)
/-- "R⃗ = S⃗", by ∗21·08. -/
def eqRef (K L : Rl G (cl (A1 a)) b) : RF := EqS (So a) (Xs a b) K.f L.f
omit P0 in
theorem ok_eqRef (K L : Rl G (cl (A1 a)) b) : OK G (eqRef K L) := q_EqS (B := rnil) (law_S1 Pa.pa b) Px.pa K.ty L.ty
omit Px in
omit P0 in
theorem ty_So : TY G (pushN (Xs a b) rnil) (So a (sect P).f) := (law_S1 (as := A1 a) Pa.pa b).ty (sect P).ty
/-- x̂(xRy) = x̂(xSy), as a function of y. -/
def eqSec (P Q : Rl G a b) : RF := EqS id (A1 a) (exch P.f) (exch Q.f)
/-- α = x̂(xRy) .≡. α = x̂(xSy), y the first variable. -/
def coSec (P Q : Rl G a b) : RF := exch (So a (sect P).f ≡ᶠ So a (sect Q).f)
omit P0 Pa Px Ea Ex in
theorem exch_at (p : RF) (y : Nat) : rapply (undN (lenA (A1 a)) (openA (free y))) (exch p) = rat y p := by
  show rapply (under (openA (free y))) (exch p) = _
  exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
omit P0 Pa Px Ea Ex in
theorem open_eqSec (y : Nat) : rat y (eqSec P Q) = EqS id (A1 a) (rat y P.f) (rat y Q.f) := by
  show rapply _ (EqS _ _ _ _) = _
  rw [apply_EqS (law_id _), exch_at, exch_at]
omit Px Ea Ex in
omit P0 in
theorem ty_eqSec : TY G (rpush b rnil) (eqSec P Q) := q_EqS (law_id _) Pa.pa (cs := A1 a) (B := rpush b rnil) (q_swap P.ty) (q_swap Q.ty)
/-- **∗32·14** and ·15, p. 257, line by line, up to the last. -/
theorem q14 [RdC Ax (sect P)] [RdC Ax (sect Q)] [s : Sec1 Ax P] [s' : Sec1 Ax Q] : Pr G Ax (eqRef (sect P) (sect Q) ≡ᶠ allN (A2 a b) (P.f ≡ᶠ Q.f)) := by
  have rich := Ea.rich; have cc := Ea.cc
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1; have pc := cl_pred Pa.pa
  have L := Lso (G := G) (Ax := Ax) (a := a) (b := b)
  have m1 := ty_memVV (as := A1 a) (b := b) (sect P).ty; have m2 := ty_memVV (as := A1 a) (b := b) (sect Q).ty
  have t1 := ty_So P; have t2 := ty_So Q
  have p1 := P.ty; have p2 := Q.ty
  have f1 := f21_3 (Ax := Ax) (sect P).ty (RdC.red (Ax := Ax)); have f2 := f21_3 (Ax := Ax) (sect Q).ty (RdC.red (Ax := Ax))
  have tc : TY G (rpush b (rpush (cl (A1 a)) rnil)) (So a (sect P).f ≡ᶠ So a (sect Q).f) := ⟨⟨t1, t2⟩, t2, t1⟩
  have tpq : TY G (rpush b (rpush a rnil)) (P.f ≡ᶠ Q.f) := ⟨⟨p1, p2⟩, p2, p1⟩
  have l1 : Pr G Ax (eqRef (sect P) (sect Q) ≡ᶠ allN (Xs a b) (memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f)) := by -- ∗21·43
    have k1 := eqS_co L (sect P).ty (sect Q).ty (RdC.red (Ax := Ax))
    have k2 : Pr G Ax (allN (Xs a b) (So a (sect P).f ≡ᶠ So a (sect Q).f) ≡ᶠ allN (Xs a b) (memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f)) := lnE (fc f1 (fc f2 f0)) (by oks) (by oks) (by tauto5)
    exact iff_syll cc k1 k2
  have l2 : Pr G Ax (allN (Xs a b) (memVV (A1 a) b (sect P).f ≡ᶠ memVV (A1 a) b (sect Q).f) ≡ᶠ allN (Xs a b) (So a (sect P).f ≡ᶠ So a (sect Q).f)) := lnE (fc f1 (fc f2 f0)) (by oks) (by oks) (by tauto5) -- ∗32·1
  have l3 : Pr G Ax (allN (Xs a b) (So a (sect P).f ≡ᶠ So a (sect Q).f) ≡ᶠ .all b (.all (cl (A1 a)) (coSec P Q))) := c11_2 (P0 := Px) (E0 := Ex) (p := So a (sect P).f ≡ᶠ So a (sect Q).f) tc -- ∗11·2
  have l4 : Pr G Ax (.all b (.all (cl (A1 a)) (coSec P Q)) ≡ᶠ .all b (eqSec P Q)) := all_iff rich cc pb (u := .all (cl (A1 a)) (coSec P Q)) (w := eqSec P Q) ⟨pc, q_swap tc⟩ (ty_eqSec P Q) fun y hy => by -- ∗20·25
    haveI := s.at_ y hy; haveI := s'.at_ y hy
    rw [open_eqSec]
    have t := q_isV (G := G) (law_id (A1 a)) (P.sec y hy).ty; have t' := q_isV (G := G) (law_id (A1 a)) (Q.sec y hy).ty
    have k := p20_25 (Ax := Ax) rich cc Pa.pa (P.sec y hy).ty (Q.sec y hy).ty (RdC.red (Ax := Ax)) (RdC.red (Ax := Ax)) fun _ hp => leib_subs rich cc Pa.pa hp Ea.mm
    rw [cel_eqC, cel_eqC] at k
    refine iff_syll cc ?_ k
    have tS : TY G (rpush (cl (A1 a)) rnil) (rapply (under (openA (free y))) (coSec P Q)) := q_at (q_swap tc) hy
    refine all_iff rich cc pc (u := rapply (under (openA (free y))) (coSec P Q)) (w := .iff (isV id (A1 a) (rat y P.f)) (isV id (A1 a) (rat y Q.f))) tS ⟨⟨t, t'⟩, t', t⟩ fun g hg => ?_
    have e : rat g (rapply (under (openA (free y))) (coSec P Q)) = rat g (.iff (isV id (A1 a) (rat y P.f)) (isV id (A1 a) (rat y Q.f))) := by
      unfold coSec
      rw [← open_exch]
      show RF.iff (rat2 g y (So a (sectF a P.f))) (rat2 g y (So a (sectF a Q.f))) = .iff (rat g (isV id (A1 a) (rat y P.f))) (rat g (isV id (A1 a) (rat y Q.f)))
      rw [open_So, open_So, open_isV (law_id _), open_isV (law_id _)]
    have o := qrat_ok hg tS
    rw [← e]
    exact lin0 ⟨⟨o, o⟩, o, o⟩ (by prop)
  have l5 : Pr G Ax (.all b (eqSec P Q) ≡ᶠ .all b (.all a (exch (P.f ≡ᶠ Q.f)))) := all_iff rich cc pb (u := eqSec P Q) (w := .all a (exch (P.f ≡ᶠ Q.f))) (ty_eqSec P Q) ⟨pa, q_swap tpq⟩ fun y hy => by -- ∗20·15
    haveI := s.at_ y hy
    rw [open_eqSec]
    have k : Pr G Ax (allN (A1 a) (rat y P.f ≡ᶠ rat y Q.f) ≡ᶠ P.sec y hy ≐ Q.sec y hy) := k20_15 (P.sec y hy) (Q.sec y hy)
    have e : rapply (under (openA (free y))) (exch (P.f ≡ᶠ Q.f)) = (rat y P.f ≡ᶠ rat y Q.f) := exch_at (a := a) (P.f ≡ᶠ Q.f) y
    show Pr G Ax (.iff _ (.all a (rapply (under (openA (free y))) (exch (P.f ≡ᶠ Q.f)))))
    rw [e]
    exact iff_comm' cc k
  have l6 : Pr G Ax (.all b (.all a (exch (P.f ≡ᶠ Q.f))) ≡ᶠ allN (A2 a b) (P.f ≡ᶠ Q.f)) := by -- ∗11·2
    have k1 := cite11_07 (Ax := Ax) rich cc pa pb tpq
    have k2 := cite11_07 (Ax := Ax) rich cc pb pa (q_swap tpq)
    rw [exch2] at k2
    exact iff_intro cc k2 k1
  exact iff_syll cc l1 (iff_syll cc l2 (iff_syll cc l3 (iff_syll cc l4 (iff_syll cc l5 l6))))
end Eq

/-! ## 3. sg and gs -/

/-- ∗12·11 where ∗32·03 ·04 put a function: at "A = R⃗", as a function of A and R. -/
class Sg11 [PrA (A2 a b)] [PrA (A2 c d)] (W : Arr G Ax a b c d) : Prop where
  red : RedAt G Ax (Ys a b c d) (sgF a b W.p)

section Ext
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] (P Q : Rl G a b)
omit Px in
/-- xPy .≡ₓ,ᵧ. xQy :⊃: α = x̂(xPy) .≡_{α,y}. α = x̂(xQy). No axiom of reducibility is used. -/
theorem sect_ext : Pr G Ax (.imp (allN (A2 a b) (P.f ≡ᶠ Q.f)) (CoS (So a) (Xs a b) (sect P).f (sect Q).f)) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1; have pc := cl_pred Pa.pa
  have p1 := P.ty; have p2 := Q.ty
  have t1 := ty_So P; have t2 := ty_So Q
  have t : TY G (rpush b (rpush a rnil)) (P.f ≡ᶠ Q.f) := ⟨⟨p1, p2⟩, p2, p1⟩
  refine genC2 Ea.rich pc pb (u := .iff (So a (sect P).f) (So a (sect Q).f)) ⟨⟨t1, t2⟩, t2, t1⟩ ⟨pa, pb, t⟩ fun g y hg hy => ?_
  show Pr G Ax (.imp _ (.iff (rat2 g y (So a (sectF a P.f))) (rat2 g y (So a (sectF a Q.f)))))
  rw [open_So, open_So]
  have k1 := (at_y (Ax := Ax) hy (p := P.f ≡ᶠ Q.f) t).2
  have k2 := eqS_2 (Lid Ax) (P.sec y hy).ty (Q.sec y hy).ty (q_lett hg) (red_predicative (Ax := Ax) Pa.pa Ea.rich Ea.cc hg)
  exact s_impT Ea.cc k1 k2
end Ext

section SgP
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d) (A : Rl G (cl (A1 a)) b) (R S : Rl G c d)
abbrev LS (a b : RTy) [Pa : PrA (A1 a)] : Law (So a) (Xs a b) := law_S1 Pa.pa b
/-- "A sg R", A the loose variable. -/
def sgV (W : Arr G Ax a b c d) (R : Rl G c d) : RF := MemK2 (So a) (Xs a b) (A2 c d) (SG W).f (cv (Xs a b)) (lN (A2 c d) R.f)
theorem ty_sgV : TY G (rpush (cl (Xs a b)) rnil) (sgV W R) :=
  q_ClS (law_S2 (LS a b) Px.pa Pc.pa) (pa2 (cl_pred Px.pa) (cl_pred Pc.pa)) (q_more2 (SG W).ty _)
    (q_ClS (LS a b) Px.pa (q_lN (cv_typed _ _) _) (q_Cl0 Pc.pa (q_lN (q_lN (q_lN R.ty _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
theorem open_sgV (g : Nat) : rat g (sgV W R) = MemK2 (So a) (Xs a b) (A2 c d) (SG W).f (lett (Xs a b) g) R.f := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S2 (LS a b) Px.pa Pc.pa), lN_fix (SG W).ty _ (fun _ => rfl), apply_ClS (LS a b), apply_lN, open_cv, apply_Cl0, apply_lN, apply_lN, open_lN]
  rfl
omit Px in
/-- "A = R⃗", A a name and R the loose variable. -/
theorem open_sgF (g : Nat) : rapply (under (openA (free g))) (sgF a b W.p) = ClS (So a) (Xs a b) (sectF a W.p) (identT (cl (Xs a b)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (LS a b)]
  have e : rapply (undN (lenA (Xs a b)) (under (openA (free g)))) (sectF a W.p) = sectF a W.p := by
    show rapply (undN 2 _) _ = _
    rw [apply_sectF]
    exact congrArg (sectF a) (q_fix (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _+3, e => cases e) W.ty)
  rw [e, r_ident]; rfl
omit Px in
theorem open_sgF2 {h : Nat} (hh : G h = some (cl (A2 c d))) (g : Nat) :
    rat h (ClS (So a) (Xs a b) (sectF a W.p) (identT (cl (Xs a b)) (free g) (bound 0))) = ClS (So a) (Xs a b) (sect (W.obj (Kls.var (A2 c d) h hh))).f (identT (cl (Xs a b)) (free g) (bound 0)) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (LS a b)]
  have e : rapply (undN (lenA (Xs a b)) (openA (free h))) (sectF a W.p) = (sect (W.obj (Kls.var (A2 c d) h hh))).f := by
    show rapply (undN 2 _) _ = _
    rw [apply_sectF, W.op hh]; rfl
  rw [e, r_ident]; rfl
theorem ok_isSg : OK G (isSg W A R) := ok_MemK2 (LS a b) A.ty R.ty (SG W).ty
variable [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ec : Cal G Ax (A2 c d)]
/-- [R] . A = R⃗ .≡. A = R⃗ with R in its place, A a name: ∗12·11 at R. -/
theorem sg_scope [r : RdC Ax R] {g : Nat} (hg : G g = some (cl (Xs a b))) :
    Pr G Ax (.iff (Cl0 (A2 c d) R.f (rapply (under (openA (free g))) (sgF a b W.p))) (ClS (So a) (Xs a b) (sect (W.obj R)).f (identT (cl (Xs a b)) (free g) (bound 0)))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have ts : TY G (rpush (cl (Xs a b)) rnil) (identT (cl (Xs a b)) (free g) (bound 0)) := q_ident (cl_pred Px.pa) (.var hg) (.idx rfl)
  have oc : ∀ P : Rl G a b, OK G (ClS (So a) (Xs a b) (sect P).f (identT (cl (Xs a b)) (free g) (bound 0))) := fun P => q_ClS (B := rnil) (LS a b) Px.pa (sect P).ty ts
  refine qtrace_predicative.mpr (lines3 (Ax := Ax) rich cc Pc.pa R.ty (q_at (ty_sgF W) hg) (oc _) (fun h hh => ?_) r.red).five
  rw [open_sgF, open_sgF2 W hh]
  have rh := rdVar (Ax := Ax) Pc Ec hh
  have k1 : Pr G Ax (Coex (A2 c d) (lett (A2 c d) h) R.f ≡ᶠ Kls.var (A2 c d) h hh ≐ R) := k20_15 (Kls.var (A2 c d) h hh) R
  exact s_impT cc (s_iff1 cc k1) (s_impT cc (s_iff1 cc (W.iff (Kls.var (A2 c d) h hh) R)) (s_impT cc (sect_ext (W.obj (Kls.var (A2 c d) h hh)) (W.obj R)) (extS (Lso (Ea := Ea)) (sect _).ty (sect _).ty ts)))
/-- **∗32·2**: A sg R .≡. A = R⃗ [∗21·3 . (∗32·03)], and ∗32·201; uncited: the scope of R, `sg_scope`. -/
theorem g2 [w : Sg11 W] [r : RdC Ax R] [PrA (Ys a b c d)] [Cal G Ax (Ys a b c d)] : Pr G Ax (isSg W A R ≡ᶠ eqRef A (sect (W.obj R))) := by
  have k1 : Pr G Ax (isSg W A R ≡ᶠ B2 (So a) (Xs a b) (A2 c d) A.f R.f (SG W).f) := g21_3b (Lso (Ea := Ea)) A.ty R.ty (SG W).ty w.red
  refine iff_syll Ec.cc k1 ?_
  have t1 := q_fitS (G := G) (B := rnil) (LS a b) Px.pa A.ty
  have t2 : TY G (rpush (cl (Xs a b)) rnil) (Cl0 (A2 c d) (lN (A2 c d) R.f) (SG W).f) := q_Cl0 Pc.pa (q_lN R.ty _) (SG W).ty
  have t3 : TY G (rpush (cl (Xs a b)) rnil) (ClS (So a) (Xs a b) (lN (Xs a b) (sect (W.obj R)).f) (identT (cl (Xs a b)) (bound 1) (bound 0))) := q_ClS (LS a b) Px.pa (q_lN (sect _).ty _) (q_ident (cl_pred Px.pa) (.idx rfl) (.idx rfl))
  refine ex_iff Ec.rich Ec.cc (cl_pred Px.pa) (u := .conj (fitS (So a) (Xs a b) A.f) (Cl0 (A2 c d) (lN (A2 c d) R.f) (SG W).f)) (w := .conj (fitS (So a) (Xs a b) A.f) (ClS (So a) (Xs a b) (lN (Xs a b) (sect (W.obj R)).f) (identT (cl (Xs a b)) (bound 1) (bound 0)))) ⟨t1, t2⟩ ⟨t1, t3⟩ fun g hg => ?_
  have e : rat g (ClS (So a) (Xs a b) (lN (Xs a b) (sect (W.obj R)).f) (identT (cl (Xs a b)) (bound 1) (bound 0))) = ClS (So a) (Xs a b) (sect (W.obj R)).f (identT (cl (Xs a b)) (free g) (bound 0)) := by
    show rapply _ (ClS _ _ _ _) = _
    rw [apply_ClS (LS a b), open_lN, r_ident]; rfl
  show Pr G Ax (.iff (.conj (rat g (fitS (So a) (Xs a b) A.f)) (rat g (Cl0 _ _ _))) (.conj (rat g (fitS (So a) (Xs a b) A.f)) (rat g (ClS _ _ _ _))))
  rw [open_Cl2, e]
  have o := qrat_ok hg t1
  have j : Pr G Ax (.iff (Cl0 (A2 c d) R.f (rapply (under (openA (free g))) (SG W).f)) _) := sg_scope W R hg
  exact lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
/-- [sgʻR] . h(sgʻR), and E! sgʻR. -/
def SgD (W : Arr G Ax a b c d) (R : Rl G c d) (h : RF) : RF := IotaS (So a) (Xs a b) (sgV W R) h
def SgE (W : Arr G Ax a b c d) (R : Rl G c d) : RF := ES (So a) (Xs a b) (sgV W R)
variable [w : Sg11 W] [r : RdC Ax R] [Py : PrA (Ys a b c d)] [Ey : Cal G Ax (Ys a b c d)]
theorem g2_all : Pr G Ax (IsCS (So a) (Xs a b) (sgV W R) (sect (W.obj R)).f) := by
  refine gen0 Ea.rich (cl_pred Px.pa) (u := .iff (sgV W R) (isV (So a) (Xs a b) (sect (W.obj R)).f)) fun g hg => ?_
  show Pr G Ax (.iff (rat g (sgV W R)) (rat g (isV (So a) (Xs a b) (sect (W.obj R)).f)))
  rw [open_sgV, open_isV (LS a b)]
  exact g2 W (Kls.var (Xs a b) g hg) R
variable [t : RdC Ax (sect (W.obj R))]
/-- R⃗ = sgʻR [∗30·3]. -/
theorem g21 : Pr G Ax (SgD W R (visV (So a) (Xs a b) (sect (W.obj R)).f)) := iff_mp' Ea.cc (g2_all W R) (g30_3 (Lso (Ea := Ea)) (ty_sgV W R) (sect (W.obj R)).ty t.red)
/-- E! sgʻR [∗14·21]. -/
theorem g22 : Pr G Ax (SgE W R) := .mp (g21 W R) (g14_21 (Lso (Ea := Ea)) (ty_sgV W R) (q_visV (LS a b) (sect (W.obj R)).ty))
theorem g21_all : Pr G Ax (IsCS (So a) (Xs a b) (sgV W R) (sect (W.obj R)).f) := by_iff Ea.cc (g21 W R) (g30_3 (Lso (Ea := Ea)) (ty_sgV W R) (sect (W.obj R)).ty t.red)
/-- sgʻR = R⃗ [∗21·2·57]. -/
theorem g23 : Pr G Ax (SgD W R (isV (So a) (Xs a b) (sect (W.obj R)).f)) :=
  iff_mp' Ea.cc (eqS_refl (Lso (Ea := Ea)) (sect (W.obj R)).ty t.red) (putS_eq (Lso (Ea := Ea)) (ty_sgV W R) (sect (W.obj R)).ty t.red (g21_all W R) (sect (W.obj R)).ty)
/-- And back, by ∗20·59 (for relations) and ∗30·3. -/
theorem g23_all : Pr G Ax (IsCS (So a) (Xs a b) (sgV W R) (sect (W.obj R)).f) :=
  by_iff Ea.cc (iff_mp' Ea.cc (g23 W R) (g20_59 (Lso (Ea := Ea)) (ty_sgV W R) (sect (W.obj R)).ty t.red)) (g30_3 (Lso (Ea := Ea)) (ty_sgV W R) (sect (W.obj R)).ty t.red)
/-- A sg R .≡. A = sgʻR [∗30·4 . ∗32·22]. -/
theorem g25 [a' : RdC Ax A] : Pr G Ax (isSg W A R ≡ᶠ SgD W R (visV (So a) (Xs a b) A.f)) := by
  refine iff_comm' Ea.cc (.mp (g22 W R) (g30_4 (Lso (Ea := Ea)) (ty_sgV W R) A.ty a'.red (ok_isSg W A R) fun g hg => ?_))
  rw [open_sgV]
  have rg := rdVar (Ax := Ax) Px Ex hg
  have k1 : Pr G Ax (MemK2 (So a) (Xs a b) (A2 c d) (SG W).f (lett (Xs a b) g) R.f ≡ᶠ EqS (So a) (Xs a b) (lett (Xs a b) g) (sect (W.obj R)).f) := g2 W (Kls.var (Xs a b) g hg) R
  have k2 : Pr G Ax (isSg W A R ≡ᶠ EqS (So a) (Xs a b) A.f (sect (W.obj R)).f) := g2 W A R
  have k3 := eqS_1 (Lso (Ea := Ea)) (q_lett hg) A.ty (sect (W.obj R)).ty rg.red a'.red
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
end SgP

/-- An equivalence for all arguments, with its significance. -/
theorem fI {as : Args} {p q : RF} (t : TY G (pushN as rnil) p) (t' : TY G (pushN as rnil) q) (h : Pr G Ax (allN as (p ≡ᶠ q))) : TY G (pushN as rnil) (p ≡ᶠ q) ∧ Pr G Ax (allN as (p ≡ᶠ q)) := ⟨⟨⟨t, t'⟩, t', t⟩, h⟩

/-! ### "α(sgʻR)y" and "{sgʻR}ʻy" -/

section DD
variable {u w : RF}
theorem open3 (K g y : Nat) (p : RF) : rat K (rat2 g y p) = rat2 g y (rapply (undN 2 (openA (free K))) p) := by
  let z : Action := ⟨free, fun | 0 => free y | 1 => free g | 2 => free K | i+3 => bound i⟩
  have h1 : rat2 g y p = rapply ⟨free, fun | 0 => free y | 1 => free g | i+2 => bound i⟩ p :=
    rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  have h2 : rat K (rat2 g y p) = rapply z p := by
    rw [h1]; exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
  have h3 : rat2 g y (rapply (undN 2 (openA (free K))) p) = rapply z p := by
    show rat y (rapply (under (openA (free g))) (rapply (under (under (openA (free K)))) _)) = _
    rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => free g | 2 => free K | i+3 => bound (i+1)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
    exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩
  rw [h2, h3]
variable [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] (hu : TY G (rpush (cl (Xs a b)) rnil) u) (hw : TY G (rpush (cl (Xs a b)) rnil) w)
/-- αKy, α and y names, K the loose variable. -/
abbrev relK (a b : RTy) (g y : Nat) : RF := rat2 g y (memVV (A1 a) b (cv (Xs a b)))
omit Px in
theorem open_relK {K : Nat} (hK : G K = some (cl (Xs a b))) (g y : Nat) : rat K (relK a b g y) = MemK (A1 a) b (lett (Xs a b) K) (lett (A1 a) g) y := by
  rw [open3, apply_memVV]
  have e : rapply (undN 2 (openA (free K))) (cv (Xs a b)) = lett (Xs a b) K := open_cv (Xs a b) K
  rw [e]; exact open_memVV (q_lett hK) g y
theorem ty_relK {g y : Nat} (hg : G g = some (cl (A1 a))) (hy : G y = some b) : TY G (rpush (cl (Xs a b)) rnil) (relK a b g y) :=
  qtyped_apply (open_maps hy) (q_at (B := rpush (cl (Xs a b)) rnil) (ty_memVV (as := A1 a) (b := b) (cv_typed (Xs a b) rnil)) hg)
/-- "α(ιK)(uK)y", a function of α and y, the scope being the smallest. -/
def xDD (a b : RTy) (u : RF) : RF := .ex (cl (Xs a b)) (.conj (IsVS (So a) (Xs a b) u) (rapply rot3 (memVV (A1 a) b (cv (Xs a b)))))
include hu
theorem ty_xDD : TY G (pushN (Xs a b) rnil) (xDD a b u) := by
  refine ⟨cl_pred Px.pa, q_more (q_IsVS (LS a b) hu) _, ?_⟩
  exact qtyped_apply (B := pushN (Xs a b) (rpush (cl (Xs a b)) rnil)) ⟨fun _ _ e => .var e, fun i c e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | 2, e => exact .idx e | i+3, e => cases e⟩ (ty_memVV (as := A1 a) (b := b) (cv_typed (Xs a b) rnil))
theorem open_xDD (g y : Nat) : rat2 g y (xDD a b u) = IotaS (So a) (Xs a b) u (relK a b g y) := by
  have t := q_IsVS (G := G) (LS a b) hu
  have f : ∀ s : Action, (∀ z, s.name z = free z) → rapply (under s) (IsVS (So a) (Xs a b) u) = IsVS (So a) (Xs a b) u := fun s n =>
    q_fix (fun z => by show liftT (s.name z) = _; rw [n]; rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) t
  show RF.ex _ (.conj (rapply (under (openA (free y))) (rapply (under (under (openA (free g)))) (IsVS (So a) (Xs a b) u))) (rapply (under (openA (free y))) (rapply (under (under (openA (free g)))) (rapply rot3 _)))) = _
  rw [f (under (openA (free g))) (fun _ => rfl), f _ (fun _ => rfl)]
  refine congrArg (fun w => RF.ex (cl (Xs a b)) (.conj (IsVS (So a) (Xs a b) u) w)) ?_
  rw [rapply_then (s := rot3) (d := under (under (openA (free g)))) (e := ⟨free, fun | 0 => bound 1 | 1 => free g | 2 => bound 0 | i+3 => bound (i+2)⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩]
  refine (rapply_then (e := ⟨free, fun | 0 => free y | 1 => free g | i+2 => bound i⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _+3 => rfl⟩).trans ?_
  exact (rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).symm
variable [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (K L : Rl G (cl (A1 a)) b) [r : RdC Ax K] [s : RdC Ax L] (k : Pr G Ax (IsCS (So a) (Xs a b) u K.f)) (k' : Pr G Ax (IsCS (So a) (Xs a b) w L.f))
include k
/-- **∗21·57** at "αKy": α(ιK)(uK)y .≡. αKy, if (ιK)(uK) is K. -/
theorem putK {g y : Nat} (hg : G g = some (cl (A1 a))) (hy : G y = some b) : Pr G Ax (IotaS (So a) (Xs a b) u (relK a b g y) ≡ᶠ MemK (A1 a) b K.f (lett (A1 a) g) y) :=
  .mp k (iotaS_put (Lso (Ea := Ea)) hu K.ty r.red (ty_relK hg hy) (ok_MemK K.ty (q_lett hg) hy) fun h hh => by
    rw [open_relK hh]
    exact extS (Lso (Ea := Ea)) (q_lett hh) K.ty (q_Cl0 Pa.pa (q_lN (q_lett hg) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.var hy)⟩))
theorem putK_all : TY G (pushN (Xs a b) rnil) (xDD a b u ≡ᶠ memVV (A1 a) b K.f) ∧ Pr G Ax (allN (Xs a b) (xDD a b u ≡ᶠ memVV (A1 a) b K.f)) := by
  have t := ty_xDD hu; have t' := ty_memVV (as := A1 a) (b := b) K.ty
  have t2 : TY G (rpush b (rpush (cl (A1 a)) rnil)) (xDD a b u ≡ᶠ memVV (A1 a) b K.f) := ⟨⟨t, t'⟩, t', t⟩
  refine ⟨t2, gen0 Ea.rich Px.pa.1 (u := .all b (xDD a b u ≡ᶠ memVV (A1 a) b K.f)) fun g hg => gen0 Ea.rich Px.pa.2.1 (u := rapply (under (openA (free g))) (xDD a b u ≡ᶠ memVV (A1 a) b K.f)) fun y hy => ?_⟩
  show Pr G Ax (rat2 g y (xDD a b u) ≡ᶠ rat2 g y (memVV (A1 a) b K.f))
  rw [open_xDD hu, open_memVV K.ty]
  exact putK hu K k hg hy
include hw k'
/-- **∗21·43** with (ιK)(uK) and (ιK)(wK) for its letters, by ∗21·57. -/
theorem putK_43 : Pr G Ax (allN (Xs a b) (xDD a b u ≡ᶠ xDD a b w) ≡ᶠ IotaEq (So a) (Xs a b) u w) := by
  have k1 := putS_two (Lso (Ea := Ea)) hu hw K.ty L.ty r.red s.red k k'
  have k2 := eqS_co (Lso (Ea := Ea)) K.ty L.ty r.red
  have t1 := ty_xDD hu; have t2 := ty_xDD hw; have t3 := (LS a b).ty K.ty; have t4 := (LS a b).ty L.ty
  have k3 : Pr G Ax (allN (Xs a b) (xDD a b u ≡ᶠ xDD a b w) ≡ᶠ allN (Xs a b) (So a K.f ≡ᶠ So a L.f)) :=
    lnE (fc (putK_all hu K k) (fc (putK_all hw L k') (fc (f21_3 K.ty r.red) (fc (f21_3 L.ty s.red) f0)))) (by oks) (by oks) (by tauto5)
  exact iff_syll Ea.cc k3 (iff_comm' Ea.cc (iff_syll Ea.cc k1 k2))
end DD

section Arrow
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d) (R : Rl G c d)
  [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ec : Cal G Ax (A2 c d)] [w : Sg11 W] [Py : PrA (Ys a b c d)] [Ey : Cal G Ax (Ys a b c d)]
/-- "sgʻR = gsʻS" and the like, each description with the scope of the whole. -/
def SgEq {c' d' : RTy} [PrA (A2 c' d')] (W : Arr G Ax a b c d) (R : Rl G c d) (W' : Arr G Ax a b c' d') (R' : Rl G c' d') : RF := IotaEq (So a) (Xs a b) (sgV W R) (sgV W' R')
/-- **∗32·24**, p. 258, line by line, and ·241: if xR₁y .≡ₓ,ᵧ. xR₂y, what sg or gs makes of the one is what sg or gs makes of the other. -/
theorem g24 {c' d' : RTy} [Pc' : PrA (A2 c' d')] [Ec' : Cal G Ax (A2 c' d')] (W' : Arr G Ax a b c' d') (R' : Rl G c' d') [w' : Sg11 W'] [Py' : PrA (Ys a b c' d')] [Ey' : Cal G Ax (Ys a b c' d')]
    [r : RdC Ax R] [r' : RdC Ax R'] [t : RdC Ax (sect (W.obj R))] [t' : RdC Ax (sect (W'.obj R'))] (h : Pr G Ax (allN (A2 a b) ((W.obj R).f ≡ᶠ (W'.obj R').f))) : Pr G Ax (SgEq W R W' R') := by
  have u1 := ty_sgV W R; have u2 := ty_sgV W' R'
  have t1 := ty_xDD u1; have t2 := ty_xDD u2; have t3 := (LS a b).ty (sect (W.obj R)).ty; have t4 := (LS a b).ty (sect (W'.obj R')).ty
  have t5 := ty_memVV (as := A1 a) (b := b) (sect (W.obj R)).ty; have t6 := ty_memVV (as := A1 a) (b := b) (sect (W'.obj R')).ty
  have k1 := putK_all u1 (sect (W.obj R)) (g23_all W R) -- ∗32·23 . ∗21·57
  have k2 := f21_3 (Ax := Ax) (sect (W.obj R)).ty t.red -- ∗21·33
  have l1 : Pr G Ax (allN (Xs a b) (xDD a b (sgV W R) ≡ᶠ So a (sect (W.obj R)).f)) := lnA (fc k1 (fc k2 f0)) (by oks) (by tauto5)
  have l2 : Pr G Ax (allN (Xs a b) (So a (sect (W.obj R)).f ≡ᶠ So a (sect (W'.obj R')).f)) := .mp h (sect_ext (W.obj R) (W'.obj R')) -- ∗31·11 . ∗20·15
  have l3 := f21_3 (Ax := Ax) (sect (W'.obj R')).ty t'.red -- ∗32·101
  have l4 := putK_all u2 (sect (W'.obj R')) (g21_all W' R') -- ∗32·211 . ∗21·57
  have l5 : Pr G Ax (allN (Xs a b) (xDD a b (sgV W R) ≡ᶠ xDD a b (sgV W' R'))) := -- (1) . ∗11·11
    lnA (fc (fI t1 t3 l1) (fc (fI t3 t4 l2) (fc l3 (fc l4 f0)))) (by oks) (by tauto5)
  exact iff_mp' Ea.cc l5 (iff_comm' Ea.cc (putK_43 u1 u2 (sect (W.obj R)) (sect (W'.obj R')) (g23_all W R) (g21_all W' R'))) -- ∗21·43

/-- "α(sgʻR)y" as a function of α: what "{sgʻR}ʻy" is the description of. -/
def sgY (W : Arr G Ax a b c d) (R : Rl G c d) (y : Nat) : RF := rat y (xDD a b (sgV W R))
/-- [{sgʻR}ʻy] . h({sgʻR}ʻy), by ∗30·01. -/
def SgY (W : Arr G Ax a b c d) (R : Rl G c d) (y : Nat) (h : RF) : RF := IotaS id (A1 a) (sgY W R y) h
variable {y : Nat} (hy : G y = some b)
include hy in
omit Ea Ex Ec w Py Ey in
theorem ty_sgY : TY G (rpush (cl (A1 a)) rnil) (sgY W R y) := qtyped_apply (open_maps hy) (ty_xDD (ty_sgV W R))
variable [r : RdC Ax R] [t : RdC Ax (sect (W.obj R))] [s : Sec1 Ax (W.obj R)]
include hy in
omit s in
theorem sgY_all : Pr G Ax (IsCS id (A1 a) (sgY W R y) (rat y (W.obj R).f)) := by
  refine gen0 Ea.rich (cl_pred Pa.pa) (u := .iff (sgY W R y) (isV id (A1 a) (rat y (W.obj R).f))) fun g hg => ?_
  show Pr G Ax (.iff (rat g (rat y (xDD a b (sgV W R)))) (rat g (isV id (A1 a) (rat y (W.obj R).f))))
  rw [open_swap, open_xDD (ty_sgV W R), open_isV (law_id _)]
  exact iff_syll Ea.cc (putK (ty_sgV W R) (sect (W.obj R)) (g23_all W R) hg hy) (q1 (W.obj R) (Kls.var (A1 a) g hg) hy)
/-- {sgʻR}ʻy = x̂(xRy) [∗32·23·13]. -/
theorem sgY_13 : Pr G Ax (SgY W R y (isV id (A1 a) ((W.obj R).sec y hy).f)) :=
  by_iff Ea.cc (iff_mp' Ea.cc (sgY_all W R hy) (g30_3 (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty (s.at_ y hy).red)) (g20_59 (Lid Ax) (ty_sgY W R hy) ((W.obj R).sec y hy).ty (s.at_ y hy).red)
end Arrow

/-! ### R⃗ʻy ∩ S⃗ʻy, R⃗ʻy ∪ S⃗ʻy, −R⃗ʻy -/
section Alg
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] (P Q : Rl G a b) {y : Nat} (hy : G y = some b)
/-- By **∗22·02 ·03 ·04** at "x ∈ R⃗ʻy". -/
def capY : Kls G (A1 a) := ⟨.conj (inRef P y) (inRef Q y), ty_inRef P hy, ty_inRef Q hy⟩
def cupY : Kls G (A1 a) := ⟨.disj (inRef P y) (inRef Q y), ty_inRef P hy, ty_inRef Q hy⟩
def negY : Kls G (A1 a) := ⟨.neg (inRef P y), ty_inRef P hy⟩
/-- x̂(xRy . xSy), x̂(xRy .∨. xSy), x̂{∼(xRy)}. -/
def andY : Kls G (A1 a) := ⟨.conj (rat y P.f) (rat y Q.f), (P.sec y hy).ty, (Q.sec y hy).ty⟩
def orY : Kls G (A1 a) := ⟨.disj (rat y P.f) (rat y Q.f), (P.sec y hy).ty, (Q.sec y hy).ty⟩
def notY : Kls G (A1 a) := ⟨.neg (rat y P.f), (P.sec y hy).ty⟩
variable [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Pc : PrA (A2 c d)] (W : Arr G Ax a b c d) (T : Rl G c d)
  [Ec : Cal G Ax (A2 c d)] [w : Sg11 W] [Py : PrA (Ys a b c d)] [Ey : Cal G Ax (Ys a b c d)]
  [r : RdC Ax T] [t : RdC Ax (sect (W.obj T))] [s : Sec1 Ax (W.obj T)] [s1 : Sec1 Ax P] [s2 : Sec1 Ax Q] [t1 : RdC Ax (sect P)] [t2 : RdC Ax (sect Q)]
omit Px Ex Q in
include hy in
omit t1 in
/-- ∗20·3 at x̂(xRy). -/
theorem sec_3 : TY G (pushN (A1 a) rnil) (∊(P.sec y hy) ≡ᶠ rat y P.f) ∧ Pr G Ax (allN (A1 a) (∊(P.sec y hy) ≡ᶠ rat y P.f)) :=
  haveI := s1.at_ y hy
  fI (tyM (P.sec y hy)) (P.sec y hy).ty (k20_3 (P.sec y hy))
include hy in
/-- From {sgʻT}ʻy = x̂(xTy) by three equations: the last three lines of ∗32·3. -/
theorem lines_3 (m1 m2 m3 : Kls G (A1 a)) [RdC Ax m2] (h1 : Pr G Ax (allN (A1 a) (rat y (W.obj T).f ≡ᶠ m1.f))) (h2 : Pr G Ax (m2 ≐ m1)) (e : Pr G Ax (allN (A1 a) (m2.f ≡ᶠ m3.f))) :
    Pr G Ax (SgY W T y (isV id (A1 a) m3.f)) := by
  haveI := s.at_ y hy
  have ty0 := ((W.obj T).sec y hy).ty; have ty1 := m1.ty; have ty2 := m2.ty; have ty3 := m3.ty
  haveI : RdC Ax m1 := ⟨red_ext ty0 ty1 (RdC.red (Ax := Ax) (α := (W.obj T).sec y hy)) h1⟩
  haveI : RdC Ax m3 := ⟨red_ext ty2 ty3 (RdC.red (Ax := Ax) (α := m2)) e⟩
  have l1 := sgY_13 W T hy
  have l2 : Pr G Ax ((W.obj T).sec y hy ≐ m1) := iff_mp' Ea.cc h1 (iff_comm' Ea.cc (k20_15 ((W.obj T).sec y hy) m1))
  have l3 : Pr G Ax (m1 ≐ m2) := iff_mp' Ea.cc h2 (eqTurn m1 m2)
  have l4 : Pr G Ax (m2 ≐ m3) := iff_mp' Ea.cc e (iff_comm' Ea.cc (k20_15 m2 m3))
  have l5 : Pr G Ax ((W.obj T).sec y hy ≐ m3) := .mp l4 (.mp (.mp l3 (.mp l2 (eqJoin _ m1 m2))) (eqJoin _ m2 m3))
  have k : Pr G Ax (IsCS id (A1 a) (sgY W T y) (rat y (W.obj T).f)) := by_iff Ea.cc (iff_mp' Ea.cc l1 (g20_59 (Lid Ax) (ty_sgY W T hy) ty0 (s.at_ y hy).red)) (g30_3 (Lid Ax) (ty_sgY W T hy) ty0 (s.at_ y hy).red)
  exact iff_mp' Ea.cc l5 (putS_eq (Lid Ax) (ty_sgY W T hy) ty0 (s.at_ y hy).red k ty3)
/-- **∗32·3**, p. 259, line by line, and ·31. -/
theorem g3 (h : TY G (pushN (A2 a b) rnil) ((W.obj T).f ≡ᶠ P.f ⋏ Q.f) ∧ Pr G Ax (allN (A2 a b) ((W.obj T).f ≡ᶠ P.f ⋏ Q.f))) : Pr G Ax (SgY W T y (isV id (A1 a) (capY P Q hy).f)) := by
  haveI := s1.at_ y hy; haveI := s2.at_ y hy
  have ty1 := (P.sec y hy).ty; have ty2 := (Q.sec y hy).ty; have i1 := ty_inRef P hy; have i2 := ty_inRef Q hy
  have t1' := tyM (P.sec y hy); have t2' := tyM (Q.sec y hy)
  haveI : RdC Ax (P.sec y hy ∩ᶜ Q.sec y hy) := ⟨Ea.cap _ _⟩
  refine lines_3 hy W T (andY P Q hy) (P.sec y hy ∩ᶜ Q.sec y hy) (capY P Q hy) (at_yf hy h).2 ?_ ?_
  · exact qtrace_predicative.mpr (p22_39 Ea.rich Ea.cc Pa.pa Ea.three Ea.mm ty1 ty2 (RdC.red (Ax := Ax) (α := P.sec y hy)) (RdC.red (Ax := Ax) (α := Q.sec y hy)) (Ea.cap _ _)).prop -- ∗22·39
  · exact lnA (fc (q18 P hy) (fc (q18 Q hy) (fc (sec_3 P hy) (fc (sec_3 Q hy) f0)))) (q := .iff (.conj ∊(P.sec y hy) ∊(Q.sec y hy)) (.conj (inRef P y) (inRef Q y))) (by oks) (by tauto5) -- ∗32·13
/-- **∗32·32** and ·33. -/
theorem g32 (h : TY G (pushN (A2 a b) rnil) ((W.obj T).f ≡ᶠ P.f ⋎ Q.f) ∧ Pr G Ax (allN (A2 a b) ((W.obj T).f ≡ᶠ P.f ⋎ Q.f))) : Pr G Ax (SgY W T y (isV id (A1 a) (cupY P Q hy).f)) := by
  haveI := s1.at_ y hy; haveI := s2.at_ y hy
  have ty1 := (P.sec y hy).ty; have ty2 := (Q.sec y hy).ty; have i1 := ty_inRef P hy; have i2 := ty_inRef Q hy
  have t1' := tyM (P.sec y hy); have t2' := tyM (Q.sec y hy)
  haveI : RdC Ax (P.sec y hy ∪ᶜ Q.sec y hy) := ⟨Ea.cup _ _⟩
  refine lines_3 hy W T (orY P Q hy) (P.sec y hy ∪ᶜ Q.sec y hy) (cupY P Q hy) (at_yf hy h).2 ?_ ?_
  · exact qtrace_predicative.mpr (p22_391 Ea.rich Ea.cc Pa.pa Ea.three Ea.mm ty1 ty2 (RdC.red (Ax := Ax) (α := P.sec y hy)) (RdC.red (Ax := Ax) (α := Q.sec y hy)) (Ea.cup _ _)).prop -- ∗22·391
  · exact lnA (fc (q18 P hy) (fc (q18 Q hy) (fc (sec_3 P hy) (fc (sec_3 Q hy) f0)))) (q := .iff (.disj ∊(P.sec y hy) ∊(Q.sec y hy)) (.disj (inRef P y) (inRef Q y))) (by oks) (by tauto5)
/-- **∗32·34** and ·35. -/
theorem g34 (h : TY G (pushN (A2 a b) rnil) ((W.obj T).f ≡ᶠ ∼ᶠP.f) ∧ Pr G Ax (allN (A2 a b) ((W.obj T).f ≡ᶠ ∼ᶠP.f))) : Pr G Ax (SgY W T y (isV id (A1 a) (negY P hy).f)) := by
  haveI := s1.at_ y hy
  have ty1 := (P.sec y hy).ty; have i1 := ty_inRef P hy
  have t1' := tyM (P.sec y hy)
  haveI : RdC Ax (−ᶜ(P.sec y hy)) := ⟨Ea.neg _⟩
  refine lines_3 hy W T (notY P hy) (−ᶜ(P.sec y hy)) (negY P hy) (at_yf hy h).2 (k22_392 (P.sec y hy)) ?_ -- ∗22·392
  exact lnA (fc (q18 P hy) (fc (sec_3 P hy) f0)) (q := .iff (.neg ∊(P.sec y hy)) (.neg (inRef P y))) (by oks) (by tauto5)
end Alg

/-! ## 4. R⃗ʻy = S⃗ʻy, and Rʻy -/

section Eq2
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (P Q : Rl G a b) {y : Nat} (hy : G y = some b)
  [d1 : RdC Ax (sect P)] [d2 : RdC Ax (sect Q)] [s1 : Sec1 Ax P] [s2 : Sec1 Ax Q]
/-- "R⃗ʻy = S⃗ʻy", each description with the scope of the whole. -/
def RefEq (P Q : Rl G a b) (y : Nat) : RF := IotaEq id (A1 a) (refV P y) (refV Q y)
omit P0 Pa Px Ea Ex d1 d2 s1 s2 in
theorem ok_RefEq [PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] (hy : G y = some b) : OK G (RefEq P Q y) := ok_IotaEq (law_id _) (ty_refV P hy) (ty_refV Q hy)
include hy
/-- **∗20·43** at R⃗ʻy and S⃗ʻy, by ∗20·57: R⃗ʻy = S⃗ʻy .≡: x ∈ R⃗ʻy .≡ₓ. x ∈ S⃗ʻy. -/
theorem ref_43 : Pr G Ax (RefEq P Q y ≡ᶠ allN (A1 a) (inRef P y ≡ᶠ inRef Q y)) := by
  haveI := s1.at_ y hy; haveI := s2.at_ y hy
  have k1 := putS_two (Lid Ax) (ty_refV P hy) (ty_refV Q hy) (P.sec y hy).ty (Q.sec y hy).ty (s1.at_ y hy).red (s2.at_ y hy).red (q13_all P hy) (q13_all Q hy)
  have k2 : Pr G Ax (EqS id (A1 a) (P.sec y hy).f (Q.sec y hy).f ≡ᶠ allN (A1 a) (∊(P.sec y hy) ≡ᶠ ∊(Q.sec y hy))) := k20_43 (P.sec y hy) (Q.sec y hy)
  have i1 := ty_inRef P hy; have i2 := ty_inRef Q hy
  have k3 : Pr G Ax (allN (A1 a) (∊(P.sec y hy) ≡ᶠ ∊(Q.sec y hy)) ≡ᶠ allN (A1 a) (inRef P y ≡ᶠ inRef Q y)) :=
    lnE (fc (put_xall (ty_refV P hy) (P.sec y hy) (q13_all P hy)) (fc (put_xall (ty_refV Q hy) (Q.sec y hy) (q13_all Q hy)) f0)) (by oks) (by oks) (by tauto5)
  exact iff_syll Ea.cc k1 (iff_syll Ea.cc k2 k3)
/-- R⃗ʻy = S⃗ʻy .≡: xRy .≡ₓ. xSy [∗32·18]. -/
theorem ref_18 : Pr G Ax (RefEq P Q y ≡ᶠ allN (A1 a) (rat y P.f ≡ᶠ rat y Q.f)) := by
  have i1 := ty_inRef P hy; have i2 := ty_inRef Q hy; have p1 := (P.sec y hy).ty; have p2 := (Q.sec y hy).ty
  exact iff_syll Ea.cc (ref_43 P Q hy) (lnE (fc (q18 P hy) (fc (q18 Q hy) f0)) (p := inRef P y ≡ᶠ inRef Q y) (q := rat y P.f ≡ᶠ rat y Q.f) ⟨⟨i1, i2⟩, i2, i1⟩ ⟨⟨p1, p2⟩, p2, p1⟩ (by tauto5))
end Eq2

section Last
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] (R S : Rl G a b) {y : Nat} (hy : G y = some b)
  [d1 : RdC Ax (sect R.hat)] [d2 : RdC Ax (sect S.hat)] [s1 : Sec1 Ax R.hat] [s2 : Sec1 Ax S.hat]
omit P0 Pa Px E0 Ea Ex d1 d2 s1 s2 in
theorem uniq_iff (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush a rnil) ψ) (k : ∀ x, G x = some a → Pr G Ax (rat x φ ≡ᶠ rat x ψ)) :
    Pr G Ax (uniq a φ ≡ᶠ uniq a ψ) := by
  have t : ∀ {φ : RF}, TY G (rpush a rnil) φ → TY G (rpush a (rpush a rnil)) (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0))) := fun h => ⟨⟨q_shift h _, q_lift h _⟩, q_ident pa (.idx rfl) (.idx rfl)⟩
  refine all_iff rich cc pa (u := .all a _) (w := .all a _) ⟨pa, t hφ⟩ ⟨pa, t hψ⟩ fun x hx => all_iff rich cc pa (u := rapply (under (openA (free x))) _) (w := rapply (under (openA (free x))) _) (q_at (t hφ) hx) (q_at (t hψ) hx) fun z hz => ?_
  have e : ∀ φ : RF, rat z (rapply (under (openA (free x))) (.imp (.conj (rshift φ) (lift1 φ)) (identT a (bound 1) (bound 0)))) = .imp (.conj (rat x φ) (rat z φ)) (ident' a x z) := fun φ => by opx; rfl
  rw [e, e]
  have oi : OK G (ident' a x z) := q_ident pa (.var hx) (.var hz)
  exact lin1 cc (k x hx) fun _ => lin1 cc (k z hz) fun _ => lin0 (by sig) (by prop)
include hy
omit E0 in
/-- **∗32·4** [∗30·21 . ∗32·18]: E! Rʻz .≡: ∃! R⃗ʻz : x, y ∈ R⃗ʻz .⊃ₓ,ᵧ. x = y. -/
theorem g4 (sy : HSymm G Ax a) (sR : HSubs G Ax a (R.yat y)) : Pr G Ax (elim (EDs R y) ≡ᶠ .conj (.ex a (inRef R.hat y)) (uniq a (inRef R.hat y))) := by
  have k1 : Pr G Ax (elim (EDs R y) ≡ᶠ .conj (.ex a (R.yat y)) (uniq a (R.yat y))) := p30_21 Ea.rich Ea.cc R hy sy sR
  have i := ty_inRef R.hat hy; have i' := ty_yat R hy
  have k : ∀ x, G x = some a → Pr G Ax (rat x (R.yat y) ≡ᶠ rat x (inRef R.hat y)) := fun x hx => by
    have j := q18_at (Ax := Ax) R.hat hy hx
    rw [open_xIn (ty_refV R.hat hy), yat_xy]
    exact iff_comm' Ea.cc j
  have k2 := ex_iff Ea.rich Ea.cc P0.pa.1 i' i k
  have k3 := uniq_iff Ea.rich Ea.cc P0.pa.1 i' i k
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
omit E0 in
/-- **∗32·42** [∗30·34 . ∗32·18]. -/
theorem g42 : Pr G Ax (RefEq R.hat S.hat y ⊃ᶠ (elim (EDs R y) ≡ᶠ elim (EDs S y))) := by
  have k1 : Pr G Ax (co a (R.yat y) (S.yat y) ⊃ᶠ (elim (EDs R y) ≡ᶠ elim (EDs S y))) := p30_34 Ea.rich Ea.cc R S hy
  have k2 : Pr G Ax (RefEq R.hat S.hat y ≡ᶠ co a (R.yat y) (S.yat y)) := ref_18 R.hat S.hat hy
  exact s_impT Ea.cc (s_iff1 Ea.cc k2) k1
omit E0 in
/-- **∗32·41**, p. 259, line by line: E! Sʻy .⊃: R⃗ʻy = S⃗ʻy .≡. Rʻy = Sʻy. Uncited: ∗20·43 with ∗20·57, ∗10·35, and ∗14·113 for the order of the two scopes. -/
theorem g41 (sy : HSymm G Ax a) : Pr G Ax (elim (EDs S y) ⊃ᶠ (RefEq R.hat S.hat y ≡ᶠ elim (DD R y S y))) := by
  have rich := Ea.rich; have cc := Ea.cc
  have pa : Predicative a := P0.pa.1
  have h1 := ty_yat R hy; have h2 := ty_yat S hy
  have oE := ok_RefEq R.hat S.hat hy
  have t1 := q_isThe pa h1; have t2 := q_isThe pa h2
  have eN : ∀ (φ : RF) (b : Nat), rat b (isThe a φ) = isN a φ b := fun φ b => by opx; rfl
  have k18 : Pr G Ax (RefEq R.hat S.hat y ≡ᶠ co a (R.yat y) (S.yat y)) := ref_18 R.hat S.hat hy -- ∗32·18
  have l1 : ∀ b, G b = some a → Pr G Ax (isN a (S.yat y) b ⊃ᶠ (co a (R.yat y) (S.yat y) ≡ᶠ isN a (R.yat y) b)) := fun b hb => by -- (1)
    have ti : TY G (rpush a rnil) (identT a (bound 0) (free b)) := q_ident pa (.idx rfl) (.var hb)
    have k1 := lines_two (Ax := Ax) (as := A1 a) rich cc Pa.pa f0 (p := .iff (S.yat y) (identT a (bound 0) (free b))) (q := .iff (R.yat y) (S.yat y)) (r := .iff (R.yat y) (identT a (bound 0) (free b))) ⟨⟨h2, ti⟩, ti, h2⟩ ⟨⟨h1, h2⟩, h2, h1⟩ ⟨⟨h1, ti⟩, ti, h1⟩ (by tauto5)
    have k2 := lines_two (Ax := Ax) (as := A1 a) rich cc Pa.pa f0 (p := .iff (S.yat y) (identT a (bound 0) (free b))) (q := .iff (R.yat y) (identT a (bound 0) (free b))) (r := .iff (R.yat y) (S.yat y)) ⟨⟨h2, ti⟩, ti, h2⟩ ⟨⟨h1, ti⟩, ti, h1⟩ ⟨⟨h1, h2⟩, h2, h1⟩ (by tauto5)
    have k1 : Pr G Ax (.imp (.conj (isN a (S.yat y) b) (co a (R.yat y) (S.yat y))) (isN a (R.yat y) b)) := k1
    have k2 : Pr G Ax (.imp (.conj (isN a (S.yat y) b) (isN a (R.yat y) b)) (co a (R.yat y) (S.yat y))) := k2
    exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
  have l2 : ∀ b, G b = some a → Pr G Ax (.iff (.conj (isN a (S.yat y) b) (co a (R.yat y) (S.yat y))) (.conj (isN a (S.yat y) b) (isN a (R.yat y) b))) := fun b hb => lin1 cc (l1 b hb) fun _ => lin0 (by sig) (by prop) -- (2), ∗5·32
  have l3 : Pr G Ax (.iff (.ex a (.conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y)))) (.ex a (.conj (isThe a (S.yat y)) (isThe a (R.yat y))))) := -- ∗10·11·281 . ∗32·18
    ex_iff rich cc pa ⟨t2, q_shift oE _⟩ ⟨t2, t1⟩ fun b hb => by
      show Pr G Ax (.iff (.conj (rat b (isThe a (S.yat y))) (rat b (rshift _))) (.conj (rat b (isThe a (S.yat y))) (rat b (isThe a (R.yat y)))))
      rw [eN, eN, ratShift]
      exact lin1 cc k18 fun _ => lin1 cc (l2 b hb) fun _ => lin0 (by sig) (by prop)
  let u : RF := .ex a (.conj (isThe a (lift1 (R.yat y))) (identT a (bound 0) (bound 1)))
  have tu : TY G (rpush a rnil) u := ⟨pa, q_isTheB pa (q_lift h1 _), q_ident pa (.idx rfl) (.idx rfl)⟩
  have l4 : Pr G Ax (.iff (.ex a (.conj (isThe a (S.yat y)) (isThe a (R.yat y)))) (.ex a (.conj (isThe a (S.yat y)) u))) := -- ∗30·3 . ∗14·13
    ex_iff rich cc pa ⟨t2, t1⟩ ⟨t2, tu⟩ fun b hb => by
      show Pr G Ax (.iff (.conj (rat b (isThe a (S.yat y))) (rat b (isThe a (R.yat y)))) (.conj (rat b (isThe a (S.yat y))) (rat b u)))
      have e : rat b u = elim (Req R y b) := by show rapply _ (RF.ex _ _) = _; opx; rfl
      rw [eN, eN, e]
      have k1 : Pr G Ax (elim (eqR b R y) ≡ᶠ isN a (R.yat y) b) := p30_3 rich cc R hy sy hb
      have k2 : Pr G Ax (elim (eqR b R y) ≡ᶠ elim (Req R y b)) := route_13 (Ax := Ax) rich pa h1 sy hb
      have o := qrat_ok hb t2; rw [eN] at o
      exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
  have tf : TY G (rpush a (rpush a rnil)) (identT a (bound 1) (bound 0)) := q_ident pa (.idx rfl) (.idx rfl)
  have l5 : Pr G Ax (.iff (.ex a (.conj (isThe a (S.yat y)) u)) (elim (DD R y S y))) := by -- ∗14·101, and ∗14·113
    have k := p14_113 (Ax := Ax) rich cc pa pa h1 h2 tf
    have ee : exch (identT a (bound 1) (bound 0)) = identT a (bound 0) (bound 1) := by rw [exch, r_ident]; rfl
    rw [ee] at k; exact k
  have l6 : Pr G Ax (.iff (.ex a (.conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y)))) (.conj (elim (EDs S y)) (RefEq R.hat S.hat y))) := by -- ∗30·2, and ∗10·35
    have k1 := exE rich pa ⟨⟨pa, t2⟩, oE⟩ (u := .conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y))) ⟨t2, q_shift oE _⟩ (C := .conj (.ex a (isThe a (S.yat y))) (RefEq R.hat S.hat y)) (Ax := Ax) fun b hb => by
      have i := QTrace.exI (Ax := Ax) hb t2 pa
      show Pr G Ax (.imp (.conj (rat b (isThe a (S.yat y))) (rat b (rshift _))) _)
      rw [ratShift]
      exact lin1 cc i fun _ => lin0 (by sig) (by prop)
    have k2 := exE rich pa ⟨oE, pa, t2, q_shift oE _⟩ (u := isThe a (S.yat y)) t2 (C := .imp (RefEq R.hat S.hat y) (.ex a (.conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y))))) (Ax := Ax) fun b hb => by
      have i := QTrace.exI (Ax := Ax) hb (u := .conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y))) ⟨t2, q_shift oE _⟩ pa
      have i : Pr G Ax (.imp (.conj (rat b (isThe a (S.yat y))) (rat b (rshift (RefEq R.hat S.hat y)))) (.ex a (.conj (isThe a (S.yat y)) (rshift (RefEq R.hat S.hat y))))) := i
      rw [ratShift] at i
      exact lin1 cc i fun _ => lin0 (by sig) (by prop)
    show Pr G Ax (.iff _ (.conj (.ex a (isThe a (S.yat y))) _))
    exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
  exact lin1 cc (iff_syll cc (iff_syll cc (iff_syll cc (iff_comm' cc l6) l3) l4) l5) fun _ => lin0 (by sig) (by prop)
end Last

/-! ## 5. The propositions -/

/-- ∗12·1 and ∗12·11 where the definitions of ∗32 put functions of terms, for "xRy" that has a predicative equivalent: at "xRy" as a function of x, and at "α = x̂(xRy)" as a function of α and y. -/
class Arr11 (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A1 a)] : Prop where
  sec : ∀ (P : Rl G a b) [RdC Ax P] (y : Nat) (hy : G y = some b), RdC Ax (P.sec y hy)
  rel : ∀ (P : Rl G a b) [RdC Ax P], RdC Ax (sect P)
instance [PrA (A2 a b)] [PrA (A1 a)] [K : Arr11 G Ax a b] (P : Rl G a b) [RdC Ax P] : RdC Ax (sect P) := K.rel P
instance [PrA (A2 a b)] [PrA (A1 a)] [K : Arr11 G Ax a b] (P : Rl G a b) [RdC Ax P] : Sec1 Ax P := ⟨K.sec P⟩
/-- "xRy" has its predicative equivalent whatever R is (`Cal.hat`): ∗12·11 at the letter R is not used. -/
instance rdHat [PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R : Rl G a b) : RdC Ax R.hat := ⟨E.hat R⟩
instance [PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R : Rl G a b) : RdC Ax ((wR (Ax := Ax)).obj R) := rdHat R
instance [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] [Conv11 G Ax a b] (R : Rl G a b) : RdC Ax ((wL (Ax := Ax)).obj R) := (inferInstance : RdC Ax R.cnv)

/-- αR⃗y; βR⃖x. -/
abbrev ofR [PrA (A2 a b)] [PrA (A1 a)] (R : Rl G a b) (α : Kls G (A1 a)) (y : Nat) : RF := isRef R.hat α y
abbrev ofL [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 b)] (R : Rl G a b) (β : Kls G (A1 b)) (x : Nat) : RF := isRef R.cnv β x
/-- [R⃗ʻy] . h(R⃗ʻy); [R⃖ʻx] . h(R⃖ʻx). -/
abbrev RrD [PrA (A2 a b)] [PrA (A1 a)] (R : Rl G a b) (y : Nat) (h : RF) : RF := RefD R.hat y h
abbrev RlD [PrA (A2 a b)] [PrA (A2 b a)] [PrA (A1 b)] (R : Rl G a b) (x : Nat) (h : RF) : RF := RefD R.cnv x h
/-- "K = …" and "… = K". -/
abbrev isK (K : Kls G as) : RF := isV id as K.f
abbrev kIs (K : Kls G as) : RF := visV id as K.f

/-- What holds of every x and y holds of every y, x being given: ∗10·1, with no exchange of quantifiers. -/
theorem at_fst [P0 : PrA (A2 a b)] {p : RF} (t : TY G (pushN (A2 a b) rnil) p) {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A2 a b) p ⊃ᶠ allN (A1 b) (rat x (exch p))) := by
  have i := QTrace.inst (Ax := Ax) hx (u := .all b p) ⟨P0.pa.2.1, t⟩ P0.pa.1
  have e : rapply (under (openA (free x))) p = rat x (exch p) := by
    have h := exch_at (a := a) (exch p) x
    rw [exch2] at h; exact h
  rw [← e]; exact i

section Referents
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [K : Arr11 G Ax a b]
  (R S : Rl G a b) (α : Kls G (A1 a)) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
/-- **∗32·1**: αR⃗y .≡. α = x̂(xRy) [∗21·3 . (∗32·01)]. -/
theorem p32_1 : Pr G Ax (ofR R α y ≡ᶠ α ≐ R.hat.sec y hy) := q1 R.hat α hy
/-- **∗32·11**: x̂(xRy) = R⃗ʻy [∗32·1 . ∗30·3]; uncited: a change of scope by ∗12·1, x̂(xRy) being put for the letter x of ∗30·3. -/
theorem p32_11 : Pr G Ax (RrD R y (kIs (R.hat.sec y hy))) := q11 R.hat hy
include hy in
/-- **∗32·12**: E! R⃗ʻy [∗32·11 . ∗14·21]. -/
theorem p32_12 : Pr G Ax (RefE R.hat y) := q12 R.hat hy
/-- **∗32·13**: R⃗ʻy = x̂(xRy) [∗32·11 . ∗20·59]. -/
theorem p32_13 : Pr G Ax (RrD R y (isK (R.hat.sec y hy))) := q13 R.hat hy
/-- **∗32·132**: αR⃗y .≡. α = R⃗ʻy .≡. α = x̂(xRy) [∗32·1·13 . ∗20·57]; uncited: ∗20·59, since ∗20·57 has the class first. -/
theorem p32_132 [RdC Ax α] : Pr G Ax ((ofR R α y ≡ᶠ RrD R y (kIs α)) ⋏ (RrD R y (kIs α) ≡ᶠ α ≐ R.hat.sec y hy)) := q132 R.hat α hy
/-- **∗32·14**: R⃗ = S⃗ .≡. R = S. -/
theorem p32_14 [RdC Ax R] [RdC Ax S] : Pr G Ax (eqRef R.arr S.arr ≡ᶠ R ≐ S) := iff_syll Ea.cc (q14 R.hat S.hat) (iff_comm' Ea.cc ((wR (Ax := Ax)).iff R S)) -- the last line is ∗21·43
include hx hy in
/-- **∗32·18**: x ∈ R⃗ʻy .≡. xRy [∗32·13 . ∗20·33]; left out by the notice of p. 257: ∗20·57; uncited: ∗20·59. -/
theorem p32_18 : Pr G Ax (RrD R y (inAt a x) ≡ᶠ rat2 x y ∊R) := q18_at R.hat hy hx
include hy in
/-- **∗32·4** [∗30·21 . ∗32·18]. -/
theorem p32_4 (sy : HSymm G Ax a) (sR : HSubs G Ax a (R.yat y)) : Pr G Ax (elim (EDs R y) ≡ᶠ .conj (.ex a (inRef R.hat y)) (uniq a (inRef R.hat y))) := g4 R hy sy sR
include hy in
/-- **∗32·41**, p. 259 (`g41`). -/
theorem p32_41 (sy : HSymm G Ax a) : Pr G Ax (elim (EDs S y) ⊃ᶠ (RefEq R.hat S.hat y ≡ᶠ elim (DD R y S y))) := g41 R S hy sy
include hy in
/-- **∗32·42** [∗30·34 . ∗32·18]; left out: ∗20·43 (p. 221) and ∗20·57 (p. 257), but the identity ∗32·13 is not cited either. -/
theorem p32_42 : Pr G Ax (RefEq R.hat S.hat y ⊃ᶠ (elim (EDs R y) ≡ᶠ elim (EDs S y))) := g42 R S hy
end Referents

section Relata
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pb : PrA (A1 b)] [Pz : PrA (Xs b a)] [E0 : Cal G Ax (A2 a b)] [Eb : Cal G Ax (A1 b)] [Ez : Cal G Ax (Xs b a)] [C : Conv11 G Ax a b] [K' : Arr11 G Ax b a]
  (R S : Rl G a b) (β : Kls G (A1 b)) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
omit E0 in
/-- **∗32·101**: βR⃖x .≡. β = ŷ(xRy) [∗21·3 . (∗32·02)]. -/
theorem p32_101 : Pr G Ax (ofL R β x ≡ᶠ β ≐ R.cnv.sec x hx) := q1 R.cnv β hx
omit E0 in
/-- **∗32·111**: ŷ(xRy) = R⃖ʻx [∗32·101 . ∗30·3]; uncited: the change of scope, as at ·11. -/
theorem p32_111 : Pr G Ax (RlD R x (kIs (R.cnv.sec x hx))) := q11 R.cnv hx
include hx in
omit E0 in
/-- **∗32·121**: E! R⃖ʻx [∗32·111 . ∗14·21]. -/
theorem p32_121 : Pr G Ax (RefE R.cnv x) := q12 R.cnv hx
omit E0 in
/-- **∗32·131**: R⃖ʻx = ŷ(xRy) [∗32·111 . ∗20·59]. -/
theorem p32_131 : Pr G Ax (RlD R x (isK (R.cnv.sec x hx))) := q13 R.cnv hx
omit E0 in
/-- **∗32·133**: βR⃖x .≡. β = R⃖ʻx .≡. β = ŷ(xRy) [∗32·101·131 . ∗20·57]; uncited: ∗20·59, as at ·132. -/
theorem p32_133 [RdC Ax β] : Pr G Ax ((ofL R β x ≡ᶠ RlD R x (kIs β)) ⋏ (RlD R x (kIs β) ≡ᶠ β ≐ R.cnv.sec x hx)) := q132 R.cnv β hx
/-- **∗32·15**: R⃖ = S⃖ .≡. R = S ["Similar proof"]. -/
theorem p32_15 [RdC Ax R] [RdC Ax S] : Pr G Ax (eqRef R.arl S.arl ≡ᶠ R ≐ S) := iff_syll Eb.cc (q14 R.cnv S.cnv) (iff_comm' Eb.cc ((wL (Ax := Ax)).iff R S))
include hx hy in
omit E0 in
/-- **∗32·181**: y ∈ R⃖ʻx .≡. xRy [∗32·131 . ∗20·33]; as at ·18. -/
theorem p32_181 : Pr G Ax (RlD R x (inAt b y) ≡ᶠ rat2 x y ∊R) := by
  have k := q18_at (Ax := Ax) R.cnv hx hy
  have e : rat2 y x R.cnv.f = rat2 x y ∊R := cv_at R y x
  rwa [e] at k
end Relata

section Both2
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Px : PrA (Xs a b)] [Pz : PrA (Xs b a)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)]
  [Ex : Cal G Ax (Xs a b)] [Ez : Cal G Ax (Xs b a)] [C : Conv11 G Ax a b] [K : Arr11 G Ax a b] [K' : Arr11 G Ax b a] (R S : Rl G a b) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
/-- **∗32·16**: R⃗ = S⃗ .≡. R⃖ = S⃖ .≡. R = S [∗32·14·15]. -/
theorem p32_16 [RdC Ax R] [RdC Ax S] : Pr G Ax ((eqRef R.arr S.arr ≡ᶠ eqRef R.arl S.arl) ⋏ (eqRef R.arl S.arl ≡ᶠ R ≐ S)) :=
  lin1 Ea.cc (p32_14 R S) fun _ => lin1 Ea.cc (p32_15 R S) fun _ => lin0 (by sig) (by prop)
include hx hy in
/-- **∗32·182**: x ∈ R⃗ʻy .≡. y ∈ R⃖ʻx [∗32·18·181]. -/
theorem p32_182 : Pr G Ax (RrD R y (inAt a x) ≡ᶠ RlD R x (inAt b y)) := iff_syll Ea.cc (p32_18 R hx hy) (iff_comm' Ea.cc (p32_181 R hx hy))
include hx hy in
/-- **∗32·19**: R ⋐ S .⊃. R⃗ʻy ⊂ S⃗ʻy . R⃖ʻx ⊂ S⃖ʻx, p. 258, line by line. -/
theorem p32_19 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ inRef S.hat y) ⋏ allN (A1 b) (inRef R.cnv x ⊃ᶠ inRef S.cnv x)) := by
  have t : TY G (pushN (A2 a b) rnil) (∊R ⊃ᶠ ∊S) := by oks
  have l1 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 a) (inRef R.hat y ⊃ᶠ inRef S.hat y)) := s_impT Ea.cc (at_y (Ax := Ax) hy t).2 (q19 R.hat S.hat hy) -- (1)
  have l2 : Pr G Ax (R ⋐ S ⊃ᶠ allN (A1 b) (inRef R.cnv x ⊃ᶠ inRef S.cnv x)) := s_impT Ea.cc (at_fst t hx) (q19 R.cnv S.cnv hx) -- (2)
  exact lin1 Ea.cc l1 fun _ => lin1 Ea.cc l2 fun _ => lin0 (by sig) (by prop)
end Both2

section Sg
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Py : PrA (Ys a b a b)] [E0 : Cal G Ax (A2 a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ey : Cal G Ax (Ys a b a b)]
  [K : Arr11 G Ax a b] [w : Sg11 (wR (G := G) (Ax := Ax) (a := a) (b := b))] (A : Rl G (cl (A1 a)) b) (R S : Rl G a b) [r : RdC Ax R] {y : Nat} (hy : G y = some b)
/-- sg, for relations of the types a and b. -/
abbrev sgW (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [Cal G Ax (A2 a b)] : Arr G Ax a b a b := wR
omit K in
/-- **∗32·2**: A sg R .≡. A = R⃗ [∗21·3 . (∗32·03)]; uncited: the scope of R (`sg_scope`), by ∗12·11. -/
theorem p32_2 : Pr G Ax (isSg (sgW G Ax a b) A R ≡ᶠ eqRef A R.arr) := g2 _ A R
/-- **∗32·21**: R⃗ = sgʻR [∗32·2 . ∗30·3]; uncited: a change of scope by ∗12·11, as at ·11. -/
theorem p32_21 : Pr G Ax (SgD (sgW G Ax a b) R (visV (So a) (Xs a b) R.arr.f)) := g21 _ R
/-- **∗32·22**: E! sgʻR [∗32·21 . ∗14·21]. -/
theorem p32_22 : Pr G Ax (SgE (sgW G Ax a b) R) := g22 _ R
/-- **∗32·23**: sgʻR = R⃗ [∗32·21 . ∗21·2·57]. -/
theorem p32_23 : Pr G Ax (SgD (sgW G Ax a b) R (isV (So a) (Xs a b) R.arr.f)) := g23 _ R
/-- **∗32·25**: A sg R .≡. A = sgʻR [∗30·4 . ∗32·22]; uncited: the scope of A, by ∗12·11, if A is any relation. -/
theorem p32_25 [RdC Ax A] : Pr G Ax (isSg (sgW G Ax a b) A R ≡ᶠ SgD (sgW G Ax a b) R (visV (So a) (Xs a b) A.f)) := g25 _ A R
omit r in
/-- **∗32·3**: {sgʻ(R ∩̇ S)}ʻy = R⃗ʻy ∩ S⃗ʻy, p. 259, line by line (`g3`); uncited: ∗21·57 at sgʻ(R ∩̇ S), and ∗20·15. -/
theorem p32_3 : Pr G Ax (SgY (sgW G Ax a b) (R ∩ᶜ S) y (isK (capY R.hat S.hat hy))) := haveI : RdC Ax (R ∩ᶜ S) := ⟨E0.cap R S⟩; g3 R.hat S.hat hy (sgW G Ax a b) (R ∩ᶜ S) (fcap R S) -- ∗23·33
omit r in
/-- **∗32·32**: {sgʻ(R ⊍ S)}ʻy = R⃗ʻy ∪ S⃗ʻy. -/
theorem p32_32 : Pr G Ax (SgY (sgW G Ax a b) (R ∪ᶜ S) y (isK (cupY R.hat S.hat hy))) := haveI : RdC Ax (R ∪ᶜ S) := ⟨E0.cup R S⟩; g32 R.hat S.hat hy (sgW G Ax a b) (R ∪ᶜ S) (fcup R S) -- ∗23·34
omit r in
/-- **∗32·34**: {sgʻ(∸R)}ʻy = −R⃗ʻy. -/
theorem p32_34 : Pr G Ax (SgY (sgW G Ax a b) (−ᶜR) y (isK (negY R.hat hy))) := haveI : RdC Ax (−ᶜR) := ⟨E0.neg R⟩; g34 R.hat hy (sgW G Ax a b) (−ᶜR) (fneg R) -- ∗23·35
end Sg

section Gs
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pb : PrA (A1 b)] [Pz : PrA (Xs b a)] [Pw : PrA (Ys b a a b)] [E0 : Cal G Ax (A2 a b)] [Eb : Cal G Ax (A1 b)] [Ez : Cal G Ax (Xs b a)]
  [Ew : Cal G Ax (Ys b a a b)] [C : Conv11 G Ax a b] [K' : Arr11 G Ax b a] [w' : Sg11 (wL (G := G) (Ax := Ax) (a := a) (b := b))] (B : Rl G (cl (A1 b)) a) (R S : Rl G a b) [r : RdC Ax R] {x : Nat} (hx : G x = some a)
/-- gs, for relations of the types a and b. -/
abbrev gsW (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A2 b a)] [Cal G Ax (A2 a b)] : Arr G Ax b a a b := wL
omit C K' in
/-- **∗32·201**: A gs R .≡. A = R⃖ [∗21·3 . (∗32·04)]; uncited: the scope of R. -/
theorem p32_201 : Pr G Ax (isSg (gsW G Ax a b) B R ≡ᶠ eqRef B R.arl) := g2 _ B R
/-- **∗32·211**: R⃖ = gsʻR [∗32·201 . ∗30·3]; uncited: the same. -/
theorem p32_211 : Pr G Ax (SgD (gsW G Ax a b) R (visV (So b) (Xs b a) R.arl.f)) := g21 _ R
/-- **∗32·221**: E! gsʻR [∗32·211 . ∗14·21]. -/
theorem p32_221 : Pr G Ax (SgE (gsW G Ax a b) R) := g22 _ R
/-- **∗32·231**: gsʻR = R⃖ [∗32·211 . ∗21·2·57]. -/
theorem p32_231 : Pr G Ax (SgD (gsW G Ax a b) R (isV (So b) (Xs b a) R.arl.f)) := g23 _ R
/-- **∗32·251**: A gs R .≡. A = gsʻR [∗30·4 . ∗32·221]; uncited: the same. -/
theorem p32_251 [RdC Ax B] : Pr G Ax (isSg (gsW G Ax a b) B R ≡ᶠ SgD (gsW G Ax a b) R (visV (So b) (Xs b a) B.f)) := g25 _ B R
omit r in
/-- **∗32·31**: {gsʻ(R ∩̇ S)}ʻx = R⃖ʻx ∩ S⃖ʻx. -/
theorem p32_31 : Pr G Ax (SgY (gsW G Ax a b) (R ∩ᶜ S) x (isK (capY R.cnv S.cnv hx))) := haveI : RdC Ax (R ∩ᶜ S) := ⟨E0.cap R S⟩; g3 R.cnv S.cnv hx (gsW G Ax a b) (R ∩ᶜ S) (swapped (fcap R S))
omit r in
/-- **∗32·33**: {gsʻ(R ⊍ S)}ʻx = R⃖ʻx ∪ S⃖ʻx. -/
theorem p32_33 : Pr G Ax (SgY (gsW G Ax a b) (R ∪ᶜ S) x (isK (cupY R.cnv S.cnv hx))) := haveI : RdC Ax (R ∪ᶜ S) := ⟨E0.cup R S⟩; g32 R.cnv S.cnv hx (gsW G Ax a b) (R ∪ᶜ S) (swapped (fcup R S))
omit r in
/-- **∗32·35**: {gsʻ(∸R)}ʻx = −R⃖ʻx. -/
theorem p32_35 : Pr G Ax (SgY (gsW G Ax a b) (−ᶜR) x (isK (negY R.cnv hx))) := haveI : RdC Ax (−ᶜR) := ⟨E0.neg R⟩; g34 R.cnv hx (gsW G Ax a b) (−ᶜR) (swapped (fneg R))
end Gs

section Cnv
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [E0 : Cal G Ax (A2 a b)] [E1 : Cal G Ax (A2 b a)] [C : Conv11 G Ax a b] (R : Rl G a b) [r : RdC Ax R]
/-- **∗32·24**: sgʻR̆ = gsʻR, p. 258, line by line (`g24`); uncited: ∗21·57 where sgʻR̆ and gsʻR stand for relations, and ∗20·25 after ∗20·15. -/
theorem p32_24 [Pb : PrA (A1 b)] [Pz : PrA (Xs b a)] [Py : PrA (Ys b a b a)] [Pw : PrA (Ys b a a b)] [Eb : Cal G Ax (A1 b)] [Ez : Cal G Ax (Xs b a)] [Ey : Cal G Ax (Ys b a b a)] [Ew : Cal G Ax (Ys b a a b)]
    [K' : Arr11 G Ax b a] [Sg11 (sgW G Ax b a)] [Sg11 (gsW G Ax a b)] : Pr G Ax (SgEq (sgW G Ax b a) R.cnv (gsW G Ax a b) R) :=
  g24 _ R.cnv _ R (f31_11 R).2
/-- **∗32·241**: gsʻR̆ = sgʻR ["Similar proof"]. -/
theorem p32_241 [C' : Conv11 G Ax b a] [Pa : PrA (A1 a)] [Px : PrA (Xs a b)] [Py : PrA (Ys a b a b)] [Pw : PrA (Ys a b b a)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [Ey : Cal G Ax (Ys a b a b)] [Ew : Cal G Ax (Ys a b b a)]
    [K : Arr11 G Ax a b] [Sg11 (sgW G Ax a b)] [Sg11 (gsW G Ax b a)] : Pr G Ax (SgEq (gsW G Ax b a) R.cnv (sgW G Ax a b) R) := by
  have k := (swapped (Ax := Ax) (f31_11 (Ax := Ax) R)).2
  have e : exch (∊R.cnv ≡ᶠ R.cv) = (R.cnv.cnv.f ≡ᶠ R.hat.f) := by
    show RF.iff (exch _) (exch (exch _)) = _
    rw [exch2]; rfl
  rw [e] at k
  exact g24 _ R.cnv _ R k
end Cnv

/-! ### The definitions, written out -/
section Defs
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b a)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)]
omit P1 Pb in
/-- **∗32·01**: R⃗ = α̂ŷ{α = x̂(xRy)}. In "α = x̂(xRy)" α is determined by the function that is the loose variable 1, y is the variable 0; within "=" x comes before y and is the variable 0. -/
theorem star32_01 (R : Rl G a b) : R.arr.f = Cl0 (A1 a) (rapply rotA ∊R) (identT (cl (A1 a)) (bound 2) (bound 0)) := rfl
omit Pa in
/-- **∗32·02**: R⃖ = β̂x̂{β = ŷ(xRy)}. -/
theorem star32_02 (R : Rl G a b) : R.arl.f = Cl0 (A1 b) (rapply rotA (exch ∊R)) (identT (cl (A1 b)) (bound 2) (bound 0)) := rfl
omit P1 Pb in
/-- **∗32·03**: sg = ÂR̂(A = R⃗); and what "A = R⃗" is at names: A = R⃗ by ∗21·08. -/
theorem star32_03 [Px : PrA (Xs a b)] [E0 : Cal G Ax (A2 a b)] {g h : Nat} (hh : G h = some (cl (A2 a b))) :
    rat2 g h (SG (sgW G Ax a b)).f = ClS (So a) (Xs a b) (Kls.arr (Kls.var (A2 a b) h hh)).f (identT (cl (Xs a b)) (free g) (bound 0)) := by
  show rat h (rapply (under (openA (free g))) (sgF a b _)) = _
  rw [open_sgF, open_sgF2 _ hh]; rfl
omit Pa in
/-- **∗32·04**: gs = ÂR̂(A = R⃖). -/
theorem star32_04 [Pz : PrA (Xs b a)] [E0 : Cal G Ax (A2 a b)] {g h : Nat} (hh : G h = some (cl (A2 a b))) :
    rat2 g h (SG (gsW G Ax a b)).f = ClS (So b) (Xs b a) (Kls.arl (Kls.var (A2 a b) h hh)).f (identT (cl (Xs b a)) (free g) (bound 0)) := by
  show rat h (rapply (under (openA (free g))) (sgF b a _)) = _
  rw [open_sgF, open_sgF2 _ hh]; rfl
end Defs
end M3

#print axioms M3.ty_sectF
#print axioms M3.apply_sectF
#print axioms M3.sect_at
#print axioms M3.open_So
#print axioms M3.q_more1
#print axioms M3.q_more2
#print axioms M3.ty_sgF
#print axioms M3.by_iff
#print axioms M3.s_iff1
#print axioms M3.ty_refV
#print axioms M3.open_refV
#print axioms M3.Lso
#print axioms M3.q1
#print axioms M3.q1_all
#print axioms M3.q11
#print axioms M3.q12
#print axioms M3.q13
#print axioms M3.q13_all
#print axioms M3.ref_put
#print axioms M3.q132
#print axioms M3.ty_inAt
#print axioms M3.open_inAt
#print axioms M3.ty_xIn
#print axioms M3.open_xIn
#print axioms M3.put_x
#print axioms M3.put_xall
#print axioms M3.put_33
#print axioms M3.ty_inRef
#print axioms M3.q18
#print axioms M3.q18_at
#print axioms M3.at_y
#print axioms M3.at_yf
#print axioms M3.q19
#print axioms M3.ok_eqRef
#print axioms M3.ty_So
#print axioms M3.exch_at
#print axioms M3.open_eqSec
#print axioms M3.ty_eqSec
#print axioms M3.q14
#print axioms M3.sect_ext
#print axioms M3.ty_sgV
#print axioms M3.open_sgV
#print axioms M3.open_sgF
#print axioms M3.open_sgF2
#print axioms M3.ok_isSg
#print axioms M3.sg_scope
#print axioms M3.g2
#print axioms M3.g2_all
#print axioms M3.g21
#print axioms M3.g22
#print axioms M3.g21_all
#print axioms M3.g23
#print axioms M3.g23_all
#print axioms M3.g25
#print axioms M3.fI
#print axioms M3.open3
#print axioms M3.open_relK
#print axioms M3.ty_relK
#print axioms M3.ty_xDD
#print axioms M3.open_xDD
#print axioms M3.putK
#print axioms M3.putK_all
#print axioms M3.putK_43
#print axioms M3.g24
#print axioms M3.ty_sgY
#print axioms M3.sgY_all
#print axioms M3.sgY_13
#print axioms M3.sec_3
#print axioms M3.lines_3
#print axioms M3.g3
#print axioms M3.g32
#print axioms M3.g34
#print axioms M3.ok_RefEq
#print axioms M3.ref_43
#print axioms M3.ref_18
#print axioms M3.uniq_iff
#print axioms M3.g4
#print axioms M3.g42
#print axioms M3.g41
#print axioms M3.at_fst
#print axioms M3.p32_1
#print axioms M3.p32_11
#print axioms M3.p32_12
#print axioms M3.p32_13
#print axioms M3.p32_132
#print axioms M3.p32_14
#print axioms M3.p32_18
#print axioms M3.p32_4
#print axioms M3.p32_41
#print axioms M3.p32_42
#print axioms M3.p32_101
#print axioms M3.p32_111
#print axioms M3.p32_121
#print axioms M3.p32_131
#print axioms M3.p32_133
#print axioms M3.p32_15
#print axioms M3.p32_181
#print axioms M3.p32_16
#print axioms M3.p32_182
#print axioms M3.p32_19
#print axioms M3.p32_2
#print axioms M3.p32_21
#print axioms M3.p32_22
#print axioms M3.p32_23
#print axioms M3.p32_25
#print axioms M3.p32_3
#print axioms M3.p32_32
#print axioms M3.p32_34
#print axioms M3.p32_201
#print axioms M3.p32_211
#print axioms M3.p32_221
#print axioms M3.p32_231
#print axioms M3.p32_251
#print axioms M3.p32_31
#print axioms M3.p32_33
#print axioms M3.p32_35
#print axioms M3.p32_24
#print axioms M3.p32_241
#print axioms M3.star32_01
#print axioms M3.star32_02
#print axioms M3.star32_03
#print axioms M3.star32_04
