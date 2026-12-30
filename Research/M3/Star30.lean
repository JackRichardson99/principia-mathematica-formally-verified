import Research.M3.Star25
import Research.M3.Star14Complete
import Research.M3.Star14PrintedPairs
import Research.M3.Star14PrintedScope
/-
∗30, descriptive functions (pp. 245–250), in printed order.
Experimental, AI-drafted, provisional. Codex's reviews of 29 and 30 December 2026 read this file and the records of ∗30, without running Lean; nothing here is independently verified.

PM print the demonstrations of ∗30: lines at ·341 ·37 ·41 ·5 ·501, references at the other 26. Each `p30_N` follows its own
demonstration, and nothing is taken over from ∗22 to ∗25 by analogy. What the print leaves out is marked "uncited".

  `R.yat y`    xRy as a function of x, y a real variable          `R.cv`    the same, y being the loose variable beyond x
  `R.xat x`    xRy as a function of y, x a real variable
  `Dsc R y ψ`  **∗30·01**: [Rʻy] . ψ(Rʻy), that is [(ιx)(xRy)] . ψ(ιx)(xRy)       `EDs R y`   E! Rʻy
  `xPQ P Q z`  xP(Qʻz) as a function of x, that is [Qʻz] . xP(Qʻz), the scope being the smallest
  `Dsc2 P Q z ψ`  **∗30·02**: [PʻQʻz] . ψ(PʻQʻz); Pʻ(Qʻz) is eliminated first and Qʻz after it, as PM direct (pp. 246–248)       `EDs2 P Q z`  E! PʻQʻz

There is no term "Rʻy" here, as there is none "(ιx)(φx)" in `Descriptions`: only propositions in which it occurs, each with its scope. `elim`
puts the definientia ∗14·01·02. xRy is ∗21·02 at the function that determines R (`Kls.mem`).

Premisses, where a route asks for them: `HSymm` is ∗13·16; `HSubs … χ` is ∗13·101 at χ; `Subs2 Ax R` is ∗13·101 at xRy, for x and for y;
`RdC Ax R` is ∗12·11 at the letter R.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## Steps of ∗1 to ∗5, for propositions of any form -/
section Steps
variable (cl : Closed Predicative G Ax) {p q r s t u v w x y : RF}
theorem ok_imp : OK G (.imp p q) ↔ OK G p ∧ OK G q := Iff.rfl
theorem ok_neg' : OK G (.neg p) ↔ OK G p := Iff.rfl
theorem ok_conj : OK G (.conj p q) ↔ OK G p ∧ OK G q := Iff.rfl
theorem ok_iff : OK G (.iff p q) ↔ (OK G p ∧ OK G q) ∧ OK G q ∧ OK G p := Iff.rfl
macro "sig" : tactic => `(tactic| (simp only [M3.ok_imp, M3.ok_conj, M3.ok_iff, M3.ok_neg'] at *; simp_all))
include cl
theorem s_iffT (h : Pr G Ax (.iff p q)) (k : Pr G Ax (.iff q r)) : Pr G Ax (.iff p r) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_iffS (h : Pr G Ax (.iff p q)) : Pr G Ax (.iff q p) := lin1 cl h fun _ => lin0 (by sig) (by prop)
theorem s_impT (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp q r)) : Pr G Ax (.imp p r) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_half (h : Pr G Ax (.imp r (.iff p q))) (k : Pr G Ax (.imp s r)) : Pr G Ax (.imp s (.imp p q)) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_two (h : Pr G Ax (.imp r (.imp p q))) (k : Pr G Ax (.imp s (.imp q p))) (l : Pr G Ax (.iff r s)) : Pr G Ax (.imp r (.iff p q)) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin1 cl l fun _ => lin0 (by sig) (by prop)
theorem s_ass (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp r (.iff q s))) : Pr G Ax (.imp (.conj p r) s) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_hyp (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp (.conj q r) s)) : Pr G Ax (.imp (.conj p r) s) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_com (h : Pr G Ax (.imp p (.imp q r))) : Pr G Ax (.imp q (.imp p r)) := lin1 cl h fun _ => lin0 (by sig) (by prop)
theorem s_mid (h : Pr G Ax (.imp (.conj p q) r)) (k : Pr G Ax (.imp s (.imp t p))) : Pr G Ax (.imp (.conj t q) (.imp s r)) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
/-- ∗30·41, line (2) at x and y. -/
theorem s_41 (h1 : Pr G Ax (.imp p q)) (h2 : Pr G Ax (.imp p r)) (k1 : Pr G Ax (.imp (.conj s q) t)) (k2 : Pr G Ax (.imp (.conj t u) s)) (k3 : Pr G Ax (.iff q u))
    (k4 : Pr G Ax (.imp r (.iff s v))) (k5 : Pr G Ax (.imp x (.iff t w))) (k6 : Pr G Ax (.imp u x)) : Pr G Ax (.imp p (.iff v w)) :=
  lin1 cl h1 fun _ => lin1 cl h2 fun _ => lin1 cl k1 fun _ => lin1 cl k2 fun _ => lin1 cl k3 fun _ => lin1 cl k4 fun _ => lin1 cl k5 fun _ => lin1 cl k6 fun _ => lin0 (by sig) (by prop)
/-- ∗30·501, the last step, ∗14·122·202 at c. -/
theorem s_501 (h : Pr G Ax (.conj (.iff p (.conj q r)) y)) (k : Pr G Ax (.iff s p)) (ot : OK G t) (ou : OK G u) : Pr G Ax (.iff (.conj t (.conj (.conj r q) u)) (.conj (.conj t s) u)) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
omit cl in
theorem s_perm (op : OK G p) (oq : OK G q) (or : OK G r) : Pr G Ax (.iff (.conj (.conj q p) r) (.conj r (.conj p q))) := lin0 (by sig) (by prop)
theorem s_turn (h : Pr G Ax (.imp p (.iff q r))) : Pr G Ax (.imp p (.iff r q)) := lin1 cl h fun _ => lin0 (by sig) (by prop)
theorem s_both (h : Pr G Ax (.imp p (.iff q r))) (k : Pr G Ax (.imp s (.iff t r))) : Pr G Ax (.imp (.conj p s) (.iff q t)) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_247 (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.iff r p)) (l : Pr G Ax (.imp s (.iff q t))) : Pr G Ax (.imp (.conj s r) t) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin1 cl l fun _ => lin0 (by sig) (by prop)
theorem s_not (h : Pr G Ax (.imp p (.neg q))) : Pr G Ax (.imp q (.neg p)) := lin1 cl h fun _ => lin0 (by sig) (by prop)
theorem s_null (h : Pr G Ax (.iff p q)) (k : Pr G Ax (.imp p r)) (l : Pr G Ax (.imp r (.neg s))) (m : Pr G Ax s) : Pr G Ax (.neg q) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin1 cl l fun _ => lin1 cl m fun _ => lin0 (by sig) (by prop)
theorem s_deny (h : Pr G Ax p) (k : Pr G Ax (.neg q)) : Pr G Ax (.neg (.imp p q)) := lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_36 (h : Pr G Ax (.imp p q)) (k : Pr G Ax (.imp r (.iff q s))) : Pr G Ax (.imp (.conj r p) s) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
theorem s_42 (h : Pr G Ax (.iff p (.conj q r))) : Pr G Ax (.imp q (.iff p r)) := lin1 cl h fun _ => lin0 (by sig) (by prop)
theorem s_join (h1 : Pr G Ax (.imp p q)) (h2 : Pr G Ax (.imp p r)) (h3 : Pr G Ax (.imp q s)) (h4 : Pr G Ax (.imp s (.imp r t))) (h5 : Pr G Ax (.imp (.conj q t) p)) : Pr G Ax (.iff p (.conj q t)) :=
  lin1 cl h1 fun _ => lin1 cl h2 fun _ => lin1 cl h3 fun _ => lin1 cl h4 fun _ => lin1 cl h5 fun _ => lin0 (by sig) (by prop)
theorem s_fac (h : Pr G Ax (.iff p q)) (k : Pr G Ax (.iff r s)) (l : Pr G Ax (.imp t (.iff q s))) (o : OK G u) : Pr G Ax (.imp t (.iff (.conj u p) (.conj u r))) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin1 cl l fun _ => lin0 (by sig) (by prop)
theorem s_fact (h : Pr G Ax (.conj (.iff p (.conj q r)) y)) (k : Pr G Ax (.iff (.conj (.conj q r) s) t)) : Pr G Ax (.iff (.conj p s) t) :=
  lin1 cl h fun _ => lin1 cl k fun _ => lin0 (by sig) (by prop)
end Steps

/-! ## 1. xRy with one argument given -/

/-- xRy as a function of x. -/
def Kls.yat (R : Kls G (A2 a b)) (y : Nat) : RF := rat y R.mem
/-- xRy as a function of y. -/
def Kls.xat (R : Kls G (A2 a b)) (x : Nat) : RF := rapply (under (openA (free x))) R.mem
/-- xRy with x the first loose variable and y the second. -/
def Kls.cv (R : Kls G (A2 a b)) : RF := exch R.mem

section Open
variable (R : Rl G a b)
theorem ty_yat [PrA (A2 a b)] {y : Nat} (hy : G y = some b) : TY G (rpush a rnil) (R.yat y) := qtyped_apply (open_maps hy) (tyM R)
theorem ty_xat [PrA (A2 a b)] {x : Nat} (hx : G x = some a) : TY G (rpush b rnil) (R.xat x) := q_at (tyM R) hx
theorem ty_cv [PrA (A2 a b)] : TY G (rpush a (rpush b rnil)) R.cv := q_swap (tyM R)
theorem open_Rcv (y : Nat) : rapply (under (openA (free y))) R.cv = R.yat y :=
  rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
theorem yat_xy (x y : Nat) : rat x (R.yat y) = rat2 x y R.mem := open_swap x y _
theorem xat_yx (x y : Nat) : rat y (R.xat x) = rat x (R.yat y) := (yat_xy R x y).symm
theorem r_bindG (s : Action) (q : Q) (a : RTy) (p : RF) : rapply s (.bind q a p) = .bind q a (rapply (under s) p) := rfl
theorem open_isThe (s : Action) (a : RTy) (p : RF) : rapply (under s) (isThe a p) = isThe a (rapply (under s) p) := by
  simp only [r_bindG, r_neg, r_disj, lift1_under]; rfl
/-- `isThe` under further loose variables. -/
theorem q_isTheB (pa : Predicative a) {B : RCtx} {p : RF} (h : TY G (rpush a B) p) : TY G (rpush a B) (isThe a p) :=
  have i : TY G (rpush a (rpush a B)) (identT a (bound 0) (bound 1)) := q_ident pa (.idx rfl) (.idx rfl)
  ⟨pa, ⟨q_lift h a, i⟩, i, q_lift h a⟩
end Open
/-- Compute the substitution of names in what is made of xRy. -/
macro "opx" : tactic => `(tactic| simp only [M3.elim, M3.rat, M3.r_bindG, M3.r_neg, M3.r_disj, M3.r_ident, M3.lift1_under, M3.open_lift1, M3.open_lift2, M3.lift2_under, M3.under_shift, M3.ratShift, M3.open_Rcv])

theorem Ez_at (a : RTy) (φ : RF) (x : Nat) : rat x (Ez a φ) = Ds a φ (identT a (free x) (bound 0)) := by opx; rfl

/-! ## 2. Definitions -/

/-- **∗30·01**: Rʻy = (ιx)(xRy). By the note on p. 246: [Rʻy] . f(Rʻy) .=. [(ιx)(xRy)] . f{(ιx)(xRy)}. -/
def Dsc (R : Rl G a b) (y : Nat) (ψ : DF) : DF := .scope a (.base (R.yat y)) ψ
/-- E! Rʻy: "every typographical occurrence" is replaced (p. 249). -/
def EDs (R : Rl G a b) (y : Nat) : DF := .E a (.base (R.yat y))
/-- xP(Qʻz), a function of x: [Qʻz] . xP(Qʻz). -/
def dPQ (P : Rl G a b) (Q : Rl G b c) (z : Nat) : DF := .scope b (.base (lift1 (Q.yat z))) (.base P.mem)
/-- **∗30·02**: PʻQʻz = Pʻ(Qʻz), "Qʻz being treated as an ordinary symbol until Pʻ(Qʻz) has been eliminated" (p. 248). -/
def Dsc2 (P : Rl G a b) (Q : Rl G b c) (z : Nat) (ψ : DF) : DF := .scope a (dPQ P Q z) ψ
def EDs2 (P : Rl G a b) (Q : Rl G b c) (z : Nat) : DF := .E a (dPQ P Q z)
/-- `dPQ`, Qʻz eliminated too. -/
def xPQ (P : Rl G a b) (Q : Rl G b c) (z : Nat) : RF := elim (dPQ P Q z)

theorem star30_01 (R : Rl G a b) (y : Nat) (ψ : DF) : Dsc R y ψ = .scope a (.base (R.yat y)) ψ ∧ EDs R y = .E a (.base (R.yat y)) := ⟨rfl, rfl⟩
/-- What ∗30·02 comes to by ∗30·01 and ∗14·01, and by ∗14·02. -/
theorem star30_02 (P : Rl G a b) (Q : Rl G b c) (z : Nat) (ψ : RF) :
    elim (Dsc2 P Q z (.base ψ)) = .ex a (.conj (isThe a (.ex b (.conj (isThe b (lift1 (Q.yat z))) P.mem))) ψ) ∧
    elim (EDs2 P Q z) = .ex a (isThe a (.ex b (.conj (isThe b (lift1 (Q.yat z))) P.mem))) := ⟨rfl, rfl⟩
/-- [Rʻy] : [Sʻz] . f(Rʻy, Sʻz); in f the first is the variable 1 and the second the variable 0. Rʻy = Sʻz, when f is =. -/
def Dsc12 (R : Rl G a b) (y : Nat) (S : Rl G c d) (z : Nat) (f : RF) : DF := .scope a (.base (R.yat y)) (.scope c (.base (lift1 (S.yat z))) (.base f))
/-- Rʻy = Sʻz. -/
def DD (R : Rl G a b) (y : Nat) (S : Rl G a d) (z : Nat) : DF := dd a (R.yat y) (S.yat z)
/-- x = Rʻy, and Rʻy = x. -/
def eqR (x : Nat) (R : Rl G a b) (y : Nat) : DF := eqD a (R.yat y) x
def Req (R : Rl G a b) (y x : Nat) : DF := dEq a (R.yat y) x

/-! ## 3. ∗30·1 to ·36 -/

section Props
variable [P0 : PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (R S : Rl G a b) {y : Nat} (hy : G y = some b)
include cc hy
omit cc in
/-- **∗30·1** [∗4·2 . (∗30·01)]: [Rʻy] . f(Rʻy) .≡. [(ιx)(xRy)] . f(ιx)(xRy). -/
theorem p30_1 {f : RF} (hf : TY G (rpush a rnil) f) : Pr G Ax (elim (.iff (Dsc R y (.base f)) (.scope a (.base (R.yat y)) (.base f)))) := by
  have pa : Predicative a := P0.pa.1
  have t := q_isThe pa (ty_yat R hy)
  show Pr G Ax (.iff (.ex a (.conj (isThe a (R.yat y)) f)) (.ex a (.conj (isThe a (R.yat y)) f)))
  exact line []
/-- **∗30·11** [∗30·1 . ∗14·1]: [Rʻy] . f(Rʻy) .≡: (∃b) : xRy .≡ₓ. x = b : fb. -/
theorem p30_11 {f : RF} (hf : TY G (rpush a rnil) f) : Pr G Ax (elim (.iff (Dsc R y (.base f)) (.base (.ex a (.conj (isThe a (R.yat y)) f))))) := by
  have pa : Predicative a := P0.pa.1
  have t := q_isThe pa (ty_yat R hy)
  have l1 := p30_1 (Ax := Ax) R hy hf
  have l2 := (route_1 (Ax := Ax) pa (ty_yat R hy) hf).1
  simp only [elim, Dsc] at l1 l2 ⊢
  exact line [l1, l2]
section Scope
variable {χ p : RF} (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) (hp : OK G p)
include rich hχ hp
section
include sy sχ
/-- **∗30·12** [∗14·31]: E! Rʻy .⊃:. [Rʻy] . p ∨ χ(Rʻy) .≡: p .∨. [Rʻy] . χ(Rʻy). -/
theorem p30_12 : Pr G Ax (elim (.imp (EDs R y) (.iff (Dsc R y (.disj (.base (rshift p)) (.base χ))) (.disj (.base p) (Dsc R y (.base χ)))))) :=
  p14_31 rich cc P0.pa.1 (ty_yat R hy) sy hχ sχ hp
omit hp in
/-- **∗30·13** [∗14·32]: E! Rʻy .⊃:. [Rʻy] . ∼χ(Rʻy) .≡. ∼{[Rʻy] . χ(Rʻy)}. ∗14·32 has ≡ for this ⊃. -/
theorem p30_13 : Pr G Ax (elim (.imp (EDs R y) (.iff (Dsc R y (.neg (.base χ))) (.neg (Dsc R y (.base χ)))))) := by
  have pa : Predicative a := P0.pa.1
  have t := q_isThe pa (ty_yat R hy)
  have l := p14_32 rich cc pa (ty_yat R hy) sy hχ sχ
  simp only [elim, Dsc, EDs] at l ⊢
  exact line [l]
/-- **∗30·14** [∗14·33]: … [Rʻy] . p ⊃ χ(Rʻy) .≡: p .⊃. [Rʻy] . χ(Rʻy). -/
theorem p30_14 : Pr G Ax (elim (.imp (EDs R y) (.iff (Dsc R y (.imp (.base (rshift p)) (.base χ))) (.imp (.base p) (Dsc R y (.base χ)))))) :=
  p14_33 rich cc P0.pa.1 (ty_yat R hy) sy hχ sχ hp
/-- **∗30·141** [∗14·331]: … [Rʻy] . χ(Rʻy) ⊃ p .≡: [Rʻy] . χ(Rʻy) .⊃. p. -/
theorem p30_141 : Pr G Ax (elim (.imp (EDs R y) (.iff (Dsc R y (.imp (.base χ) (.base (rshift p)))) (.imp (Dsc R y (.base χ)) (.base p))))) :=
  p14_331 rich cc P0.pa.1 (ty_yat R hy) sy hχ sχ hp
/-- **∗30·142** [∗14·332]: … [Rʻy] . p ≡ χ(Rʻy) .≡: p .≡. [Rʻy] . χ(Rʻy). -/
theorem p30_142 : Pr G Ax (elim (.imp (EDs R y) (.iff (Dsc R y (.iff (.base (rshift p)) (.base χ))) (.iff (.base p) (Dsc R y (.base χ)))))) :=
  p14_332 rich cc P0.pa.1 (ty_yat R hy) sy hχ sχ hp
end
/-- **∗30·15** [∗14·34]: p : [Rʻy] . χ(Rʻy) :≡: [Rʻy] . p . χ(Rʻy). -/
theorem p30_15 : Pr G Ax (elim (.iff (.conj (.base p) (Dsc R y (.base χ))) (Dsc R y (.conj (.base (rshift p)) (.base χ))))) :=
  p14_34 rich cc P0.pa.1 (ty_yat R hy) hχ hp
end Scope
section Two
variable [P1 : PrA (A2 c d)] (S' : Rl G c d) {z : Nat} (hz : G z = some d) {f : RF} (hf : TY G (rpush c (rpush a rnil)) f)
include rich hz hf
/-- **∗30·16** [∗14·113]: [Rʻy] . f(Rʻy, Sʻz) .≡. [Sʻz] . f(Rʻy, Sʻz). -/
theorem p30_16 : Pr G Ax (elim (.iff (Dsc12 R y S' z f) (Dsc12 S' z R y (exch f)))) := by
  have pa : Predicative a := P0.pa.1; have pc : Predicative c := P1.pa.1
  have t := ty_yat R hy; have t' := ty_yat S' hz
  have tf := q_swap hf
  have l := p14_113 rich cc pa pc t t' hf
  have o := pr_ok cc l
  exact lin1 cc l fun _ => lin0 ⟨o, o.2, o.1⟩ (by intro v; simp only [elim, Dsc12, ↓pv_iff, ↓pv_imp]; exact Iff.symm)
/-- **∗30·17** [∗14·112]: [Rʻy] . f(Rʻy, Sʻz) .≡: (∃b,c) : xRy .≡ₓ. x = b : xSz .≡ₓ. x = c : f(b,c). -/
theorem p30_17 : Pr G Ax (elim (.iff (Dsc12 R y S' z f) (.base (pairEx a c (R.yat y) (S'.yat z) f)))) :=
  p14_112 rich cc P0.pa.1 P1.pa.1 (ty_yat R hy) (ty_yat S' hz) hf
end Two
include rich
/-- **∗30·18** [∗14·18]: E! Rʻy : (z) . φz :⊃. φ(Rʻy). -/
theorem p30_18 {φ : RF} (hφ : TY G (rpush a rnil) φ) : Pr G Ax (elim (.imp (.conj (EDs R y) (.base (.all a φ))) (Dsc R y (.base φ)))) := by
  have pa : Predicative a := P0.pa.1
  have t := q_isThe pa (ty_yat R hy)
  have l := p14_18 rich cc pa (ty_yat R hy) hφ
  simp only [elim, Dsc, EDs] at l ⊢
  exact line [l]
/-- **∗30·19** [∗14·15]: Rʻy = b .⊃: ψ(Rʻy) .≡. ψb. -/
theorem p30_19 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (Req R y x) (.iff (Dsc R y (.base ψ)) (.base (rat x ψ))))) :=
  p14_15 rich cc P0.pa.1 (ty_yat R hy) sy hψ sψ hx
omit rich cc in
/-- **∗30·2** [∗4·2 . ∗14·11 . (∗30·01)]: E! Rʻy .≡: (∃b) : xRy .≡ₓ. x = b. -/
theorem p30_2 : Pr G Ax (elim (.iff (EDs R y) (.base (.ex a (isThe a (R.yat y)))))) :=
  (route_1 (Ax := Ax) P0.pa.1 (ty_yat R hy) (ty_yat R hy)).2
/-- **∗30·21** [∗14·203 . (∗30·01)]: E! Rʻy .≡:. (∃x) . xRy : xRy . zRy .⊃ₓ,𝓏. x = z. -/
theorem p30_21 (sy : HSymm G Ax a) (sR : HSubs G Ax a (R.yat y)) : Pr G Ax (elim (.iff (EDs R y) (.base (.conj (.ex a (R.yat y)) (uniq a (R.yat y)))))) :=
  p14_203 rich cc P0.pa.1 (ty_yat R hy) sy sR
omit P0 hy in
/-- ∗14·28 with the description eliminated twice, once for each occurrence: E!(ιx)(φx) .≡. (ιx)(φx) = (ιx)(φx).
    This is not the ∗14·28 that PM prove on p. 193 and that `route_28` follows. There one b serves for both occurrences, (∃b) : φx .≡ₓ. x = b : b = b.
    Here the second has a (∃c) of its own, brought in by ∗10·24 (`QTrace.exI`), which PM do not cite. -/
theorem two_28 (pa : Predicative a) {φ : RF} (hφ : TY G (rpush a rnil) φ) : Pr G Ax (elim (.iff (.E a (.base φ)) (dd a φ φ))) := by
  have t := q_isThe pa hφ
  have te : TY G (rpush a rnil) (Ez a φ) := by typ2
  simp only [elim]
  refine ex_iff rich cc pa (u := isThe a φ) (w := .conj (isThe a φ) (Ez a φ)) t ⟨t, te⟩ fun x hx => ?_
  have i := QTrace.exI (Ax := Ax) hx (u := .conj (isThe a φ) (identT a (free x) (bound 0))) (by typ2) pa
  exact line [i, q_refl (Ax := Ax) rich pa hx]
/-- **∗30·22** [∗14·28 . (∗30·01)]: E! Rʻy .≡. Rʻy = (ιx)(xRy). By `two_28`, not by the ∗14·28 of p. 193: the route is PARTIAL. -/
theorem p30_22 : Pr G Ax (elim (.iff (EDs R y) (Dsc R y (.scope a (.base (lift1 (R.yat y))) (.base (identT a (bound 1) (bound 0))))))) :=
  two_28 rich cc P0.pa.1 (ty_yat R hy)
/-- **∗30·3** [∗14·202]: x = Rʻy .≡: zRy .≡_z. z = x. -/
theorem p30_3 (sy : HSymm G Ax a) {x : Nat} (hx : G x = some a) : Pr G Ax (elim (.iff (eqR x R y) (.base (isN a (R.yat y) x)))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy
  have t := q_isThe pa h
  have l := p14_202 rich cc pa h sy hx
  simp only [elim, eqR] at l ⊢
  exact line [l]
/-- **∗30·31** [∗14·122 . ∗30·3]: x = Rʻy .≡: xRy : zRy .⊃_z. z = x. -/
theorem p30_31 (sy : HSymm G Ax a) (sR : HSubs G Ax a (R.yat y)) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.iff (eqR x R y) (.base (.conj (rat x (R.yat y)) (onlyN a (R.yat y) x))))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy
  have t := q_isThe pa h
  have l1 := p14_122 rich cc pa h sy sR hx
  have l2 := p30_3 rich cc R hy sy hx
  simp only [elim, eqR] at l2 ⊢
  exact line [l1, l2]
omit cc in
/-- **∗30·32** [∗14·22]: E! Rʻy .≡. (Rʻy)Ry. -/
theorem p30_32 : Pr G Ax (elim (.iff (EDs R y) (Dsc R y (.base (R.yat y))))) := route_22 rich P0.pa.1 (ty_yat R hy)
/-- **∗30·33** [∗14·26]: E! Rʻy .⊃:. ψ(Rʻy) :≡: (∃x) . xRy . ψx :≡: xRy .⊃ₓ. ψx. "p ≡ q ≡ r" is "p ≡ q . q ≡ r". -/
theorem p30_33 (sy : HSymm G Ax a) {ψ : RF} (hψ : TY G (rpush a rnil) ψ) (sψ : HSubs G Ax a ψ) :
    Pr G Ax (elim (.imp (EDs R y) (.conj (.iff (Dsc R y (.base ψ)) (.base (.ex a (.conj (R.yat y) ψ)))) (.iff (.base (.ex a (.conj (R.yat y) ψ))) (.base (.all a (.imp (R.yat y) ψ))))))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy
  have t := q_isThe pa h
  have l := p14_26 rich cc pa h sy hψ sψ
  simp only [elim, Dsc, EDs] at l ⊢
  exact line [l]
/-- **∗30·34** [∗14·271]: xRy .≡ₓ. xSy :⊃: E! Rʻy .≡. E! Sʻy. -/
theorem p30_34 : Pr G Ax (elim (.imp (.base (co a (R.yat y) (S.yat y))) (.iff (EDs R y) (EDs S y)))) :=
  p14_271 rich cc P0.pa.1 (ty_yat R hy) (ty_yat S hy)
/-- **∗30·341**, p. 249, line by line: xRy .≡ₓ. xSy :⊃: E! Rʻy .≡. Rʻy = Sʻy. -/
theorem p30_341 (sy : HSymm G Ax a) : Pr G Ax (elim (.imp (.base (co a (R.yat y) (S.yat y))) (.iff (EDs R y) (DD R y S y)))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h' := ty_yat S hy
  have t := q_isThe pa h; have t' := q_isThe pa h'
  have te : TY G (rpush a rnil) (Ez a (S.yat y)) := by typ2
  have oC : OK G (co a (R.yat y) (S.yat y)) := by typ2
  have l1 : Pr G Ax (elim (.imp (DD R y S y) (EDs R y))) := route_21 pa h te (rich a (predicative_wf _ pa)) -- (1) ∗14·21
  have l27 := p14_27 rich cc pa h sy h'
  simp only [elim, DD, EDs] at l1 l27 ⊢
  have l2 : Pr G Ax (.imp (co a (R.yat y) (S.yat y)) (.imp (.ex a (isThe a (R.yat y))) (.ex a (.conj (isThe a (R.yat y)) (Ez a (S.yat y)))))) := line [l27] -- (2) ∗14·27 . Comm
  exact line [l1, l2]

section Rel
variable [E : Cal G Ax (A2 a b)]
omit rich cc in
/-- (x,y) : xRy .≡. xSy :⊃: xRy .≡ₓ. xSy, by ∗11·1 and ∗10·11·21 (T3-03, T3-02). -/
theorem co_at : Pr G Ax (.imp (allN (A2 a b) (∊R ≡ᶠ ∊S)) (co a (R.yat y) (S.yat y))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h' := ty_yat S hy
  refine genC E.rich pa (okA (p := ∊R ≡ᶠ ∊S) (by oks)) (u := .iff (R.yat y) (S.yat y)) (by typ2) fun x hx => ?_
  have i := at_two (Ax := Ax) E.cc pa P0.pa.2.1 (u := ∊R ≡ᶠ ∊S) (by oks) hx hy
  rw [rat2_iff, ← yat_xy, ← yat_xy] at i
  exact i
omit rich cc in
/-- **∗30·35** [∗30·34 . ∗21·43]: R = S .⊃: E! Rʻy .≡. E! Sʻy. -/
theorem p30_35 [RdC Ax R] [RdC Ax S] : Pr G Ax (elim (.imp (.base (R ≐ S)) (.iff (EDs R y) (EDs S y)))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h' := ty_yat S hy
  have t := q_isThe pa h; have t' := q_isThe pa h'
  have o1 := okE R S; have o2 : OK G (allN (A2 a b) (∊R ≡ᶠ ∊S)) := okA (by oks)
  have cc := E.cc
  have l1 := p30_34 E.rich E.cc R S hy
  have l2 := k20_43 (Ax := Ax) R S
  simp only [elim, EDs] at l1 ⊢
  exact line [l1, l2, co_at R S hy]
omit rich cc in
/-- **∗30·36** [∗14·27 . Imp . ∗21·43]: E! Rʻy . R = S .⊃. Rʻy = Sʻy. -/
theorem p30_36 (sy : HSymm G Ax a) [RdC Ax R] [RdC Ax S] : Pr G Ax (elim (.imp (.conj (EDs R y) (.base (R ≐ S))) (DD R y S y))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h' := ty_yat S hy
  have t := q_isThe pa h; have t' := q_isThe pa h'
  have o1 := okE R S; have o2 : OK G (allN (A2 a b) (∊R ≡ᶠ ∊S)) := okA (by oks)
  have cc := E.cc
  have l1 := p14_27 E.rich E.cc pa h sy h'
  have l2 := k20_43 (Ax := Ax) R S
  simp only [elim, EDs, DD] at l1 ⊢
  exact line [l1, l2, co_at R S hy]
end Rel
end Props

/-! ## 4. ∗30·37 to ·42 -/

section Arg
variable [P0 : PrA (A2 a b)] (rich : Rich G) (cc : Closed Predicative G Ax) (R S : Rl G a b)
/-- Rʻy = Rʻŵ, as a function of w: what ∗13·12 is applied to in ∗30·37. -/
def fnEq (y : Nat) : RF := elim (.scope a (.base (lift1 (R.yat y))) (.scope a (.base (lift1 R.cv)) (.base (identT a (bound 1) (bound 0)))))
omit P0 in
theorem fnEq_at (y w : Nat) : rat w (fnEq R y) = elim (DD R y R w) := by
  simp only [fnEq, DD]; opx; rfl
include rich cc
omit rich in
/-- w = w′ .⊃: xRw .≡ₓ. xRw′. -/
theorem co_arg (rich : Rich G) (sb : HSymm G Ax b) (sR : ∀ x, G x = some a → HSubs G Ax b (R.xat x)) {w w' : Nat} (hw : G w = some b) (hw' : G w' = some b) : Pr G Ax (.imp (ident' b w w') (co a (R.yat w) (R.yat w'))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have h := ty_yat R hw; have h' := ty_yat R hw'
  refine genC rich pa (by typ2) (u := .iff (R.yat w) (R.yat w')) (by typ2) fun x hx => ?_
  have i1 := qtrace_predicative.mpr (sR x hx hw hw')
  have i2 := qtrace_predicative.mpr (sR x hx hw' hw)
  change Pr G Ax (.imp _ (.imp (rat w (R.xat x)) (rat w' (R.xat x)))) at i1
  change Pr G Ax (.imp _ (.imp (rat w' (R.xat x)) (rat w (R.xat x)))) at i2
  rw [xat_yx, xat_yx] at i1 i2
  exact line [i1, i2, cite16 cc sb hw hw']
/-- xRw .≡ₓ. xRw′ .⊃: Rʻy = Rʻw .≡. Rʻy = Rʻw′. -/
theorem dd_arg (sa : HSymm G Ax a) {y w w' : Nat} (hy : G y = some b) (hw : G w = some b) (hw' : G w' = some b) :
    Pr G Ax (.imp (co a (R.yat w) (R.yat w')) (.iff (elim (DD R y R w)) (elim (DD R y R w')))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy; have h1 := ty_yat R hw; have h2 := ty_yat R hw'
  have t := q_isThe pa h; have t1 := q_isThe pa h1; have t2 := q_isThe pa h2
  have e1 : TY G (rpush a rnil) (Ez a (R.yat w)) := by typ2
  have e2 : TY G (rpush a rnil) (Ez a (R.yat w')) := by typ2
  exact ex_iffC rich cc pa (by typ2) (Ax := Ax) (u := .conj (isThe a (R.yat y)) (Ez a (R.yat w))) (w := .conj (isThe a (R.yat y)) (Ez a (R.yat w'))) ⟨t, e1⟩ ⟨t, e2⟩ fun x hx => by
    show Pr G Ax (.imp _ (.iff (.conj _ (rat x (Ez a (R.yat w)))) (.conj _ (rat x (Ez a (R.yat w'))))))
    rw [Ez_at, Ez_at]
    exact s_fac cc (eq_isN rich cc pa h1 sa hx) (eq_isN rich cc pa h2 sa hx) (co_isN rich cc pa h1 h2 hx) (qrat_ok hx t)
/-- ∗13·101 at Rʻy = Rʻŵ, from ∗13·101 at xRŵ and ∗13·16. -/
theorem fnEq_subs (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sR : ∀ x, G x = some a → HSubs G Ax b (R.xat x)) {y : Nat} (hy : G y = some b) : HSubs G Ax b (fnEq R y) := fun {w w'} hw hw' => by
  refine qtrace_predicative.mp ?_
  show Pr G Ax (.imp (ident' b w w') (.imp (rat w (fnEq R y)) (rat w' (fnEq R y))))
  rw [fnEq_at, fnEq_at]
  exact s_half cc (dd_arg rich cc R sa hy hw hw') (co_arg cc R rich sb sR hw hw')
/-- **∗30·37**, p. 249, line by line: E! Rʻy . y = z .⊃. Rʻy = Rʻz. -/
theorem p30_37 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sR : ∀ x, G x = some a → HSubs G Ax b (R.xat x)) {y z : Nat} (hy : G y = some b) (hz : G z = some b) :
    Pr G Ax (elim (.imp (.conj (EDs R y) (.base (ident' b y z))) (DD R y R z))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have h := ty_yat R hy; have h' := ty_yat R hz
  have t := q_isThe pa h; have t' := q_isThe pa h'
  have l28 := two_28 (Ax := Ax) rich cc pa h
  have s : HSubs G Ax b (fnEq R y) := fnEq_subs rich cc R sa sb sR hy
  have m1 := qtrace_predicative.mpr (s hy hz); have m2 := qtrace_predicative.mpr (s hz hy)
  change Pr G Ax (.imp (ident' b y z) (.imp (rat y (fnEq R y)) (rat z (fnEq R y)))) at m1
  change Pr G Ax (.imp (ident' b z y) (.imp (rat z (fnEq R y)) (rat y (fnEq R y)))) at m2
  rw [fnEq_at, fnEq_at] at m1 m2
  have l1 : Pr G Ax (elim (.imp (EDs R y) (DD R y R y))) := lin1 cc l28 fun o => lin0 ⟨o, o.1.1, o.1.2⟩ (by intro v; simp only [EDs, DD, elim, ↓pv_iff, ↓pv_imp]; exact Iff.mp) -- (1) ∗14·28, with two eliminations: uncited ∗10·24, see `two_28`
  have l2 : Pr G Ax (.imp (ident' b y z) (.iff (elim (DD R y R y)) (elim (DD R y R z)))) := s_two cc m1 m2 (cite16 cc sb hy hz) -- (2) ∗13·12
  exact s_ass cc l1 l2 -- Ass
/-- **∗30·4** [∗14·241]: E! Rʻy .⊃: x = Rʻy .≡. xRy. PM's letter is a; from "for every a" to a: ∗10·1. -/
theorem p30_4 (sa : HSymm G Ax a) {y : Nat} (hy : G y = some b) (sR : HSubs G Ax a (R.yat y)) {x : Nat} (hx : G x = some a) :
    Pr G Ax (elim (.imp (EDs R y) (.iff (eqR x R y) (.base (rat x (R.yat y)))))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_yat R hy
  have t := q_isThe pa h
  have te : TY G (rpush a rnil) (Ez a (R.yat y)) := by typ2
  have l := p14_241 rich cc pa h sa sR
  simp only [elim] at l
  have i := QTrace.inst (Ax := Ax) hx (u := .iff (R.yat y) (Ez a (R.yat y))) (by typ2) pa
  simp only [elim, EDs, eqR]
  exact line [l, i]
/-- (y) . E! Rʻy, and (y) . Rʻy = Sʻy. -/
def allE : DF := .all b (.E a (.base R.cv))
def allDD : DF := .all b (.scope a (.base R.cv) (.scope a (.base (lift1 S.cv)) (.base (identT a (bound 1) (bound 0)))))
omit P0 rich cc in
theorem allE_at (y : Nat) : rat y (elim (.E a (.base R.cv))) = elim (EDs R y) := by simp only [EDs]; opx; rfl
omit P0 rich cc in
theorem allDD_at (y : Nat) : rat y (elim (.scope a (.base R.cv) (.scope a (.base (lift1 S.cv)) (.base (identT a (bound 1) (bound 0)))))) = elim (DD R y S y) := by simp only [DD]; opx; rfl
omit rich cc in
theorem ty_allE : TY G (rpush b rnil) (elim (.E a (.base R.cv))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_cv R
  exact ⟨pa, q_isTheB pa h⟩
omit rich cc in
theorem ty_allDD : TY G (rpush b rnil) (elim (.scope a (.base R.cv) (.scope a (.base (lift1 S.cv)) (.base (identT a (bound 1) (bound 0)))))) := by
  have pa : Predicative a := P0.pa.1
  have h := ty_cv R; have h' := ty_cv S
  exact ⟨pa, q_isTheB pa h, pa, q_isTheB pa (q_lift h' a), q_ident pa (.idx rfl) (.idx rfl)⟩
omit rich cc in
/-- **∗30·41**, p. 250, line by line: (y) . Rʻy = Sʻy .≡: (y) . E! Rʻy : R = S. -/
theorem p30_41 [E : Cal G Ax (A2 a b)] [RdC Ax R] [RdC Ax S] (sa : HSymm G Ax a) (sR : ∀ y, G y = some b → HSubs G Ax a (R.yat y)) (sS : ∀ y, G y = some b → HSubs G Ax a (S.yat y)) :
    Pr G Ax (elim (.iff (allDD R S) (.conj (allE R) (.base (R ≐ S))))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have rich := E.rich; have cc := E.cc
  have tE := ty_allE R; have tD := ty_allDD R S
  have oA : OK G (elim (allDD R S)) := ⟨pb, tD⟩
  have oE : OK G (elim (allE R)) := ⟨pb, tE⟩
  have o1 := okE R S; have o2 : OK G (allN (A2 a b) (∊R ≡ᶠ ∊S)) := okA (by oks)
  have iD : ∀ y, G y = some b → Pr G Ax (.imp (elim (allDD R S)) (elim (DD R y S y))) := fun y hy => by have i := QTrace.inst (Ax := Ax) hy tD pb; rwa [allDD_at] at i
  have iE : ∀ y, G y = some b → Pr G Ax (.imp (elim (allE R)) (elim (EDs R y))) := fun y hy => by have i := QTrace.inst (Ax := Ax) hy tE pb; rwa [allE_at] at i
  have l1 : Pr G Ax (.imp (elim (allDD R S)) (elim (allE R))) := genC rich pb oA tE fun y hy => by -- (1) ∗14·21 . ∗10·11·27
    have h := ty_yat R hy; have h' := ty_yat S hy
    have t := q_isThe pa h; have t' := q_isThe pa h'
    have te : TY G (rpush a rnil) (Ez a (S.yat y)) := by typ2
    have k : Pr G Ax (elim (.imp (DD R y S y) (EDs R y))) := route_21 pa h te (rich a (predicative_wf _ pa))
    rw [allE_at]
    exact s_impT cc (iD y hy) k
  have l2a : Pr G Ax (.imp (elim (allDD R S)) (allN (A2 a b) (∊R ≡ᶠ ∊S))) := genC2 rich pa pb (u := ∊R ≡ᶠ ∊S) (by oks) oA fun x y hx hy => by
    have h := ty_yat R hy; have h' := ty_yat S hy
    have t := q_isThe pa h; have t' := q_isThe pa h'
    have te : TY G (rpush a rnil) (Ez a (R.yat y)) := by typ2
    have i := iD y hy
    have j := iE y hy
    have k1 := p14_142 rich cc pa h sa h' hx -- ∗14·142
    have k2 := p14_142 rich cc pa h' sa h hx -- and with R and S exchanged,
    have k3 := p14_131 rich cc pa h h' sa -- by ∗14·131, uncited ("∗14·13·142")
    have k4 := p30_4 rich cc R sa hy (sR y hy) hx -- (1) . ∗30·4
    have k5 := p30_4 rich cc S sa hy (sS y hy) hx -- ∗30·4 at S needs E! Sʻy:
    have k6 : Pr G Ax (elim (.imp (DD S y R y) (EDs S y))) := route_21 pa h' te (rich a (predicative_wf _ pa)) -- uncited: ∗14·21 after ∗14·131
    rw [rat2_iff, ← yat_xy, ← yat_xy]
    exact s_41 cc i (s_impT cc l1 j) k1 k2 k3 k4 k5 k6
  have l2 : Pr G Ax (.imp (elim (allDD R S)) (R ≐ S)) := by -- (2) ∗21·43
    have k := k20_43 (Ax := Ax) R S
    generalize elim (allDD R S) = A at *
    exact line [l2a, k]
  have l3 : Pr G Ax (.imp (.conj (elim (allE R)) (R ≐ S)) (elim (allDD R S))) := genC rich pb ⟨oE, o1⟩ tD fun y hy => by -- (3) ∗30·36, at y by ∗10·1 and generalized by ∗10·11·21. The printed ∗10·35 is not used here; for a use of it see `line3_by_35`
    have h := ty_yat R hy; have h' := ty_yat S hy
    have t := q_isThe pa h; have t' := q_isThe pa h'
    have k := p30_36 (Ax := Ax) R S hy sa
    rw [allDD_at]
    exact s_hyp cc (iE y hy) k
  show Pr G Ax (.iff (elim (allDD R S)) (.conj (elim (allE R)) (R ≐ S)))
  generalize elim (allDD R S) = A at *
  generalize elim (allE R) = B at *
  exact line [l1, l2, l3]
omit rich cc in
/-- **∗30·42** [∗30·41]: (y) . E! Rʻy .⊃: (y) . Rʻy = Sʻy .≡. R = S. -/
theorem p30_42 [E : Cal G Ax (A2 a b)] [RdC Ax R] [RdC Ax S] (sa : HSymm G Ax a) (sR : ∀ y, G y = some b → HSubs G Ax a (R.yat y)) (sS : ∀ y, G y = some b → HSubs G Ax a (S.yat y)) :
    Pr G Ax (elim (.imp (allE R) (.iff (allDD R S) (.base (R ≐ S))))) := by
  have cc := E.cc
  have k := p30_41 (Ax := Ax) R S sa sR sS
  have oA : OK G (elim (allDD R S)) := ⟨P0.pa.2.1, ty_allDD R S⟩
  have oE : OK G (elim (allE R)) := ⟨P0.pa.2.1, ty_allE R⟩
  have o1 := okE R S
  change Pr G Ax (.iff (elim (allDD R S)) (.conj (elim (allE R)) (R ≐ S))) at k
  show Pr G Ax (.imp (elim (allE R)) (.iff (elim (allDD R S)) (R ≐ S)))
  generalize elim (allDD R S) = A at *
  generalize elim (allE R) = B at *
  exact line [k]
end Arg

/-! ## 5. ∗30·5 to ·52 -/

section Double
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] (rich : Rich G) (cc : Closed Predicative G Ax) (P : Rl G a b) (Q : Rl G b c) {z : Nat} (hz : G z = some c)
omit P0 P1 in
theorem xPQ_at (x z : Nat) : rat x (xPQ P Q z) = Ds b (Q.yat z) (P.xat x) := by simp only [xPQ, dPQ]; opx; rfl
include hz
theorem ty_xPQ : TY G (rpush a rnil) (xPQ P Q z) := by
  have pb : Predicative b := P1.pa.1
  exact ⟨pb, q_isTheB pb (q_lift (ty_yat Q hz) a), tyM P⟩
include rich cc
/-- c = Qʻz .⊃: xP(Qʻz) .≡. xPc  [∗14·242]. -/
theorem xPQ_c (sb : HSymm G Ax b) (sP : Subs2 Ax P) {x v : Nat} (hx : G x = some a) (hv : G v = some b) :
    Pr G Ax (.imp (isN b (Q.yat z) v) (.iff (rat x (xPQ P Q z)) (rat x (P.yat v)))) := by
  have pb : Predicative b := P1.pa.1
  have h := ty_yat Q hz; have h' := ty_xat P hx
  have t := q_isThe pb h
  have o := ok_isN pb h hv
  have l := p14_242 rich cc pb h sb h' (sP.2 x hx) hv
  simp only [elim] at l
  rw [xPQ_at, ← xat_yx]
  exact line [l]
/-- ∗13·101 at xP(Qʻz), from ∗13·101 at xPc. -/
theorem xPQ_subs (sP : Subs2 Ax P) : HSubs G Ax a (xPQ P Q z) := fun {x x'} hx hx' => by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  refine qtrace_predicative.mp ?_
  have h := ty_yat Q hz; have h1 := ty_xat P hx; have h2 := ty_xat P hx'
  have t := q_isThe pb h
  show Pr G Ax (.imp (ident' a x x') (.imp (rat x (xPQ P Q z)) (rat x' (xPQ P Q z))))
  rw [xPQ_at, xPQ_at]
  have oi : OK G (ident' a x x') := q_ident pa (.var hx) (.var hx')
  have l : Pr G Ax (.imp (Ds b (Q.yat z) (P.xat x)) (.imp (ident' a x x') (Ds b (Q.yat z) (P.xat x')))) := exE rich pb (by typ2) (u := .conj (isThe b (Q.yat z)) (P.xat x)) (by typ2) fun v hv => by
    have m := qtrace_predicative.mpr (sP.1 v hv hx hx')
    change Pr G Ax (.imp _ (.imp (rat x (P.yat v)) (rat x' (P.yat v)))) at m
    rw [← xat_yx, ← xat_yx] at m
    have o := ok_isN pb h hv
    exact line [m, .exI hv (u := .conj (isThe b (Q.yat z)) (P.xat x')) (by typ2) pb]
  exact line [l]
/-- **∗30·5**, p. 250, line by line: E! PʻQʻz .⊃. E! Qʻz. -/
theorem p30_5 : Pr G Ax (elim (.imp (EDs2 P Q z) (EDs Q z))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have h := ty_yat Q hz; have t := q_isThe pb h
  have tθ := ty_xPQ P Q hz; have t2 := q_isThe pa tθ
  have l1 : Pr G Ax (.iff (elim (EDs2 P Q z)) (.ex a (isThe a (xPQ P Q z)))) := (route_1 (Ax := Ax) pa tθ tθ).2 -- ∗30·2
  have l2 : Pr G Ax (.imp (.ex a (isThe a (xPQ P Q z))) (.ex a (.iff (xPQ P Q z) (identT a (bound 0) (bound 0))))) := -- ∗10·1
    ex_imp rich cc pa t2 (w := .iff (xPQ P Q z) (identT a (bound 0) (bound 0))) (by typ2) fun u hu => by
      have o := ok_isN pa tθ hu
      exact line [at_isN (Ax := Ax) pa tθ hu hu]
  have l3 : Pr G Ax (.imp (.ex a (.iff (xPQ P Q z) (identT a (bound 0) (bound 0)))) (.ex a (xPQ P Q z))) := -- ∗13·15
    ex_imp rich cc pa (u := .iff (xPQ P Q z) (identT a (bound 0) (bound 0))) (by typ2) tθ fun u hu => line [q_refl (Ax := Ax) rich pa hu]
  have l4 : Pr G Ax (.imp (.ex a (xPQ P Q z)) (elim (EDs Q z))) := exE rich pa (show OK G (.ex b (isThe b (Q.yat z))) from ⟨pb, t⟩) tθ fun u hu => by -- ∗14·21
    rw [xPQ_at]
    exact route_21 pb h (ty_xat P hu) (rich b (predicative_wf _ pb))
  have o1 : OK G (elim (EDs2 P Q z)) := ⟨pa, t2⟩
  have o2 : OK G (elim (EDs Q z)) := ⟨pb, t⟩
  show Pr G Ax (.imp (elim (EDs2 P Q z)) (elim (EDs Q z)))
  generalize elim (EDs2 P Q z) = A at *
  generalize elim (EDs Q z) = B at *
  exact line [l1, l2, l3, l4]
omit P0 P1 rich cc hz in
/-- "c = Qʻz" and "b = Pʻc", b being the variable 1 and c the variable 0. -/
def cEq (Q : Rl G b c) (z : Nat) : DF := .scope b (.base (lift1 (lift1 (Q.yat z)))) (.base (identT b (bound 1) (bound 0)))
def bEq (P : Rl G a b) : DF := .scope a (.base (lift2 P.cv)) (.base (identT a (bound 2) (bound 0)))
/-- (∃b,c) . c = Qʻz . b = Pʻc . φb. -/
def rhs501 (P : Rl G a b) (Q : Rl G b c) (z : Nat) (φ : RF) : DF := .ex a (.ex b (.conj (.conj (cEq Q z) (bEq P)) (.base (rshift φ))))
/-- (∃c) . b = Pʻc . c = Qʻz, a function of b. -/
def fn51 (P : Rl G a b) (Q : Rl G b c) (z : Nat) : DF := .ex b (.conj (bEq P) (cEq Q z))
/-- uPc . xPc ⊃ₓ x = u . φu, a function of c: the second line of ∗30·501. -/
def om (P : Rl G a b) (φ : RF) (u : Nat) : RF := .conj (.conj (P.xat u) (.all a (.imp P.cv (identT a (bound 0) (free u))))) (rshift (rat u φ))
omit P0 P1 rich cc hz in
theorem cEq_at (u v : Nat) : rat v (rapply (under (openA (free u))) (elim (cEq Q z))) = Ds b (Q.yat z) (identT b (free v) (bound 0)) := by simp only [cEq]; opx; rfl
omit P0 P1 rich cc hz in
theorem bEq_at (u v : Nat) : rat v (rapply (under (openA (free u))) (elim (bEq P))) = Ds a (P.yat v) (identT a (free u) (bound 0)) := by simp only [bEq]; opx; rfl
omit P0 P1 rich cc hz in
theorem om_at (φ : RF) (u v : Nat) : rat v (om P φ u) = .conj (.conj (rat u (P.yat v)) (onlyN a (P.yat v) u)) (rat u φ) := by
  show RF.conj (.conj (rat v (P.xat u)) (.all a (.imp (rapply (under (openA (free v))) P.cv) _))) (rat v (rshift (rat u φ))) = _
  rw [xat_yx, open_Rcv, ratShift]; rfl
omit P0 rich cc in
theorem ty_cEq : TY G (rpush b (rpush a rnil)) (elim (cEq Q z)) := by
  have pb : Predicative b := P1.pa.1
  exact ⟨pb, q_isTheB pb (q_lift (q_lift (ty_yat Q hz) a) b), q_ident pb (.idx rfl) (.idx rfl)⟩
omit P1 rich cc hz in
theorem ty_bEq : TY G (rpush b (rpush a rnil)) (elim (bEq P)) := by
  have pa : Predicative a := P0.pa.1
  exact ⟨pa, q_isTheB pa (q_lift2 (B := rnil) (ty_cv P) a), q_ident pa (.idx rfl) (.idx rfl)⟩
omit P1 rich cc hz in
theorem ty_om {φ : RF} (hφ : TY G (rpush a rnil) φ) {u : Nat} (hu : G u = some a) : TY G (rpush b rnil) (om P φ u) :=
  ⟨⟨ty_xat P hu, P0.pa.1, ty_cv P, q_ident P0.pa.1 (.idx rfl) (.var hu)⟩, q_shift (qrat_ok hu hφ) b⟩
/-- Uncited in ∗30·501: "uP(Qʻz) : xP(Qʻz) .⊃ₓ. x = u : φu", where each "Qʻz" has the smallest scope, is
    "[Qʻz] : uP(Qʻz) : xP(Qʻz) .⊃ₓ. x = u : φu", where there is one, with the larger. ∗14·205 begins from the second. -/
theorem scope_501 (sb : HSymm G Ax b) (sP : Subs2 Ax P) {φ : RF} (hφ : TY G (rpush a rnil) φ) {u : Nat} (hu : G u = some a) :
    Pr G Ax (.iff (.conj (.conj (onlyN a (xPQ P Q z) u) (rat u (xPQ P Q z))) (rat u φ)) (Ds b (Q.yat z) (om P φ u))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have h := ty_yat Q hz; have t := q_isThe pb h
  have tθ := ty_xPQ P Q hz; have tω := ty_om P hφ hu; have tx := ty_xat P hu
  have oφ := qrat_ok hu hφ
  have oO : OK G (onlyN a (xPQ P Q z) u) := by typ2
  have oD : OK G (Ds b (Q.yat z) (om P φ u)) := ⟨pb, t, tω⟩
  have oθ := qrat_ok hu tθ
  have only : ∀ v, G v = some b → Pr G Ax (.imp (isN b (Q.yat z) v) (.iff (onlyN a (xPQ P Q z) u) (onlyN a (P.yat v) u))) := fun v hv => by
    have hP := ty_yat P hv
    have o := ok_isN pb h hv
    exact all_iffC rich cc pa o (u := .imp (xPQ P Q z) (identT a (bound 0) (free u))) (w := .imp (P.yat v) (identT a (bound 0) (free u))) (by typ2) (by typ2) fun x hx =>
      line [xPQ_c rich cc P Q hz sb sP hx hv]
  have k1 : Pr G Ax (.imp (rat u (xPQ P Q z)) (.imp (.conj (onlyN a (xPQ P Q z) u) (rat u φ)) (Ds b (Q.yat z) (om P φ u)))) := by
    rw [xPQ_at]
    refine exE rich pb (by typ2) (u := .conj (isThe b (Q.yat z)) (P.xat u)) (by typ2) fun v hv => ?_
    have hP := ty_yat P hv
    have o := ok_isN pb h hv
    have oOP : OK G (onlyN a (P.yat v) u) := by typ2
    have i := QTrace.exI (Ax := Ax) hv (u := .conj (isThe b (Q.yat z)) (om P φ u)) ⟨t, tω⟩ pb
    have e := om_at P φ u v
    change Pr G Ax (.imp (.conj (rat v (isThe b (Q.yat z))) (rat v (om P φ u))) _) at i
    rw [e] at i
    show Pr G Ax (.imp (.conj (rat v (isThe b (Q.yat z))) (rat v (P.xat u))) _)
    rw [xat_yx]
    exact line [i, only v hv]
  have k2 : Pr G Ax (.imp (Ds b (Q.yat z) (om P φ u)) (.conj (.conj (onlyN a (xPQ P Q z) u) (rat u (xPQ P Q z))) (rat u φ))) := by
    refine exE rich pb (by typ2) (u := .conj (isThe b (Q.yat z)) (om P φ u)) ⟨t, tω⟩ fun v hv => ?_
    have hP := ty_yat P hv
    have o := ok_isN pb h hv
    have oOP : OK G (onlyN a (P.yat v) u) := by typ2
    show Pr G Ax (.imp (.conj (rat v (isThe b (Q.yat z))) (rat v (om P φ u))) _)
    rw [om_at]
    exact line [xPQ_c rich cc P Q hz sb sP hu hv, only v hv]
  exact line [k1, k2]
/-- **∗30·501**, p. 250, line by line: φ(PʻQʻz) .≡. (∃b,c) . c = Qʻz . b = Pʻc . φb. -/
theorem p30_501 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) {φ : RF} (hφ : TY G (rpush a rnil) φ) :
    Pr G Ax (elim (.iff (Dsc2 P Q z (.base φ)) (rhs501 P Q z φ))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have h := ty_yat Q hz; have t := q_isThe pb h
  have tθ := ty_xPQ P Q hz; have t2 := q_isThe pa tθ
  have tb := ty_bEq P; have tc := ty_cEq (a := a) Q hz
  refine ex_iff rich cc pa (u := .conj (isThe a (xPQ P Q z)) φ) (w := .ex b (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift φ))) ⟨t2, hφ⟩ ⟨pb, ⟨tc, tb⟩, q_shift hφ b⟩ fun u hu => ?_
  have tω := ty_om P hφ hu
  have oφ := qrat_ok hu hφ
  have l1 := p14_122 rich cc pa tθ sa (xPQ_subs rich cc P Q hz sP) hu -- ∗14·1·122
  have l2 := scope_501 rich cc P Q hz sb sP hφ hu -- uncited: the change of scope
  have l3 := p14_205 rich cc pb h sb tω -- ∗14·205
  simp only [elim] at l3
  have te : TY G (rpush b rnil) (Ez b (Q.yat z)) := by typ2
  have tw : TY G (rpush b rnil) (rapply (under (openA (free u))) (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift φ))) := q_at (p := .conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift φ)) ⟨⟨tc, tb⟩, q_shift hφ b⟩ hu
  have l4 := ex_iff rich cc pb (Ax := Ax) (u := .conj (Ez b (Q.yat z)) (om P φ u)) (w := rapply (under (openA (free u))) (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift φ))) ⟨te, tω⟩ tw fun v hv => by -- ∗14·122·202
    have hP := ty_yat P hv; have t3 := q_isThe pa hP
    have m1 := p14_122 rich cc pa hP sa (sP.1 v hv) hu
    have m2 := p30_3 rich cc P hv sa hu
    have e : rat v (rapply (under (openA (free u))) (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift φ))) =
        .conj (.conj (Ds b (Q.yat z) (identT b (free v) (bound 0))) (Ds a (P.yat v) (identT a (free u) (bound 0)))) (rat u φ) := by
      rw [← cEq_at Q u v, ← bEq_at P u v]
      show RF.conj _ (rat v (rapply _ (rshift φ))) = _
      rw [under_shift, ratShift]; rfl
    rw [e]
    show Pr G Ax (.iff (.conj (rat v (Ez b (Q.yat z))) (rat v (om P φ u))) _)
    rw [om_at]
    have oz := qrat_ok hv te
    rw [Ez_at] at oz ⊢
    exact s_501 cc m1 m2 oz oφ
  show Pr G Ax (.iff (.conj (rat u (isThe a (xPQ P Q z))) (rat u φ)) _)
  rw [rat_isThe]
  exact s_fact cc l1 (s_iffT cc l2 (s_iffT cc l3 l4))
omit P0 P1 rich cc hz in
theorem fn51_at (u v : Nat) : rat v (rapply (under (openA (free u))) (.conj (elim (bEq P)) (elim (cEq Q z)))) =
    .conj (Ds a (P.yat v) (identT a (free u) (bound 0))) (Ds b (Q.yat z) (identT b (free v) (bound 0))) := by
  rw [← cEq_at Q u v, ← bEq_at P u v]; rfl
omit rich cc in
theorem ty_fn51 : TY G (rpush a rnil) (elim (fn51 P Q z)) := ⟨P1.pa.1, ty_bEq P, ty_cEq Q hz⟩
/-- ∗13·101 at (∃c) . b̂ = Pʻc . c = Qʻz, from ∗13·16. -/
theorem fn51_subs (sa : HSymm G Ax a) : HSubs G Ax a (elim (fn51 P Q z)) := fun {x x'} hx hx' => by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  refine qtrace_predicative.mp ?_
  have h := ty_yat Q hz; have t := q_isThe pb h
  have oi : OK G (ident' a x x') := q_ident pa (.var hx) (.var hx')
  have tw : ∀ {u}, G u = some a → TY G (rpush b rnil) (rapply (under (openA (free u))) (.conj (elim (bEq P)) (elim (cEq Q z)))) := fun hu =>
    q_at (p := .conj (elim (bEq P)) (elim (cEq Q z))) ⟨ty_bEq P, ty_cEq Q hz⟩ hu
  have o1 : OK G (rat x (elim (fn51 P Q z))) := qrat_ok hx (ty_fn51 P Q hz)
  have o2 : OK G (rat x' (elim (fn51 P Q z))) := qrat_ok hx' (ty_fn51 P Q hz)
  have l : Pr G Ax (.imp (rat x (elim (fn51 P Q z))) (.imp (ident' a x x') (rat x' (elim (fn51 P Q z))))) := exE rich pb ⟨oi, o2⟩ (tw hx) fun v hv => by
    have hP := ty_yat P hv; have t3 := q_isThe pa hP
    have i : Pr G Ax (.imp _ (rat x' (elim (fn51 P Q z)))) := QTrace.exI (Ax := Ax) hv (tw hx') pb
    have m : Pr G Ax (.imp (ident' a x x') (.imp (rat x (Ez a (P.yat v))) (rat x' (Ez a (P.yat v))))) := qtrace_predicative.mpr (Ez_subs rich cc pa sa hP hx hx')
    rw [Ez_at, Ez_at] at m
    change Pr G Ax (.imp (rat v (rapply (under (openA (free x'))) (.conj (elim (bEq P)) (elim (cEq Q z))))) _) at i
    show Pr G Ax (.imp (rat v (rapply (under (openA (free x))) (.conj (elim (bEq P)) (elim (cEq Q z))))) _)
    rw [fn51_at] at i ⊢
    exact s_mid cc i m
  exact s_com cc l
/-- **∗30·51** [∗30·501 . ∗13·195]: b = PʻQʻz .≡. (∃c) . b = Pʻc . c = Qʻz. -/
theorem p30_51 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) {x : Nat} (hx : G x = some a) :
    Pr G Ax (.iff (elim (Dsc2 P Q z (.base (identT a (free x) (bound 0))))) (rat x (elim (fn51 P Q z)))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have h := ty_yat Q hz; have t := q_isThe pb h
  have tθ := ty_xPQ P Q hz; have t2 := q_isThe pa tθ
  have tb := ty_bEq P; have tc := ty_cEq (a := a) Q hz
  have ti : TY G (rpush a rnil) (identT a (free x) (bound 0)) := by typ2
  have tf := ty_fn51 P Q hz
  have l1 := p30_501 rich cc P Q hz sa sb sP ti -- ∗30·501
  have l2 := ex_iff rich cc pa (Ax := Ax) (u := .ex b (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift (identT a (free x) (bound 0))))) (w := .conj (identT a (free x) (bound 0)) (elim (fn51 P Q z)))
      ⟨pb, ⟨tc, tb⟩, q_shift ti b⟩ ⟨ti, tf⟩ fun u hu => by -- uncited: ∗10·35, x = b taken out of (∃c)
    have oi : OK G (ident' a x u) := q_ident pa (.var hx) (.var hu)
    have tw : TY G (rpush b rnil) (rapply (under (openA (free u))) (.conj (elim (bEq P)) (elim (cEq Q z)))) := q_at (p := .conj (elim (bEq P)) (elim (cEq Q z))) ⟨tb, tc⟩ hu
    have tv : TY G (rpush b rnil) (rapply (under (openA (free u))) (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift (identT a (free x) (bound 0))))) :=
      q_at (p := .conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift (identT a (free x) (bound 0)))) ⟨⟨tc, tb⟩, q_shift ti b⟩ hu
    have m1 := cite10_35 (Ax := Ax) rich cc pb oi tw
    have m2 := ex_iff rich cc pb (Ax := Ax) tv (w := .conj (rshift (ident' a x u)) (rapply (under (openA (free u))) (.conj (elim (bEq P)) (elim (cEq Q z))))) ⟨q_shift oi b, tw⟩ fun v hv => by
      have hP := ty_yat P hv; have t3 := q_isThe pa hP
      have e : rat v (rapply (under (openA (free u))) (.conj (.conj (elim (cEq Q z)) (elim (bEq P))) (rshift (identT a (free x) (bound 0))))) =
          .conj (.conj (Ds b (Q.yat z) (identT b (free v) (bound 0))) (Ds a (P.yat v) (identT a (free u) (bound 0)))) (ident' a x u) := by
        rw [← cEq_at Q u v, ← bEq_at P u v]
        show RF.conj _ (rat v (rapply _ (rshift _))) = _
        rw [under_shift, ratShift]; rfl
      rw [e]
      show Pr G Ax (.iff _ (.conj (rat v (rshift (ident' a x u))) (rat v (rapply (under (openA (free u))) (.conj (elim (bEq P)) (elim (cEq Q z)))))))
      rw [ratShift, fn51_at]
      exact s_perm (⟨pa, t3, q_ident pa (.var hu) (.idx rfl)⟩ : OK G (Ds a (P.yat v) (identT a (free u) (bound 0)))) (⟨pb, t, q_ident pb (.var hv) (.idx rfl)⟩ : OK G (Ds b (Q.yat z) (identT b (free v) (bound 0)))) oi
    exact s_iffT cc m2 (s_iffS cc m1)
  have l3 := cite195' rich cc pa sa tf (fn51_subs rich cc P Q hz sa) hx -- ∗13·195, x = b being turned by ∗13·16 (uncited)
  exact s_iffT cc l1 (s_iffT cc l2 l3)
/-- **∗30·52** [∗30·51 . ∗14·204]: E! PʻQʻz .≡. (∃b,c) . b = Pʻc . c = Qʻz. -/
theorem p30_52 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sP : Subs2 Ax P) : Pr G Ax (elim (.iff (EDs2 P Q z) (.ex a (fn51 P Q z)))) := by
  have pa : Predicative a := P0.pa.1
  have tθ := ty_xPQ P Q hz; have t2 := q_isThe pa tθ
  have tf := ty_fn51 P Q hz
  have l1 := p14_204 rich cc pa tθ sa -- ∗14·204
  simp only [elim] at l1
  have tu : TY G (rpush a rnil) (.ex a (.conj (isThe a (lift1 (xPQ P Q z))) (identT a (bound 0) (bound 1)))) := by typ2
  have l2 := ex_iff rich cc pa (Ax := Ax) tu tf fun u hu => by
    have k1 := route_13 (Ax := Ax) rich pa tθ sa hu -- uncited: ∗14·13
    have k2 := p30_51 rich cc P Q hz sa sb sP hu -- ∗30·51
    have e : rat u (.ex a (.conj (isThe a (lift1 (xPQ P Q z))) (identT a (bound 0) (bound 1)))) = Ds a (xPQ P Q z) (identT a (bound 0) (free u)) := by opx; rfl
    rw [e]
    exact s_iffT cc (s_iffS cc k1) k2
  exact s_iffT cc l1 l2
end Double

/-! ## 6. Not numbered in PM -/

section Extra
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] [P2 : PrA (A2 b d)] (rich : Rich G) (cc : Closed Predicative G Ax) (R : Rl G a b) (S : Rl G b c) (T' : Rl G b d) {z w : Nat} (hz : G z = some c) (hw : G w = some d)
include rich cc hz
omit P2 in
/-- P. 247: E! Rʻy . y = Sʻz .⊃. Rʻy = RʻSʻz. PM argue in the text, from ∗30·37 by ∗30·18 and ∗14·21. This proof is ours: ∗30·3, ∗14·242, ∗14·27. -/
theorem p247_1 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sR : Subs2 Ax R) {y : Nat} (hy : G y = some b) :
    Pr G Ax (elim (.imp (.conj (EDs R y) (eqR y S z)) (dd a (R.yat y) (xPQ R S z)))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have h := ty_yat R hy; have hS := ty_yat S hz
  have tθ := ty_xPQ R S hz
  have k1 : Pr G Ax (.imp (isN b (S.yat z) y) (co a (R.yat y) (xPQ R S z))) := genC rich pa (ok_isN pb hS hy) (u := .iff (R.yat y) (xPQ R S z)) ⟨⟨h, tθ⟩, tθ, h⟩ fun x hx =>
    s_turn cc (xPQ_c rich cc R S hz sb sR hx hy)
  have k2 := p30_3 rich cc S hz sb hy
  have k3 := p14_27 rich cc pa h sa tθ
  exact s_247 cc k1 k2 k3
/-- P. 247: E! RʻTʻw . Tʻw = Sʻz .⊃. RʻTʻw = RʻSʻz, "in like manner". This proof is ours too. -/
theorem p247_2 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sR : Subs2 Ax R) (hw : G w = some d) :
    Pr G Ax (elim (.imp (.conj (EDs2 R T' w) (DD T' w S z)) (dd a (xPQ R T' w) (xPQ R S z)))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P1.pa.1
  have hT := ty_yat T' hw; have hS := ty_yat S hz
  have t1 := q_isThe pb hT; have t2 := q_isThe pb hS
  have h1 := ty_xPQ R T' hw; have h2 := ty_xPQ R S hz
  have oC : OK G (co a (xPQ R T' w) (xPQ R S z)) := ⟨pa, ⟨h1, h2⟩, h2, h1⟩
  have k1 : Pr G Ax (.imp (.ex b (.conj (isThe b (T'.yat w)) (isThe b (S.yat z)))) (co a (xPQ R T' w) (xPQ R S z))) := exE rich pb oC ⟨t1, t2⟩ fun v hv => by
    show Pr G Ax (.imp (.conj (rat v (isThe b (T'.yat w))) (rat v (isThe b (S.yat z)))) _)
    rw [rat_isThe, rat_isThe]
    exact genC rich pa ⟨ok_isN pb hT hv, ok_isN pb hS hv⟩ (u := .iff (xPQ R T' w) (xPQ R S z)) ⟨⟨h1, h2⟩, h2, h1⟩ fun x hx =>
      s_both cc (xPQ_c rich cc R T' hw sb sR hx hv) (xPQ_c rich cc R S hz sb sR hx hv)
  have k2 := dd_both rich cc pb hT sb hS
  have k3 := p14_27 rich cc pa h1 sa h2
  exact s_247 cc k1 k2 k3
end Extra
section Null
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)]
/-- "We do not necessarily have Rʻy = (ιx)(xRy)" (pp. 246, 249): for Λ̇ its denial is derivable, by ∗30·22, ∗14·201 and ∗25·105. So "E! Rʻy" cannot be left out of
    ∗30·18 or ∗30·37 as a hypothesis. -/
theorem null_undescribed {y : Nat} (hy : G y = some b) : Pr G Ax (.neg (elim (DD (𝚲 : Rl G a b) y (𝚲 : Rl G a b) y))) := by
  have pa : Predicative a := P0.pa.1; have pb : Predicative b := P0.pa.2.1
  have rich := E.rich; have cc := E.cc
  have h := ty_yat (𝚲 : Rl G a b) hy
  have k1 := p30_22 rich cc (𝚲 : Rl G a b) hy
  have k2 := route_201 (Ax := Ax) pa h rich
  have k3 : Pr G Ax (.imp (.ex a ((𝚲 : Rl G a b).yat y)) (.neg (.all a (.all b ∼ᶠ∊(𝚲 : Rl G a b))))) := by
    have oA : OK G (.all a (.all b ∼ᶠ∊(𝚲 : Rl G a b))) := ⟨pa, pb, tyM _⟩
    refine exE rich pa oA h fun x hx => ?_
    have i := at_two (Ax := Ax) cc pa pb (u := ∼ᶠ∊(𝚲 : Rl G a b)) (tyM _) hx hy
    rw [yat_xy]
    exact s_not cc i
  exact s_null cc k1 k2 k3 p25_105
/-- The same against ∗30·37 without its hypothesis: "y = y .⊃. Λ̇ʻy = Λ̇ʻy" is refutable. -/
theorem need_E_37 {y : Nat} (hy : G y = some b) : Pr G Ax (.neg (.imp (ident' b y y) (elim (DD (𝚲 : Rl G a b) y (𝚲 : Rl G a b) y)))) :=
  s_deny E.cc (q_refl (Ax := Ax) E.rich P0.pa.2.1 hy) (null_undescribed hy)
end Null
end M3

#print axioms M3.ok_imp
#print axioms M3.ok_neg'
#print axioms M3.ok_conj
#print axioms M3.ok_iff
#print axioms M3.s_iffT
#print axioms M3.s_iffS
#print axioms M3.s_impT
#print axioms M3.s_half
#print axioms M3.s_two
#print axioms M3.s_ass
#print axioms M3.s_hyp
#print axioms M3.s_com
#print axioms M3.s_mid
#print axioms M3.s_41
#print axioms M3.s_501
#print axioms M3.s_perm
#print axioms M3.s_turn
#print axioms M3.s_both
#print axioms M3.s_247
#print axioms M3.s_not
#print axioms M3.s_null
#print axioms M3.s_deny
#print axioms M3.s_36
#print axioms M3.s_42
#print axioms M3.s_join
#print axioms M3.s_fac
#print axioms M3.s_fact
#print axioms M3.ty_yat
#print axioms M3.ty_xat
#print axioms M3.ty_cv
#print axioms M3.open_Rcv
#print axioms M3.yat_xy
#print axioms M3.xat_yx
#print axioms M3.r_bindG
#print axioms M3.open_isThe
#print axioms M3.q_isTheB
#print axioms M3.Ez_at
#print axioms M3.star30_01
#print axioms M3.star30_02
#print axioms M3.p30_1
#print axioms M3.p30_11
#print axioms M3.p30_12
#print axioms M3.p30_13
#print axioms M3.p30_14
#print axioms M3.p30_141
#print axioms M3.p30_142
#print axioms M3.p30_15
#print axioms M3.p30_16
#print axioms M3.p30_17
#print axioms M3.p30_18
#print axioms M3.p30_19
#print axioms M3.p30_2
#print axioms M3.p30_21
#print axioms M3.two_28
#print axioms M3.p30_22
#print axioms M3.p30_3
#print axioms M3.p30_31
#print axioms M3.p30_32
#print axioms M3.p30_33
#print axioms M3.p30_34
#print axioms M3.p30_341
#print axioms M3.co_at
#print axioms M3.p30_35
#print axioms M3.p30_36
#print axioms M3.fnEq_at
#print axioms M3.co_arg
#print axioms M3.dd_arg
#print axioms M3.fnEq_subs
#print axioms M3.p30_37
#print axioms M3.p30_4
#print axioms M3.allE_at
#print axioms M3.allDD_at
#print axioms M3.ty_allE
#print axioms M3.ty_allDD
#print axioms M3.p30_41
#print axioms M3.p30_42
#print axioms M3.xPQ_at
#print axioms M3.ty_xPQ
#print axioms M3.xPQ_c
#print axioms M3.xPQ_subs
#print axioms M3.p30_5
#print axioms M3.cEq_at
#print axioms M3.bEq_at
#print axioms M3.om_at
#print axioms M3.ty_cEq
#print axioms M3.ty_bEq
#print axioms M3.ty_om
#print axioms M3.scope_501
#print axioms M3.p30_501
#print axioms M3.fn51_at
#print axioms M3.ty_fn51
#print axioms M3.fn51_subs
#print axioms M3.p30_51
#print axioms M3.p30_52
#print axioms M3.p247_1
#print axioms M3.p247_2
#print axioms M3.null_undescribed
#print axioms M3.need_E_37
