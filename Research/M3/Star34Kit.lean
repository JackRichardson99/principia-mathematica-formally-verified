import Research.M3.Star33
/-
∗34 · Tools: the relative product, and propositions of ∗10 and ∗11 at names.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗34, without running Lean; nothing here is independently verified. No existing file is changed.

  `prodF b p q`     (∃y) . p(x,y) . q(y,z), as a function of x and z; y is of type b
  `Kls.prod R S`    R | S, **∗34·01**      `R.sq` R², **∗34·02**      `R.cu` R³, **∗34·03**      `prod3 P Q R` P | Q | R, **∗34·22**
  `prK p q`         the same where a factor is given by a description, as in (CnvʻR̆) | S: x̂ẑ{(∃y) . x(CnvʻR̆)y . ySz}, the description with the smallest scope
  `Th b p q x z`    (∃y) . p(x,y) . q(y,z), x and z being names

The middle variable y is apparent in R | S and has a type of its own. PM say so themselves: "This definition is only significant when ᗡʻR and DʻS belong to the same type" (p. 269).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Renaming, and lines at names -/

/-- Two renamings that agree on what occurs give the same. -/
theorem ap_congr : ∀ {p : RF} {B : RCtx} {s t : Action}, (∀ z, s.name z = t.name z) → (∀ i c, B i = some c → s.idx i = t.idx i) → TY G B p → rapply s p = rapply t p := by
  intro p
  induction p with
  | atom u => intro B s t n i h; exact let ⟨_, h⟩ := h; congrArg RF.atom (act_same n i h)
  | neg p ih => exact fun n i h => congrArg RF.neg (ih n i h)
  | disj p q ih ih' => exact fun n i h => by show RF.disj _ _ = RF.disj _ _; rw [ih n i h.1, ih' n i h.2]
  | bind q a p ih => exact fun n i h => congrArg (RF.bind q a) (ih (fun z => by show liftT _ = liftT _; rw [n]) (fun j c e => by
      cases j with
      | zero => rfl
      | succ j => show liftT _ = liftT _; rw [i j c e]) h.2)
/-- What has two variables at most is not touched by a renaming of others. -/
theorem fix2 {p : RF} (h : TY G (pushN (A2 a b) rnil) p) {s : Action} (n : ∀ z, s.name z = free z) (i0 : s.idx 0 = bound 0) (i1 : s.idx 1 = bound 1) : rapply s p = p :=
  q_fix n (fun j c e => by match j, e with | 0, _ => exact i0 | 1, _ => exact i1 | _+2, e => cases e) h
theorem fix1 {p : RF} (h : TY G (rpush a rnil) p) {s : Action} (n : ∀ z, s.name z = free z) (i0 : s.idx 0 = bound 0) : rapply s p = p :=
  q_fix n (fun j c e => by match j, e with | 0, _ => exact i0 | _+1, e => cases e) h
theorem more2 {p : RF} (h : TY G (pushN (A2 a b) rnil) p) (B : RCtx) : TY G (rpush b (rpush a B)) p := q_more2 h B

section Names
variable [P0 : PrA (A2 a b)] {p : RF}
omit P0 in
theorem ok2 (h : TY G (pushN (A2 a b) rnil) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b) : OK G (rat2 x y p) := qrat_ok hy (q_at h hx)
/-- From x and y to names: ∗11·1. -/
theorem Fa.at2 (cc : Closed Predicative G Ax) (h : Fa G Ax (A2 a b) p) {x y : Nat} (hx : G x = some a) (hy : G y = some b) : Pr G Ax (rat2 x y p) := .mp h.2 (at_two (a := a) (b := b) cc P0.pa.1 P0.pa.2.1 h.1 hx hy)
/-- And back: **∗11·11**. -/
theorem gen2 (rich : Rich G) (h : TY G (pushN (A2 a b) rnil) p) (k : ∀ x y, G x = some a → G y = some b → Pr G Ax (rat2 x y p)) : Fa G Ax (A2 a b) p :=
  ⟨h, gen0 rich P0.pa.1 (u := .all b p) fun x hx => gen0 rich P0.pa.2.1 (u := rapply (under (openA (free x))) p) fun y hy => k x y hx hy⟩
theorem Fa.at1 {p : RF} [Pa : PrA (A1 a)] (h : Fa G Ax (A1 a) p) {x : Nat} (hx : G x = some a) : Pr G Ax (rat x p) := .mp h.2 (QTrace.inst (Ax := Ax) hx h.1 Pa.pa.1)
end Names

/-! ## 2. The relative product -/

/-- (∃y) . p(x,y) . q(y,z), as a function of x and z. -/
def prodF (b : RTy) (p q : RF) : RF := .ex b (lift1 p ⋏ exch q)
/-- The same, x and z being names. -/
def Th (b : RTy) (p q : RF) (x z : Nat) : RF := .ex b (atx x p ⋏ rat z q)
section Prod
variable [P1 : PrA (A2 b c)] {p q p' q' : RF}
omit P1 in
theorem ty_ex3 {B : RCtx} (hq : TY G (pushN (A2 b c) rnil) q) : TY G (rpush b (rpush c B)) (exch q) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | _+2, e => cases e⟩ hq
theorem ty_prodF (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : TY G (pushN (A2 a c) rnil) (prodF b p q) := ⟨P1.pa.1, q_lift hp c, ty_ex3 hq⟩
omit P1 in
theorem open_prodL (hq : TY G (pushN (A2 b c) rnil) q) (x : Nat) : atx x (prodF b p q) = .ex b (lift1 (atx x p) ⋏ exch q) := by
  show RF.ex b (.conj (rapply (under (under (openA (free x)))) (lift1 p)) (rapply (under (under (openA (free x)))) (exch q))) = _
  rw [lift1_under, exch_under, fix2 hq (fun _ => rfl) rfl rfl]
omit P1 in
theorem open_prodF (hq : TY G (pushN (A2 b c) rnil) q) (x z : Nat) : rat2 x z (prodF b p q) = Th b p q x z := by
  show rat z (atx x _) = _
  rw [open_prodL hq]
  show RF.ex b (.conj (rapply (under (openA (free z))) (lift1 _)) (rapply (under (openA (free z))) (exch q))) = _
  rw [open_lift1, show rapply (under (openA (free z))) (exch q) = rat z q from exch_at (a := b) q z]; rfl
theorem at_Th (p q : RF) (x y z : Nat) : rat y (atx x p ⋏ rat z q) = (rat2 x y p ⋏ rat2 y z q) := by
  show RF.conj _ (rat y (rat z q)) = _
  rw [open_swap]
variable [P0 : PrA (A2 a b)] {x z : Nat} (hx : G x = some a) (hz : G z = some c)
include hx hz in
omit P0 P1 in
theorem ty_Th (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : TY G (rpush b rnil) (atx x p ⋏ rat z q) := ⟨q_at hp hx, qtyped_apply (open_maps hz) hq⟩
include hx hz in
omit P0 in
theorem ok_Th (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : OK G (Th b p q x z) := ⟨P1.pa.1, ty_Th hx hz hp hq⟩
section
variable (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q)
include hp hq hx hz
omit P0 in
/-- **∗10·24**: xRy . ySz .⊃. (∃y) . xRy . ySz. -/
theorem Th_I {y : Nat} (hy : G y = some b) : Pr G Ax (rat2 x y p ⋏ rat2 y z q ⊃ᶠ Th b p q x z) := by
  have k := QTrace.exI (Ax := Ax) hy (ty_Th hx hz hp hq) P1.pa.1
  rwa [at_Th] at k
omit P0 in
/-- **∗10·23**, with ∗10·11. -/
theorem Th_E (rich : Rich G) {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (rat2 x y p ⋏ rat2 y z q ⊃ᶠ C)) : Pr G Ax (Th b p q x z ⊃ᶠ C) :=
  exE rich P1.pa.1 oC (ty_Th hx hz hp hq) fun y hy => by rw [at_Th]; exact k y hy
variable (hp' : TY G (pushN (A2 a b) rnil) p') (hq' : TY G (pushN (A2 b c) rnil) q') (rich : Rich G) (cc : Closed Predicative G Ax)
include rich cc hp' hq'
omit P0 in
/-- **∗10·281**, with ∗10·11. -/
theorem Th_iff (k : ∀ y, G y = some b → Pr G Ax (rat2 x y p ⋏ rat2 y z q ≡ᶠ rat2 x y p' ⋏ rat2 y z q')) : Pr G Ax (Th b p q x z ≡ᶠ Th b p' q' x z) :=
  ex_iff rich cc P1.pa.1 (ty_Th hx hz hp hq) (ty_Th hx hz hp' hq') fun y hy => by rw [at_Th, at_Th]; exact k y hy
omit P0 in
/-- The same under a hypothesis. -/
theorem Th_iffC {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (C ⊃ᶠ (rat2 x y p ⋏ rat2 y z q ≡ᶠ rat2 x y p' ⋏ rat2 y z q'))) : Pr G Ax (C ⊃ᶠ (Th b p q x z ≡ᶠ Th b p' q' x z)) :=
  ex_iffC rich cc P1.pa.1 oC (ty_Th hx hz hp hq) (ty_Th hx hz hp' hq') fun y hy => by rw [at_Th, at_Th]; exact k y hy
omit P0 in
/-- **∗10·28**, with ∗10·11·21. -/
theorem Th_impC {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (C ⊃ᶠ (rat2 x y p ⋏ rat2 y z q ⊃ᶠ rat2 x y p' ⋏ rat2 y z q'))) : Pr G Ax (C ⊃ᶠ (Th b p q x z ⊃ᶠ Th b p' q' x z)) :=
  ex_impC rich cc P1.pa.1 oC (ty_Th hx hz hp hq) (ty_Th hx hz hp' hq') fun y hy => by rw [at_Th, at_Th]; exact k y hy
end
/-- (∃y) . p(x,y) . q(y,z) .≡. (∃y) . p′(x,y) . q′(y,z), for every x and z: ∗10·11·281 and ∗11·11. -/
theorem prod_congr [P2 : PrA (A2 a c)] (rich : Rich G) (cc : Closed Predicative G Ax) (h : Fa G Ax (A2 a b) (p ≡ᶠ p')) (k : Fa G Ax (A2 b c) (q ≡ᶠ q')) : Fa G Ax (A2 a c) (prodF b p q ≡ᶠ prodF b p' q') := by
  have h1 : TY G (pushN (A2 a b) rnil) p := h.1.1.1; have h2 : TY G (pushN (A2 a b) rnil) p' := h.1.1.2
  have k1 : TY G (pushN (A2 b c) rnil) q := k.1.1.1; have k2 : TY G (pushN (A2 b c) rnil) q' := k.1.1.2
  refine gen2 rich (tyI (ty_prodF h1 k1) (ty_prodF h2 k2)) fun x z hx hz => ?_
  show Pr G Ax (rat2 x z (prodF b p q) ≡ᶠ rat2 x z (prodF b p' q'))
  rw [open_prodF k1, open_prodF k2]
  exact Th_iff hx hz h1 k1 h2 k2 rich cc fun y hy => by
    have i := h.at2 cc hx hy; have j := k.at2 cc hy hz
    have i : Pr G Ax (rat2 x y p ≡ᶠ rat2 x y p') := i
    have j : Pr G Ax (rat2 y z q ≡ᶠ rat2 y z q') := j
    exact lin1 cc i fun _ => lin1 cc j fun _ => lin0 (by sig) (by prop)
end Prod

section Def
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)]
/-- x̂ẑ{(∃y) . p(x,y) . q(y,z)}. -/
def prK {p q : RF} (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) : Rl G a c := ⟨prodF b p q, ty_prodF hp hq⟩
/-- **∗34·01**: R | S = x̂ẑ{(∃y) . xRy . ySz}. -/
def Kls.prod (R : Rl G a b) (S : Rl G b c) : Rl G a c := prK (tyM R) (tyM S)
/-- **∗34·02**: R² = R | R. -/
def Kls.sq [PrA (A2 a a)] (R : Rl G a a) : Rl G a a := R.prod R
/-- **∗34·03**: R³ = R² | R. -/
def Kls.cu [PrA (A2 a a)] (R : Rl G a a) : Rl G a a := R.sq.prod R
/-- **∗34·22**: P | Q | R = (P | Q) | R. -/
def prod3 [PrA (A2 a c)] [PrA (A2 c d)] (P : Rl G a b) (Q : Rl G b c) (R : Rl G c d) : Rl G a d := (P.prod Q).prod R
/-- ∗12·11 where ∗34·01 puts a function: at "(∃y) . xRy . ySz", for an R and an S that have predicative functions. -/
class Prod11 (G : RCtx) (Ax : RF → Prop) (a b c : RTy) [PrA (A2 a b)] [PrA (A2 b c)] : Prop where
  red : ∀ (R : Rl G a b) (S : Rl G b c) [RdC Ax R] [RdC Ax S], RedAt G Ax (A2 a c) (R.prod S).f
instance [w : Prod11 G Ax a b c] (R : Rl G a b) (S : Rl G b c) [RdC Ax R] [RdC Ax S] : RdC Ax (R.prod S) := ⟨w.red R S⟩
instance [PrA (A2 a a)] [Prod11 G Ax a a a] (R : Rl G a a) [RdC Ax R] : RdC Ax R.sq := (inferInstance : RdC Ax (R.prod R))
instance [PrA (A2 a a)] [Prod11 G Ax a a a] (R : Rl G a a) [RdC Ax R] : RdC Ax R.cu := (inferInstance : RdC Ax (R.sq.prod R))
instance [PrA (A2 a c)] [PrA (A2 c d)] [Prod11 G Ax a b c] [Prod11 G Ax a c d] (P : Rl G a b) (Q : Rl G b c) (R : Rl G c d) [RdC Ax P] [RdC Ax Q] [RdC Ax R] : RdC Ax (prod3 P Q R) := (inferInstance : RdC Ax ((P.prod Q).prod R))
variable [P2 : PrA (A2 a c)] [E : Cal G Ax (A2 a c)]
/-- ∗12·11 for a product of which a factor is a description that is a relation. -/
theorem rd_prK [Prod11 G Ax a b c] {p q : RF} {R : Rl G a b} {S : Rl G b c} [RdC Ax R] [RdC Ax S] (h : Fa G Ax (A2 a b) (∊R ≡ᶠ p)) (k : Fa G Ax (A2 b c) (∊S ≡ᶠ q)) : RdC Ax (prK h.1.1.2 k.1.1.2) :=
  ⟨red_ext (R.prod S).ty (prK h.1.1.2 k.1.1.2).ty (RdC.red (α := R.prod S)) (prod_congr E.rich E.cc h k).2⟩
omit P0 in
/-- ∗21·3 at x̂ẑ{(∃y) . p(x,y) . q(y,z)}, at names. -/
theorem prK_at {p q : RF} (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q) [RdC Ax (prK hp hq)] {x z : Nat} (hx : G x = some a) (hz : G z = some c) :
    Pr G Ax (rat2 x z ∊(prK hp hq) ≡ᶠ Th b p q x z) := by
  have k : Pr G Ax (rat2 x z ∊(prK hp hq) ≡ᶠ rat2 x z (prodF b p q)) := (f20_3 (prK hp hq)).at2 E.cc hx hz
  rwa [open_prodF hq] at k
end Def

/-! ## 3. ∗11 -/
section Three
variable (rich : Rich G) (cc : Closed Predicative G Ax)
include rich cc
/-- **∗11·55**: (∃x,y) . φx . ψ(x,y) .≡: (∃x) : φx : (∃y) . ψ(x,y). -/
theorem n11_55 [P : PrA (A2 a b)] {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (pushN (A2 a b) rnil) ψ) : Pr G Ax (.ex a (.ex b (rshift φ ⋏ ψ)) ≡ᶠ .ex a (φ ⋏ .ex b ψ)) := by
  refine ex_iff rich cc P.pa.1 (u := .ex b (rshift φ ⋏ ψ)) (w := φ ⋏ .ex b ψ) ⟨P.pa.2.1, q_shift hφ b, hψ⟩ ⟨hφ, P.pa.2.1, hψ⟩ fun x hx => ?_
  have k := cite10_35 (Ax := Ax) rich cc P.pa.2.1 (qrat_ok hx hφ) (q_at hψ hx)
  show Pr G Ax (.ex b (atx x (rshift φ) ⋏ atx x ψ) ≡ᶠ rat x φ ⋏ .ex b (atx x ψ))
  rw [show atx x (rshift φ) = rshift (rat x φ) from under_shift _ φ]
  exact iff_comm' cc k
/-- **∗11·54**: (∃x,y) . φx . ψy .≡: (∃x) . φx : (∃y) . ψy. -/
theorem n11_54 (pa : Predicative a) (pb : Predicative b) {φ ψ : RF} (hφ : TY G (rpush a rnil) φ) (hψ : TY G (rpush b rnil) ψ) : Pr G Ax (.ex a (.ex b (rshift φ ⋏ ψ)) ≡ᶠ .ex a φ ⋏ .ex b ψ) := by
  have o1 : OK G (.ex a φ) := ⟨pa, hφ⟩; have o2 : OK G (.ex b ψ) := ⟨pb, hψ⟩
  have t1 : TY G (rpush b (rpush a rnil)) (rshift φ ⋏ ψ) := ⟨q_shift hφ b, q_more hψ _⟩
  have t2 : TY G (rpush a rnil) (.ex b (rshift φ ⋏ ψ)) := ⟨pb, t1⟩
  have e : ∀ x y, rat2 x y (rshift φ ⋏ ψ) = (rat x φ ⋏ rat y ψ) := fun x y => by
    show RF.conj (rat y (atx x (rshift φ))) (rat y (atx x ψ)) = _
    rw [show atx x (rshift φ) = rshift (rat x φ) from under_shift _ φ, ratShift, show atx x ψ = ψ from fix1 hψ (fun _ => rfl) rfl]
  refine iff_intro cc (exE2 rich pa pb t1 (C := .ex a φ ⋏ .ex b ψ) ⟨o1, o2⟩ fun x y hx hy => ?_) ?_
  · rw [e]
    exact lin1 cc (QTrace.exI (Ax := Ax) hx hφ pa) fun _ => lin1 cc (QTrace.exI (Ax := Ax) hy hψ pb) fun _ => lin0 (by sig) (by prop)
  · have k : Pr G Ax (.ex a φ ⊃ᶠ (.ex b ψ ⊃ᶠ .ex a (.ex b (rshift φ ⋏ ψ)))) := exE rich pa ⟨o2, pa, t2⟩ hφ fun x hx => by
      have o := qrat_ok hx hφ
      have k' : Pr G Ax (.ex b ψ ⊃ᶠ (rat x φ ⊃ᶠ .ex a (.ex b (rshift φ ⋏ ψ)))) := exE rich pb ⟨o, pa, t2⟩ hψ fun y hy => by
        have i := QTrace.exI (Ax := Ax) hy (u := atx x (rshift φ ⋏ ψ)) (q_at t1 hx) pb
        have i : Pr G Ax (rat2 x y (rshift φ ⋏ ψ) ⊃ᶠ rat x (.ex b (rshift φ ⋏ ψ))) := i
        rw [e] at i
        exact lin1 cc i fun _ => lin1 cc (QTrace.exI (Ax := Ax) hx t2 pa) fun _ => lin0 (by sig) (by prop)
      exact lin1 cc k' fun _ => lin0 (by sig) (by prop)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- **∗11·6**: (∃z) : (∃y) . ψy . φ(y,z) : χz .≡: (∃y) : ψy : (∃z) . φ(y,z) . χz. -/
theorem n11_6 [P : PrA (A2 b c)] {φ ψ χ : RF} (hψ : TY G (rpush b rnil) ψ) (hφ : TY G (pushN (A2 b c) rnil) φ) (hχ : TY G (rpush c rnil) χ) :
    Pr G Ax (.ex c (.ex b (lift1 ψ ⋏ exch φ) ⋏ χ) ≡ᶠ .ex b (ψ ⋏ .ex c (φ ⋏ χ))) := by
  have pb := P.pa.1; have pc := P.pa.2.1
  have t1 : TY G (rpush b (rpush c rnil)) (lift1 ψ ⋏ exch φ) := ⟨q_lift hψ c, q_swap hφ⟩
  have t2 : TY G (rpush c rnil) (.ex b (lift1 ψ ⋏ exch φ) ⋏ χ) := ⟨⟨pb, t1⟩, hχ⟩
  have t3 : TY G (rpush c (rpush b rnil)) (φ ⋏ χ) := ⟨hφ, q_more hχ _⟩
  have t4 : TY G (rpush b rnil) (ψ ⋏ .ex c (φ ⋏ χ)) := ⟨hψ, pc, t3⟩
  have e1 : ∀ z y, rat y (atx z (lift1 ψ ⋏ exch φ)) = (rat y ψ ⋏ rat2 y z φ) := fun z y => by
    show RF.conj (rat y (rapply _ (lift1 ψ))) (rat y (rapply _ (exch φ))) = _
    rw [open_lift1, show rapply (under (openA (free z))) (exch φ) = rat z φ from exch_at (a := b) φ z, open_swap]
  have e2 : ∀ y z, rat z (atx y (φ ⋏ χ)) = (rat2 y z φ ⋏ rat z χ) := fun y z => by
    show RF.conj _ (rat z (atx y χ)) = _
    rw [show atx y χ = χ from fix1 hχ (fun _ => rfl) rfl]
  have O1 : OK G (.ex c (.ex b (lift1 ψ ⋏ exch φ) ⋏ χ)) := ⟨pc, t2⟩
  have O2 : OK G (.ex b (ψ ⋏ .ex c (φ ⋏ χ))) := ⟨pb, t4⟩
  refine iff_intro cc (exE rich pc O2 t2 fun z hz => ?_) (exE rich pb O1 t4 fun y hy => ?_)
  · have oz := qrat_ok hz hχ
    have k : Pr G Ax (.ex b (atx z (lift1 ψ ⋏ exch φ)) ⊃ᶠ (rat z χ ⊃ᶠ .ex b (ψ ⋏ .ex c (φ ⋏ χ)))) := exE rich pb ⟨oz, O2⟩ (q_at t1 hz) fun y hy => by
      rw [e1]
      have i := QTrace.exI (Ax := Ax) hz (q_at t3 hy) pc
      have j : Pr G Ax (rat y ψ ⋏ .ex c (atx y (φ ⋏ χ)) ⊃ᶠ .ex b (ψ ⋏ .ex c (φ ⋏ χ))) := QTrace.exI (Ax := Ax) hy t4 pb
      rw [e2] at i
      exact lin1 cc i fun _ => lin1 cc j fun _ => lin0 (by sig) (by prop)
    show Pr G Ax (.ex b (atx z (lift1 ψ ⋏ exch φ)) ⋏ rat z χ ⊃ᶠ _)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  · have oy := qrat_ok hy hψ
    have k : Pr G Ax (.ex c (atx y (φ ⋏ χ)) ⊃ᶠ (rat y ψ ⊃ᶠ .ex c (.ex b (lift1 ψ ⋏ exch φ) ⋏ χ))) := exE rich pc ⟨oy, O1⟩ (q_at t3 hy) fun z hz => by
      rw [e2]
      have i := QTrace.exI (Ax := Ax) hy (q_at t1 hz) pb
      have j : Pr G Ax (.ex b (atx z (lift1 ψ ⋏ exch φ)) ⋏ rat z χ ⊃ᶠ .ex c (.ex b (lift1 ψ ⋏ exch φ) ⋏ χ)) := QTrace.exI (Ax := Ax) hz t2 pc
      rw [e1] at i
      exact lin1 cc i fun _ => lin1 cc j fun _ => lin0 (by sig) (by prop)
    show Pr G Ax (rat y ψ ⋏ .ex c (atx y (φ ⋏ χ)) ⊃ᶠ _)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
end Three

/-! ### ∗11·24 ·27 at a relative product -/
/-- xRy . ySz as a function of z, x and y, in this order from within. -/
def triZ (p q : RF) : RF := rapply ⟨free, fun | 0 => bound 2 | 1 => bound 1 | i+2 => bound (i+3)⟩ p ⋏ lift1 q
section Tri
variable [P0 : PrA (A2 a b)] [P1 : PrA (A2 b c)] {p q : RF} (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 b c) rnil) q)
include hp hq
omit P0 P1 in
theorem ty_triZ : TY G (rpush c (rpush a (rpush b rnil))) (triZ p q) :=
  ⟨qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | _+2, e => cases e⟩ hp, q_lift hq a⟩
omit P0 P1 hp hq in
theorem open_triZ (y : Nat) : rapply (under (under (openA (free y)))) (triZ p q) = (rshift (rat y p) ⋏ lift1 (atx y q)) := by
  show RF.conj (rapply _ (rapply _ p)) (rapply _ (lift1 q)) = _
  rw [lift1_under, show rshift (rat y p) = rapply ⟨free, fun | 0 => free y | i+1 => bound (i+1)⟩ p from rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | _+1 => rfl⟩,
    rapply_then (e := ⟨free, fun | 0 => free y | i+1 => bound (i+1)⟩) (p := p) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
variable (rich : Rich G) (cc : Closed Predicative G Ax)
include rich cc
/-- **∗11·27 ·24**: (∃x,z) : (∃y) . xRy . ySz :≡: (∃y) : (∃x,z) . xRy . ySz. This is an exchange of quantifiers. -/
theorem n11_24 : Pr G Ax (.ex a (.ex c (prodF b p q)) ≡ᶠ .ex b (.ex a (.ex c (triZ p q)))) := by
  have pa := P0.pa.1; have pb := P1.pa.1; have pc := P1.pa.2.1
  have t := ty_triZ hp hq; have u := ty_prodF hp hq
  have t1 : TY G (rpush b rnil) (.ex a (.ex c (triZ p q))) := ⟨pa, pc, t⟩
  have O1 : OK G (.ex a (.ex c (prodF b p q))) := ⟨pa, pc, u⟩; have O2 : OK G (.ex b (.ex a (.ex c (triZ p q)))) := ⟨pb, t1⟩
  have e : ∀ x y z, rat2 x z (rshift (rat y p) ⋏ lift1 (atx y q)) = (rat2 x y p ⋏ rat2 y z q) := fun x y z => by
    show RF.conj (rat z (atx x (rshift _))) (rat z (atx x (lift1 _))) = _
    rw [show atx x (rshift (rat y p)) = rshift (rat x (rat y p)) from under_shift _ _, ratShift, show atx x (lift1 (atx y q)) = atx y q from open_lift1 _ _, open_swap]
  have ty : ∀ {y}, G y = some b → TY G (pushN (A2 a c) rnil) (rshift (rat y p) ⋏ lift1 (atx y q)) := fun hy => ⟨q_shift (qtyped_apply (open_maps hy) hp) c, q_lift (q_at hq hy) a⟩
  have o : ∀ y, rat y (.ex a (.ex c (triZ p q))) = .ex a (.ex c (rshift (rat y p) ⋏ lift1 (atx y q))) := fun y => congrArg (fun r => RF.ex a (.ex c r)) (open_triZ y)
  refine iff_intro cc (exE2 rich pa pc u O2 fun x z hx hz => ?_) (exE rich pb O1 t1 fun y hy => ?_)
  · rw [open_prodF hq]
    refine Th_E hx hz hp hq rich O2 fun y hy => ?_
    have i := QTrace.exI (Ax := Ax) hy t1 pb
    rw [o] at i
    have j := QTrace.exI (Ax := Ax) hz (q_at (ty hy) hx) pc
    have j : Pr G Ax (rat2 x z (rshift (rat y p) ⋏ lift1 (atx y q)) ⊃ᶠ _) := j
    rw [e] at j
    have l : Pr G Ax (.ex c (atx x (rshift (rat y p) ⋏ lift1 (atx y q))) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hx (u := .ex c (rshift (rat y p) ⋏ lift1 (atx y q))) ⟨pc, ty hy⟩ pa
    exact lin1 cc i fun _ => lin1 cc j fun _ => lin1 cc l fun _ => lin0 (by sig) (by prop)
  · rw [o]
    refine exE2 rich pa pc (ty hy) O1 fun x z hx hz => ?_
    rw [e]
    have i := Th_I (Ax := Ax) hx hz hp hq hy
    have j : Pr G Ax (rat2 x z (prodF b p q) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hz (q_at u hx) pc
    rw [open_prodF hq] at j
    have l : Pr G Ax (.ex c (atx x (prodF b p q)) ⊃ᶠ _) := QTrace.exI (Ax := Ax) hx (u := .ex c (prodF b p q)) ⟨pc, u⟩ pa
    exact lin1 cc i fun _ => lin1 cc j fun _ => lin1 cc l fun _ => lin0 (by sig) (by prop)
end Tri
end M3

#print axioms M3.ap_congr
#print axioms M3.fix2
#print axioms M3.fix1
#print axioms M3.more2
#print axioms M3.ok2
#print axioms M3.Fa.at2
#print axioms M3.gen2
#print axioms M3.Fa.at1
#print axioms M3.ty_ex3
#print axioms M3.ty_prodF
#print axioms M3.open_prodL
#print axioms M3.open_prodF
#print axioms M3.at_Th
#print axioms M3.ty_Th
#print axioms M3.ok_Th
#print axioms M3.Th_I
#print axioms M3.Th_E
#print axioms M3.Th_iff
#print axioms M3.Th_iffC
#print axioms M3.Th_impC
#print axioms M3.prod_congr
#print axioms M3.rd_prK
#print axioms M3.prK_at
#print axioms M3.n11_55
#print axioms M3.n11_54
#print axioms M3.n11_6
#print axioms M3.ty_triZ
#print axioms M3.open_triZ
#print axioms M3.n11_24
