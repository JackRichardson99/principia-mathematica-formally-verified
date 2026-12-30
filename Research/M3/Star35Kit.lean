import Research.M3.Star34
/-
∗35 · Tools: relations with limited domains and converse domains.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗35, without running Lean; nothing here is independently verified. No existing file is changed.

  `limK p r`     x̂ŷ{px . r(x,y)}            `α ↿ R`    α↿R, **∗35·01**: x̂ŷ(x ∈ α . xRy)
  `rimK r q`     x̂ŷ{r(x,y) . qy}            `R ↾ β`    R↾β, **∗35·02**: x̂ŷ(xRy . y ∈ β)
  `bimK p r q`   x̂ŷ{px . r(x,y) . qy}       `bim α R β` α↿R↾β, **∗35·03**: x̂ŷ(x ∈ α . xRy . y ∈ β)
  `upK p q`      x̂ŷ{px . qy}                `α ⇑ β`    α↑β, **∗35·04**: x̂ŷ(x ∈ α . y ∈ β)
  `capDs α hu`    α ∩ (ια)(uα), by ∗22·02, as in α ∩ D‘R, the description with the smallest scope

p and q are "x ∈ α" and "y ∈ β", or, where the limiting class is a description as in R ↾ D‘S, "x ∈ (ια)(uα)". x and y may be of two types.
"x ∈ α" is here taken as a function of x and y. `Cyl11` is ∗12·11 at this function; ∗12·11 at the four functions which the definitions put is got from it.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- By ∗1 to ∗5 from the lines named, `cc` being the closure of the premisses. -/
syntax "by5" term:max "[" term,* "]" : term
macro_rules
  | `(by5 $_c []) => `(M3.lin0 (by sig) (by prop))
  | `(by5 $c [$d]) => `(M3.lin1 $c $d fun _ => by5 $c [])
  | `(by5 $c [$d, $ds,*]) => `(M3.lin1 $c $d fun _ => by5 $c [$ds,*])

/-! ## 1. The four relations -/

section Def
variable [P0 : PrA (A2 a b)] {p q r : RF}
def limK (hp : TY G (rpush a rnil) p) (hr : TY G (pushN (A2 a b) rnil) r) : Rl G a b := ⟨rshift p ⋏ r, q_shift hp b, hr⟩
def rimK (hr : TY G (pushN (A2 a b) rnil) r) (hq : TY G (rpush b rnil) q) : Rl G a b := ⟨r ⋏ q, hr, q_more hq _⟩
def bimK (hp : TY G (rpush a rnil) p) (hr : TY G (pushN (A2 a b) rnil) r) (hq : TY G (rpush b rnil) q) : Rl G a b := ⟨(rshift p ⋏ r) ⋏ q, ⟨q_shift hp b, hr⟩, q_more hq _⟩
omit P0 in
def upK (hp : TY G (rpush a rnil) p) (hq : TY G (rpush b rnil) q) : Rl G a b := ⟨rshift p ⋏ q, q_shift hp b, q_more hq _⟩
variable [Pa : PrA (A1 a)] [Pb : PrA (A1 b)]
omit Pb in
/-- **∗35·01**: α↿R = x̂ŷ(x ∈ α . xRy). -/
def Kls.lim (α : Kls G (A1 a)) (R : Rl G a b) : Rl G a b := limK (tyM α) (tyM R)
omit Pa in
/-- **∗35·02**: R↾β = x̂ŷ(xRy . y ∈ β). -/
def Kls.rim (R : Rl G a b) (β : Kls G (A1 b)) : Rl G a b := rimK (tyM R) (tyM β)
/-- **∗35·03**: α↿R↾β = x̂ŷ(x ∈ α . xRy . y ∈ β). -/
def bim (α : Kls G (A1 a)) (R : Rl G a b) (β : Kls G (A1 b)) : Rl G a b := bimK (tyM α) (tyM R) (tyM β)
omit P0 in
/-- **∗35·04**: α↑β = x̂ŷ(x ∈ α . y ∈ β). -/
def Kls.up (α : Kls G (A1 a)) (β : Kls G (A1 b)) : Rl G a b := upK (tyM α) (tyM β)
end Def
scoped infixr:72 " ↿ " => Kls.lim
scoped infixl:71 " ↾ " => Kls.rim
scoped infix:72 " ⇑ " => Kls.up

/-! ## 2. ∗12·11 at these functions -/

/-- ∗12·11 at "x ∈ α" and at "y ∈ β", each as a function of x and y. -/
class Cyl11 (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A1 a)] [PrA (A1 b)] : Prop where
  fst : ∀ α : Kls G (A1 a), RedAt G Ax (A2 a b) (rshift ∊α)
  snd : ∀ β : Kls G (A1 b), RedAt G Ax (A2 a b) ∊β
section Red
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] {p q r : RF}
/-- ∗12·11 at "φ(x,y) . ψ(x,y)", if φ and ψ have predicative functions. -/
theorem red_and (hp : TY G (pushN (A2 a b) rnil) p) (hr : TY G (pushN (A2 a b) rnil) r) (i : RedAt G Ax (A2 a b) p) (j : RedAt G Ax (A2 a b) r) : RedAt G Ax (A2 a b) (p ⋏ r) := by
  let K : Rl G a b := ⟨p, hp⟩; let L : Rl G a b := ⟨r, hr⟩
  haveI : RdC Ax K := ⟨i⟩; haveI : RdC Ax L := ⟨j⟩
  exact red_ext (K ∩ᶜ L).ty (χ := p ⋏ r) ⟨hp, hr⟩ (E0.cap K L) (mkF (fc (f20_3 K) (fc (f20_3 L) f0)) (q := ∊K ⋏ ∊L ≡ᶠ p ⋏ r) (tyI ⟨tyM K, tyM L⟩ ⟨hp, hr⟩) (by show ∀ v, (∀ s ∈ [(∊K ≡ᶠ p), (∊L ≡ᶠ r)], pv v s) → _; tauto5)).2
variable [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] [C : Cyl11 G Ax a b]
omit E0 in
theorem name1 (x y : Nat) (p : RF) : rat2 x y (rshift p) = rat x p := by
  show rat y (atx x (rshift p)) = _
  rw [show atx x (rshift p) = rshift (rat x p) from under_shift _ p, ratShift]
omit P0 E0 Pa Pb Ea Eb C in
theorem name2 (hq : TY G (rpush b rnil) q) (x y : Nat) : rat2 x y q = rat y q := congrArg (rat y) (fix1 hq (fun _ => rfl) rfl)
omit E0 Pb Ea Eb C in
theorem all_fst (rich : Rich G) (h : Fa G Ax (A1 a) p) : Fa G Ax (A2 a b) (rshift p) := gen2 rich (q_shift h.1 b) fun x y hx _ => by rw [name1]; exact h.at1 hx
omit E0 Pa Ea Eb C in
theorem all_snd (rich : Rich G) (h : Fa G Ax (A1 b) q) : Fa G Ax (A2 a b) q := gen2 rich (q_more h.1 _) fun x y _ hy => by rw [name2 h.1]; exact h.at1 hy
omit Eb in
/-- ∗12·11 at "px", as a function of x and y, if px .≡. x ∈ α. -/
theorem red_fst {α : Kls G (A1 a)} (h : Fa G Ax (A1 a) (∊α ≡ᶠ p)) : RedAt G Ax (A2 a b) (rshift p) :=
  red_ext (q_shift (tyM α) b) (q_shift h.1.1.2 b) (C.fst α) (all_fst (b := b) (p := ∊α ≡ᶠ p) Ea.rich h).2
omit Ea in
theorem red_snd {β : Kls G (A1 b)} (h : Fa G Ax (A1 b) (∊β ≡ᶠ q)) : RedAt G Ax (A2 a b) q :=
  red_ext (q_more (tyM β) _) (q_more h.1.1.2 _) (C.snd β) (all_snd (a := a) (q := ∊β ≡ᶠ q) Eb.rich h).2
omit Pa Pb Ea Eb C in
theorem self2 {as : Args} [P : PrA as] [E : Cal G Ax as] {p : RF} (h : TY G (pushN as rnil) p) : Fa G Ax as (p ≡ᶠ p) := mkF f0 (tyI h h) (by tauto5)
omit Eb in
theorem rd_lim {α : Kls G (A1 a)} (h : Fa G Ax (A1 a) (∊α ≡ᶠ p)) (R : Rl G a b) : RdC Ax (limK h.1.1.2 (tyM R)) := ⟨red_and (q_shift h.1.1.2 b) (tyM R) (red_fst h) (E0.hat R)⟩
omit Ea in
theorem rd_rim (R : Rl G a b) {β : Kls G (A1 b)} (h : Fa G Ax (A1 b) (∊β ≡ᶠ q)) : RdC Ax (rimK (tyM R) h.1.1.2) := ⟨red_and (tyM R) (q_more h.1.1.2 _) (E0.hat R) (red_snd h)⟩
theorem rd_bim {α : Kls G (A1 a)} {β : Kls G (A1 b)} (h : Fa G Ax (A1 a) (∊α ≡ᶠ p)) (R : Rl G a b) (k : Fa G Ax (A1 b) (∊β ≡ᶠ q)) : RdC Ax (bimK h.1.1.2 (tyM R) k.1.1.2) :=
  ⟨red_and (p := rshift p ⋏ ∊R) ⟨q_shift h.1.1.2 b, tyM R⟩ (q_more k.1.1.2 _) (rd_lim h R).red (red_snd k)⟩
theorem rd_up {α : Kls G (A1 a)} {β : Kls G (A1 b)} (h : Fa G Ax (A1 a) (∊α ≡ᶠ p)) (k : Fa G Ax (A1 b) (∊β ≡ᶠ q)) : RdC Ax (upK h.1.1.2 k.1.1.2) :=
  ⟨red_and (q_shift h.1.1.2 b) (q_more k.1.1.2 _) (red_fst h) (red_snd k)⟩
instance (α : Kls G (A1 a)) (R : Rl G a b) [Ea : Cal G Ax (A1 a)] : RdC Ax (α ↿ R) := rd_lim (self2 (tyM α)) R
instance (R : Rl G a b) (β : Kls G (A1 b)) [Eb : Cal G Ax (A1 b)] : RdC Ax (R ↾ β) := rd_rim R (self2 (tyM β))
instance (α : Kls G (A1 a)) (R : Rl G a b) (β : Kls G (A1 b)) [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] : RdC Ax (bim α R β) := rd_bim (self2 (tyM α)) R (self2 (tyM β))
instance (α : Kls G (A1 a)) (β : Kls G (A1 b)) [Ea : Cal G Ax (A1 a)] [Eb : Cal G Ax (A1 b)] : RdC Ax (α ⇑ β) := rd_up (self2 (tyM α)) (self2 (tyM β))
end Red

/-! ## 3. ∗21·3 at these relations, at names -/

section At
variable [P0 : PrA (A2 a b)] [E0 : Cal G Ax (A2 a b)] {p q r : RF} (hp : TY G (rpush a rnil) p) (hr : TY G (pushN (A2 a b) rnil) r) (hq : TY G (rpush b rnil) q) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hx hy
theorem limK_at [RdC Ax (limK hp hr)] : Pr G Ax (rat2 x y ∊(limK hp hr) ≡ᶠ rat x p ⋏ rat2 x y r) := by
  have k : Pr G Ax (rat2 x y ∊(limK hp hr) ≡ᶠ rat2 x y (rshift p) ⋏ rat2 x y r) := (f20_3 (limK hp hr)).at2 E0.cc hx hy
  rwa [name1] at k
theorem rimK_at [RdC Ax (rimK hr hq)] : Pr G Ax (rat2 x y ∊(rimK hr hq) ≡ᶠ rat2 x y r ⋏ rat y q) := by
  have k : Pr G Ax (rat2 x y ∊(rimK hr hq) ≡ᶠ rat2 x y r ⋏ rat2 x y q) := (f20_3 (rimK hr hq)).at2 E0.cc hx hy
  rwa [name2 hq] at k
theorem bimK_at [RdC Ax (bimK hp hr hq)] : Pr G Ax (rat2 x y ∊(bimK hp hr hq) ≡ᶠ (rat x p ⋏ rat2 x y r) ⋏ rat y q) := by
  have k : Pr G Ax (rat2 x y ∊(bimK hp hr hq) ≡ᶠ (rat2 x y (rshift p) ⋏ rat2 x y r) ⋏ rat2 x y q) := (f20_3 (bimK hp hr hq)).at2 E0.cc hx hy
  rwa [name1, name2 hq] at k
theorem upK_at [RdC Ax (upK hp hq)] : Pr G Ax (rat2 x y ∊(upK hp hq) ≡ᶠ rat x p ⋏ rat y q) := by
  have k : Pr G Ax (rat2 x y ∊(upK hp hq) ≡ᶠ rat2 x y (rshift p) ⋏ rat2 x y q) := (f20_3 (upK hp hq)).at2 E0.cc hx hy
  rwa [name1, name2 hq] at k
end At

/-! ## 4. α ∩ D‘R: a class and a description -/

section CapD
variable [Pa : PrA (A1 a)] {u : RF}
/-- α ∩ (ια)(uα) = x̂{x ∈ α . x ∈ (ια)(uα)}, **∗22·02**. -/
def capDs (α : Kls G (A1 a)) (hu : TY G (rpush (cl (A1 a)) rnil) u) : Kls G (A1 a) := ⟨∊α ⋏ xIn a u, tyM α, ty_xIn hu⟩
/-- (ια)(uα) ∩ α. -/
def dsCap (hu : TY G (rpush (cl (A1 a)) rnil) u) (α : Kls G (A1 a)) : Kls G (A1 a) := ⟨xIn a u ⋏ ∊α, ty_xIn hu, tyM α⟩
-- x ∈ α at a name: ∗22·33, ∗22·34, ∗22·35, ∗22·1
variable [Ea : Cal G Ax (A1 a)] {x : Nat} (hx : G x = some a)
include hx
theorem cap1 (α β : Kls G (A1 a)) : Pr G Ax (rat x ∊(α ∩ᶜ β) ≡ᶠ rat x ∊α ⋏ rat x ∊β) := Fa.at1 (fcap α β) hx
theorem cup1 (α β : Kls G (A1 a)) : Pr G Ax (rat x ∊(α ∪ᶜ β) ≡ᶠ rat x ∊α ⋎ rat x ∊β) := Fa.at1 (fcup α β) hx
theorem neg1 (α : Kls G (A1 a)) : Pr G Ax (rat x ∊(−ᶜα) ≡ᶠ ∼ᶠ(rat x ∊α)) := Fa.at1 (fneg α) hx
omit Ea in
theorem le1 (α β : Kls G (A1 a)) : Pr G Ax (α ⋐ β ⊃ᶠ (rat x ∊α ⊃ᶠ rat x ∊β)) := QTrace.inst (Ax := Ax) hx (u := ∊α ⊃ᶠ ∊β) ⟨tyM α, tyM β⟩ Pa.pa.1
end CapD
namespace Is
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)] {u : RF} {q : Kls G (A1 a)} (I : Is Ax u q) (α : Kls G (A1 a))
include I
theorem redR : RdC Ax (capDs α I.ty) := by
  have t := tyM q; have i := I.tyx; have j := tyM α
  exact ⟨red_ext (ψ := (α ∩ᶜ q).f) (α ∩ᶜ q).ty (capDs α I.ty).ty (Ea.cap α q) (mkF (fc I.mem f0) (q := ∊α ⋏ ∊q ≡ᶠ ∊α ⋏ xIn a u) (tyI ⟨j, t⟩ ⟨j, i⟩) (by tauto5)).2⟩
theorem redR' : RdC Ax (dsCap I.ty α) := by
  have t := tyM q; have i := I.tyx; have j := tyM α
  exact ⟨red_ext (ψ := (q ∩ᶜ α).f) (q ∩ᶜ α).ty (dsCap I.ty α).ty (Ea.cap q α) (mkF (fc I.mem f0) (q := ∊q ⋏ ∊α ≡ᶠ xIn a u ⋏ ∊α) (tyI ⟨t, j⟩ ⟨i, j⟩) (by tauto5)).2⟩
/-- **∗22·33**: x ∈ α ∩ (ια)(uα) .≡. x ∈ α . x ∈ (ια)(uα), by ∗20·3 at the class so defined. -/
theorem capDs33 : Fa G Ax (A1 a) (∊(capDs α I.ty) ≡ᶠ ∊α ⋏ xIn a u) := haveI := I.redR α; f20_3 (capDs α I.ty)
theorem dsCap33 : Fa G Ax (A1 a) (∊(dsCap I.ty α) ≡ᶠ xIn a u ⋏ ∊α) := haveI := I.redR' α; f20_3 (dsCap I.ty α)
/-- ∗22·33 at a name. -/
theorem capDs_at {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊(capDs α I.ty) ≡ᶠ rat x ∊α ⋏ IotaS id (A1 a) u (inAt a x)) := by
  have k : Pr G Ax (rat x ∊(capDs α I.ty) ≡ᶠ rat x ∊α ⋏ rat x (xIn a u)) := (I.capDs33 α).at1 hx
  rwa [open_xIn I.ty] at k
theorem dsCap_at {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊(dsCap I.ty α) ≡ᶠ IotaS id (A1 a) u (inAt a x) ⋏ rat x ∊α) := by
  have k : Pr G Ax (rat x ∊(dsCap I.ty α) ≡ᶠ rat x (xIn a u) ⋏ rat x ∊α) := (I.dsCap33 α).at1 hx
  rwa [open_xIn I.ty] at k
omit Ea in
/-- (ια)(uα) ⊂ α and α ⊂ (ια)(uα) at a name: **∗22·1**. -/
theorem leK_at {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊α) ⊃ᶠ (IotaS id (A1 a) u (inAt a x) ⊃ᶠ rat x ∊α)) := by
  have k : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊α) ⊃ᶠ (rat x (xIn a u) ⊃ᶠ rat x ∊α)) := QTrace.inst (Ax := Ax) hx (u := xIn a u ⊃ᶠ ∊α) ⟨I.tyx, tyM α⟩ Pa.pa.1
  rwa [open_xIn I.ty] at k
end Is
-- The same with "x ∈ D‘R" written out, for D, ᗡ and C.
section W
variable [P0 : PrA (A2 a b)] [Pc : PrA (A2 c d)] [Pa : PrA (A1 a)] {W : Mk G Ax a b c d} {R : Rl G c d} {q : Kls G (A1 a)} (I : Is Ax (dV W R) q) (α : Kls G (A1 a)) {x : Nat} (hx : G x = some a)
include I hx
theorem aAt [Ea : Cal G Ax (A1 a)] : Pr G Ax (rat x ∊(capDs α (ty_dV W R)) ≡ᶠ rat x ∊α ⋏ DoD W R (inAt a x)) := I.capDs_at α hx
theorem Aat [Ea : Cal G Ax (A1 a)] : Pr G Ax (rat x ∊(dsCap (ty_dV W R) α) ≡ᶠ DoD W R (inAt a x) ⋏ rat x ∊α) := I.dsCap_at α hx
theorem lAt : Pr G Ax (allN (A1 a) (xIn a (dV W R) ⊃ᶠ ∊α) ⊃ᶠ (DoD W R (inAt a x) ⊃ᶠ rat x ∊α)) := I.leK_at α hx
end W
end M3

#print axioms M3.red_and
#print axioms M3.name1
#print axioms M3.name2
#print axioms M3.all_fst
#print axioms M3.all_snd
#print axioms M3.red_fst
#print axioms M3.red_snd
#print axioms M3.self2
#print axioms M3.rd_lim
#print axioms M3.rd_rim
#print axioms M3.rd_bim
#print axioms M3.rd_up
#print axioms M3.limK_at
#print axioms M3.rimK_at
#print axioms M3.bimK_at
#print axioms M3.upK_at
#print axioms M3.cap1
#print axioms M3.cup1
#print axioms M3.neg1
#print axioms M3.le1
#print axioms M3.Is.redR
#print axioms M3.Is.redR'
#print axioms M3.Is.capDs33
#print axioms M3.Is.dsCap33
#print axioms M3.Is.capDs_at
#print axioms M3.Is.dsCap_at
#print axioms M3.Is.leK_at
#print axioms M3.aAt
#print axioms M3.Aat
#print axioms M3.lAt
