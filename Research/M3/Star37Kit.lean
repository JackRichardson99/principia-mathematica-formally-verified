import Research.M3.Star36
/-
∗37 · Tools: R‘‘β, the class of the terms that have the relation R to members of β.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

  `imgK p r`   x̂{(∃y) . py . r(x,y)}        `R “ β`   R‘‘β, **∗37·01**: x̂{(∃y) . y ∈ β . xRy}
  `Im b p r x` (∃y) . py . r(x,y), x being a name

p is "y ∈ β", or, where β is itself a description as in R‘‘ᗡ‘R, "y ∈ (ια)(uα)". x and y may be of two types.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b c d : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Def
variable [P0 : PrA (A2 a b)] {p r : RF}
def imgK (hp : TY G (rpush b rnil) p) (hr : TY G (pushN (A2 a b) rnil) r) : Kls G (A1 a) := ⟨.ex b (p ⋏ r), P0.pa.2.1, q_more hp _, hr⟩
/-- **∗37·01**: R‘‘β = x̂{(∃y) . y ∈ β . xRy}. -/
def Kls.img [Pb : PrA (A1 b)] (R : Rl G a b) (β : Kls G (A1 b)) : Kls G (A1 a) := imgK (tyM β) (tyM R)
end Def
scoped infixr:80 " “ " => Kls.img
/-- ∗12·1 at "(∃y) . y ∈ β . xRy" as a function of x, for an R that has a predicative function. -/
class Img11 (G : RCtx) (Ax : RF → Prop) (a b : RTy) [PrA (A2 a b)] [PrA (A1 b)] : Prop where
  red : ∀ (R : Rl G a b) (β : Kls G (A1 b)) [RdC Ax R], RedAt G Ax (A1 a) (R “ β).f
instance [PrA (A2 a b)] [PrA (A1 b)] [w : Img11 G Ax a b] (R : Rl G a b) (β : Kls G (A1 b)) [RdC Ax R] : RdC Ax (R “ β) := ⟨w.red R β⟩

def Im (b : RTy) (p r : RF) (x : Nat) : RF := .ex b (p ⋏ atx x r)

section At
variable [P0 : PrA (A2 a b)] [Pa : PrA (A1 a)] [Pb : PrA (A1 b)] {p q r s : RF} {x : Nat}
theorem at_Im (p r : RF) (x y : Nat) : rat y (p ⋏ atx x r) = (rat y p ⋏ rat2 x y r) := rfl
section
variable (hx : G x = some a) (hp : TY G (rpush b rnil) p) (hr : TY G (pushN (A2 a b) rnil) r)
include hx hp hr
omit P0 Pa Pb in
theorem ty_Im : TY G (rpush b rnil) (p ⋏ atx x r) := ⟨hp, q_at hr hx⟩
omit Pa Pb in
theorem ok_Im : OK G (Im b p r x) := ⟨P0.pa.2.1, ty_Im hx hp hr⟩
omit Pa Pb in
theorem Im_I {y : Nat} (hy : G y = some b) : Pr G Ax (rat y p ⋏ rat2 x y r ⊃ᶠ Im b p r x) := .exI hy (ty_Im hx hp hr) P0.pa.2.1
omit Pb in
/-- ∗20·3 at x̂{(∃y) . py . r(x,y)}. -/
theorem imgK_at [Ea : Cal G Ax (A1 a)] [RdC Ax (imgK hp hr)] : Pr G Ax (rat x ∊(imgK hp hr) ≡ᶠ Im b p r x) := by
  have k : Pr G Ax (rat x ∊(imgK hp hr) ≡ᶠ .ex b (atx x p ⋏ atx x r)) := (f20_3 (imgK hp hr)).at1 hx
  rwa [show atx x p = p from fix1 hp (fun _ => rfl) rfl] at k
variable (rich : Rich G)
include rich
omit Pa Pb in
theorem Im_E {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (rat y p ⋏ rat2 x y r ⊃ᶠ C)) : Pr G Ax (Im b p r x ⊃ᶠ C) := exE rich P0.pa.2.1 oC (ty_Im hx hp hr) k
variable (cc : Closed Predicative G Ax) (hq : TY G (rpush b rnil) q) (hs : TY G (pushN (A2 a b) rnil) s)
include cc hq hs
omit Pa Pb in
/-- ∗10·281, and under a hypothesis. -/
theorem Im_iff (k : ∀ y, G y = some b → Pr G Ax (rat y p ⋏ rat2 x y r ≡ᶠ rat y q ⋏ rat2 x y s)) : Pr G Ax (Im b p r x ≡ᶠ Im b q s x) := ex_iff rich cc P0.pa.2.1 (ty_Im hx hp hr) (ty_Im hx hq hs) k
omit Pa Pb in
theorem Im_iffC {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (C ⊃ᶠ (rat y p ⋏ rat2 x y r ≡ᶠ rat y q ⋏ rat2 x y s))) : Pr G Ax (C ⊃ᶠ (Im b p r x ≡ᶠ Im b q s x)) := ex_iffC rich cc P0.pa.2.1 oC (ty_Im hx hp hr) (ty_Im hx hq hs) k
omit Pa Pb in
/-- ∗10·28 under a hypothesis. -/
theorem Im_impC {C : RF} (oC : OK G C) (k : ∀ y, G y = some b → Pr G Ax (C ⊃ᶠ (rat y p ⋏ rat2 x y r ⊃ᶠ rat y q ⋏ rat2 x y s))) : Pr G Ax (C ⊃ᶠ (Im b p r x ⊃ᶠ Im b q s x)) := by
  have o := ok_Im hx hq hs
  have l1 := Im_E (Ax := Ax) hx hp hr rich (C := C ⊃ᶠ Im b q s x) ⟨oC, o⟩ fun y hy => by
    have o1 : OK G (rat y p ⋏ rat2 x y r) := qrat_ok hy (ty_Im hx hp hr)
    exact by5 cc [k y hy, Im_I hx hq hs hy]
  exact by5 cc [l1]
end
end At

/-! ## Classes at a name: ∗10·11 with ∗20·43, and ∗22·1 -/
section Kl
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)] (K L : Kls G (A1 a))
theorem klAt [RdC Ax K] [RdC Ax L] (k : ∀ x, G x = some a → Pr G Ax (rat x ∊K ≡ᶠ rat x ∊L)) : Pr G Ax (K ≐ L) :=
  iff_mp' Ea.cc (gen0 Ea.rich Pa.pa.1 (u := ∊K ≡ᶠ ∊L) k) (k20_43 K L)
theorem klAtC [RdC Ax K] [RdC Ax L] {C : RF} (oC : OK G C) (k : ∀ x, G x = some a → Pr G Ax (C ⊃ᶠ (rat x ∊K ≡ᶠ rat x ∊L))) : Pr G Ax (C ⊃ᶠ K ≐ L) :=
  s_impT Ea.cc (genC Ea.rich Pa.pa.1 oC (u := ∊K ≡ᶠ ∊L) (tyI (as := A1 a) (tyM K) (tyM L)) k) (s_iff2 Ea.cc (k20_43 K L))
/-- From x ∈ K .≡ₓ. x ∈ L to K = L: ∗20·43. -/
theorem ofEqF1 [RdC Ax K] [RdC Ax L] (h : Fa G Ax (A1 a) (∊K ≡ᶠ ∊L)) : Pr G Ax (K ≐ L) := iff_mp' Ea.cc h.2 (k20_43 K L)
theorem subAt (k : ∀ x, G x = some a → Pr G Ax (rat x ∊K ⊃ᶠ rat x ∊L)) : Pr G Ax (K ⋐ L) := gen0 Ea.rich Pa.pa.1 (u := ∊K ⊃ᶠ ∊L) k
theorem subAtC {C : RF} (oC : OK G C) (k : ∀ x, G x = some a → Pr G Ax (C ⊃ᶠ (rat x ∊K ⊃ᶠ rat x ∊L))) : Pr G Ax (C ⊃ᶠ K ⋐ L) := genC Ea.rich Pa.pa.1 oC (u := ∊K ⊃ᶠ ∊L) ⟨tyM K, tyM L⟩ k
/-- α ⊂ (ια)(uα) and (ια)(uα) ⊂ α at names, with a hypothesis; and at one name. -/
theorem inXC {u C : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (oC : OK G C) (k : ∀ x, G x = some a → Pr G Ax (C ⊃ᶠ (rat x ∊K ⊃ᶠ IotaS id (A1 a) u (inAt a x)))) : Pr G Ax (C ⊃ᶠ allN (A1 a) (∊K ⊃ᶠ xIn a u)) :=
  genC Ea.rich Pa.pa.1 oC (u := ∊K ⊃ᶠ xIn a u) ⟨tyM K, ty_xIn hu⟩ fun x hx => by
    show Pr G Ax (C ⊃ᶠ (rat x ∊K ⊃ᶠ rat x (xIn a u))); rw [open_xIn hu]; exact k x hx
theorem inX {u : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (k : ∀ x, G x = some a → Pr G Ax (rat x ∊K ⊃ᶠ IotaS id (A1 a) u (inAt a x))) : Pr G Ax (allN (A1 a) (∊K ⊃ᶠ xIn a u)) :=
  gen0 Ea.rich Pa.pa.1 (u := ∊K ⊃ᶠ xIn a u) fun x hx => by
    show Pr G Ax (rat x ∊K ⊃ᶠ rat x (xIn a u)); rw [open_xIn hu]; exact k x hx
theorem Xin {u : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (k : ∀ x, G x = some a → Pr G Ax (IotaS id (A1 a) u (inAt a x) ⊃ᶠ rat x ∊K)) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊K)) :=
  gen0 Ea.rich Pa.pa.1 (u := xIn a u ⊃ᶠ ∊K) fun x hx => by
    show Pr G Ax (rat x (xIn a u) ⊃ᶠ rat x ∊K); rw [open_xIn hu]; exact k x hx
theorem XinC {u C : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) (oC : OK G C) (k : ∀ x, G x = some a → Pr G Ax (C ⊃ᶠ (IotaS id (A1 a) u (inAt a x) ⊃ᶠ rat x ∊K))) : Pr G Ax (C ⊃ᶠ allN (A1 a) (xIn a u ⊃ᶠ ∊K)) :=
  genC Ea.rich Pa.pa.1 oC (u := xIn a u ⊃ᶠ ∊K) ⟨ty_xIn hu, tyM K⟩ fun x hx => by
    show Pr G Ax (C ⊃ᶠ (rat x (xIn a u) ⊃ᶠ rat x ∊K)); rw [open_xIn hu]; exact k x hx
omit Ea in
theorem at_inX {u : RF} (hu : TY G (rpush (cl (A1 a)) rnil) u) {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (∊K ⊃ᶠ xIn a u) ⊃ᶠ (rat x ∊K ⊃ᶠ IotaS id (A1 a) u (inAt a x))) := by
  have k : Pr G Ax (allN (A1 a) (∊K ⊃ᶠ xIn a u) ⊃ᶠ (rat x ∊K ⊃ᶠ rat x (xIn a u))) := QTrace.inst (Ax := Ax) hx (u := ∊K ⊃ᶠ xIn a u) ⟨tyM K, ty_xIn hu⟩ Pa.pa.1
  rwa [open_xIn hu] at k
end Kl
namespace Is
variable [Pa : PrA (A1 a)] [Ea : Cal G Ax (A1 a)] {u w : RF} {q : Kls G (A1 a)} (I : Is Ax u q) (K : Kls G (A1 a)) [k0 : RdC Ax K]
include I
/-- (ια)(uα) = K, from x ∈ (ια)(uα) .≡. x ∈ K at names: ∗10·11 with ∗20·43 at a description; and under a hypothesis. -/
theorem ofAt (k : ∀ x, G x = some a → Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊K)) : Pr G Ax (IotaS id (A1 a) u (isK K)) := I.ofF (xinAll I.ty (tyM K) k)
theorem ofAtC {C : RF} (oC : OK G C) (k : ∀ x, G x = some a → Pr G Ax (C ⊃ᶠ (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊K))) : Pr G Ax (C ⊃ᶠ IotaS id (A1 a) u (isK K)) :=
  s_impT Ea.cc (genC Ea.rich Pa.pa.1 oC (u := xIn a u ≡ᶠ ∊K) (tyI (as := A1 a) I.tyx (tyM K)) fun x hx => by
    show Pr G Ax (C ⊃ᶠ (rat x (xIn a u) ≡ᶠ rat x ∊K)); rw [open_xIn I.ty]; exact k x hx) (s_iff2 Ea.cc (I.eqK K))
/-- And back. -/
theorem atE {x : Nat} (hx : G x = some a) : Pr G Ax (IotaS id (A1 a) u (isK K) ⊃ᶠ (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊K)) := by
  have i : Pr G Ax (allN (A1 a) (xIn a u ≡ᶠ ∊K) ⊃ᶠ (rat x (xIn a u) ≡ᶠ rat x ∊K)) := QTrace.inst (Ax := Ax) hx (u := xIn a u ≡ᶠ ∊K) (tyI (as := A1 a) I.tyx (tyM K)) Pa.pa.1
  rw [open_xIn I.ty] at i
  exact s_impT Ea.cc (s_iff1 Ea.cc (I.eqK K)) i
omit k0 in
/-- (ια)(uα) ⊂ K .⊃. K ∩ (ια)(uα) = (ια)(uα), at a name: **∗22·621**, with ∗22·51, ∗20·57 and ∗20·43. -/
theorem at621 {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊K) ⊃ᶠ (rat x ∊(capDs K I.ty) ≡ᶠ IotaS id (A1 a) u (inAt a x))) := by
  haveI := I.red
  have l1 : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ ∊K) ⊃ᶠ q ⋐ K) := lnI (fc I.mem f0) ⟨I.tyx, tyM K⟩ (q := ∊q ⊃ᶠ ∊K) ⟨tyM q, tyM K⟩ (by tauto5)
  have m : Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊q) := by rw [← open_xIn I.ty]; exact I.mem.at1 hx
  exact by5 Ea.cc [l1, k22_621 (Ax := Ax) q K, atEq1 (Ax := Ax) (q ∩ᶜ K) q hx, cap1 (Ax := Ax) hx q K, I.capDs_at K hx, m]
/-- K ⊂ (ια)(uα) .⊃. K ∩ (ια)(uα) = K, at a name: **∗22·621**, in the same way. -/
theorem at621' {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (∊K ⊃ᶠ xIn a u) ⊃ᶠ (rat x ∊(capDs K I.ty) ≡ᶠ rat x ∊K)) := by
  haveI := I.red
  have l1 : Pr G Ax (allN (A1 a) (∊K ⊃ᶠ xIn a u) ⊃ᶠ K ⋐ q) := lnI (fc I.mem f0) ⟨tyM K, I.tyx⟩ (q := ∊K ⊃ᶠ ∊q) ⟨tyM K, tyM q⟩ (by tauto5)
  have m : Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x ∊q) := by rw [← open_xIn I.ty]; exact I.mem.at1 hx
  exact by5 Ea.cc [l1, k22_621 (Ax := Ax) K q, atEq1 (Ax := Ax) (K ∩ᶜ q) K hx, cap1 (Ax := Ax) hx K q, I.capDs_at K hx, m]
/-- "K = (ια)(uα)" for "(ια)(uα) = K": **∗20·59**. -/
theorem turn : Pr G Ax (IotaS id (A1 a) u (kIs K) ≡ᶠ IotaS id (A1 a) u (isK K)) := g20_59 (Lid Ax) I.ty K.ty k0.red
end Is
end M3

#print axioms M3.imgK
#print axioms M3.Kls.img
#print axioms M3.Im
#print axioms M3.at_Im
#print axioms M3.ty_Im
#print axioms M3.ok_Im
#print axioms M3.Im_I
#print axioms M3.imgK_at
#print axioms M3.Im_E
#print axioms M3.Im_iff
#print axioms M3.Im_iffC
#print axioms M3.Im_impC
#print axioms M3.klAt
#print axioms M3.klAtC
#print axioms M3.ofEqF1
#print axioms M3.subAt
#print axioms M3.subAtC
#print axioms M3.inXC
#print axioms M3.inX
#print axioms M3.Xin
#print axioms M3.XinC
#print axioms M3.at_inX
#print axioms M3.Is.ofAt
#print axioms M3.Is.ofAtC
#print axioms M3.Is.atE
#print axioms M3.Is.at621
#print axioms M3.Is.at621'
#print axioms M3.Is.turn
