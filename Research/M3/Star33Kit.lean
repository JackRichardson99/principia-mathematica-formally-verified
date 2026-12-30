import Research.M3.Star32
/-
∗33 · Tools: classes that are given by a description, and relations of which only the second argument is a relation.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗33, without running Lean; nothing here is independently verified.

D‘R, ᗡ‘R, C‘R, R⃗‘y and R⃖‘x are descriptions (ια)(uα), and each is shown to be a class q. `Is Ax u q` says so, and §1 gives for it what PM quote at such
a description: ∗20·33, ∗20·43, ∗22·34 (·33), ∗24·14, ∗24·51. The step from q to the description is ∗20·57 each time, taken only inside these lemmas; but
`cup34` and `cap33` are ∗20·3 at the class ẑ{z ∈ (ια)(uα) .∨. z ∈ (ια)(wα)} (or with ".") itself. That ∗12·1 may be had for this
class (`redCup`, `redCap`) is shown by `mem`, and so by ∗20·57.

  `xIn a u`     x ∈ (ια)(uα) as a function of x, the scope being the smallest (`Star32`)
  `cupX`, `capX`   (ια)(uα) ∪ (ια)(wα), (ια)(uα) ∩ (ια)(wα), by ∗22·03 ·02
  `Sr ds p`     [R] . p(R), or [R] . p(x,R): ∗21·01 at the last variable     `MemR ds p x χ`   xKR, by ∗21·08·081     `MemS ds p χ`   R ∈ λ, λ a class of relations
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- What holds for all arguments, with its significance. -/
abbrev Fa (G : RCtx) (Ax : RF → Prop) (as : Args) (p : RF) : Prop := TY G (pushN as rnil) p ∧ Pr G Ax (allN as p)

/-! ## 1. Descriptions that are classes -/

/-- (ια)(uα) is q: uα .≡_α. α = q, and q has a predicative function. -/
structure Is (Ax : RF → Prop) [PrA (A1 a)] (u : RF) (q : Kls G (A1 a)) : Prop where
  ty : TY G (rpush (cl (A1 a)) rnil) u
  red : RdC Ax q
  is : Pr G Ax (IsCS id (A1 a) u q.f)

section Fact
variable {as : Args} [P : PrA as] [E : Cal G Ax as] {ps : List RF} {p q : RF}
theorem mkF (h : Facts G Ax as ps) (hq : TY G (pushN as rnil) q) (k : ∀ v, (∀ p ∈ ps, pv v p) → pv v q) : Fa G Ax as q := ⟨hq, lnA h hq k⟩
omit P E in
theorem tyI (h : TY G (pushN as rnil) p) (k : TY G (pushN as rnil) q) : TY G (pushN as rnil) (p ≡ᶠ q) := ⟨⟨h, k⟩, k, h⟩
/-- ∗20·3 for every argument. -/
theorem f20_3 (α : Kls G as) [RdC Ax α] : Fa G Ax as (∊α ≡ᶠ α.f) := ⟨tyI (tyM α) α.ty, k20_3 α⟩
end Fact

section Is
variable [Pa : PrA (A1 a)] {u w : RF} {q r : Kls G (A1 a)}
/-- (ια)(uα) ∪ (ια)(wα), **∗22·03**. -/
def cupX (hu : TY G (rpush (cl (A1 a)) rnil) u) (hw : TY G (rpush (cl (A1 a)) rnil) w) : Kls G (A1 a) := ⟨xIn a u ⋎ xIn a w, ty_xIn hu, ty_xIn hw⟩
/-- (ια)(uα) ∩ (ια)(wα), **∗22·02**. -/
def capX (hu : TY G (rpush (cl (A1 a)) rnil) u) (hw : TY G (rpush (cl (A1 a)) rnil) w) : Kls G (A1 a) := ⟨xIn a u ⋏ xIn a w, ty_xIn hu, ty_xIn hw⟩
namespace Is
variable [Ea : Cal G Ax (A1 a)] (I : Is Ax u q) (J : Is Ax w r)
include I
omit Ea in
theorem tyx : TY G (pushN (A1 a) rnil) (xIn a u) := ty_xIn I.ty
/-- x ∈ (ια)(uα) .≡. x ∈ q: **∗20·57**. -/
theorem mem : Fa G Ax (A1 a) (xIn a u ≡ᶠ ∊q) := haveI := I.red; put_xall I.ty q I.is
/-- x ∈ (ια)(uα) .≡. qx: ∗20·57 and **∗20·3**. -/
theorem app : Fa G Ax (A1 a) (xIn a u ≡ᶠ q.f) := by
  haveI := I.red
  have t := I.tyx; have t' := q.ty
  exact mkF (fc I.mem (fc (f20_3 q) f0)) (tyI t t') (by tauto5)
/-- The same at a name. -/
theorem app_at {x : Nat} (hx : G x = some a) : Pr G Ax (IotaS id (A1 a) u (inAt a x) ≡ᶠ rat x q.f) := by
  have i := QTrace.inst (Ax := Ax) hx (u := xIn a u ≡ᶠ q.f) I.app.1 Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (xIn a u ≡ᶠ q.f) ⊃ᶠ (rat x (xIn a u) ≡ᶠ rat x q.f)) := i
  rw [open_xIn I.ty] at i
  exact .mp I.app.2 i
/-- **∗20·33** at a description. -/
theorem eq33 {ψ : RF} (hψ : TY G (pushN (A1 a) rnil) ψ) : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) ψ) ≡ᶠ allN (A1 a) (xIn a u ≡ᶠ ψ)) := haveI := I.red; put_33 I.ty q I.is hψ
/-- **∗20·43** at a description and a class. -/
theorem eqK (K : Kls G (A1 a)) [RdC Ax K] : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) K.f) ≡ᶠ allN (A1 a) (xIn a u ≡ᶠ ∊K)) := by
  have t := I.tyx; have t' := K.ty; have t'' := tyM K
  exact iff_syll Ea.cc (I.eq33 K.ty) (lnE (fc (f20_3 K) f0) (tyI t t') (tyI t t'') (by tauto5))
include J in
/-- **∗20·43** at two descriptions. -/
theorem eq43 : Pr G Ax (IotaEq id (A1 a) u w ≡ᶠ allN (A1 a) (xIn a u ≡ᶠ xIn a w)) := by
  haveI := I.red; haveI := J.red
  have k1 := putS_two (Lid Ax) I.ty J.ty q.ty r.ty I.red.red J.red.red I.is J.is
  have k2 : Pr G Ax (EqS id (A1 a) q.f r.f ≡ᶠ allN (A1 a) (∊q ≡ᶠ ∊r)) := k20_43 q r
  have i1 := I.tyx; have i2 := J.tyx; have i3 := tyM q; have i4 := tyM r
  exact iff_syll Ea.cc k1 (iff_syll Ea.cc k2 (lnE (fc I.mem (fc J.mem f0)) (tyI i3 i4) (tyI i1 i2) (by tauto5)))
omit Ea in
include J in
theorem okEq : OK G (IotaEq id (A1 a) u w) := ok_IotaEq (law_id _) I.ty J.ty
omit Ea in
theorem okK (K : Kls G (A1 a)) : OK G (IotaS id (A1 a) u (isV id (A1 a) K.f)) := ok_IotaS (law_id _) I.ty (q_isV (law_id _) K.ty)
omit Ea in
theorem okAt {x : Nat} (hx : G x = some a) : OK G (IotaS id (A1 a) u (inAt a x)) := by
  have k := qrat_ok hx I.tyx
  rwa [open_xIn I.ty] at k
/-- **∗24·51** at a description: ∼∃!(ια)(uα) .≡. (ια)(uα) = Λ. -/
theorem nul : Pr G Ax (∼ᶠ(.ex a (xIn a u)) ≡ᶠ IotaS id (A1 a) u (isV id (A1 a) (𝚲 : Kls G (A1 a)).f)) := by
  haveI := I.red
  have k1 : Pr G Ax (∼ᶠ∃!ᶜ q ≡ᶠ q ≐ 𝚲) := p24_51 q
  have k2 : Pr G Ax (.ex a (xIn a u) ≡ᶠ ∃!ᶜ q) := n10_281 Ea.rich Ea.cc Pa.pa I.tyx (tyM q) I.mem.2
  have k3 := putS_eq (Lid Ax) I.ty q.ty I.red.red I.is (𝚲 : Kls G (A1 a)).ty
  have k3 : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) (𝚲 : Kls G (A1 a)).f) ≡ᶠ q ≐ 𝚲) := k3
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
/-- **∗24·14** at a description: (x) . x ∈ (ια)(uα) .≡. (ια)(uα) = V. -/
theorem uni : Pr G Ax (allN (A1 a) (xIn a u) ≡ᶠ IotaS id (A1 a) u (isV id (A1 a) (𝐕 : Kls G (A1 a)).f)) := by
  haveI := I.red
  have k1 : Pr G Ax (allN (A1 a) ∊q ≡ᶠ q ≐ 𝐕) := p24_14 q
  have k2 : Pr G Ax (allN (A1 a) (xIn a u) ≡ᶠ allN (A1 a) ∊q) := lnE (fc I.mem f0) I.tyx (tyM q) (by tauto5)
  have k3 := putS_eq (Lid Ax) I.ty q.ty I.red.red I.is (𝐕 : Kls G (A1 a)).ty
  have k3 : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) (𝐕 : Kls G (A1 a)).f) ≡ᶠ q ≐ 𝐕) := k3
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin0 (by sig) (by prop)
include J
/-- ∗12·1 at "x ∈ (ια)(uα) .∨. x ∈ (ια)(wα)", from ∗12·1 at the classes. -/
theorem redCup : RdC Ax (cupX I.ty J.ty) := by
  have t := tyM q; have t' := tyM r; have i := I.tyx; have j := J.tyx
  exact ⟨red_ext (ψ := (q ∪ᶜ r).f) (q ∪ᶜ r).ty (cupX I.ty J.ty).ty (Ea.cup q r) (mkF (fc I.mem (fc J.mem f0)) (q := ∊q ⋎ ∊r ≡ᶠ xIn a u ⋎ xIn a w) (tyI ⟨t, t'⟩ ⟨i, j⟩) (by tauto5)).2⟩
theorem redCap : RdC Ax (capX I.ty J.ty) := by
  have t := tyM q; have t' := tyM r; have i := I.tyx; have j := J.tyx
  exact ⟨red_ext (ψ := (q ∩ᶜ r).f) (q ∩ᶜ r).ty (capX I.ty J.ty).ty (Ea.cap q r) (mkF (fc I.mem (fc J.mem f0)) (q := ∊q ⋏ ∊r ≡ᶠ xIn a u ⋏ xIn a w) (tyI ⟨t, t'⟩ ⟨i, j⟩) (by tauto5)).2⟩
/-- **∗22·34**: x ∈ (ια)(uα) ∪ (ια)(wα) .≡: x ∈ (ια)(uα) .∨. x ∈ (ια)(wα). By ∗20·3 at the class so defined; no description is replaced. -/
theorem cup34 : Fa G Ax (A1 a) (∊(cupX I.ty J.ty) ≡ᶠ xIn a u ⋎ xIn a w) := haveI := I.redCup J; f20_3 (cupX I.ty J.ty)
/-- **∗22·33**, in the same way. -/
theorem cap33 : Fa G Ax (A1 a) (∊(capX I.ty J.ty) ≡ᶠ xIn a u ⋏ xIn a w) := haveI := I.redCap J; f20_3 (capX I.ty J.ty)
/-- x ∈ q ∪ r .≡. x ∈ (ια)(uα) ∪ (ια)(wα): ∗20·57 at both, for what is quoted of the classes q and r. -/
theorem cupq : Fa G Ax (A1 a) (∊(q ∪ᶜ r) ≡ᶠ ∊(cupX I.ty J.ty)) := by
  have i := I.tyx; have j := J.tyx
  exact mkF (fc I.mem (fc J.mem (fc (I.cup34 J) (fc (fcup q r) f0)))) (tyI (tyM _) (tyM _)) (by tauto5)
theorem capq : Fa G Ax (A1 a) (∊(q ∩ᶜ r) ≡ᶠ ∊(capX I.ty J.ty)) := by
  have i := I.tyx; have j := J.tyx
  exact mkF (fc I.mem (fc J.mem (fc (I.cap33 J) (fc (fcap q r) f0)))) (tyI (tyM _) (tyM _)) (by tauto5)
omit J
/-- From (ια)(uα) = K to x ∈ (ια)(uα) .≡ₓ. x ∈ K and back, by ∗20·43. -/
theorem toF {K : Kls G (A1 a)} [RdC Ax K] (e : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) K.f))) : Fa G Ax (A1 a) (xIn a u ≡ᶠ ∊K) := ⟨tyI I.tyx (tyM K), by_iff Ea.cc e (I.eqK K)⟩
theorem ofF {K : Kls G (A1 a)} [RdC Ax K] (h : Fa G Ax (A1 a) (xIn a u ≡ᶠ ∊K)) : Pr G Ax (IotaS id (A1 a) u (isV id (A1 a) K.f)) := iff_mp' Ea.cc h.2 (I.eqK K)
include J
theorem toF2 (e : Pr G Ax (IotaEq id (A1 a) u w)) : Fa G Ax (A1 a) (xIn a u ≡ᶠ xIn a w) := ⟨tyI I.tyx J.tyx, by_iff Ea.cc e (I.eq43 J)⟩
theorem ofF2 (h : Fa G Ax (A1 a) (xIn a u ≡ᶠ xIn a w)) : Pr G Ax (IotaEq id (A1 a) u w) := iff_mp' Ea.cc h.2 (I.eq43 J)
/-- **∗24·56** at two descriptions. -/
theorem ex56 : Pr G Ax (.ex a ∊(cupX I.ty J.ty) ≡ᶠ .ex a (xIn a u) ⋎ .ex a (xIn a w)) := by
  haveI := I.red; haveI := J.red
  have k1 : Pr G Ax (.ex a ∊(q ∪ᶜ r) ≡ᶠ .ex a ∊q ⋎ .ex a ∊r) := p24_56 q r
  have k2 : Pr G Ax (.ex a ∊(q ∪ᶜ r) ≡ᶠ .ex a ∊(cupX I.ty J.ty)) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (tyM _) (tyM _) (I.cupq J).2
  have k3 : Pr G Ax (.ex a (xIn a u) ≡ᶠ .ex a ∊q) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa I.tyx (tyM q) I.mem.2
  have k4 : Pr G Ax (.ex a (xIn a w) ≡ᶠ .ex a ∊r) := n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa J.tyx (tyM r) J.mem.2
  have o : OK G (.ex a (xIn a u) ⋎ .ex a (xIn a w)) := ⟨⟨Pa.pa.1, I.tyx⟩, Pa.pa.1, J.tyx⟩
  exact lin1 Ea.cc k1 fun _ => lin1 Ea.cc k2 fun _ => lin1 Ea.cc k3 fun _ => lin1 Ea.cc k4 fun _ => lin0 (by sig) (by prop)
/-- ∗22·34 ·33 at a name. -/
theorem cup_at {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊(cupX I.ty J.ty) ≡ᶠ IotaS id (A1 a) u (inAt a x) ⋎ IotaS id (A1 a) w (inAt a x)) := by
  have i := QTrace.inst (Ax := Ax) hx (I.cup34 J).1 Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (∊(cupX I.ty J.ty) ≡ᶠ xIn a u ⋎ xIn a w) ⊃ᶠ (rat x ∊(cupX I.ty J.ty) ≡ᶠ rat x (xIn a u) ⋎ rat x (xIn a w))) := i
  rw [open_xIn I.ty, open_xIn J.ty] at i
  exact .mp (I.cup34 J).2 i
theorem cap_at {x : Nat} (hx : G x = some a) : Pr G Ax (rat x ∊(capX I.ty J.ty) ≡ᶠ IotaS id (A1 a) u (inAt a x) ⋏ IotaS id (A1 a) w (inAt a x)) := by
  have i := QTrace.inst (Ax := Ax) hx (I.cap33 J).1 Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (∊(capX I.ty J.ty) ≡ᶠ xIn a u ⋏ xIn a w) ⊃ᶠ (rat x ∊(capX I.ty J.ty) ≡ᶠ rat x (xIn a u) ⋏ rat x (xIn a w))) := i
  rw [open_xIn I.ty, open_xIn J.ty] at i
  exact .mp (I.cap33 J).2 i
omit Ea in
/-- α ⊂ β at a name. -/
theorem le_at {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ⊃ᶠ (IotaS id (A1 a) u (inAt a x) ⊃ᶠ IotaS id (A1 a) w (inAt a x))) := by
  have i := QTrace.inst (Ax := Ax) hx (u := xIn a u ⊃ᶠ xIn a w) ⟨I.tyx, J.tyx⟩ Pa.pa.1
  have i : Pr G Ax (allN (A1 a) (xIn a u ⊃ᶠ xIn a w) ⊃ᶠ (rat x (xIn a u) ⊃ᶠ rat x (xIn a w))) := i
  rw [open_xIn I.ty, open_xIn J.ty] at i
  exact i
end Is
end Is

/-! ## 2. ∗10 and ∗11 with a further variable -/

section Ex
variable [P0 : PrA (A2 a b)] {p q : RF}
/-- p(x,y), given x, as a function of y. -/
abbrev atx (x : Nat) (p : RF) : RF := rapply (under (openA (free x))) p
theorem inst1 (hp : TY G (pushN (A2 a b) rnil) p) {x : Nat} (hx : G x = some a) : Pr G Ax (allN (A2 a b) p ⊃ᶠ allN (A1 b) (atx x p)) :=
  QTrace.inst (Ax := Ax) hx (u := .all b p) ⟨P0.pa.2.1, hp⟩ P0.pa.1
theorem tyE (hp : TY G (pushN (A2 a b) rnil) p) : TY G (pushN (A1 a) rnil) (.ex b p) := ⟨P0.pa.2.1, hp⟩
variable [Pb : PrA (A1 b)] (rich : Rich G) (cc : Closed Predicative G Ax)
include rich cc
/-- ∗10·281, for every x. -/
theorem ex281 (h : Fa G Ax (A2 a b) (p ≡ᶠ q)) : Fa G Ax (A1 a) (.ex b p ≡ᶠ .ex b q) := by
  have tp : TY G (pushN (A2 a b) rnil) p := h.1.1.1; have tq : TY G (pushN (A2 a b) rnil) q := h.1.1.2
  refine ⟨tyI (tyE tp) (tyE tq), gen0 rich P0.pa.1 fun x hx => ?_⟩
  exact n10_281 (as := A1 b) rich cc Pb.pa (p := atx x p) (q := atx x q) (q_at tp hx) (q_at tq hx) (.mp h.2 (inst1 h.1 hx))
variable (hp : TY G (pushN (A2 a b) rnil) p) (hq : TY G (pushN (A2 a b) rnil) q)
include hp hq
/-- ∗10·28·27: φ(x,y) .⊃ₓ,ᵧ. ψ(x,y) :⊃: (x) : (∃y) . φ(x,y) .⊃. (∃y) . ψ(x,y). -/
theorem ex28 : Pr G Ax (allN (A2 a b) (p ⊃ᶠ q) ⊃ᶠ allN (A1 a) (.ex b p ⊃ᶠ .ex b q)) :=
  genC rich P0.pa.1 (allN_q P0.pa (p := p ⊃ᶠ q) ⟨hp, hq⟩) (u := .ex b p ⊃ᶠ .ex b q) ⟨tyE hp, tyE hq⟩ fun x hx =>
    s_impT cc (inst1 (p := p ⊃ᶠ q) ⟨hp, hq⟩ hx) (n10_28 (as := A1 b) rich cc Pb.pa (p := atx x p) (q := atx x q) (q_at hp hx) (q_at hq hx))
/-- ∗10·42, for every x. -/
theorem ex42 : Fa G Ax (A1 a) (.ex b (p ⋎ q) ≡ᶠ .ex b p ⋎ .ex b q) :=
  ⟨tyI (tyE (p := p ⋎ q) ⟨hp, hq⟩) ⟨tyE hp, tyE hq⟩, gen0 rich P0.pa.1 fun x hx =>
    iff_comm' cc (n10_42 (as := A1 b) rich cc Pb.pa (p := atx x p) (q := atx x q) (q_at hp hx) (q_at hq hx))⟩
/-- ∗10·5, for every x. -/
theorem ex5 : Fa G Ax (A1 a) (.ex b (p ⋏ q) ⊃ᶠ .ex b p ⋏ .ex b q) :=
  ⟨⟨tyE (p := p ⋏ q) ⟨hp, hq⟩, ⟨tyE hp, tyE hq⟩⟩, gen0 rich P0.pa.1 fun x hx =>
    n10_5 (as := A1 b) rich cc Pb.pa (p := atx x p) (q := atx x q) (q_at hp hx) (q_at hq hx)⟩
omit cc hq Pb in
/-- ∗10·25, for every x: (x,y) . φ(x,y) .⊃: (x) : (∃y) . φ(x,y), detached. -/
theorem ex25 (h : Pr G Ax (allN (A2 a b) p)) : Fa G Ax (A1 a) (.ex b p) := by
  refine ⟨tyE hp, gen0 rich P0.pa.1 fun x hx => ?_⟩
  obtain ⟨y, _, hy⟩ := rich b (predicative_wf _ P0.pa.2.1) 0
  exact .mp (.mp (.mp h (inst1 hp hx)) (QTrace.inst (Ax := Ax) hy (u := atx x p) (q_at hp hx) P0.pa.2.1)) (QTrace.exI (Ax := Ax) hy (u := atx x p) (q_at hp hx) P0.pa.2.1)
end Ex
section Two
variable [P0 : PrA (A2 a b)] {p : RF} (rich : Rich G) (cc : Closed Predicative G Ax) (hp : TY G (pushN (A2 a b) rnil) p)
include rich hp
/-- ∗10·24: φ(x,y) .⊃. (∃y) . φ(x,y), y a name, for every x. -/
theorem ex24 {y : Nat} (hy : G y = some b) : Fa G Ax (A1 a) (rat y p ⊃ᶠ .ex b p) :=
  ⟨⟨qtyped_apply (open_maps hy) hp, tyE hp⟩, gen0 rich P0.pa.1 fun x hx => by
    have i := QTrace.exI (Ax := Ax) hy (u := atx x p) (q_at hp hx) P0.pa.2.1
    show Pr G Ax (.imp (rat x (rat y p)) (.ex b (atx x p)))
    rw [open_swap]; exact i⟩
include cc
/-- ∗10·23: (y) : φ(x,y) .⊃. ψx :≡: (∃y) . φ(x,y) .⊃. ψx, for every x. -/
theorem ex23 {φ : RF} (hφ : TY G (rpush a rnil) φ) : Fa G Ax (A1 a) (.all b (p ⊃ᶠ rshift φ) ≡ᶠ (.ex b p ⊃ᶠ φ)) := by
  have pa := P0.pa.1; have pb := P0.pa.2.1
  have t1 : TY G (rpush a rnil) (.all b (p ⊃ᶠ rshift φ)) := ⟨pb, hp, q_shift hφ b⟩
  have t2 : TY G (rpush a rnil) (.ex b p ⊃ᶠ φ) := ⟨⟨pb, hp⟩, hφ⟩
  refine ⟨tyI (as := A1 a) t1 t2, gen0 rich pa fun x hx => ?_⟩
  have e : atx x (rshift φ) = rshift (rat x φ) := under_shift (openA (free x)) φ
  show Pr G Ax (.all b (atx x p ⊃ᶠ atx x (rshift φ)) ≡ᶠ (.ex b (atx x p) ⊃ᶠ rat x φ))
  rw [e]
  have q1 := q_at hp hx; have o := qrat_ok hx hφ
  have o1 : OK G (.all b (atx x p ⊃ᶠ rshift (rat x φ))) := ⟨pb, q1, q_shift o b⟩
  have o2 : OK G (.ex b (atx x p)) := ⟨pb, q1⟩
  refine iff_intro cc ?_ ?_
  · have k : Pr G Ax (.ex b (atx x p) ⊃ᶠ (.all b (atx x p ⊃ᶠ rshift (rat x φ)) ⊃ᶠ rat x φ)) := exE rich pb ⟨o1, o⟩ q1 fun y hy => by
      have i := QTrace.inst (Ax := Ax) hy (u := atx x p ⊃ᶠ rshift (rat x φ)) ⟨q1, q_shift o b⟩ pb
      have i : Pr G Ax (.all b (atx x p ⊃ᶠ rshift (rat x φ)) ⊃ᶠ (rat y (atx x p) ⊃ᶠ rat y (rshift (rat x φ)))) := i
      rw [ratShift] at i
      exact lin1 cc i fun _ => lin0 (by sig) (by prop)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  · refine genC rich pb ⟨o2, o⟩ (u := atx x p ⊃ᶠ rshift (rat x φ)) ⟨q1, q_shift o b⟩ fun y hy => ?_
    show Pr G Ax (_ ⊃ᶠ (rat y (atx x p) ⊃ᶠ rat y (rshift (rat x φ))))
    rw [ratShift]
    exact lin1 cc (QTrace.exI (Ax := Ax) hy q1 pb) fun _ => lin0 (by sig) (by prop)
/-- ∗11·2 (∗11·23): (∃x,y) . φ(x,y) .≡. (∃y,x) . φ(x,y). -/
theorem ex11_2 : Pr G Ax (.ex a (.ex b p) ≡ᶠ .ex b (.ex a (exch p))) := cite11_23 (Ax := Ax) rich cc P0.pa.1 P0.pa.2.1 hp fun x y => open_exch x y p
end Two
theorem act_same {B : RCtx} {s u : Action} (n : ∀ z, s.name z = u.name z) (i : ∀ j c, B j = some c → s.idx j = u.idx j) : ∀ {t : T} {c : RTy}, RHas G B t c → act s t = act u t := by
  intro t c h
  induction h with
  | var _ => exact n _
  | idx e => exact i _ _ e
  | ap _ _ ih jh => exact congrArg₂ app ih jh
/-- y ∈ β as a function of x and y, taken as a function of y and x. -/
theorem exch_one {φ : RF} (h : TY G (rpush b rnil) φ) : exch φ = rshift φ := by
  have e : ∀ {p : RF} {B : RCtx} {s t : Action}, (∀ z, s.name z = t.name z) → (∀ i c, B i = some c → s.idx i = t.idx i) → TY G B p → rapply s p = rapply t p := by
    intro p
    induction p with
    | atom u =>
      intro B s t n i h
      exact let ⟨_, h⟩ := h; congrArg RF.atom (act_same n i h)
    | neg p ih => exact fun n i h => congrArg RF.neg (ih n i h)
    | disj p q ih ih' => exact fun n i h => by show RF.disj _ _ = RF.disj _ _; rw [ih n i h.1, ih' n i h.2]
    | bind q a p ih => exact fun n i h => congrArg (RF.bind q a) (ih (fun z => by show liftT _ = liftT _; rw [n]) (fun j c e => by
        cases j with
        | zero => rfl
        | succ j => show liftT _ = liftT _; rw [i j c e]) h.2)
  exact e (B := rpush b rnil) (fun _ => rfl) (fun j c e => by match j, e with | 0, _ => rfl | _+1, e => cases e) h

/-! ### ∃! R⃗‘y as a function of y -/

/-- x ∈ (ια)(vα) as a function of x, when v has a further variable, the next after x. -/
def xIn2 (a : RTy) (v : RF) : RF := .ex (cl (A1 a)) (.conj (lift1 (IsVS id (A1 a) v)) (exch (inC (A1 a) (cv (A1 a)))))
/-- "αR⃗y" with α the first variable and y the next. -/
def refV2 [PrA (A1 a)] (P : Rl G a b) : RF := exch (memVV (A1 a) b (sect P).f)
/-- "x ∈ R⃗‘y" as a function of x and y. -/
def inRef2 [PrA (A1 a)] (P : Rl G a b) : RF := xIn2 a (refV2 P)
/-- ∃! R⃗‘y as a function of y, by ∗24·03. -/
def exR [PrA (A1 a)] (P : Rl G a b) : RF := .ex a (inRef2 P)
section In2
variable [Pa : PrA (A1 a)]
omit Pa in
theorem apply_IsVS (s : Action) (v : RF) : rapply (under s) (IsVS id (A1 a) v) = IsVS id (A1 a) (rapply (under s) v) := by
  show RF.all _ (.iff (rapply (under (under s)) (lift1 v)) (rapply (under (under s)) (EqS _ _ _ _))) = _
  rw [lift1_under, apply_EqS (law_id _), under_cv', apply_lN, under_cv']
theorem ty_xIn2 {v : RF} (hv : TY G (rpush (cl (A1 a)) (rpush b rnil)) v) : TY G (rpush a (rpush b rnil)) (xIn2 a v) := by
  have pc := cl_pred Pa.pa
  have t := q_isV (G := G) (law_id (A1 a)) (cv_typed (A1 a) (rpush b rnil))
  have t1 : TY G (rpush (cl (A1 a)) (rpush b rnil)) (IsVS id (A1 a) v) := ⟨pc, ⟨q_lift hv _, t⟩, t, q_lift hv _⟩
  refine ⟨pc, q_lift t1 _, ?_⟩
  exact qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ (in_typed (as := A1 a) Pa.pa (cv_typed (A1 a) (rpush b rnil)))
theorem open_xIn2 {v : RF} {y : Nat} (hv : TY G (rpush (cl (A1 a)) rnil) (atx y v)) : atx y (xIn2 a v) = xIn a (atx y v) := by
  show RF.ex _ (.conj (rapply (under (under (openA (free y)))) (lift1 _)) (rapply (under (under (openA (free y)))) (exch _))) = _
  rw [lift1_under, apply_IsVS, exch_under]
  have t := q_IsVS (G := G) (law_id (A1 a)) hv
  have e1 : lift1 (IsVS id (A1 a) (atx y v)) = IsVS id (A1 a) (atx y v) := q_fix (fun _ => rfl) (fun j c e => by cases j with | zero => rfl | succ _ => cases e) t
  have e2 : rapply (under (under (openA (free y)))) (inC (A1 a) (cv (A1 a))) = inC (A1 a) (cv (A1 a)) := by
    show rapply (undN (lenA (A1 a)) (under (openA (free y)))) _ = _
    rw [apply_inC, under_cv']
  rw [e1, e2]; rfl
variable [Px : PrA (Xs a b)] (P : Rl G a b)
theorem ty_refV2 : TY G (rpush (cl (A1 a)) (rpush b rnil)) (refV2 P) := q_swap (ty_memVV (sect P).ty)
theorem ty_exR [P0 : PrA (A2 a b)] : TY G (rpush b rnil) (exR P) := ⟨P0.pa.1, ty_xIn2 (ty_refV2 P)⟩
omit Px in
theorem open_refV2 (y : Nat) : atx y (refV2 P) = refV P y := exch_at (a := cl (A1 a)) _ y
theorem open_inRef2 {y : Nat} (hy : G y = some b) : atx y (inRef2 P) = inRef P y := by
  have e := open_refV2 P y
  rw [inRef2, open_xIn2 (by rw [e]; exact ty_refV P hy), e]
theorem open_exR {y : Nat} (hy : G y = some b) : rat y (exR P) = .ex a (inRef P y) := congrArg (RF.ex a) (open_inRef2 P hy)
/-- ∃! R⃗‘y .≡. (∃x) . xRy, for every y: ∗32·18 under the quantifier. -/
theorem fexR [P0 : PrA (A2 a b)] [Ea : Cal G Ax (A1 a)] [Ex : Cal G Ax (Xs a b)] [RdC Ax (sect P)] [Sec1 Ax P] : TY G (rpush b rnil) (exR P ≡ᶠ .ex a (exch P.f)) ∧ Pr G Ax (.all b (exR P ≡ᶠ .ex a (exch P.f))) := by
  have t1 := ty_exR P; have t2 : TY G (rpush b rnil) (.ex a (exch P.f)) := ⟨P0.pa.1, q_swap P.ty⟩
  refine ⟨⟨⟨t1, t2⟩, t2, t1⟩, gen0 Ea.rich P0.pa.2.1 fun y hy => ?_⟩
  show Pr G Ax (rat y (exR P) ≡ᶠ .ex a (atx y (exch P.f)))
  rw [open_exR P hy, show atx y (exch P.f) = rat y P.f from exch_at (a := a) P.f y]
  exact n10_281 (as := A1 a) Ea.rich Ea.cc Pa.pa (ty_inRef P hy) (qtyped_apply (open_maps hy) P.ty) (q18 P hy).2
end In2

/-! ## 3. Relations and classes of which the last argument is a relation -/

/-- [R] . p(…,R), R being the loose variable 0: ∗21·01. -/
def Sr (ds : Args) (p : RF) : RF := Cl0 ds (cv ds) (lift1 p)
/-- xKR for a relation R given by χ and a name x: ∗21·08·081. -/
def MemR (a : RTy) (ds : Args) (p : RF) (x : Nat) (χ : RF) : RF := ClS (Sr ds) (A2 a (cl ds)) p (Cl0 ds (lN ds χ) (.atom (app (app (bound 1) (free x)) (bound 0))))
/-- xKR as a function of x, R being the next variable. -/
def memRV (a : RTy) (ds : Args) (p : RF) : RF := ClS (Sr ds) (A2 a (cl ds)) p (Cl0 ds (lN ds (lN ds (cv ds))) (.atom (app (app (bound 1) (bound 2)) (bound 0))))
/-- R ∈ λ for a relation R given by χ, λ being the class of relations determined by p. -/
def MemS (ds : Args) (p χ : RF) : RF := ClS (Sr ds) (A1 (cl ds)) p (Cl0 ds (lN ds χ) (.atom (app (bound 1) (bound 0))))

section Sr
variable {ds : Args}
theorem apply_Sr (s : Action) (p : RF) : rapply (under s) (Sr ds p) = Sr ds (rapply (under s) p) := by
  show rapply _ (Cl0 _ _ _) = _
  rw [apply_Cl0, under_cv', lift1_under]; rfl
theorem open_Sr (h : Nat) (p : RF) : rat h (Sr ds p) = Cl0 ds (lett ds h) p := by
  show rapply _ (Cl0 _ _ _) = _
  rw [apply_Cl0, open_cv, open_lift1]
variable [Pd : PrA ds]
theorem q_Sr {B : RCtx} {p : RF} (h : TY G (rpush (cl ds) B) p) : TY G (rpush (cl ds) B) (Sr ds p) := q_Cl0 Pd.pa (cv_typed ds _) (q_lift h _)
theorem law_Sr1 : Law (Sr ds) (A1 (cl ds)) := ⟨fun s p => apply_Sr s p, fun h => q_Sr h⟩
theorem law_Sr2 (a : RTy) : Law (Sr ds) (A2 a (cl ds)) := ⟨fun s p => apply_Sr (under s) p, fun h => q_Sr h⟩
variable (rich : Rich G) (cc : Closed Predicative G Ax) {C p q ψ χ : RF}
include rich cc
/-- f{R} .≡. g{R}, if f and g are equivalent for all functions, under a hypothesis. -/
theorem cl0_iff (oC : OK G C) (hψ : TY G (pushN ds rnil) ψ) (hp : TY G (rpush (cl ds) rnil) p) (hq : TY G (rpush (cl ds) rnil) q) (k : ∀ h, G h = some (cl ds) → Pr G Ax (C ⊃ᶠ (rat h p ≡ᶠ rat h q))) :
    Pr G Ax (C ⊃ᶠ (Cl0 ds ψ p ≡ᶠ Cl0 ds ψ q)) := by
  have f := q_fit (G := G) (B := rnil) Pd.pa hψ
  refine ex_iffC rich cc (cl_pred Pd.pa) oC (u := .conj (fitF ds ψ) p) (w := .conj (fitF ds ψ) q) ⟨f, hp⟩ ⟨f, hq⟩ fun h hh => ?_
  have o := qrat_ok hh f
  show Pr G Ax (.imp _ (.iff (.conj (rat h (fitF ds ψ)) (rat h p)) (.conj (rat h (fitF ds ψ)) (rat h q))))
  exact lin1 cc (k h hh) fun _ => lin0 (by sig) (by prop)
theorem cong_Sr1 : Lawful G Ax (Sr ds) (A1 (cl ds)) where
  toLaw := law_Sr1
  cong {p q} hp hq := by
    have pc := cl_pred Pd.pa
    have oH : OK G (allN (A1 (cl ds)) (p ≡ᶠ q)) := ⟨pc, tyI (as := A1 (cl ds)) hp hq⟩
    refine genC rich pc oH (u := .iff (Sr ds p) (Sr ds q)) (tyI (as := A1 (cl ds)) (q_Sr hp) (q_Sr hq)) fun g hg => ?_
    show Pr G Ax (.imp _ (.iff (rat g (Sr ds p)) (rat g (Sr ds q))))
    rw [open_Sr, open_Sr]
    exact cl0_iff rich cc oH (q_lett hg) hp hq fun h hh => QTrace.inst (Ax := Ax) hh (u := p ≡ᶠ q) (tyI (as := A1 (cl ds)) hp hq) pc
theorem cong_Sr2 (pa : Predicative a) : Lawful G Ax (Sr ds) (A2 a (cl ds)) where
  toLaw := law_Sr2 a
  cong {p q} hp hq := by
    have pc := cl_pred Pd.pa
    have t : TY G (rpush (cl ds) (rpush a rnil)) (p ≡ᶠ q) := ⟨⟨hp, hq⟩, hq, hp⟩
    have oH : OK G (allN (A2 a (cl ds)) (p ≡ᶠ q)) := ⟨pa, pc, t⟩
    refine genC2 rich pa pc (u := .iff (Sr ds p) (Sr ds q)) ⟨⟨q_Sr hp, q_Sr hq⟩, q_Sr hq, q_Sr hp⟩ oH fun x g hx hg => ?_
    show Pr G Ax (.imp _ (.iff (rat g (rapply (under (openA (free x))) (Sr ds p))) (rat g (rapply (under (openA (free x))) (Sr ds q)))))
    rw [apply_Sr, apply_Sr, open_Sr, open_Sr]
    exact cl0_iff rich cc oH (q_lett hg) (q_at hp hx) (q_at hq hx) fun h hh => at_two (Ax := Ax) cc pa pc t hx hh
/-- For any relation, if it is so for those given by a name. -/
theorem sr_any (oC : OK G C) (hχ : TY G (pushN ds rnil) χ) (hp : TY G (rpush (cl ds) rnil) p) (hq : TY G (rpush (cl ds) rnil) q)
    (k : ∀ h, G h = some (cl ds) → Pr G Ax (C ⊃ᶠ (Cl0 ds (lett ds h) p ≡ᶠ Cl0 ds (lett ds h) q))) : Pr G Ax (C ⊃ᶠ (Cl0 ds χ p ≡ᶠ Cl0 ds χ q)) := by
  have one : ∀ {p q : RF}, TY G (rpush (cl ds) rnil) p → TY G (rpush (cl ds) rnil) q → (∀ h, G h = some (cl ds) → Pr G Ax (C ⊃ᶠ (Cl0 ds (lett ds h) p ≡ᶠ Cl0 ds (lett ds h) q))) → Pr G Ax (Cl0 ds χ p ⊃ᶠ (C ⊃ᶠ Cl0 ds χ q)) := fun hp hq k => by
    refine cl_E rich Pd.pa ⟨oC, q_Cl0 (B := rnil) Pd.pa hχ hq⟩ hχ hp fun h hh => ?_
    have l := q_lett (G := G) hh
    have j := cl_I (Ax := Ax) Pd.pa l hp hh
    have k0 : Pr G Ax (Coex ds (lett ds h) (lett ds h)) := necN rich Pd.pa (p := .iff (lett ds h) (lett ds h)) (tyI l l) (by prop)
    exact lin1 cc (k h hh) fun _ => lin1 cc j fun _ => lin1 cc k0 fun _ => lin1 cc (p20_11 (Ax := Ax) rich cc Pd.pa l hχ hq) fun _ => lin0 (by sig) (by prop)
  have k1 := one hp hq k
  have k2 := one hq hp fun h hh => lin1 cc (k h hh) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
end Sr

section Mem
variable {ds : Args} [Pd : PrA ds] {p χ : RF}
section
variable [P2 : PrA (A2 a (cl ds))]
theorem ok_MemR (hp : TY G (pushN (A2 a (cl ds)) rnil) p) (hχ : TY G (pushN ds rnil) χ) {x : Nat} (hx : G x = some a) : OK G (MemR a ds p x χ) :=
  q_ClS (B := rnil) (law_Sr2 a) P2.pa hp (q_Cl0 Pd.pa (q_lN hχ _) ⟨_, .ap (.ap (.idx rfl) (.var hx)) (.idx rfl)⟩)
theorem ty_memRV {B : RCtx} (hp : TY G (pushN (A2 a (cl ds)) rnil) p) : TY G (rpush a (rpush (cl ds) B)) (memRV a ds p) :=
  q_ClS (law_Sr2 a) P2.pa (q_more2 hp _) (q_Cl0 Pd.pa (q_lN (q_lN (cv_typed ds _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)
omit P2 in
theorem open_memRV (hp : TY G (pushN (A2 a (cl ds)) rnil) p) (x h : Nat) : rat x (rapply (under (openA (free h))) (memRV a ds p)) = MemR a ds p x (lett ds h) := by
  show rapply _ (rapply _ (ClS _ _ _ _)) = _
  rw [apply_ClS (law_Sr2 a), lN_fix hp _ (fun _ => rfl), apply_ClS (law_Sr2 a), lN_fix hp _ (fun _ => rfl), apply_Cl0, apply_lN, apply_lN, open_cv, apply_Cl0, apply_lN, open_lN]
  rfl
variable [E : Cal G Ax (A2 a (cl ds))]
/-- **∗21·3** for a term and a relation: xKR .≡. p(x,R), R being taken with the scope of the whole. -/
theorem g21_3r (hp : TY G (pushN (A2 a (cl ds)) rnil) p) (d : RedAt G Ax (A2 a (cl ds)) p) (hχ : TY G (pushN ds rnil) χ) {x : Nat} (hx : G x = some a) :
    Pr G Ax (MemR a ds p x χ ≡ᶠ Cl0 ds χ (atx x p)) := by
  have rich := E.rich; have cc := E.cc
  have L : Lawful G Ax (Sr ds) (A2 a (cl ds)) := cong_Sr2 rich cc P2.pa.1
  refine scopeS L hp d (f := Cl0 ds (lN ds χ) (.atom (app (app (bound 1) (free x)) (bound 0)))) (q_Cl0 Pd.pa (q_lN hχ _) ⟨_, .ap (.ap (.idx rfl) (.var hx)) (.idx rfl)⟩) (q_Cl0 (B := rnil) Pd.pa hχ (q_at hp hx)) fun F hF => ?_
  have l : TY G (pushN (A2 a (cl ds)) rnil) (lett (A2 a (cl ds)) F) := q_lett hF
  have e : rat F (Cl0 ds (lN ds χ) (.atom (app (app (bound 1) (free x)) (bound 0)))) = Cl0 ds χ (atx x (lett (A2 a (cl ds)) F)) := by
    show rapply _ _ = _
    rw [open_Cl0, open_lN]; rfl
  rw [e]
  have oC := q_CoS (G := G) (B := rnil) L.toLaw P2.pa l hp
  refine sr_any rich cc oC hχ (q_at l hx) (q_at hp hx) fun h hh => ?_
  have i := at_two (Ax := Ax) cc P2.pa.1 P2.pa.2.1 (u := .iff (Sr ds (lett (A2 a (cl ds)) F)) (Sr ds p)) ⟨⟨q_Sr l, q_Sr hp⟩, q_Sr hp, q_Sr l⟩ hx hh
  have i : Pr G Ax (.imp (CoS (Sr ds) (A2 a (cl ds)) (lett (A2 a (cl ds)) F) p) (.iff (rat h (rapply (under (openA (free x))) (Sr ds (lett (A2 a (cl ds)) F)))) (rat h (rapply (under (openA (free x))) (Sr ds p))))) := i
  rw [apply_Sr, apply_Sr, open_Sr, open_Sr] at i
  exact i
end
variable [P1 : PrA (A1 (cl ds))]
theorem ok_MemS (hp : TY G (pushN (A1 (cl ds)) rnil) p) (hχ : TY G (pushN ds rnil) χ) : OK G (MemS ds p χ) :=
  q_ClS (B := rnil) law_Sr1 P1.pa hp (q_Cl0 Pd.pa (q_lN hχ _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩)
/-- **∗20·3** for a class of relations: R ∈ λ .≡. p(R). -/
theorem g20_3s [E : Cal G Ax (A1 (cl ds))] (hp : TY G (pushN (A1 (cl ds)) rnil) p) (d : RedAt G Ax (A1 (cl ds)) p) (hχ : TY G (pushN ds rnil) χ) : Pr G Ax (MemS ds p χ ≡ᶠ Cl0 ds χ p) := by
  have rich := E.rich; have cc := E.cc
  have L : Lawful G Ax (Sr ds) (A1 (cl ds)) := cong_Sr1 rich cc
  refine scopeS L hp d (f := Cl0 ds (lN ds χ) (.atom (app (bound 1) (bound 0)))) (q_Cl0 Pd.pa (q_lN hχ _) ⟨_, .ap (.idx rfl) (.idx rfl)⟩) (q_Cl0 (B := rnil) Pd.pa hχ hp) fun F hF => ?_
  have l : TY G (pushN (A1 (cl ds)) rnil) (lett (A1 (cl ds)) F) := q_lett hF
  have e : rat F (Cl0 ds (lN ds χ) (.atom (app (bound 1) (bound 0)))) = Cl0 ds χ (lett (A1 (cl ds)) F) := by
    show rapply _ _ = _
    rw [open_Cl0, open_lN]; rfl
  rw [e]
  have oC := q_CoS (G := G) (B := rnil) L.toLaw P1.pa l hp
  refine sr_any rich cc oC hχ l hp fun h hh => ?_
  have i := QTrace.inst (Ax := Ax) hh (u := .iff (Sr ds (lett (A1 (cl ds)) F)) (Sr ds p)) (tyI (as := A1 (cl ds)) (q_Sr l) (q_Sr hp)) P1.pa.1
  have i : Pr G Ax (.imp (CoS (Sr ds) (A1 (cl ds)) (lett (A1 (cl ds)) F) p) (.iff (rat h (Sr ds (lett (A1 (cl ds)) F))) (rat h (Sr ds p)))) := i
  rw [open_Sr, open_Sr] at i
  exact i
end Mem
end M3

#print axioms M3.mkF
#print axioms M3.tyI
#print axioms M3.f20_3
#print axioms M3.Is.tyx
#print axioms M3.Is.mem
#print axioms M3.Is.app
#print axioms M3.Is.app_at
#print axioms M3.Is.eq33
#print axioms M3.Is.eqK
#print axioms M3.Is.eq43
#print axioms M3.Is.okEq
#print axioms M3.Is.okK
#print axioms M3.Is.okAt
#print axioms M3.Is.nul
#print axioms M3.Is.uni
#print axioms M3.Is.redCup
#print axioms M3.Is.redCap
#print axioms M3.Is.cup34
#print axioms M3.Is.cap33
#print axioms M3.Is.cupq
#print axioms M3.Is.capq
#print axioms M3.Is.toF
#print axioms M3.Is.ofF
#print axioms M3.Is.toF2
#print axioms M3.Is.ofF2
#print axioms M3.Is.ex56
#print axioms M3.Is.cup_at
#print axioms M3.Is.cap_at
#print axioms M3.Is.le_at
#print axioms M3.inst1
#print axioms M3.tyE
#print axioms M3.ex281
#print axioms M3.ex28
#print axioms M3.ex42
#print axioms M3.ex5
#print axioms M3.ex25
#print axioms M3.ex24
#print axioms M3.ex23
#print axioms M3.ex11_2
#print axioms M3.act_same
#print axioms M3.exch_one
#print axioms M3.apply_IsVS
#print axioms M3.ty_xIn2
#print axioms M3.open_xIn2
#print axioms M3.ty_refV2
#print axioms M3.ty_exR
#print axioms M3.open_refV2
#print axioms M3.open_inRef2
#print axioms M3.open_exR
#print axioms M3.fexR
#print axioms M3.apply_Sr
#print axioms M3.open_Sr
#print axioms M3.q_Sr
#print axioms M3.law_Sr1
#print axioms M3.law_Sr2
#print axioms M3.cl0_iff
#print axioms M3.cong_Sr1
#print axioms M3.cong_Sr2
#print axioms M3.sr_any
#print axioms M3.ok_MemR
#print axioms M3.ty_memRV
#print axioms M3.open_memRV
#print axioms M3.g21_3r
#print axioms M3.ok_MemS
#print axioms M3.g20_3s
