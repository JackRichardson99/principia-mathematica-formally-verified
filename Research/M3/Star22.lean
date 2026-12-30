import Research.M3.Star20PrintedE
import Research.M3.Star20Strength
/-
CC-141, CC-142 · Pilot for ∗22: the definitions ∗22·01 to ·05 and ·53, and the printed
demonstrations of ∗22·1 to ·52.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

∗22 adds no primitive. α, β, γ stand for ẑ(ψz), ẑ(χz), ẑ(θz) with any significant ψ, χ, θ
(p. 217: "x̂(φx)" where they are not apparent variables), and an operation on classes is an
operation on the functions that determine them:

  α ⊂ β    `SubC as ψ χ`   x ∈ α .⊃ₓ. x ∈ β
  α ∩ β    `capM as ψ χ`   x ∈ α . x ∈ β
  α ∪ β    `cupM as ψ χ`   x ∈ α .∨. x ∈ β
  − α      `negM as ψ`     x ∼∈ α
  α − β    `difM as ψ χ`   α ∩ − β

"x ∈ α" is `inC as ψ`, with the class of the smallest scope. Nothing here is a class object.

`p22_N` follows the lines or references printed for ∗22·N. The real variable x is bound: "⊢ . φx"
is stated as "⊢ . (x) . φx", which is ∗10·11 one way and ∗10·1 the other; `at_x` and `at_xy`
give names back. As `as` is any list of arguments, each is also the demonstration of ∗23·N,
omitted by PM as "precisely analogous" (p. 226). Completeness for quantifiers is used in
`leib_subs` only, for ∗13·101 in ∗20·43 and ∗20·2.

Premisses: ∗20·3 for the list of arguments (`Three`), ∗12·1 at the functions named (`RedAt`), and
`Leib`. `env22_1` and `env22_2` supply them all from ∗12·1, and from ∗12·1 with ∗12·11.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. The definitions -/

/-- ∗22·01. -/
abbrev SubC (as : Args) (ψ χ : RF) : RF := allN as (.imp (inC as ψ) (inC as χ))
/-- ∗22·02. -/
abbrev capM (as : Args) (ψ χ : RF) : RF := .conj (inC as ψ) (inC as χ)
/-- ∗22·03. -/
abbrev cupM (as : Args) (ψ χ : RF) : RF := .disj (inC as ψ) (inC as χ)
/-- ∗22·04. -/
abbrev negM (as : Args) (ψ : RF) : RF := .neg (inC as ψ)
/-- ∗22·05. -/
abbrev difM (as : Args) (ψ χ : RF) : RF := capM as ψ (negM as χ)
/-- "x ∈ ẑ(ψz)" before elimination. -/
abbrev memC (as : Args) (ψ : RF) : CF := .cls as (.base (lNs as (lenA as) ψ)) (.base (.atom (sp1 (lenA as) (bound 0))))
/-- f{α ∩ β}, written with ẑ and ∈, is f{ẑ(…)} for the function `capM`: classes inside a
    class may be eliminated first. -/
theorem star22_02 (as : Args) (ψ χ f : RF) : cel (.cls as (.conj (memC as ψ) (memC as χ)) (.base f)) = Cl0 as (capM as ψ χ) f :=
  (cel_inside as _ _).trans (p20_1 as _ f)
theorem star22_03 (as : Args) (ψ χ f : RF) : cel (.cls as (.disj (memC as ψ) (memC as χ)) (.base f)) = Cl0 as (cupM as ψ χ) f :=
  (cel_inside as _ _).trans (p20_1 as _ f)
theorem star22_04 (as : Args) (ψ f : RF) : cel (.cls as (.neg (memC as ψ)) (.base f)) = Cl0 as (negM as ψ) f :=
  (cel_inside as _ _).trans (p20_1 as _ f)
/-- ∗22·01 for one argument, written out. -/
theorem star22_01 (a : RTy) (ψ χ : RF) : SubC (A1 a) ψ χ = cel (.all a (.imp (memC (A1 a) ψ) (memC (A1 a) χ))) := rfl
/-- ∗23·01 for two. -/
theorem star23_01 (a b : RTy) (ψ χ : RF) : SubC (A2 a b) ψ χ = cel (.all a (.all b (.imp (memC (A2 a b) ψ) (memC (A2 a b) χ)))) := rfl
/-- In the no-class reading the two sides of ∗22·2, ·3 and ·31 are one and the same formula. So
    ∗20·3 with the definition gives ∗22·33·34·35, and the equations themselves are not used. This is
    a fact about the reading, not about PM (CC-126, rule 8). -/
example (as : Args) (ψ χ : RF) : capM as ψ χ = .conj (inC as ψ) (inC as χ) := rfl
example (as : Args) (ψ χ : RF) : cupM as ψ χ = .disj (inC as ψ) (inC as χ) := rfl
example (as : Args) (ψ : RF) : negM as ψ = .neg (inC as ψ) := rfl
theorem star22_05 (as : Args) (ψ χ : RF) : difM as ψ χ = capM as ψ (negM as χ) := rfl
/-- ∗22·53: α ∩ β ∩ γ is (α ∩ β) ∩ γ. -/
abbrev cap3 (as : Args) (ψ χ θ : RF) : RF := capM as (capM as ψ χ) θ
theorem star22_53 (as : Args) (ψ χ θ : RF) : cap3 as ψ χ θ = capM as (capM as ψ χ) θ := rfl

/-! ## 2. Propositions of ∗10 (and of ∗11) for lists of arguments -/

section Ten
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {p q r s : RF}
  (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r) (hs : TY G (pushN as rnil) s)
include rich cc pa hp
include hq in
/-- ∗10·271: φx ≡ₓ ψx .⊃: (x) . φx .≡. (x) . ψx, detached. -/
theorem n10_271 (d : Pr G Ax (Coex as p q)) : Pr G Ax (.iff (allN as p) (allN as q)) := by
  have t : TY G (pushN as rnil) (.iff p q) := ⟨⟨hp, hq⟩, hq, hp⟩
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (Coex as p q) := allN_q pa t
  have k1 := under2 (Ax := Ax) rich cc pa t hp hq fun v h k => ((pv_iff v p q).mp h).mp k
  have k2 := under2 (Ax := Ax) rich cc pa t hq hp fun v h k => ((pv_iff v p q).mp h).mpr k
  exact line [d, k1, k2]
include hq in
/-- ∗10·22: (x) . φx . ψx .≡: (x) . φx : (x) . ψx. -/
theorem n10_22 : Pr G Ax (.iff (allN as (.conj p q)) (.conj (allN as p) (allN as q))) := by
  have t : TY G (pushN as rnil) (.conj p q) := ⟨hp, hq⟩
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (allN as (.conj p q)) := allN_q pa t
  have k1 := under1 (Ax := Ax) rich cc pa t hp fun v h => ((pv_conj v p q).mp h).1
  have k2 := under1 (Ax := Ax) rich cc pa t hq fun v h => ((pv_conj v p q).mp h).2
  have k3 := under2 (Ax := Ax) rich cc pa hp hq t fun v h k => (pv_conj v p q).mpr ⟨h, k⟩
  exact line [k1, k2, k3]
include hq hr in
/-- ∗10·3: φx ⊃ₓ ψx : ψx ⊃ₓ χx .⊃. φx ⊃ₓ χx. -/
theorem n10_3 : Pr G Ax (.imp (.conj (allN as (.imp p q)) (allN as (.imp q r))) (allN as (.imp p r))) :=
  under2 rich cc pa (p := .imp p q) (q := .imp q r) (r := .imp p r) ⟨hp, hq⟩ ⟨hq, hr⟩ ⟨hp, hr⟩ fun v => by
    rw [pv_imp, pv_imp, pv_imp]; exact fun h k x => k (h x)
include hq hr in
/-- ∗10·29: φx ⊃ₓ ψx : φx ⊃ₓ χx .≡: φx .⊃ₓ. ψx . χx. -/
theorem n10_29 : Pr G Ax (.iff (.conj (allN as (.imp p q)) (allN as (.imp p r))) (allN as (.imp p (.conj q r)))) := by
  have t : TY G (pushN as rnil) (.imp p (.conj q r)) := ⟨hp, hq, hr⟩
  have t1 : TY G (pushN as rnil) (.imp p q) := ⟨hp, hq⟩
  have t2 : TY G (pushN as rnil) (.imp p r) := ⟨hp, hr⟩
  have o1 : OK G (allN as (.imp p q)) := allN_q pa t1
  have o2 : OK G (allN as (.imp p r)) := allN_q pa t2
  have o3 : OK G (allN as (.imp p (.conj q r))) := allN_q pa t
  have k1 := under1 (Ax := Ax) rich cc pa t t1 fun v => by rw [pv_imp, pv_imp, pv_conj]; exact fun h x => (h x).1
  have k2 := under1 (Ax := Ax) rich cc pa t t2 fun v => by rw [pv_imp, pv_imp, pv_conj]; exact fun h x => (h x).2
  have k3 := under2 (Ax := Ax) rich cc pa t1 t2 t fun v => by rw [pv_imp, pv_imp, pv_imp, pv_conj]; exact fun h k x => ⟨h x, k x⟩
  exact line [k1, k2, k3]
include hq hr in
/-- ∗10·31: φx ⊃ₓ ψx .⊃: φx . χx .⊃ₓ. ψx . χx. -/
theorem n10_31 : Pr G Ax (.imp (allN as (.imp p q)) (allN as (.imp (.conj p r) (.conj q r)))) :=
  under1 rich cc pa (p := .imp p q) (q := .imp (.conj p r) (.conj q r)) ⟨hp, hq⟩ ⟨⟨hp, hr⟩, hq, hr⟩ fun v => by
    rw [pv_imp, pv_imp, pv_conj, pv_conj]; exact fun h x => ⟨h x.1, x.2⟩
include hq hr hs in
/-- ∗10·39: φx ⊃ₓ χx : ψx ⊃ₓ θx .⊃: φx . ψx .⊃ₓ. χx . θx. -/
theorem n10_39 : Pr G Ax (.imp (.conj (allN as (.imp p q)) (allN as (.imp r s))) (allN as (.imp (.conj p r) (.conj q s)))) :=
  under2 rich cc pa (p := .imp p q) (q := .imp r s) (r := .imp (.conj p r) (.conj q s)) ⟨hp, hq⟩ ⟨hr, hs⟩ ⟨⟨hp, hr⟩, hq, hs⟩ fun v => by
    rw [pv_imp, pv_imp, pv_imp, pv_conj, pv_conj]; exact fun h k x => ⟨h x.1, k x.2⟩
include hq hr hs in
/-- ∗10·413, detached: from φx ≡ₓ χx and ψx ≡ₓ θx, that φx ⊃ₓ ψx is χx ⊃ₓ θx. -/
theorem n10_413 (d : Pr G Ax (Coex as p q)) (e : Pr G Ax (Coex as r s)) : Pr G Ax (.iff (allN as (.imp p r)) (allN as (.imp q s))) := by
  have t : TY G (pushN as rnil) (.iff (.imp p r) (.imp q s)) := ⟨⟨⟨hp, hr⟩, hq, hs⟩, ⟨hq, hs⟩, hp, hr⟩
  refine n10_271 rich cc pa ⟨hp, hr⟩ ⟨hq, hs⟩ ?_
  have o1 := ok_same pa hp hq; have o2 := ok_same pa hr hs
  have o3 : OK G (Coex as (.imp p r) (.imp q s)) := allN_q pa t
  have k := under2 (Ax := Ax) rich cc pa (p := .iff p q) (q := .iff r s) (r := .iff (.imp p r) (.imp q s)) ⟨⟨hp, hq⟩, hq, hp⟩ ⟨⟨hr, hs⟩, hs, hr⟩ t fun v => by
    rw [pv_iff, pv_iff, pv_iff, pv_imp, pv_imp]; exact fun h k => imp_congr h k
  exact line [d, e, k]
end Ten

/-- ∗10·251: (x) . ∼φx .⊃. ∼{(x) . φx}. -/
theorem n10_251 (rich : Rich G) (cc : Closed Predicative G Ax) : ∀ {as : Args} {p : RF}, PredicativeA as → TY G (pushN as rnil) p → Pr G Ax (.imp (allN as (.neg p)) (.neg (allN as p)))
  | .nil, p, _, h => by
      have h : OK G p := h
      show Pr G Ax (.imp (.neg p) (.neg p))
      exact line []
  | .cons a r, p, pa, h => by
      obtain ⟨y, _, hy⟩ := rich a (predicative_wf _ pa.1) 0
      have t1 : TY G (rpush a rnil) (allN r (.neg p)) := allN_q (p := .neg p) pa.2 h
      have t2 : TY G (rpush a rnil) (allN r p) := allN_q pa.2 h
      have p1 := pa.1
      have o1 : OK G (.all a (allN r (.neg p))) := ⟨p1, t1⟩
      have o2 : OK G (.all a (allN r p)) := ⟨p1, t2⟩
      have i := n10_251 (as := r) (p := rapply (undN (lenA r) (openA (free y))) p) rich cc pa.2 (qtyped_apply (maps_undN r (open_maps hy)) h)
      have i : Pr G Ax (.imp (rat y (allN r (.neg p))) (.neg (rat y (allN r p)))) := by
        show Pr G Ax (.imp (rapply _ _) (.neg (rapply _ _)))
        rw [apply_allN, apply_allN]; exact i
      have j := QTrace.inst (Ax := Ax) hy t1 p1
      have l := QTrace.inst (Ax := Ax) hy t2 p1
      have o3 := qrat_ok hy t1; have o4 := qrat_ok hy t2
      show Pr G Ax (.imp (.all a (allN r (.neg p))) (.neg (.all a (allN r p))))
      exact line [i, j, l]

/-! ## 3. The premisses -/

/-- ∗20·3 for lists `as`: proved for one argument and for two (`p20_3all`, `p21_3all`). -/
abbrev Three (G : RCtx) (Ax : RF → Prop) (as : Args) : Prop := ∀ {p : RF}, TY G (pushN as rnil) p → RedAt G Ax as p → Pr G Ax (Coex as (inC as p) p)
theorem three_1 {a : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) : Three G Ax (A1 a) := fun h r => p20_3all rich cc pa h r
theorem three_2 {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) : Three G Ax (A2 a b) := fun h r => p21_3all rich cc pa pb h r
theorem ty_cap {as : Args} (pa : PredicativeA as) {ψ χ : RF} (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) : TY G (pushN as rnil) (capM as ψ χ) := ⟨in_typed pa h, in_typed pa k⟩
theorem ty_cup {as : Args} (pa : PredicativeA as) {ψ χ : RF} (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) : TY G (pushN as rnil) (cupM as ψ χ) := ⟨in_typed pa h, in_typed pa k⟩
theorem ty_neg {as : Args} (pa : PredicativeA as) {ψ : RF} (h : TY G (pushN as rnil) ψ) : TY G (pushN as rnil) (negM as ψ) := in_typed (ψ := ψ) pa h

/-! ## 4. ∗22·1 to ·38 -/

section Props
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) (three : Three G Ax as) (mm : Leib G Ax as) {ψ χ θ η : RF}
  (hψ : TY G (pushN as rnil) ψ) (hχ : TY G (pushN as rnil) χ) (hθ : TY G (pushN as rnil) θ) (hη : TY G (pushN as rnil) η)
theorem ok_sub (pa : PredicativeA as) (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) : OK G (SubC as ψ χ) := allN_q pa (p := .imp _ _) ⟨in_typed pa h, in_typed pa k⟩
omit rich in
include pa hψ hχ in
/-- **∗22·1** [∗4·2 . (∗22·01)]. -/
theorem p22_1 : Pr G Ax (.iff (SubC as ψ χ) (allN as (.imp (inC as ψ) (inC as χ)))) := by
  have o := ok_sub (G := G) pa hψ hχ
  exact line []
include rich cc pa
include mm in
/-- ∗20·2, with its premisses in the form used here. -/
theorem c20_2 (h : TY G (pushN as rnil) ψ) (r : RedAt G Ax as ψ) : Pr G Ax (Eq0 as ψ ψ) := p20_2 rich cc pa h r (leib_subs rich cc pa h mm)
include three mm in
/-- ∗20·43: α = β .≡: x ∈ α .≡ₓ. x ∈ β. -/
theorem c20_43 (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.iff (Eq0 as ψ χ) (Coex as (inC as ψ) (inC as χ))) :=
  p20_31 rich cc pa h k (three h r) (three k s) r (leib_subs rich cc pa h mm)
include three mm in
/-- "⊢ . (1) . ∗10·11 . ∗20·43 . ⊃ ⊢ . Prop". -/
theorem c20_43' (h : TY G (pushN as rnil) ψ) (k : TY G (pushN as rnil) χ) (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (d : Pr G Ax (Coex as (inC as ψ) (inC as χ))) : Pr G Ax (Eq0 as ψ χ) :=
  iff_mp' cc d (c20_43 rich cc pa three mm h k r s)
include hψ
include hχ mm in
/-- **∗22·2** [∗20·2 . (∗22·02)]. -/
theorem p22_2 (r : RedAt G Ax as (capM as ψ χ)) : Pr G Ax (Eq0 as (capM as ψ χ) (.conj (inC as ψ) (inC as χ))) := c20_2 rich cc pa mm (ty_cap pa hψ hχ) r
include hχ mm in
/-- **∗22·3** [∗20·2 . (∗22·03)]. -/
theorem p22_3 (r : RedAt G Ax as (cupM as ψ χ)) : Pr G Ax (Eq0 as (cupM as ψ χ) (.disj (inC as ψ) (inC as χ))) := c20_2 rich cc pa mm (ty_cup pa hψ hχ) r
include mm in
/-- **∗22·31** [∗20·2 . (∗22·04)]. -/
theorem p22_31 (r : RedAt G Ax as (negM as ψ)) : Pr G Ax (Eq0 as (negM as ψ) (.neg (inC as ψ))) := c20_2 rich cc pa mm (ty_neg pa hψ) r
include three
omit rich cc in
include hχ in
/-- **∗22·33** [∗20·3 . ∗22·2]: x ∈ α ∩ β .≡. x ∈ α . x ∈ β. -/
theorem p22_33 (r : RedAt G Ax as (capM as ψ χ)) : Pr G Ax (Coex as (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ))) := three (ty_cap pa hψ hχ) r
omit rich cc in
include hχ in
/-- **∗22·34** [∗20·3 . ∗22·3]. -/
theorem p22_34 (r : RedAt G Ax as (cupM as ψ χ)) : Pr G Ax (Coex as (inC as (cupM as ψ χ)) (.disj (inC as ψ) (inC as χ))) := three (ty_cup pa hψ hχ) r
omit rich cc in
/-- **∗22·35** [∗20·3 . ∗22·31]. -/
theorem p22_35 (r : RedAt G Ax as (negM as ψ)) : Pr G Ax (Coex as (inC as (negM as ψ)) (.neg (inC as ψ))) := three (ty_neg pa hψ) r
include hχ in
/-- **∗22·32** [∗20·2 . (∗22·05) . ∗22·2 . ∗20·32]: α − β = x̂(x ∈ α . x ∼∈ β). *Not as printed.* The
    first three references give α − β = x̂(x ∈ α . x ∈ − β); to put "x ∼∈ β" for "x ∈ − β" under
    the circumflex wants ∗20·3 (that is ∗22·35, not yet proved) and ∗20·15. ∗20·32 says only
    x̂{x ∈ ẑ(φz)} = ẑ(φz). -/
theorem p22_32 (r : RedAt G Ax as (negM as χ)) (s : RedAt G Ax as (difM as ψ χ)) : Pr G Ax (Eq0 as (difM as ψ χ) (.conj (inC as ψ) (.neg (inC as χ)))) := by
  have tn := ty_neg (G := G) pa hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa tn
  have t1 : TY G (pushN as rnil) (difM as ψ χ) := ⟨i, n⟩
  have t2 : TY G (pushN as rnil) (.conj (inC as ψ) (.neg (inC as χ))) := ⟨i, j⟩
  have o1 := ok_same pa n tn
  have o2 := ok_same pa t1 t2
  have o3 := ok_Eq0 pa t1 t2
  have k := under1 (Ax := Ax) rich cc pa (p := .iff (inC as (negM as χ)) (negM as χ)) (q := .iff (difM as ψ χ) (.conj (inC as ψ) (.neg (inC as χ)))) ⟨⟨n, tn⟩, tn, n⟩ ⟨⟨t1, t2⟩, t2, t1⟩ fun v => by
    rw [pv_iff, pv_iff, pv_conj, pv_conj]; exact fun h => and_congr .rfl h
  exact line [three tn r, k, p20_13 (Ax := Ax) rich cc pa t1 t2 s]
/-- The lines of ∗22·351. -/
structure Lines351 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ : RF) : Prop where
  /-- (x) : ∼{x ∈ − α .≡. x ∈ α} [∗22·35 . ∗5·19 . ∗10·11] -/
  one : HTrace G Ax (allN as (.neg (.iff (inC as (negM as ψ)) (inC as ψ))))
  /-- ∼{(x) : x ∈ − α .≡. x ∈ α} [∗10·251] -/
  two : HTrace G Ax (.neg (Coex as (inC as (negM as ψ)) (inC as ψ)))
  /-- ∼(− α = α) [∗20·43 . Transp] -/
  prop : HTrace G Ax (.neg (Eq0 as (negM as ψ) ψ))
include mm in
/-- **∗22·351**: − α ≠ α. -/
theorem p22_351 (r : RedAt G Ax as ψ) (s : RedAt G Ax as (negM as ψ)) : Lines351 G Ax as ψ := by
  have tn := ty_neg (G := G) pa hψ
  have i := in_typed pa hψ; have n := in_typed pa tn
  have t : TY G (pushN as rnil) (.iff (inC as (negM as ψ)) (inC as ψ)) := ⟨⟨n, i⟩, i, n⟩
  have o1 := ok_same pa n tn
  have o2 : OK G (allN as (.neg (.iff (inC as (negM as ψ)) (inC as ψ)))) := allN_q pa (p := .neg _) t
  have o3 := ok_same pa n i
  have o4 := ok_Eq0 pa tn hψ
  have k := under1 (Ax := Ax) rich cc pa (p := .iff (inC as (negM as ψ)) (.neg (inC as ψ))) (q := .neg (.iff (inC as (negM as ψ)) (inC as ψ))) ⟨⟨n, i⟩, i, n⟩ t fun v => by
    rw [pv_neg v (.iff _ _), pv_iff, pv_iff, pv_neg]; exact fun h k => (h.symm.trans k).elim fun a b => (fun c : ¬ pv v (inC as ψ) => c (a c)) fun c => b c c
  have one : Pr G Ax (allN as (.neg (.iff (inC as (negM as ψ)) (inC as ψ)))) := .mp (p22_35 pa three hψ s) k
  have two : Pr G Ax (.neg (Coex as (inC as (negM as ψ)) (inC as ψ))) := .mp one (n10_251 rich cc pa t)
  have prop : Pr G Ax (.neg (Eq0 as (negM as ψ) ψ)) := line [two, c20_43 rich cc pa three mm tn hψ s r]
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
omit three in
include hχ in
/-- **∗22·36** [∗20·41]: α ∩ β ∈ Cls. -/
theorem p22_36 (r : RedAt G Ax as (capM as ψ χ)) (s : RedAt G Ax (A1 (cl as)) (isCls as)) : Pr G Ax (cel (memUp as (capM as ψ χ) (isCls as))) := p20_41 rich cc pa (ty_cap pa hψ hχ) r s
omit three in
include hχ in
/-- **∗22·37** [∗20·41]. -/
theorem p22_37 (r : RedAt G Ax as (cupM as ψ χ)) (s : RedAt G Ax (A1 (cl as)) (isCls as)) : Pr G Ax (cel (memUp as (cupM as ψ χ) (isCls as))) := p20_41 rich cc pa (ty_cup pa hψ hχ) r s
omit three in
/-- **∗22·38** [∗20·41]. -/
theorem p22_38 (r : RedAt G Ax as (negM as ψ)) (s : RedAt G Ax (A1 (cl as)) (isCls as)) : Pr G Ax (cel (memUp as (negM as ψ) (isCls as))) := p20_41 rich cc pa (ty_neg pa hψ) r s

/-! ## 5. ∗22·39 to ·392 -/

/-- The lines of ∗22·39, and of the two proofs "similar" to it: m is x ∈ α ∩ β, u the same by
    ∗22·33, w the function of the right-hand side. -/
structure Lines39 (G : RCtx) (Ax : RF → Prop) (as : Args) (l u w : RF) : Prop where
  one : HTrace G Ax (Coex as (inC as l) u)
  two : HTrace G Ax (Coex as (inC as l) w)
  prop : HTrace G Ax (Eq0 as l w)
include hχ mm in
/-- **∗22·39** [∗22·33 . ∗20·3 . ∗20·33]: ẑ(φz) ∩ ẑ(ψz) = ẑ(φz . ψz). -/
theorem p22_39 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (c : RedAt G Ax as (capM as ψ χ)) : Lines39 G Ax as (capM as ψ χ) (.conj (inC as ψ) (inC as χ)) (.conj ψ χ) := by
  have t := ty_cap (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have tw : TY G (pushN as rnil) (.conj ψ χ) := ⟨hψ, hχ⟩
  have one := p22_33 (Ax := Ax) pa three hψ hχ c
  have o1 := ok_same pa i hψ; have o2 := ok_same pa j hχ; have o3 := ok_same pa n t; have o4 := ok_same pa t tw; have o5 := ok_same pa n tw; have o6 := ok_Eq0 pa t tw
  have k := under2 (Ax := Ax) rich cc pa (p := .iff (inC as ψ) ψ) (q := .iff (inC as χ) χ) (r := .iff (capM as ψ χ) (.conj ψ χ)) ⟨⟨i, hψ⟩, hψ, i⟩ ⟨⟨j, hχ⟩, hχ, j⟩ ⟨⟨t, tw⟩, tw, t⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff, pv_conj, pv_conj]; exact fun h k => and_congr h k
  have two : Pr G Ax (Coex as (inC as (capM as ψ χ)) (.conj ψ χ)) := line [one, three hψ r, three hχ s, k, sm_trans (Ax := Ax) rich cc pa n t tw]
  have prop : Pr G Ax (Eq0 as (capM as ψ χ) (.conj ψ χ)) := iff_mp' cc two (p20_33 rich cc pa t tw one c (leib_subs rich cc pa t mm))
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
include hχ mm in
/-- **∗22·391** [Similar proof]: ẑ(φz) ∪ ẑ(ψz) = ẑ(φz ∨ ψz). -/
theorem p22_391 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (c : RedAt G Ax as (cupM as ψ χ)) : Lines39 G Ax as (cupM as ψ χ) (.disj (inC as ψ) (inC as χ)) (.disj ψ χ) := by
  have t := ty_cup (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have tw : TY G (pushN as rnil) (.disj ψ χ) := ⟨hψ, hχ⟩
  have one := p22_34 (Ax := Ax) pa three hψ hχ c
  have o1 := ok_same pa i hψ; have o2 := ok_same pa j hχ; have o3 := ok_same pa n t; have o4 := ok_same pa t tw; have o5 := ok_same pa n tw; have o6 := ok_Eq0 pa t tw
  have k := under2 (Ax := Ax) rich cc pa (p := .iff (inC as ψ) ψ) (q := .iff (inC as χ) χ) (r := .iff (cupM as ψ χ) (.disj ψ χ)) ⟨⟨i, hψ⟩, hψ, i⟩ ⟨⟨j, hχ⟩, hχ, j⟩ ⟨⟨t, tw⟩, tw, t⟩ fun v => by
    rw [pv_iff, pv_iff, pv_iff, pv_disj, pv_disj]; exact fun h k => or_congr h k
  have two : Pr G Ax (Coex as (inC as (cupM as ψ χ)) (.disj ψ χ)) := line [one, three hψ r, three hχ s, k, sm_trans (Ax := Ax) rich cc pa n t tw]
  have prop : Pr G Ax (Eq0 as (cupM as ψ χ) (.disj ψ χ)) := iff_mp' cc two (p20_33 rich cc pa t tw one c (leib_subs rich cc pa t mm))
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
include mm in
/-- **∗22·392** [Similar proof]: − ẑ(φz) = ẑ(∼φz). -/
theorem p22_392 (r : RedAt G Ax as ψ) (c : RedAt G Ax as (negM as ψ)) : Lines39 G Ax as (negM as ψ) (.neg (inC as ψ)) (.neg ψ) := by
  have t := ty_neg (G := G) pa hψ
  have i := in_typed pa hψ; have n := in_typed pa t
  have tw : TY G (pushN as rnil) (.neg ψ) := hψ
  have one := p22_35 (Ax := Ax) pa three hψ c
  have o1 := ok_same pa i hψ; have o3 := ok_same pa n t; have o4 := ok_same pa t tw; have o5 := ok_same pa n tw; have o6 := ok_Eq0 pa t tw
  have k := under1 (Ax := Ax) rich cc pa (p := .iff (inC as ψ) ψ) (q := .iff (negM as ψ) (.neg ψ)) ⟨⟨i, hψ⟩, hψ, i⟩ ⟨⟨t, tw⟩, tw, t⟩ fun v => by
    rw [pv_iff, pv_iff, pv_neg, pv_neg]; exact fun h => not_congr h
  have two : Pr G Ax (Coex as (inC as (negM as ψ)) (.neg ψ)) := line [one, three hψ r, k, sm_trans (Ax := Ax) rich cc pa n t tw]
  have prop : Pr G Ax (Eq0 as (negM as ψ) (.neg ψ)) := iff_mp' cc two (p20_33 rich cc pa t tw one c (leib_subs rich cc pa t mm))
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩

/-! ## 6. ∗22·4 to ·49 -/

include hχ
omit three in
/-- **∗22·4** [∗22·1 . ∗4·38 . ∗10·22]: α ⊂ β . β ⊂ α .≡: x ∈ α .≡ₓ. x ∈ β. No premiss. -/
theorem p22_4 : Pr G Ax (.iff (.conj (SubC as ψ χ) (SubC as χ ψ)) (Coex as (inC as ψ) (inC as χ))) := by
  have i := in_typed pa hψ; have j := in_typed pa hχ
  exact iff_comm' cc (n10_22 rich cc pa (p := .imp _ _) (q := .imp _ _) ⟨i, j⟩ ⟨j, i⟩)
/-- The lines of ∗22·4. In the no-class reading the two sides of each equivalence in the first are
    one formula (∗22·01), so the first and second lines say little here. -/
structure Lines4 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ : RF) : Prop where
  /-- α ⊂ β .≡: x ∈ α .⊃ₓ. x ∈ β :. β ⊂ α .≡: x ∈ β .⊃ₓ. x ∈ α [∗22·1] -/
  one : HTrace G Ax (.conj (.iff (SubC as ψ χ) (allN as (.imp (inC as ψ) (inC as χ)))) (.iff (SubC as χ ψ) (allN as (.imp (inC as χ) (inC as ψ)))))
  /-- α ⊂ β . β ⊂ α .≡: x ∈ α .⊃ₓ. x ∈ β : x ∈ β .⊃ₓ. x ∈ α [∗4·38] -/
  two : HTrace G Ax (.iff (.conj (SubC as ψ χ) (SubC as χ ψ)) (.conj (allN as (.imp (inC as ψ) (inC as χ))) (allN as (.imp (inC as χ) (inC as ψ)))))
  /-- … ≡: x ∈ α .≡ₓ. x ∈ β [∗10·22] -/
  prop : HTrace G Ax (.iff (.conj (SubC as ψ χ) (SubC as χ ψ)) (Coex as (inC as ψ) (inC as χ)))
omit three in
theorem p22_4_lines : Lines4 G Ax as ψ χ := by
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa hχ hψ
  have one : Pr G Ax (.conj (.iff (SubC as ψ χ) (allN as (.imp (inC as ψ) (inC as χ)))) (.iff (SubC as χ ψ) (allN as (.imp (inC as χ) (inC as ψ))))) :=
    line [p22_1 (Ax := Ax) pa hψ hχ, p22_1 (Ax := Ax) pa hχ hψ]
  have two : Pr G Ax (.iff (.conj (SubC as ψ χ) (SubC as χ ψ)) (.conj (allN as (.imp (inC as ψ) (inC as χ))) (allN as (.imp (inC as χ) (inC as ψ))))) := line [one]
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp (p22_4 rich cc pa hψ hχ)⟩
include mm in
/-- **∗22·41** [∗22·4 . ∗20·43]: α ⊂ β . β ⊂ α .≡. α = β. -/
theorem p22_41 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) : Pr G Ax (.iff (.conj (SubC as ψ χ) (SubC as χ ψ)) (Eq0 as ψ χ)) :=
  iff_syll cc (p22_4 rich cc pa hψ hχ) (iff_comm' cc (c20_43 rich cc pa three mm hψ hχ r s))
omit three hχ in
omit cc in
/-- **∗22·42** [Id . ∗10·11]: α ⊂ α. No premiss. -/
theorem p22_42 : Pr G Ax (SubC as ψ ψ) := by
  have i := in_typed pa hψ
  exact necN rich pa (p := .imp _ _) ⟨i, i⟩ fun v => (pv_imp v _ _).mpr id
/-- **∗22·43** [∗3·26 . ∗10·11]: α ∩ β ⊂ α. ∗22·33 is wanted and not cited. -/
theorem p22_43 (r : RedAt G Ax as (capM as ψ χ)) : Pr G Ax (SubC as (capM as ψ χ) ψ) := by
  have t := ty_cap (G := G) pa hψ hχ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have n := in_typed pa t
  have k := necN (Ax := Ax) rich pa (p := .imp (.conj (inC as ψ) (inC as χ)) (inC as ψ)) ⟨t, i⟩ fun v => by rw [pv_imp, pv_conj]; exact And.left
  exact iff_mp' cc k (n10_413 rich cc pa n t i i (p22_33 pa three hψ hχ r) (sm_refl rich pa i))
omit three in
include hθ in
/-- **∗22·44** [∗10·3]: α ⊂ β . β ⊂ γ .⊃. α ⊂ γ. No premiss. -/
theorem p22_44 : Pr G Ax (.imp (.conj (SubC as ψ χ) (SubC as χ θ)) (SubC as ψ θ)) := n10_3 rich cc pa (in_typed pa hψ) (in_typed pa hχ) (in_typed pa hθ)
/-- The lines of ∗22·45. -/
structure Lines45 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ θ : RF) : Prop where
  /-- α ⊂ β . α ⊂ γ .≡: x ∈ α .⊃ₓ. x ∈ β : x ∈ α .⊃ₓ. x ∈ γ [∗22·1] -/
  one : HTrace G Ax (.iff (.conj (SubC as ψ χ) (SubC as ψ θ)) (.conj (allN as (.imp (inC as ψ) (inC as χ))) (allN as (.imp (inC as ψ) (inC as θ)))))
  /-- … ≡: x ∈ α .⊃ₓ. x ∈ β . x ∈ γ [∗10·29] -/
  two : HTrace G Ax (.iff (.conj (SubC as ψ χ) (SubC as ψ θ)) (allN as (.imp (inC as ψ) (.conj (inC as χ) (inC as θ)))))
  /-- … ≡: x ∈ α .⊃ₓ. x ∈ β ∩ γ [∗22·33 . ∗10·413] -/
  prop : HTrace G Ax (.iff (.conj (SubC as ψ χ) (SubC as ψ θ)) (SubC as ψ (capM as χ θ)))
include hθ in
/-- **∗22·45**: α ⊂ β . α ⊂ γ .≡. α ⊂ β ∩ γ. -/
theorem p22_45 (r : RedAt G Ax as (capM as χ θ)) : Lines45 G Ax as ψ χ θ := by
  have t := ty_cap (G := G) pa hχ hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa hψ hθ
  have one : Pr G Ax (.iff (.conj (SubC as ψ χ) (SubC as ψ θ)) (.conj (SubC as ψ χ) (SubC as ψ θ))) := line []
  have two := iff_syll cc one (n10_29 rich cc pa i j l)
  have prop := iff_syll cc two (n10_413 rich cc pa i i t n (sm_refl rich pa i) (.mp (p22_33 pa three hχ hθ r) (sm_symm rich cc pa n t)))
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
include hθ in
/-- **∗22·47** [∗22·43·44]: α ⊂ γ .⊃. α ∩ β ⊂ γ. -/
theorem p22_47 (r : RedAt G Ax as (capM as ψ χ)) : Pr G Ax (.imp (SubC as ψ θ) (SubC as (capM as ψ χ) θ)) := by
  have t := ty_cap (G := G) pa hψ hχ
  have o1 := ok_sub (G := G) pa hψ hθ; have o2 := ok_sub (G := G) pa t hθ; have o3 := ok_sub (G := G) pa t hψ
  exact line [p22_43 (Ax := Ax) rich cc pa three hψ hχ r, p22_44 (Ax := Ax) rich cc pa t hψ hθ]
include hθ in
/-- **∗22·48** [∗10·31]: α ⊂ β .⊃. α ∩ γ ⊂ β ∩ γ. ∗22·33 is wanted and not cited. -/
theorem p22_48 (r : RedAt G Ax as (capM as ψ θ)) (s : RedAt G Ax as (capM as χ θ)) : Pr G Ax (.imp (SubC as ψ χ) (SubC as (capM as ψ θ) (capM as χ θ))) := by
  have t := ty_cap (G := G) pa hψ hθ; have t' := ty_cap (G := G) pa hχ hθ
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa t t'
  have o3 : OK G (allN as (.imp (capM as ψ θ) (capM as χ θ))) := allN_q pa (p := .imp _ _) ⟨t, t'⟩
  exact line [n10_31 (Ax := Ax) rich cc pa i j l, n10_413 (Ax := Ax) rich cc pa n t n' t' (p22_33 pa three hψ hθ r) (p22_33 pa three hχ hθ s)]
/-- The lines of ∗22·481. -/
structure Lines481 (G : RCtx) (Ax : RF → Prop) (as : Args) (ψ χ θ : RF) : Prop where
  /-- Hp .⊃: α ⊂ β . β ⊂ α [∗22·41] -/
  one : HTrace G Ax (.imp (Eq0 as ψ χ) (.conj (SubC as ψ χ) (SubC as χ ψ)))
  /-- ⊃: α ∩ γ ⊂ β ∩ γ . β ∩ γ ⊂ α ∩ γ [∗22·48] -/
  two : HTrace G Ax (.imp (Eq0 as ψ χ) (.conj (SubC as (capM as ψ θ) (capM as χ θ)) (SubC as (capM as χ θ) (capM as ψ θ))))
  /-- ⊃: α ∩ γ = β ∩ γ [∗22·41] -/
  prop : HTrace G Ax (.imp (Eq0 as ψ χ) (Eq0 as (capM as ψ θ) (capM as χ θ)))
include hθ mm in
/-- **∗22·481**: α = β .⊃. α ∩ γ = β ∩ γ. -/
theorem p22_481 (r : RedAt G Ax as ψ) (s : RedAt G Ax as χ) (r' : RedAt G Ax as (capM as ψ θ)) (s' : RedAt G Ax as (capM as χ θ)) : Lines481 G Ax as ψ χ θ := by
  have t := ty_cap (G := G) pa hψ hθ; have t' := ty_cap (G := G) pa hχ hθ
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa hχ hψ; have o3 := ok_sub (G := G) pa t t'; have o4 := ok_sub (G := G) pa t' t
  have o5 := ok_Eq0 pa hψ hχ; have o6 := ok_Eq0 pa t t'
  have one : Pr G Ax (.imp (Eq0 as ψ χ) (.conj (SubC as ψ χ) (SubC as χ ψ))) := line [p22_41 (Ax := Ax) rich cc pa three mm hψ hχ r s]
  have two : Pr G Ax (.imp (Eq0 as ψ χ) (.conj (SubC as (capM as ψ θ) (capM as χ θ)) (SubC as (capM as χ θ) (capM as ψ θ)))) :=
    line [one, p22_48 (Ax := Ax) rich cc pa three hψ hχ hθ r' s', p22_48 (Ax := Ax) rich cc pa three hχ hψ hθ s' r']
  have prop : Pr G Ax (.imp (Eq0 as ψ χ) (Eq0 as (capM as ψ θ) (capM as χ θ))) := line [two, p22_41 (Ax := Ax) rich cc pa three mm t t' r' s']
  exact ⟨qtrace_predicative.mp one, qtrace_predicative.mp two, qtrace_predicative.mp prop⟩
include hθ hη in
/-- **∗22·49** [∗10·39]: α ⊂ β . γ ⊂ δ .⊃. α ∩ γ ⊂ β ∩ δ. ∗22·33 is wanted and not cited. -/
theorem p22_49 (r : RedAt G Ax as (capM as ψ θ)) (s : RedAt G Ax as (capM as χ η)) : Pr G Ax (.imp (.conj (SubC as ψ χ) (SubC as θ η)) (SubC as (capM as ψ θ) (capM as χ η))) := by
  have t := ty_cap (G := G) pa hψ hθ; have t' := ty_cap (G := G) pa hχ hη
  have i := in_typed pa hψ; have j := in_typed pa hχ; have l := in_typed pa hθ; have m := in_typed pa hη; have n := in_typed pa t; have n' := in_typed pa t'
  have o1 := ok_sub (G := G) pa hψ hχ; have o2 := ok_sub (G := G) pa t t'; have o4 := ok_sub (G := G) pa hθ hη
  have o3 : OK G (allN as (.imp (capM as ψ θ) (capM as χ η))) := allN_q pa (p := .imp _ _) ⟨t, t'⟩
  exact line [n10_39 (Ax := Ax) rich cc pa i j l m, n10_413 (Ax := Ax) rich cc pa n t n' t' (p22_33 pa three hψ hθ r) (p22_33 pa three hχ hη s)]

/-! ## 7. ∗22·5 to ·52 -/

omit three hψ hχ in
/-- ∗3·03, for two asserted lines; then ∗10·11·27. -/
theorem two_lines {p q r : RF} (hp : TY G (pushN as rnil) p) (hq : TY G (pushN as rnil) q) (hr : TY G (pushN as rnil) r) (d : Pr G Ax (allN as p)) (e : Pr G Ax (allN as q)) (h : ∀ v, pv v p → pv v q → pv v r) : Pr G Ax (allN as r) := by
  have o1 : OK G (allN as p) := allN_q pa hp
  have o2 : OK G (allN as q) := allN_q pa hq
  have o3 : OK G (allN as r) := allN_q pa hr
  exact line [d, e, under2 (Ax := Ax) rich cc pa hp hq hr h]
omit hχ in
/-- ∗22·5, line (1) [∗22·33 . ∗4·24]: x ∈ α ∩ α .≡. x ∈ α. -/
theorem p22_5a (r : RedAt G Ax as (capM as ψ ψ)) : Pr G Ax (Coex as (inC as (capM as ψ ψ)) (inC as ψ)) := by
  have t := ty_cap (G := G) pa hψ hψ
  have i := in_typed pa hψ; have n := in_typed pa t
  exact .mp (p22_33 pa three hψ hψ r) (under1 rich cc pa (p := .iff (inC as (capM as ψ ψ)) (.conj (inC as ψ) (inC as ψ))) (q := .iff (inC as (capM as ψ ψ)) (inC as ψ)) ⟨⟨n, t⟩, t, n⟩ ⟨⟨n, i⟩, i, n⟩ fun v => by
    rw [pv_iff, pv_iff, pv_conj]; exact fun h => h.trans ⟨And.left, fun x => ⟨x, x⟩⟩)
omit hχ in
include mm in
/-- **∗22·5** [(1) . ∗10·11 . ∗20·43]: α ∩ α = α. -/
theorem p22_5 (r : RedAt G Ax as ψ) (s : RedAt G Ax as (capM as ψ ψ)) : Pr G Ax (Eq0 as (capM as ψ ψ) ψ) :=
  c20_43' rich cc pa three mm (ty_cap pa hψ hψ) hψ s r (p22_5a rich cc pa three hψ s)
include mm in
/-- **∗22·51** [∗22·33 . ∗4·3 . ∗10·11 . ∗20·43]: α ∩ β = β ∩ α. -/
theorem p22_51 (r : RedAt G Ax as (capM as ψ χ)) (s : RedAt G Ax as (capM as χ ψ)) : Pr G Ax (Eq0 as (capM as ψ χ) (capM as χ ψ)) := by
  have t := ty_cap (G := G) pa hψ hχ; have t' := ty_cap (G := G) pa hχ hψ
  have n := in_typed pa t; have n' := in_typed pa t'
  refine c20_43' rich cc pa three mm t t' r s ?_
  refine two_lines rich cc pa (p := .iff (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ))) (q := .iff (inC as (capM as χ ψ)) (.conj (inC as χ) (inC as ψ))) (r := .iff _ _) ⟨⟨n, t⟩, t, n⟩ ⟨⟨n', t'⟩, t', n'⟩ ⟨⟨n, n'⟩, n', n⟩ (p22_33 pa three hψ hχ r) (p22_33 pa three hχ hψ s) fun v => ?_
  rw [pv_iff, pv_iff, pv_iff, pv_conj, pv_conj]
  exact fun h k => h.trans (and_comm.trans k.symm)
include hθ mm in
/-- **∗22·52** [∗22·33 . ∗4·32 . ∗10·11 . ∗20·43]: (α ∩ β) ∩ γ = α ∩ (β ∩ γ). ∗22·33 is used four times. -/
theorem p22_52 (r1 : RedAt G Ax as (capM as ψ χ)) (r2 : RedAt G Ax as (capM as χ θ)) (r3 : RedAt G Ax as (capM as (capM as ψ χ) θ)) (r4 : RedAt G Ax as (capM as ψ (capM as χ θ))) :
    Pr G Ax (Eq0 as (capM as (capM as ψ χ) θ) (capM as ψ (capM as χ θ))) := by
  have t1 := ty_cap (G := G) pa hψ hχ; have t2 := ty_cap (G := G) pa hχ hθ
  have t3 := ty_cap (G := G) pa t1 hθ; have t4 := ty_cap (G := G) pa hψ t2
  have n1 := in_typed pa t1; have n2 := in_typed pa t2; have n3 := in_typed pa t3; have n4 := in_typed pa t4
  have l := in_typed pa hθ; have i := in_typed pa hψ
  refine c20_43' rich cc pa three mm t3 t4 r3 r4 ?_
  -- x ∈ (α ∩ β) ∩ γ .≡. (x ∈ α . x ∈ β) . x ∈ γ
  have left : Pr G Ax (Coex as (inC as (capM as (capM as ψ χ) θ)) (.conj (.conj (inC as ψ) (inC as χ)) (inC as θ))) := by
    refine two_lines rich cc pa (p := .iff (inC as (capM as (capM as ψ χ) θ)) (.conj (inC as (capM as ψ χ)) (inC as θ))) (q := .iff (inC as (capM as ψ χ)) (.conj (inC as ψ) (inC as χ))) (r := .iff _ _) ⟨⟨n3, t3⟩, t3, n3⟩ ⟨⟨n1, t1⟩, t1, n1⟩ ⟨⟨n3, t1, l⟩, ⟨t1, l⟩, n3⟩ (p22_33 pa three t1 hθ r3) (p22_33 pa three hψ hχ r1) fun v => ?_
    rw [pv_iff, pv_iff, pv_iff, pv_conj, pv_conj, pv_conj]
    exact fun h k => h.trans (and_congr (k.trans (pv_conj v _ _).symm) .rfl)
  -- x ∈ α ∩ (β ∩ γ) .≡. x ∈ α . (x ∈ β . x ∈ γ)
  have right : Pr G Ax (Coex as (inC as (capM as ψ (capM as χ θ))) (.conj (inC as ψ) (.conj (inC as χ) (inC as θ)))) := by
    refine two_lines rich cc pa (p := .iff (inC as (capM as ψ (capM as χ θ))) (.conj (inC as ψ) (inC as (capM as χ θ)))) (q := .iff (inC as (capM as χ θ)) (.conj (inC as χ) (inC as θ))) (r := .iff _ _) ⟨⟨n4, t4⟩, t4, n4⟩ ⟨⟨n2, t2⟩, t2, n2⟩ ⟨⟨n4, i, t2⟩, ⟨i, t2⟩, n4⟩ (p22_33 pa three hψ t2 r4) (p22_33 pa three hχ hθ r2) fun v => ?_
    rw [pv_iff, pv_iff, pv_iff, pv_conj, pv_conj, pv_conj]
    exact fun h k => h.trans (and_congr .rfl (k.trans (pv_conj v _ _).symm))
  -- ∗4·32
  refine two_lines rich cc pa (p := .iff (inC as (capM as (capM as ψ χ) θ)) (.conj (.conj (inC as ψ) (inC as χ)) (inC as θ))) (q := .iff (inC as (capM as ψ (capM as χ θ))) (.conj (inC as ψ) (.conj (inC as χ) (inC as θ)))) (r := .iff (inC as (capM as (capM as ψ χ) θ)) (inC as (capM as ψ (capM as χ θ)))) ⟨⟨n3, t1, l⟩, ⟨t1, l⟩, n3⟩ ⟨⟨n4, i, t2⟩, ⟨i, t2⟩, n4⟩ ⟨⟨n3, n4⟩, n4, n3⟩ left right fun v => ?_
  rw [pv_iff, pv_iff, pv_iff, pv_conj, pv_conj, pv_conj, pv_conj]
  exact fun h k => h.trans (and_assoc.trans k.symm)
end Props

/-! ## 8. At names: ∗22·441 and ·46, and ∗23·441 and ·46 -/

section Names
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {ψ χ : RF}
include cc pa
omit cc in
/-- ∗10·1: what is asserted for all x, at the name x. -/
theorem at_x {u : RF} (h : TY G (rpush a rnil) u) {x : Nat} (hx : G x = some a) (d : Pr G Ax (allN (A1 a) u)) : Pr G Ax (rat x u) := .mp d (.inst hx h pa)
include pb in
/-- ∗11·1. -/
theorem at_xy {u : RF} (h : TY G (rpush b (rpush a rnil)) u) {x y : Nat} (hx : G x = some a) (hy : G y = some b) (d : Pr G Ax (allN (A2 a b) u)) : Pr G Ax (rat2 x y u) := .mp d (at_two cc pa pb h hx hy)
section
variable (hψ : TY G (rpush a rnil) ψ) (hχ : TY G (rpush a rnil) χ) {x : Nat} (hx : G x = some a)
include hψ hχ hx
/-- **∗22·441** [∗10·1 . Imp]: α ⊂ β . x ∈ α .⊃. x ∈ β. No premiss. -/
theorem p22_441 : Pr G Ax (.imp (.conj (SubC (A1 a) ψ χ) (rat x (inC (A1 a) ψ))) (rat x (inC (A1 a) χ))) := by
  have i : TY G (rpush a rnil) (inC (A1 a) ψ) := in_typed (as := A1 a) (pa1 pa) hψ
  have j : TY G (rpush a rnil) (inC (A1 a) χ) := in_typed (as := A1 a) (pa1 pa) hχ
  have k : Pr G Ax (.imp (SubC (A1 a) ψ χ) (.imp (rat x (inC (A1 a) ψ)) (rat x (inC (A1 a) χ)))) := .inst hx (u := .imp (inC (A1 a) ψ) (inC (A1 a) χ)) ⟨i, j⟩ pa
  have o1 : OK G (SubC (A1 a) ψ χ) := ok_sub (as := A1 a) (pa1 pa) hψ hχ
  have o2 := qrat_ok hx i; have o3 := qrat_ok hx j
  exact line [k]
/-- **∗22·46** [∗22·441 . Perm]. -/
theorem p22_46 : Pr G Ax (.imp (.conj (rat x (inC (A1 a) ψ)) (SubC (A1 a) ψ χ)) (rat x (inC (A1 a) χ))) := by
  have o1 : OK G (SubC (A1 a) ψ χ) := ok_sub (as := A1 a) (pa1 pa) hψ hχ
  have o2 := qrat_ok hx (in_typed (as := A1 a) (pa1 pa) hψ); have o3 := qrat_ok hx (in_typed (as := A1 a) (pa1 pa) hχ)
  exact line [p22_441 (Ax := Ax) cc pa hψ hχ hx]
end
section
variable (hψ : TY G (rpush b (rpush a rnil)) ψ) (hχ : TY G (rpush b (rpush a rnil)) χ) {x y : Nat} (hx : G x = some a) (hy : G y = some b)
include hψ hχ hx hy pb
/-- ∗23·441. -/
theorem p23_441 : Pr G Ax (.imp (.conj (SubC (A2 a b) ψ χ) (rat2 x y (inC (A2 a b) ψ))) (rat2 x y (inC (A2 a b) χ))) := by
  have i : TY G (rpush b (rpush a rnil)) (inC (A2 a b) ψ) := in_typed (as := A2 a b) (pa2 pa pb) hψ
  have j : TY G (rpush b (rpush a rnil)) (inC (A2 a b) χ) := in_typed (as := A2 a b) (pa2 pa pb) hχ
  have k : Pr G Ax (.imp (SubC (A2 a b) ψ χ) (.imp (rat2 x y (inC (A2 a b) ψ)) (rat2 x y (inC (A2 a b) χ)))) := at_two cc pa pb (u := .imp (inC (A2 a b) ψ) (inC (A2 a b) χ)) ⟨i, j⟩ hx hy
  have o1 : OK G (SubC (A2 a b) ψ χ) := ok_sub (as := A2 a b) (pa2 pa pb) hψ hχ
  have o2 := ok_at2 i hx hy; have o3 := ok_at2 j hx hy
  exact line [k]
/-- ∗23·46. -/
theorem p23_46 : Pr G Ax (.imp (.conj (rat2 x y (inC (A2 a b) ψ)) (SubC (A2 a b) ψ χ)) (rat2 x y (inC (A2 a b) χ))) := by
  have o1 : OK G (SubC (A2 a b) ψ χ) := ok_sub (as := A2 a b) (pa2 pa pb) hψ hχ
  have o2 := ok_at2 (in_typed (as := A2 a b) (pa2 pa pb) hψ) hx hy; have o3 := ok_at2 (in_typed (as := A2 a b) (pa2 pa pb) hχ) hx hy
  exact line [p23_441 (Ax := Ax) cc pa pb hψ hχ hx hy]
end
end Names

/-! ## 9. All premisses at once -/

/-- **For ∗22 it is enough to have ∗12·1 for expressions.** -/
theorem env22_1 (hG : WFC G) (rich : Rich G) {a : RTy} (pa : Predicative a) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) :
    Three G (Hist G c .expressions ks) (A1 a) ∧ Leib G (Hist G c .expressions ks) (A1 a) ∧ (∀ ψ, TY G (rpush a rnil) ψ → RedAt G (Hist G c .expressions ks) (A1 a) ψ) ∧
      RedAt G (Hist G c .expressions ks) (A1 (cl (A1 a))) (isCls (A1 a)) :=
  have p := premisses_1 hG rich pa (c := c) k
  ⟨three_1 rich (hist_closed hG _ _ _) pa, p.2.2, p.1, red_expressions (as := A1 (cl (A1 a))) (pa1 (cl_pred (pa1 pa))) (isCls_typed (pa1 pa) rnil) k⟩
/-- For the ∗23 analogues, ∗12·1 and ∗12·11. -/
theorem env22_2 (hG : WFC G) (rich : Rich G) {a b : RTy} (pa : Predicative a) (pb : Predicative b) {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) (k2 : 2 ∈ ks) :
    Three G (Hist G c .expressions ks) (A2 a b) ∧ Leib G (Hist G c .expressions ks) (A2 a b) ∧ (∀ ψ, TY G (rpush b (rpush a rnil)) ψ → RedAt G (Hist G c .expressions ks) (A2 a b) ψ) ∧
      RedAt G (Hist G c .expressions ks) (A1 (cl (A2 a b))) (isCls (A2 a b)) :=
  have p := premisses_2 hG rich pa pb (c := c) k k2
  ⟨three_2 rich (hist_closed hG _ _ _) pa pb, p.2.2, p.1, red_expressions (as := A1 (cl (A2 a b))) (pa1 (cl_pred (pa2 pa pb))) (isCls_typed (pa2 pa pb) rnil) k⟩
end M3

#print axioms M3.star22_02
#print axioms M3.star22_03
#print axioms M3.star22_04
#print axioms M3.star22_01
#print axioms M3.star23_01
#print axioms M3.star22_05
#print axioms M3.star22_53
#print axioms M3.n10_271
#print axioms M3.n10_22
#print axioms M3.n10_3
#print axioms M3.n10_29
#print axioms M3.n10_31
#print axioms M3.n10_39
#print axioms M3.n10_413
#print axioms M3.n10_251
#print axioms M3.three_1
#print axioms M3.three_2
#print axioms M3.ty_cap
#print axioms M3.ty_cup
#print axioms M3.ty_neg
#print axioms M3.ok_sub
#print axioms M3.p22_1
#print axioms M3.c20_2
#print axioms M3.c20_43
#print axioms M3.c20_43'
#print axioms M3.p22_2
#print axioms M3.p22_3
#print axioms M3.p22_31
#print axioms M3.p22_33
#print axioms M3.p22_34
#print axioms M3.p22_35
#print axioms M3.p22_32
#print axioms M3.p22_351
#print axioms M3.p22_36
#print axioms M3.p22_37
#print axioms M3.p22_38
#print axioms M3.p22_39
#print axioms M3.p22_391
#print axioms M3.p22_392
#print axioms M3.p22_4
#print axioms M3.p22_4_lines
#print axioms M3.p22_41
#print axioms M3.p22_42
#print axioms M3.p22_43
#print axioms M3.p22_44
#print axioms M3.p22_45
#print axioms M3.p22_47
#print axioms M3.p22_48
#print axioms M3.p22_481
#print axioms M3.p22_49
#print axioms M3.two_lines
#print axioms M3.p22_5a
#print axioms M3.p22_5
#print axioms M3.p22_51
#print axioms M3.p22_52
#print axioms M3.at_x
#print axioms M3.at_xy
#print axioms M3.p22_441
#print axioms M3.p22_46
#print axioms M3.p23_441
#print axioms M3.p23_46
#print axioms M3.env22_1
#print axioms M3.env22_2
