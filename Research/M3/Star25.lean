import Research.M3.Star24
import Research.M3.HistoricalRoutes
import Research.M3.Star14PrintedTwo
import Research.M3.Star23Symbols
/-
CC-182 · ∗25, the universal relation, the null relation, and the existence of relations (pp. 241–243), in printed order.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

PM print no demonstration in ∗25: "Proofs will not be given, as they proceed precisely as in ∗24" (p. 241). `Star24` proves ∗24 for any list of
arguments, line by line. So the demonstration of ∗25·N here is that of ∗24·N, step for step, with the two arguments x, y in place of x. The lines
are the `have`s of `p24_N`. Three are not instances:

  ∗25·313   has R ∸ S = R, where ∗24·313 has α = α − β. The route is the same without the last turning
  ∗25·37    is about x, y, z, w, and is proved here in full, with ∗13·21, "the analogue, for two variables, of ∗13·191" (p. 180)
  ∗25·412   and ·37 are misprinted on p. 242. PM correct both in the "Additional errata to Volume I" of Vol. II (1912). They are proved as corrected;
            the printed forms are refuted in `Star25Premisses`

  `Rl G a b`   P, Q, R, S …: a significant function ψ(x,y), x of type a and y of type b, for the relation x̂ŷψ(x,y) it determines
  `∊R`         xRy, x and y bound              `R ⋐ S`, `R ≐ S`     R ⋐ S, R = S
  `R ∩ᶜ S`, `R ∪ᶜ S`, `−ᶜR`, `R −ᶜ S`          R ∩̇ S, R ⊍ S, ∸R, R ∸ S
  `𝐕`, `𝚲`, `∃!ᶜ R`                            V̇, Λ̇, ∃̇!R

They are the signs of `Star24Kit` at two arguments; `star25_ops` says that they are those of ∗23. `[RdC Ax R]` is ∗12·11 at the letter R, as PM's
route has it. The classes of the routes are in `handover/star25/ROUTE-CLASSES.csv`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-- A relation of terms of type a to terms of type b, by a function that determines it. -/
abbrev Rl (G : RCtx) (a b : RTy) : Type := Kls G (A2 a b)

/-! ## Definitions -/

/-- **∗25·01**: V̇ = x̂ŷ(x = x . y = y). -/
theorem star25_01 (a b : RTy) [PrA (A2 a b)] : (𝐕 : Rl G a b).f = .conj (identT a (bound 1) (bound 1)) (identT b (bound 0) (bound 0)) := rfl
/-- **∗25·02**: Λ̇ = ∸V̇. -/
theorem star25_02 [PrA (A2 a b)] : (𝚲 : Rl G a b) = −ᶜ𝐕 := rfl
/-- **∗25·03**: ∃̇!R .=. (∃x,y) . xRy. -/
theorem star25_03 (R : Rl G a b) : ∃!ᶜ R = .ex a (.ex b ∊R) := rfl
/-- The signs are those of ∗23·01 to ·05, and xRy is that of ∗21·02. -/
theorem star25_ops [PrA (A2 a b)] (R S : Rl G a b) :
    ∊R = inR a b R.f ∧ (R ⋐ S) = SubR a b R.f S.f ∧ (R ∩ᶜ S).f = capR a b R.f S.f ∧ (R ∪ᶜ S).f = cupR a b R.f S.f ∧ (−ᶜR).f = negR a b R.f ∧
    (R −ᶜ S).f = difR a b R.f S.f ∧ (R ≐ S) = EqR a b R.f S.f := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section Props
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (P Q R S : Rl G a b)

/-! ## ∗25·1 to ·36 (pp. 241–242) -/

/-- **∗25·1**: Λ̇ ≠ V̇. -/
theorem p25_1 : Pr G Ax (∼ᶠ((𝚲 : Rl G a b) ≐ 𝐕)) := p24_1
/-- **∗25·101**: V̇ = ∸Λ̇. -/
theorem p25_101 : Pr G Ax ((𝐕 : Rl G a b) ≐ −ᶜ𝚲) := p24_101
/-- **∗25·102**: (x,y) . φ(x,y) .≡. x̂ŷφ(x,y) = V̇. -/
theorem p25_102 [RdC Ax R] : Pr G Ax (.all a (.all b R.f) ≡ᶠ R ≐ 𝐕) := p24_102 R
/-- **∗25·103**: (x,y) . ∼φ(x,y) .≡. x̂ŷφ(x,y) = Λ̇. -/
theorem p25_103 [RdC Ax R] : Pr G Ax (.all a (.all b ∼ᶠR.f) ≡ᶠ R ≐ 𝚲) := p24_103 R
/-- **∗25·104**: (x,y) . xV̇y. -/
theorem p25_104 : Pr G Ax (.all a (.all b ∊(𝐕 : Rl G a b))) := p24_104 (as := A2 a b)
/-- **∗25·105**: (x,y) . ∼(xΛ̇y). -/
theorem p25_105 : Pr G Ax (.all a (.all b ∼ᶠ∊(𝚲 : Rl G a b))) := p24_105 (as := A2 a b)
/-- **∗25·11**: (R) . R ⋐ V̇. -/
theorem p25_11 : Pr G Ax (.all (cl (A2 a b)) (SubC (A2 a b) (cv (A2 a b)) (lN (A2 a b) (𝐕 : Rl G a b).f))) := p24_11
/-- **∗25·12**: (R) . Λ̇ ⋐ R. -/
theorem p25_12 : Pr G Ax (.all (cl (A2 a b)) (SubC (A2 a b) (lN (A2 a b) (𝚲 : Rl G a b).f) (cv (A2 a b)))) := p24_12
/-- **∗25·13**: R = Λ̇ .≡. R ⋐ Λ̇. -/
theorem p25_13 [RdC Ax R] : Pr G Ax (R ≐ 𝚲 ≡ᶠ R ⋐ 𝚲) := p24_13 R
/-- **∗25·14**: (x,y) . xRy .≡. R = V̇. -/
theorem p25_14 [RdC Ax R] : Pr G Ax (.all a (.all b ∊R) ≡ᶠ R ≐ 𝐕) := p24_14 R
/-- **∗25·141**: V̇ ⋐ R .≡. V̇ = R. -/
theorem p25_141 [RdC Ax R] : Pr G Ax (𝐕 ⋐ R ≡ᶠ 𝐕 ≐ R) := p24_141 R
/-- **∗25·15**: (x,y) . ∼(xRy) .≡. R = Λ̇. -/
theorem p25_15 [RdC Ax R] : Pr G Ax (.all a (.all b ∼ᶠ∊R) ≡ᶠ R ≐ 𝚲) := p24_15 R
/-- **∗25·17**: R = V̇ .≡. ∸R = Λ̇. -/
theorem p25_17 [RdC Ax R] : Pr G Ax (R ≐ 𝐕 ≡ᶠ −ᶜR ≐ 𝚲) := p24_17 R
/-- **∗25·21**: R ∩̇ ∸R = Λ̇. -/
theorem p25_21 : Pr G Ax (R ∩ᶜ −ᶜR ≐ 𝚲) := p24_21 R
/-- **∗25·22**: R ⊍ ∸R = V̇. -/
theorem p25_22 : Pr G Ax (R ∪ᶜ −ᶜR ≐ 𝐕) := p24_22 R
/-- **∗25·23**: R ∩̇ Λ̇ = Λ̇. -/
theorem p25_23 : Pr G Ax (R ∩ᶜ 𝚲 ≐ 𝚲) := p24_23 R
/-- **∗25·24**: R ⊍ Λ̇ = R. -/
theorem p25_24 [RdC Ax R] : Pr G Ax (R ∪ᶜ 𝚲 ≐ R) := p24_24 R
/-- **∗25·26**: R ∩̇ V̇ = R. -/
theorem p25_26 [RdC Ax R] : Pr G Ax (R ∩ᶜ 𝐕 ≐ R) := p24_26 R
/-- **∗25·27**: R ⊍ V̇ = V̇. -/
theorem p25_27 : Pr G Ax (R ∪ᶜ 𝐕 ≐ 𝐕) := p24_27 R
/-- **∗25·3**: R ⋐ S .≡. R ∸ S = Λ̇. -/
theorem p25_3 : Pr G Ax (R ⋐ S ≡ᶠ R −ᶜ S ≐ 𝚲) := p24_3 R S
/-- **∗25·31**: R ⋐ S .≡. ∸R ⊍ S = V̇. -/
theorem p25_31 : Pr G Ax (R ⋐ S ≡ᶠ −ᶜR ∪ᶜ S ≐ 𝐕) := p24_31 R S
/-- **∗25·311**: R ⋐ ∸S .≡. R ∩̇ S = Λ̇. -/
theorem p25_311 : Pr G Ax (R ⋐ −ᶜS ≡ᶠ R ∩ᶜ S ≐ 𝚲) := p24_311 R S
/-- **∗25·312**: ∸R ⋐ S .≡. R ⊍ S = V̇. -/
theorem p25_312 : Pr G Ax (−ᶜR ⋐ S ≡ᶠ R ∪ᶜ S ≐ 𝐕) := p24_312 R S
/-- **∗25·313**: R ∩̇ S = Λ̇ .≡. R ∸ S = R. -/
theorem p25_313 [RdC Ax R] : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ≡ᶠ R −ᶜ S ≐ R) := kl [p24_311 R S, k22_621 R (−ᶜS)] -- ∗25·311 . ∗23·621, as ∗24·313; no turning is needed
/-- **∗25·32**: R ⊍ S = Λ̇ .≡. R = Λ̇ . S = Λ̇. -/
theorem p25_32 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ∪ᶜ S ≐ 𝚲 ≡ᶠ R ≐ 𝚲 ⋏ S ≐ 𝚲) := p24_32 R S
/-- **∗25·33**: R = V̇ .⊃. R ⊍ S = V̇. -/
theorem p25_33 [RdC Ax R] : Pr G Ax (R ≐ 𝐕 ⊃ᶠ R ∪ᶜ S ≐ 𝐕) := p24_33 R S
/-- **∗25·34**: R = Λ̇ .⊃. R ∩̇ S = Λ̇. -/
theorem p25_34 [RdC Ax R] : Pr G Ax (R ≐ 𝚲 ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := p24_34 R S
/-- **∗25·35**: R = V̇ .⊃. R ∩̇ S = S. -/
theorem p25_35 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ≐ 𝐕 ⊃ᶠ R ∩ᶜ S ≐ S) := p24_35 R S
/-- **∗25·36**: R = Λ̇ .⊃. R ⊍ S = S. -/
theorem p25_36 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ≐ 𝚲 ⊃ᶠ R ∪ᶜ S ≐ S) := p24_36 R S
end Props

/-! ## ∗25·37 (p. 242) -/

section Pairs
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (R S : Rl G a b)
/-- ∗13·101 at "xSy", for x and for y: what ∗13·21 asks when φ(z,w) is ∼(xRy . zSw). -/
def Subs2 (Ax : RF → Prop) (S : Rl G a b) : Prop :=
  (∀ w, G w = some b → HSubs G Ax a (rat w ∊S)) ∧ ∀ z, G z = some a → HSubs G Ax b (rapply (under (openA (free z))) ∊S)
/-- ∗13·101 at "φ!(x,y)", for x and for y, φ a name. -/
def Subs2N (G : RCtx) (Ax : RF → Prop) (a b : RTy) : Prop :=
  ∀ g, G g = some (cl (A2 a b)) → (∀ w, G w = some b → HSubs G Ax a (.atom (app (app (free g) (bound 0)) (free w)))) ∧
    ∀ z, G z = some a → HSubs G Ax b (.atom (app (app (free g) (free z)) (bound 0)))
/-- "x = z . y = w", "z = x . w = y", with x, y, z, w the loose variables, in this order. -/
def eq4 (a b : RTy) : RF := .conj (identT a (bound 3) (bound 1)) (identT b (bound 2) (bound 0))
/-- "xRy", with the four loose variables. -/
def fst2 (R : Rl G a b) : RF := rshift (rshift ∊R)
/-- "zSw". -/
def snd2 (S : Rl G a b) : RF := lift2 (lift2 ∊S)
/-- "x ≠ z .∨. y ≠ w". -/
def ne4 (a b : RTy) : RF := .disj (.neg (identT a (bound 3) (bound 1))) (.neg (identT b (bound 2) (bound 0)))
theorem ty_fst2 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (fst2 R) := q_shift (q_shift (tyM R) a) b
theorem ty_snd2 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (snd2 S) := q_lift2 (q_lift2 (B := rnil) (tyM S) a) b
omit E in
theorem ty_eq4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (eq4 a b) :=
  ⟨q_ident P0.pa.1 (.idx rfl) (.idx rfl), q_ident P0.pa.2.1 (.idx rfl) (.idx rfl)⟩
omit P0 E in
theorem open_snd2 (x y : Nat) : rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (snd2 S)) = ∊S := by
  show rapply _ (rapply _ (lift2 (lift2 ∊S))) = _
  rw [lift2_under, open_lift2, open_lift2]
omit P0 E in
theorem open_fst2 (x y : Nat) : rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (fst2 R)) = rshift (rshift (rat2 x y ∊R)) := by
  show rapply _ (rapply _ (rshift (rshift ∊R))) = _
  rw [under_shift, under_shift, under_shift, under_shift]
/-- ∗13·101 at a constant, and at ∼(p . q) where p does not contain the variable. -/
theorem subs_not {c : RTy} (pc : Predicative c) (cc : Closed Predicative G Ax) {p q : RF} (op : OK G p) (tq : TY G (rpush c rnil) q) (sy : HSymm G Ax c) (h : HSubs G Ax c q) :
    HSubs G Ax c (∼ᶠ(rshift p ⋏ q)) := fun {x y} hx hy => by
  have o1 := qrat_ok hx tq; have o2 := qrat_ok hy tq
  have oi : OK G (ident' c x y) := q_ident pc (.var hx) (.var hy)
  have oi' : OK G (ident' c y x) := q_ident pc (.var hy) (.var hx)
  have m : Pr G Ax (.imp (ident' c y x) (.imp (rat y q) (rat x q))) := qtrace_predicative.mpr (h hy hx)
  refine qtrace_predicative.mp ?_
  show Pr G Ax (.imp (ident' c x y) (.imp (∼ᶠ(rat x (rshift p) ⋏ rat x q)) (∼ᶠ(rat y (rshift p) ⋏ rat y q))))
  rw [ratShift, ratShift]
  exact line [m, qtrace_predicative.mpr (sy hx hy)]
/-- **∗25·37**: R ∩̇ S = Λ̇ .≡:. xRy . zSw .⊃ₓ,ᵧ,𝓏,𝓌: x ≠ z .∨. y ≠ w. The page has "zRw"; corrected by PM. `sa`, `sb` are ∗13·16. -/
theorem p25_37 (hG : WFC G) (sa : HSymm G Ax a) (sb : HSymm G Ax b) (sS : Subs2 Ax S) :
    Pr G Ax (R ∩ᶜ S ≐ 𝚲 ≡ᶠ .all a (.all b (.all a (.all b (fst2 R ⋏ snd2 S ⊃ᶠ ne4 a b))))) := by
  have pa : Predicative a := P0.pa.1
  have pb : Predicative b := P0.pa.2.1
  have t1 := ty_fst2 R; have t2 := ty_snd2 S; have t3 := ty_eq4 (G := G) (a := a) (b := b)
  have t4 : TY G (rpush b (rpush a (rpush b (rpush a rnil)))) (ne4 a b) := t3
  have cc := E.cc
  have oL3 : OK G (.all a (.all b (.all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S)))))) := ⟨pa, pb, pa, pb, t3, t1, t2⟩
  have l1 : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ≡ᶠ allN (A2 a b) ∼ᶠ∊(R ∩ᶜ S)) := kl [p24_15 (R ∩ᶜ S)] -- ∗25·15
  have l2 : Pr G Ax (allN (A2 a b) ∼ᶠ∊(R ∩ᶜ S) ≡ᶠ allN (A2 a b) ∼ᶠ(∊R ⋏ ∊S)) := lnE (fc (fcap R S) f0) (by oks) (by oks) (by tauto5) -- ∗23·33
  have l3 : Pr G Ax (.all a (.all b ∼ᶠ(∊R ⋏ ∊S)) ≡ᶠ .all a (.all b (.all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S)))))) := -- ∗13·21; uncited: ∗13·16
    all_iff E.rich E.cc pa (u := .all b ∼ᶠ(∊R ⋏ ∊S)) (w := .all b (.all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S))))) ⟨pb, tyM R, tyM S⟩ ⟨pb, pa, pb, t3, t1, t2⟩ fun x hx =>
    all_iff E.rich E.cc pb (u := rapply (under (openA (free x))) (∼ᶠ(∊R ⋏ ∊S))) (w := rapply (under (openA (free x))) (.all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S)))))
      (q_at (p := ∼ᶠ(∊R ⋏ ∊S)) ⟨tyM R, tyM S⟩ hx) (q_at (p := .all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S)))) ⟨pa, pb, t3, t1, t2⟩ hx) fun y hy => by
      have oR : OK G (rat2 x y ∊R) := ok_at2 (tyM R) hx hy
      have oS : OK G (rat2 x y ∊S) := ok_at2 (tyM S) hx hy
      have tS := tyM S
      have e1 : rapply (under (openA (free x))) (rshift (rshift (rat2 x y ∊R))) = rshift (rat2 x y ∊R) := (under_shift _ _).trans (congrArg rshift (ratShift x _))
      -- φ(z,w): ∼(xRy . zSw)
      have tφ : TY G (rpush b (rpush a rnil)) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)) := ⟨q_shift (q_shift oR a) b, tS⟩
      have r1 : ∀ w, G w = some b → HSubs G Ax a (rat w (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))) := fun w hw => by
        show HSubs G Ax a (∼ᶠ(rat w (rshift (rshift (rat2 x y ∊R))) ⋏ rat w ∊S))
        rw [ratShift]
        exact subs_not pa E.cc oR (qtyped_apply (open_maps hw) tS) sa (sS.1 w hw)
      have r2 : HSubs G Ax b (rapply (under (openA (free x))) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))) := by
        show HSubs G Ax b (∼ᶠ(rapply (under (openA (free x))) (rshift (rshift (rat2 x y ∊R))) ⋏ rapply (under (openA (free x))) ∊S))
        rw [e1]
        exact subs_not pb E.cc oR (q_at tS hx) sb (sS.2 x hx)
      have i : HSubs G Ax a (step21 b y (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))) := (inner_steps E.rich E.cc pa pb tφ hy r1).1
      have c := qtrace_predicative.mpr (printed_21 (Ax := Ax) hG E.rich E.cc pa pb tφ hx hy sa sb i r2)
      have c : Pr G Ax (.iff (.all a (.all b (.imp (at2 a b x y) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))))) (∼ᶠ(rat2 x y (rshift (rshift (rat2 x y ∊R))) ⋏ rat2 x y ∊S))) := c
      have e0 : rat2 x y (rshift (rshift (rat2 x y ∊R))) = rat2 x y ∊R := by
        show rat y (rapply (under (openA (free x))) _) = _
        rw [e1, ratShift]
      rw [e0] at c
      have t5 : TY G (rpush b (rpush a rnil)) (at2 a b x y) := by typ2
      have t6 : TY G (rpush b (rpush a rnil)) (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) := by typ2
      have s : Pr G Ax (.iff (.all a (.all b (.imp (at2 a b x y) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)))))
          (.all a (.all b (.imp (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)))))) := -- ∗13·16
        all_iff E.rich E.cc pa ⟨pb, t5, tφ⟩ ⟨pb, t6, tφ⟩ fun z hz =>
        all_iff E.rich E.cc pb (u := rapply (under (openA (free z))) (.imp (at2 a b x y) _)) (w := rapply (under (openA (free z))) (.imp (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) _))
          (q_at (p := .imp _ _) ⟨t5, tφ⟩ hz) (q_at (p := .imp _ _) ⟨t6, tφ⟩ hz) fun w hw => by
          have oq := ok_at2 tφ hz hw
          show Pr G Ax (.iff (.imp (rat2 z w (at2 a b x y)) (rat2 z w _)) (.imp (.conj (rat2 z w (identT a (free x) (bound 1))) (rat2 z w (identT b (free y) (bound 0)))) (rat2 z w _)))
          rw [rat2_at2, show rat2 z w (identT a (free x) (bound 1)) = ident' a x z by (show rapply _ (rapply _ _) = _; rw [r_ident, r_ident]; rfl),
            show rat2 z w (identT b (free y) (bound 0)) = ident' b y w by (show rapply _ (rapply _ _) = _; rw [r_ident, r_ident]; rfl)]
          have o1 : OK G (ident' a z x) := q_ident pa (.var hz) (.var hx)
          have o2 : OK G (ident' a x z) := q_ident pa (.var hx) (.var hz)
          have o3 : OK G (ident' b w y) := q_ident pb (.var hw) (.var hy)
          have o4 : OK G (ident' b y w) := q_ident pb (.var hy) (.var hw)
          have c1 : Pr G Ax (.iff (ident' a z x) (ident' a x z)) := cite16 E.cc sa hz hx
          have c2 : Pr G Ax (.iff (ident' b w y) (ident' b y w)) := cite16 E.cc sb hw hy
          show Pr G Ax (.iff (.imp (.conj (ident' a z x) (ident' b w y)) _) (.imp (.conj (ident' a x z) (ident' b y w)) _))
          generalize rat2 z w (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)) = Q at oq ⊢
          exact line [c1, c2]
      show Pr G Ax (.iff (∼ᶠ(rat2 x y ∊R ⋏ rat2 x y ∊S)) (.all a (.all b (.imp
        (.conj (rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (identT a (bound 3) (bound 1))))
          (rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (identT b (bound 2) (bound 0)))))
        (∼ᶠ(rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (fst2 R)) ⋏ rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (snd2 S))))))))
      rw [open_fst2, open_snd2, r_ident, r_ident, r_ident, r_ident]
      have o5 : OK G (.all a (.all b (.imp (at2 a b x y) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))))) := ⟨pa, pb, t5, tφ⟩
      have o6 : OK G (.all a (.all b (.imp (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S))))) := ⟨pa, pb, t6, tφ⟩
      have k : Pr G Ax (.iff (∼ᶠ(rat2 x y ∊R ⋏ rat2 x y ∊S)) (.all a (.all b (.imp (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)))))) := by
        generalize RF.all a (.all b (.imp (at2 a b x y) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)))) = X at c s o5
        generalize RF.all a (.all b (.imp (.conj (identT a (free x) (bound 1)) (identT b (free y) (bound 0))) (∼ᶠ(rshift (rshift (rat2 x y ∊R)) ⋏ ∊S)))) = Y at s o6 ⊢
        exact line [c, s]
      exact k
  have l4 : Pr G Ax (.all a (.all b (.all a (.all b (eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S))))) ≡ᶠ .all a (.all b (.all a (.all b (fst2 R ⋏ snd2 S ⊃ᶠ ne4 a b))))) := -- Transp . ∗4·51; T3-07
    lines_iff (as := .cons a (.cons b (.cons a (.cons b .nil)))) E.rich E.cc ⟨pa, pb, pa, pb, trivial⟩ f0 (p := eq4 a b ⊃ᶠ ∼ᶠ(fst2 R ⋏ snd2 S)) (q := fst2 R ⋏ snd2 S ⊃ᶠ ne4 a b)
      ⟨t3, t1, t2⟩ ⟨⟨t1, t2⟩, t4⟩ (by unfold eq4 ne4; tauto5)
  have l2 : Pr G Ax (allN (A2 a b) ∼ᶠ∊(R ∩ᶜ S) ≡ᶠ .all a (.all b ∼ᶠ(∊R ⋏ ∊S))) := l2
  have oM : OK G (.all a (.all b ∼ᶠ(∊R ⋏ ∊S))) := ⟨pa, pb, tyM R, tyM S⟩
  have oR4 : OK G (.all a (.all b (.all a (.all b (fst2 R ⋏ snd2 S ⊃ᶠ ne4 a b))))) := ⟨pa, pb, pa, pb, ⟨t1, t2⟩, t4⟩
  exact kl [l1, l2, l3, l4]
end Pairs

section Props
variable [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (P Q R S : Rl G a b)

/-! ## ∗25·38 to ·62 (pp. 242–243) -/

/-- **∗25·38**: R ∩̇ S = Λ̇ .⊃: R ≠ S .∨. R = Λ̇ . S = Λ̇. -/
theorem p25_38 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ⊃ᶠ ∼ᶠ(R ≐ S) ⋎ (R ≐ 𝚲 ⋏ S ≐ 𝚲)) := p24_38 R S
/-- **∗25·39**: R ∩̇ S = Λ̇ .≡: xRy .⊃ₓ,ᵧ. ∼(xSy). -/
theorem p25_39 : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ≡ᶠ .all a (.all b (∊R ⊃ᶠ ∼ᶠ∊S))) := p24_39 R S
/-- **∗25·4**: P ∩̇ Q = Λ̇ .≡. (P ⊍ Q) ∸ P = Q .≡. (P ⊍ Q) ∸ Q = P. -/
theorem p25_4 [RdC Ax P] [RdC Ax Q] : Pr G Ax ((P ∩ᶜ Q ≐ 𝚲 ≡ᶠ (P ∪ᶜ Q) −ᶜ P ≐ Q) ⋏ ((P ∪ᶜ Q) −ᶜ P ≐ Q ≡ᶠ (P ∪ᶜ Q) −ᶜ Q ≐ P)) := p24_4 P Q
/-- **∗25·401**: Q ⋐ P .⊃. (Q ⊍ R) ∸ P = R ∸ P. -/
theorem p25_401 : Pr G Ax (Q ⋐ P ⊃ᶠ (Q ∪ᶜ R) −ᶜ P ≐ R −ᶜ P) := p24_401 P Q R
/-- **∗25·402**: P ∩̇ Q = Λ̇ . R ⋐ P . S ⋐ Q .⊃. R ∩̇ S = Λ̇. -/
theorem p25_402 : Pr G Ax (P ∩ᶜ Q ≐ 𝚲 ⋏ R ⋐ P ⋏ S ⋐ Q ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := p24_402 P Q R S
/-- **∗25·41**: R = (R ∩̇ S) ⊍ (R ∸ S). -/
theorem p25_41 [RdC Ax R] : Pr G Ax (R ≐ (R ∩ᶜ S) ∪ᶜ (R −ᶜ S)) := p24_41 R S
/-- **∗25·411**: S ⋐ R .⊃. R = S ⊍ (R ∸ S). -/
theorem p25_411 [RdC Ax R] [RdC Ax S] : Pr G Ax (S ⋐ R ⊃ᶠ R ≐ S ∪ᶜ (R −ᶜ S)) := p24_411 R S
/-- **∗25·412**: Q ⋐ P . S ⋐ Q .⊃. (P ∸ Q) ⊍ (Q ∸ S) = P ∸ S. The page has "R ⋐ Q"; corrected by PM. -/
theorem p25_412 [RdC Ax P] [RdC Ax Q] : Pr G Ax (Q ⋐ P ⋏ S ⋐ Q ⊃ᶠ (P −ᶜ Q) ∪ᶜ (Q −ᶜ S) ≐ P −ᶜ S) := p24_412 P Q S
/-- **∗25·42**: P ∩̇ Q ⋐ R . P ∸ Q ⋐ R .≡. P ⋐ R. -/
theorem p25_42 [RdC Ax P] : Pr G Ax (P ∩ᶜ Q ⋐ R ⋏ P −ᶜ Q ⋐ R ≡ᶠ P ⋐ R) := p24_42 P Q R
/-- **∗25·43**: P ∸ Q ⋐ R .≡. P ⋐ Q ⊍ R. -/
theorem p25_43 : Pr G Ax (P −ᶜ Q ⋐ R ≡ᶠ P ⋐ Q ∪ᶜ R) := p24_43 P Q R
/-- **∗25·431**: (P ⊍ R) ∩̇ (Q ⊍ ∸R) = (P ∩̇ Q) ⊍ (P ∸ R) ⊍ (Q ∩̇ R). -/
theorem p25_431 : Pr G Ax ((P ∪ᶜ R) ∩ᶜ (Q ∪ᶜ −ᶜR) ≐ ((P ∩ᶜ Q) ∪ᶜ (P −ᶜ R)) ∪ᶜ (Q ∩ᶜ R)) := p24_431 P Q R
/-- **∗25·432**: (P ∸ R) ⊍ (Q ∩̇ R) = (P ∩̇ Q) ⊍ (P ∸ R) ⊍ (Q ∩̇ R). -/
theorem p25_432 : Pr G Ax ((P −ᶜ R) ∪ᶜ (Q ∩ᶜ R) ≐ ((P ∩ᶜ Q) ∪ᶜ (P −ᶜ R)) ∪ᶜ (Q ∩ᶜ R)) := p24_432 P Q R
/-- **∗25·44**: (P ⊍ R) ∩̇ (Q ⊍ ∸R) = (P ∩̇ ∸R) ⊍ (Q ∩̇ R). -/
theorem p25_44 : Pr G Ax ((P ∪ᶜ R) ∩ᶜ (Q ∪ᶜ −ᶜR) ≐ (P ∩ᶜ −ᶜR) ∪ᶜ (Q ∩ᶜ R)) := p24_44 P Q R
/-- **∗25·45**: (P ∩̇ R) ⊍ (Q ∸ R) = Λ̇ .≡. Q ⋐ R . R ⋐ ∸P. -/
theorem p25_45 : Pr G Ax ((P ∩ᶜ R) ∪ᶜ (Q −ᶜ R) ≐ 𝚲 ≡ᶠ Q ⋐ R ⋏ R ⋐ −ᶜP) := p24_45 P Q R
/-- **∗25·46**: (P ∩̇ R) ⊍ (Q ∸ R) = Λ̇ .⊃. P ∩̇ Q = Λ̇. -/
theorem p25_46 [RdC Ax Q] : Pr G Ax ((P ∩ᶜ R) ∪ᶜ (Q −ᶜ R) ≐ 𝚲 ⊃ᶠ P ∩ᶜ Q ≐ 𝚲) := p24_46 P Q R
/-- **∗25·47**: P ∩̇ Q = Λ̇ . P ⊍ Q = R .≡. P ⋐ R . Q = R ∸ P. -/
theorem p25_47 [RdC Ax Q] [RdC Ax R] : Pr G Ax (P ∩ᶜ Q ≐ 𝚲 ⋏ P ∪ᶜ Q ≐ R ≡ᶠ P ⋐ R ⋏ Q ≐ R −ᶜ P) := p24_47 P Q R
/-- **∗25·48**: R ⋐ P . R' ⋐ P . S ⋐ Q . S' ⋐ Q . P ∩̇ Q = Λ̇ .⊃: R ⊍ S = R' ⊍ S' .≡. R = R' . S = S'. -/
theorem p25_48 (R' S' : Rl G a b) [RdC Ax R] [RdC Ax R'] [RdC Ax S] [RdC Ax S'] : Pr G Ax (R ⋐ P ⋏ R' ⋐ P ⋏ S ⋐ Q ⋏ S' ⋐ Q ⋏ P ∩ᶜ Q ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S ≐ R' ∪ᶜ S' ≡ᶠ R ≐ R' ⋏ S ≐ S')) := p24_48 P Q R R' S S'
/-- **∗25·481**: P ∩̇ Q = Λ̇ . P ∩̇ R = Λ̇ .⊃: P ⊍ Q = P ⊍ R .≡. Q = R. -/
theorem p25_481 [RdC Ax P] [RdC Ax Q] [RdC Ax R] : Pr G Ax (P ∩ᶜ Q ≐ 𝚲 ⋏ P ∩ᶜ R ≐ 𝚲 ⊃ᶠ (P ∪ᶜ Q ≐ P ∪ᶜ R ≡ᶠ Q ≐ R)) := p24_481 P Q R
/-- **∗25·482**: R ⋐ P . S ⋐ Q . P ∩̇ Q = Λ̇ .⊃: R ⊍ S = P ⊍ Q .≡. R = P . S = Q. -/
theorem p25_482 [RdC Ax P] [RdC Ax Q] [RdC Ax R] [RdC Ax S] : Pr G Ax (R ⋐ P ⋏ S ⋐ Q ⋏ P ∩ᶜ Q ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S ≐ P ∪ᶜ Q ≡ᶠ R ≐ P ⋏ S ≐ Q)) := p24_482 P Q R S
/-- **∗25·49**: P ∩̇ Q = Λ̇ .⊃: P ⋐ Q ⊍ R .≡. P ⋐ R. -/
theorem p25_49 [RdC Ax P] : Pr G Ax (P ∩ᶜ Q ≐ 𝚲 ⊃ᶠ (P ⋐ Q ∪ᶜ R ≡ᶠ P ⋐ R)) := p24_49 P Q R
/-- **∗25·491**: Q ∩̇ R = Λ̇ . P ⋐ Q ⊍ R .⊃. P ∸ Q = P ∩̇ R . P ∸ R = P ∩̇ Q . P = (P ∸ Q) ⊍ (P ∸ R). -/
theorem p25_491 [RdC Ax P] [RdC Ax Q] [RdC Ax R] : Pr G Ax (Q ∩ᶜ R ≐ 𝚲 ⋏ P ⋐ Q ∪ᶜ R ⊃ᶠ P −ᶜ Q ≐ P ∩ᶜ R ⋏ P −ᶜ R ≐ P ∩ᶜ Q ⋏ P ≐ (P −ᶜ Q) ∪ᶜ (P −ᶜ R)) := p24_491 P Q R
/-- **∗25·492**: Q ⋐ P . P ∸ Q = R .⊃. P ∸ R = Q. -/
theorem p25_492 [RdC Ax P] [RdC Ax Q] [RdC Ax R] : Pr G Ax (Q ⋐ P ⋏ P −ᶜ Q ≐ R ⊃ᶠ P −ᶜ R ≐ Q) := p24_492 P Q R
/-- **∗25·493**: Q ∩̇ R = Λ̇ .⊃. P = (P ∸ Q) ⊍ (P ∸ R). -/
theorem p25_493 [RdC Ax P] : Pr G Ax (Q ∩ᶜ R ≐ 𝚲 ⊃ᶠ P ≐ (P −ᶜ Q) ∪ᶜ (P −ᶜ R)) := p24_493 P Q R
/-- **∗25·494**: R ⋐ P . S ⋐ Q . P ∩̇ Q = Λ̇ .⊃. (R ⊍ S) ∸ P = S . (R ⊍ S) ∸ Q = R. -/
theorem p25_494 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ⋐ P ⋏ S ⋐ Q ⋏ P ∩ᶜ Q ≐ 𝚲 ⊃ᶠ (R ∪ᶜ S) −ᶜ P ≐ S ⋏ (R ∪ᶜ S) −ᶜ Q ≐ R) := p24_494 P Q R S
/-- **∗25·495**: P ∩̇ R = Λ̇ .⊃. (P ⊍ R) ∸ (Q ⊍ R) = P ∸ Q. -/
theorem p25_495 [RdC Ax P] : Pr G Ax (P ∩ᶜ R ≐ 𝚲 ⊃ᶠ (P ∪ᶜ R) −ᶜ (Q ∪ᶜ R) ≐ P −ᶜ Q) := p24_495 P Q R
omit E in
/-- **∗25·5**: ∃̇!R .≡. (∃x,y) . xRy. -/
theorem p25_5 : Pr G Ax (∃!ᶜ R ≡ᶠ .ex a (.ex b ∊R)) := p24_5 R
/-- **∗25·51**: ∼∃̇!R .≡. R = Λ̇. -/
theorem p25_51 [RdC Ax R] : Pr G Ax (∼ᶠ∃!ᶜ R ≡ᶠ R ≐ 𝚲) := p24_51 R
/-- **∗25·52**: ∃̇!V̇. -/
theorem p25_52 : Pr G Ax (∃!ᶜ (𝐕 : Rl G a b)) := p24_52
/-- **∗25·53**: ∼∃̇!Λ̇. -/
theorem p25_53 : Pr G Ax (∼ᶠ∃!ᶜ (𝚲 : Rl G a b)) := p24_53
/-- **∗25·54**: ∃̇!R .≡. R ≠ Λ̇. -/
theorem p25_54 [RdC Ax R] : Pr G Ax (∃!ᶜ R ≡ᶠ ∼ᶠ(R ≐ 𝚲)) := p24_54 R
/-- **∗25·55**: ∼(R ⋐ S) .≡. ∃̇!R ∸ S. -/
theorem p25_55 : Pr G Ax (∼ᶠ(R ⋐ S) ≡ᶠ ∃!ᶜ (R −ᶜ S)) := p24_55 R S
/-- **∗25·56**: ∃̇!(R ⊍ S) .≡: ∃̇!R .∨. ∃̇!S. -/
theorem p25_56 : Pr G Ax (∃!ᶜ (R ∪ᶜ S) ≡ᶠ ∃!ᶜ R ⋎ ∃!ᶜ S) := p24_56 R S
/-- **∗25·561**: ∃̇!(R ∩̇ S) .⊃. ∃̇!R . ∃̇!S. -/
theorem p25_561 : Pr G Ax (∃!ᶜ (R ∩ᶜ S) ⊃ᶠ ∃!ᶜ R ⋏ ∃!ᶜ S) := p24_561 R S
/-- **∗25·57**: R ∩̇ S = Λ̇ .⊃: ∃̇!R .⊃. R ≠ S. -/
theorem p25_57 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ∩ᶜ S ≐ 𝚲 ⊃ᶠ (∃!ᶜ R ⊃ᶠ ∼ᶠ(R ≐ S))) := p24_57 R S
/-- **∗25·571**: ∃̇!R . R = S .⊃. ∃̇!(R ∩̇ S). -/
theorem p25_571 [RdC Ax R] [RdC Ax S] : Pr G Ax (∃!ᶜ R ⋏ R ≐ S ⊃ᶠ ∃!ᶜ (R ∩ᶜ S)) := p24_571 R S
/-- **∗25·58**: R ⋐ S .⊃: ∃̇!R .⊃. ∃̇!S. -/
theorem p25_58 : Pr G Ax (R ⋐ S ⊃ᶠ (∃!ᶜ R ⊃ᶠ ∃!ᶜ S)) := p24_58 R S
/-- **∗25·6**: R ⋐ S .⊃: R ≠ S .≡. ∃̇!S ∸ R. -/
theorem p25_6 [RdC Ax R] [RdC Ax S] : Pr G Ax (R ⋐ S ⊃ᶠ (∼ᶠ(R ≐ S) ≡ᶠ ∃!ᶜ (S −ᶜ R))) := p24_6 R S
/-- **∗25·61**: ∼∃̇!S .⊃. R ⊍ S = R. -/
theorem p25_61 [RdC Ax R] [RdC Ax S] : Pr G Ax (∼ᶠ∃!ᶜ S ⊃ᶠ R ∪ᶜ S ≐ R) := p24_61 R S
/-- **∗25·62**: ∼∃̇!S .⊃. R ∩̇ S = Λ̇. -/
theorem p25_62 [RdC Ax S] : Pr G Ax (∼ᶠ∃!ᶜ S ⊃ᶠ R ∩ᶜ S ≐ 𝚲) := p24_62 R S
end Props

/-! ## ∗25·63 (p. 243), for a class of relations -/

/-- **∗25·63**: Λ̇ ∼∈ κ .≡: R ∈ κ .⊃_R. ∃̇!R. -/
theorem p25_63 [P0 : PrA (A2 a b)] [E : Cal G Ax (A2 a b)] (κ : Kls G (A1 (cl (A2 a b)))) :
    Pr G Ax (∼ᶠ((𝚲 : Rl G a b).inK κ) ≡ᶠ .all (cl (A2 a b)) (inKV κ ⊃ᶠ exV (A2 a b))) := p24_63 κ
end M3

#print axioms M3.star25_01
#print axioms M3.star25_02
#print axioms M3.star25_03
#print axioms M3.star25_ops
#print axioms M3.p25_1
#print axioms M3.p25_101
#print axioms M3.p25_102
#print axioms M3.p25_103
#print axioms M3.p25_104
#print axioms M3.p25_105
#print axioms M3.p25_11
#print axioms M3.p25_12
#print axioms M3.p25_13
#print axioms M3.p25_14
#print axioms M3.p25_141
#print axioms M3.p25_15
#print axioms M3.p25_17
#print axioms M3.p25_21
#print axioms M3.p25_22
#print axioms M3.p25_23
#print axioms M3.p25_24
#print axioms M3.p25_26
#print axioms M3.p25_27
#print axioms M3.p25_3
#print axioms M3.p25_31
#print axioms M3.p25_311
#print axioms M3.p25_312
#print axioms M3.p25_313
#print axioms M3.p25_32
#print axioms M3.p25_33
#print axioms M3.p25_34
#print axioms M3.p25_35
#print axioms M3.p25_36
#print axioms M3.ty_fst2
#print axioms M3.ty_snd2
#print axioms M3.ty_eq4
#print axioms M3.open_snd2
#print axioms M3.open_fst2
#print axioms M3.subs_not
#print axioms M3.p25_37
#print axioms M3.p25_38
#print axioms M3.p25_39
#print axioms M3.p25_4
#print axioms M3.p25_401
#print axioms M3.p25_402
#print axioms M3.p25_41
#print axioms M3.p25_411
#print axioms M3.p25_412
#print axioms M3.p25_42
#print axioms M3.p25_43
#print axioms M3.p25_431
#print axioms M3.p25_432
#print axioms M3.p25_44
#print axioms M3.p25_45
#print axioms M3.p25_46
#print axioms M3.p25_47
#print axioms M3.p25_48
#print axioms M3.p25_481
#print axioms M3.p25_482
#print axioms M3.p25_49
#print axioms M3.p25_491
#print axioms M3.p25_492
#print axioms M3.p25_493
#print axioms M3.p25_494
#print axioms M3.p25_495
#print axioms M3.p25_5
#print axioms M3.p25_51
#print axioms M3.p25_52
#print axioms M3.p25_53
#print axioms M3.p25_54
#print axioms M3.p25_55
#print axioms M3.p25_56
#print axioms M3.p25_561
#print axioms M3.p25_57
#print axioms M3.p25_571
#print axioms M3.p25_58
#print axioms M3.p25_6
#print axioms M3.p25_61
#print axioms M3.p25_62
#print axioms M3.p25_63
