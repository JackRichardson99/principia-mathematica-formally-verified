import Research.M3.Star22Rest
import Research.M3.Star22Premisses
/-
CC-160, CC-163, CC-164 · ∗23, the calculus of relations: the definitions ∗23·01 to ·05, ·53 and ·71,
and the 72 propositions, in printed order.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

PM print no demonstration in ∗23: "Proofs will be omitted in the present number, as they are
precisely analogous to those of analogous propositions in ∗22" (p. 226). `Star22` and `Star22Rest`
prove ∗22 for any list of arguments. So the demonstration of ∗23·N here is that of ∗22·N, word for
word, with two arguments in place of one, ∗21·3 in place of ∗20·3, and so ∗12·11 in place of ∗12·1.

A relation is no object. R, S, T stand for x̂ŷψ(x,y), x̂ŷχ(x,y), x̂ŷθ(x,y) with any significant ψ, χ, θ,
or for x̂ŷφ!(x,y) where they are apparent variables (p. 226). In ψ, "x" is bound 1, of type a, and "y" is
bound 0, of type b.

  xRy      `inR a b ψ`      ∗21·02, the relation having the smallest scope
  R ⋐ S    `SubR a b ψ χ`   xRy .⊃. xSy, for all x and y
  R ∩̇ S    `capR a b ψ χ`   xRy . xSy
  R ⊍ S    `cupR a b ψ χ`   xRy .∨. xSy
  ∸R       `negR a b ψ`     ∼(xRy)
  R ∸ S    `difR a b ψ χ`   R ∩̇ ∸S
  R = S    `EqR a b ψ χ`    ∗21·01 twice over ∗13·01

A real variable is bound: "⊢ . xRy" is stated "⊢ . (x,y) . xRy" (∗11·11, ∗11·1); `at_xy` gives the names back.
∗12·11 is a premiss at each function at which it is used (`RedAt`), and ∗13·101 for relations is the
premiss `Leib`. `star23` supplies them all.

Two statements differ from their analogues in ∗22, on the page: ∗23·45 has ⊃ for ≡, and ∗23·81 has
"∸R ⋐ ∸S" for "∸S ⋐ ∸R". The first is proved as printed. The second is false as printed, and is
proved in the form of ∗22·81.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. The definitions -/

/-- "xRy", R being x̂ŷψ(x,y): ∗21·02. -/
abbrev inR (a b : RTy) (ψ : RF) : RF := inC (A2 a b) ψ
/-- ∗23·01. -/
abbrev SubR (a b : RTy) (ψ χ : RF) : RF := SubC (A2 a b) ψ χ
/-- ∗23·02. -/
abbrev capR (a b : RTy) (ψ χ : RF) : RF := capM (A2 a b) ψ χ
/-- ∗23·03. -/
abbrev cupR (a b : RTy) (ψ χ : RF) : RF := cupM (A2 a b) ψ χ
/-- ∗23·04. -/
abbrev negR (a b : RTy) (ψ : RF) : RF := negM (A2 a b) ψ
/-- ∗23·05. -/
abbrev difR (a b : RTy) (ψ χ : RF) : RF := difM (A2 a b) ψ χ
/-- R = S. -/
abbrev EqR (a b : RTy) (ψ χ : RF) : RF := Eq0 (A2 a b) ψ χ
/-- φ(x,y) .≡ₓ,ᵧ. ψ(x,y). -/
abbrev CoexR (a b : RTy) (ψ χ : RF) : RF := Coex (A2 a b) ψ χ
/-- "xRy" before the relation is eliminated. -/
abbrev memR (a b : RTy) (ψ : RF) : CF := memC (A2 a b) ψ
/-- f{x̂ŷψ(x,y)} after ∗21·01, written out: (∃φ) : φ!(x,y) .≡ₓ,ᵧ. ψ(x,y) : f{φ!(x̂,ŷ)}. -/
abbrev ClR (a b : RTy) (ψ f : RF) : RF :=
  .ex (cl (A2 a b)) (.conj (.all a (.all b (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0))) (lift2 ψ)))) f)

/-- **∗23·01**, written out, the right-hand side freed of relations by ∗21·01·02. -/
theorem star23_01_read (a b : RTy) (ψ χ : RF) : SubR a b ψ χ = cel (.all a (.all b (.imp (memR a b ψ) (memR a b χ)))) := rfl
/-- **∗23·02**: f{R ∩̇ S} is f{x̂ŷ(xRy . xSy)}. -/
theorem star23_02 (a b : RTy) (ψ χ f : RF) : cel (.cls (A2 a b) (.conj (memR a b ψ) (memR a b χ)) (.base f)) = ClR a b (capR a b ψ χ) f :=
  star22_02 (A2 a b) ψ χ f
/-- **∗23·03**: f{R ⊍ S} is f{x̂ŷ(xRy .∨. xSy)}. -/
theorem star23_03 (a b : RTy) (ψ χ f : RF) : cel (.cls (A2 a b) (.disj (memR a b ψ) (memR a b χ)) (.base f)) = ClR a b (cupR a b ψ χ) f :=
  star22_03 (A2 a b) ψ χ f
/-- **∗23·04**: f{∸R} is f{x̂ŷ ∼(xRy)}. -/
theorem star23_04 (a b : RTy) (ψ f : RF) : cel (.cls (A2 a b) (.neg (memR a b ψ)) (.base f)) = ClR a b (negR a b ψ) f :=
  star22_04 (A2 a b) ψ f
/-- **∗23·05**: R ∸ S is R ∩̇ ∸S. -/
theorem star23_05 (a b : RTy) (ψ χ : RF) : difR a b ψ χ = capR a b ψ (negR a b χ) := rfl
/-- **∗23·53**: R ∩̇ S ∩̇ T is (R ∩̇ S) ∩̇ T. -/
abbrev cap3R (a b : RTy) (ψ χ θ : RF) : RF := cap3 (A2 a b) ψ χ θ
theorem star23_53 (a b : RTy) (ψ χ θ : RF) : cap3R a b ψ χ θ = capR a b (capR a b ψ χ) θ := rfl
/-- **∗23·71**: R ⊍ S ⊍ T is (R ⊍ S) ⊍ T. -/
abbrev cup3R (a b : RTy) (ψ χ θ : RF) : RF := cup3 (A2 a b) ψ χ θ
theorem star23_71 (a b : RTy) (ψ χ θ : RF) : cup3R a b ψ χ θ = cupR a b (cupR a b ψ χ) θ := rfl

/-! ## 2. The order of the arguments -/

/-- **∗21·02** in primitive terms. In "xRy", R is x̂ŷψ(x,y), and the first argument φ! is given is x. -/
theorem star23_xRy (a b : RTy) (ψ : RF) : inR a b ψ =
    .ex (cl (A2 a b)) (.conj (.all a (.all b (.iff (.atom (app (app (bound 2) (bound 1)) (bound 0))) (lift2 (lift2 (lift2 ψ)))))) (.atom (app (app (bound 0) (bound 2)) (bound 1)))) := rfl
/-- R with its arguments the other way about: ŷx̂ψ(x,y), a relation of the types b and a. ∗31 will have
    this as the converse of R; it is used here in the tests only. -/
abbrev turn (ψ : RF) : RF := exch ψ

section Props
variable {a b : RTy} (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) (mm : Leib G Ax (A2 a b)) {ψ χ θ η f : RF}
  (hψ : TY G (rpush b (rpush a rnil)) ψ) (hχ : TY G (rpush b (rpush a rnil)) χ) (hθ : TY G (rpush b (rpush a rnil)) θ) (hη : TY G (rpush b (rpush a rnil)) η)
  (hf : TY G (rpush (cl (A2 a b)) rnil) f) {x y : Nat} (hx : G x = some a) (hy : G y = some b)

/-! ## 3. ∗23·1 to ·38 -/
include pa pb hψ hχ in
/-- **∗23·1**: ⊢:. R ⋐ S .≡: xRy .⊃ₓ,ᵧ . xSy. -/
theorem p23_1 : Pr G Ax (.iff (SubR a b ψ χ) (allN (A2 a b) (.imp (inR a b ψ) (inR a b χ)))) :=
  p22_1 (pa2 pa pb) hψ hχ
include rich cc pa pb mm hψ hχ in
/-- **∗23·2**: ⊢. R ∩̇ S = x̂ŷ(xRy . xSy). -/
theorem p23_2 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (EqR a b (capR a b ψ χ) (.conj (inR a b ψ) (inR a b χ))) :=
  p22_2 rich cc (pa2 pa pb) mm hψ hχ r1
include rich cc pa pb mm hψ hχ in
/-- **∗23·3**: ⊢. R ⊍ S = x̂ŷ(xRy .∨. xSy). -/
theorem p23_3 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (EqR a b (cupR a b ψ χ) (.disj (inR a b ψ) (inR a b χ))) :=
  p22_3 rich cc (pa2 pa pb) mm hψ hχ r1
include rich cc pa pb mm hψ in
/-- **∗23·31**: ⊢. ∸R = x̂ŷ{∼(xRy)}. -/
theorem p23_31 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) : Pr G Ax (EqR a b (negR a b ψ) (.neg (inR a b ψ))) :=
  p22_31 rich cc (pa2 pa pb) mm hψ r1
include rich cc pa pb hψ hχ in
/-- **∗23·32**: ⊢. R ∸ S = x̂ŷ{xRy . ∼(xSy)}. -/
theorem p23_32 (r1 : RedAt G Ax (A2 a b) (negR a b χ)) (r2 : RedAt G Ax (A2 a b) (difR a b ψ χ)) : Pr G Ax (EqR a b (difR a b ψ χ) (.conj (inR a b ψ) (.neg (inR a b χ)))) :=
  p22_32 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1 r2
include pa pb rich cc hψ hχ in
/-- **∗23·33**: ⊢: x(R ∩̇ S)y .≡. xRy . xSy. -/
theorem p23_33 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (CoexR a b (inR a b (capR a b ψ χ)) (.conj (inR a b ψ) (inR a b χ))) :=
  p22_33 (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1
include pa pb rich cc hψ hχ in
/-- **∗23·34**: ⊢:. x(R ⊍ S)y .≡: xRy .∨. xSy. -/
theorem p23_34 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (CoexR a b (inR a b (cupR a b ψ χ)) (.disj (inR a b ψ) (inR a b χ))) :=
  p22_34 (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1
include pa pb rich cc hψ in
/-- **∗23·35**: ⊢: x ∸R y .≡. ∼(xRy). -/
theorem p23_35 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) : Pr G Ax (CoexR a b (inR a b (negR a b ψ)) (.neg (inR a b ψ))) :=
  p22_35 (pa2 pa pb) (three_2 rich cc pa pb) hψ r1
include rich cc pa pb mm hψ in
/-- The lines of ∗22·351, for relations. -/
theorem p23_351_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) : Lines351 G Ax (A2 a b) ψ :=
  p22_351 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ r1 r2
include rich cc pa pb mm hψ in
/-- **∗23·351**: ⊢. ∸R ≠ R. -/
theorem p23_351 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) : Pr G Ax (.neg (EqR a b (negR a b ψ) ψ)) :=
  qtrace_predicative.mpr (p23_351_lines rich cc pa pb mm hψ r1 r2).prop
include rich cc pa pb hψ hχ in
/-- **∗23·36**: ⊢. R ∩̇ S ∈ Rel. -/
theorem p23_36 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A1 (cl (A2 a b))) (isCls (A2 a b))) : Pr G Ax (cel (memUp (A2 a b) (capR a b ψ χ) (isCls (A2 a b)))) :=
  p22_36 rich cc (pa2 pa pb) hψ hχ r1 r2
include rich cc pa pb hψ hχ in
/-- **∗23·37**: ⊢. R ⊍ S ∈ Rel. -/
theorem p23_37 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A1 (cl (A2 a b))) (isCls (A2 a b))) : Pr G Ax (cel (memUp (A2 a b) (cupR a b ψ χ) (isCls (A2 a b)))) :=
  p22_37 rich cc (pa2 pa pb) hψ hχ r1 r2
include rich cc pa pb hψ in
/-- **∗23·38**: ⊢. ∸R ∈ Rel. -/
theorem p23_38 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) (r2 : RedAt G Ax (A1 (cl (A2 a b))) (isCls (A2 a b))) : Pr G Ax (cel (memUp (A2 a b) (negR a b ψ) (isCls (A2 a b)))) :=
  p22_38 rich cc (pa2 pa pb) hψ r1 r2
/-! ## 4. ∗23·39 to ·49 -/
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·39, for relations. -/
theorem p23_39_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Lines39 G Ax (A2 a b) (capR a b ψ χ) (.conj (inR a b ψ) (inR a b χ)) (.conj ψ χ) :=
  p22_39 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3
include rich cc pa pb mm hψ hχ in
/-- **∗23·39**: ⊢. x̂ŷφ(x,y) ∩̇ x̂ŷψ(x,y) = x̂ŷ{φ(x,y) . ψ(x,y)}. -/
theorem p23_39 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (EqR a b (capR a b ψ χ) (.conj ψ χ)) :=
  qtrace_predicative.mpr (p23_39_lines rich cc pa pb mm hψ hχ r1 r2 r3).prop
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·391, for relations. -/
theorem p23_391_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Lines39 G Ax (A2 a b) (cupR a b ψ χ) (.disj (inR a b ψ) (inR a b χ)) (.disj ψ χ) :=
  p22_391 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3
include rich cc pa pb mm hψ hχ in
/-- **∗23·391**: ⊢. x̂ŷφ(x,y) ⊍ x̂ŷψ(x,y) = x̂ŷ{φ(x,y) .∨. ψ(x,y)}. -/
theorem p23_391 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (EqR a b (cupR a b ψ χ) (.disj ψ χ)) :=
  qtrace_predicative.mpr (p23_391_lines rich cc pa pb mm hψ hχ r1 r2 r3).prop
include rich cc pa pb mm hψ in
/-- The lines of ∗22·392, for relations. -/
theorem p23_392_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) : Lines39 G Ax (A2 a b) (negR a b ψ) (.neg (inR a b ψ)) (.neg ψ) :=
  p22_392 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ r1 r2
include rich cc pa pb mm hψ in
/-- **∗23·392**: ⊢. ∸x̂ŷφ(x,y) = x̂ŷ{∼φ(x,y)}. -/
theorem p23_392 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) : Pr G Ax (EqR a b (negR a b ψ) (.neg ψ)) :=
  qtrace_predicative.mpr (p23_392_lines rich cc pa pb mm hψ r1 r2).prop
include rich cc pa pb hψ hχ in
/-- **∗23·4**: ⊢:. R ⋐ S . S ⋐ R .≡: xRy .≡ₓ,ᵧ . xSy. -/
theorem p23_4 : Pr G Ax (.iff (.conj (SubR a b ψ χ) (SubR a b χ ψ)) (CoexR a b (inR a b ψ) (inR a b χ))) :=
  p22_4 rich cc (pa2 pa pb) hψ hχ
include rich cc pa pb hψ hχ in
/-- The lines of ∗22·4, for relations. -/
theorem p23_4_lines : Lines4 G Ax (A2 a b) ψ χ :=
  p22_4_lines rich cc (pa2 pa pb) hψ hχ
include rich cc pa pb mm hψ hχ in
/-- **∗23·41**: ⊢: R ⋐ S . S ⋐ R .≡. R = S. -/
theorem p23_41 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) : Pr G Ax (.iff (.conj (SubR a b ψ χ) (SubR a b χ ψ)) (EqR a b ψ χ)) :=
  p22_41 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2
include rich pa pb hψ in
/-- **∗23·42**: ⊢. R ⋐ R. -/
theorem p23_42 : Pr G Ax (SubR a b ψ ψ) :=
  p22_42 rich (pa2 pa pb) hψ
include rich cc pa pb hψ hχ in
/-- **∗23·43**: ⊢. R ∩̇ S ⋐ R. -/
theorem p23_43 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (SubR a b (capR a b ψ χ) ψ) :=
  p22_43 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1
include rich cc pa pb hψ hχ hθ in
/-- **∗23·44**: ⊢: R ⋐ S . S ⋐ T .⊃. R ⋐ T. -/
theorem p23_44 : Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b χ θ)) (SubR a b ψ θ)) :=
  p22_44 rich cc (pa2 pa pb) hψ hχ hθ
/-- **∗23·441**: ⊢: R ⋐ S . xRy .⊃. xSy. Proved in `Star22` (`p23_441`), at names x and y. -/
example := @p23_441
include rich cc pa pb hψ hχ hθ in
/-- The lines of ∗22·45 for relations, with its ≡, which ∗23·45 does not print. -/
theorem p23_45_lines (r1 : RedAt G Ax (A2 a b) (capR a b χ θ)) : Lines45 G Ax (A2 a b) ψ χ θ :=
  p22_45 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1
include rich cc pa pb hψ hχ hθ in
/-- **∗23·45**: ⊢: R ⋐ S . R ⋐ T .⊃. R ⋐ S ∩̇ T. The page has ⊃, where ∗22·45 has ≡. This is the page's statement; the converse is in
    `p23_45_lines`. -/
theorem p23_45 (r1 : RedAt G Ax (A2 a b) (capR a b χ θ)) : Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (capR a b χ θ))) := by
  have o1 := ok_sub (G := G) (pa2 pa pb) hψ hχ; have o2 := ok_sub (G := G) (pa2 pa pb) hψ hθ; have o3 := ok_sub (G := G) (pa2 pa pb) hψ (ty_cap (pa2 pa pb) hχ hθ)
  exact line [qtrace_predicative.mpr (p23_45_lines rich cc pa pb hψ hχ hθ r1).prop]
/-- **∗23·46**: ⊢: xRy . R ⋐ S .⊃. xSy. Proved in `Star22` (`p23_46`), at names x and y. -/
example := @p23_46
include rich cc pa pb hψ hχ hθ in
/-- **∗23·47**: ⊢: R ⋐ T .⊃. R ∩̇ S ⋐ T. -/
theorem p23_47 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (.imp (SubR a b ψ θ) (SubR a b (capR a b ψ χ) θ)) :=
  p22_47 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1
include rich cc pa pb hψ hχ hθ in
/-- **∗23·48**: ⊢: R ⋐ S .⊃. R ∩̇ T ⋐ S ∩̇ T. -/
theorem p23_48 (r1 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ θ)) : Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (capR a b ψ θ) (capR a b χ θ))) :=
  p22_48 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- The lines of ∗22·481, for relations. -/
theorem p23_481_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r4 : RedAt G Ax (A2 a b) (capR a b χ θ)) : Lines481 G Ax (A2 a b) ψ χ θ :=
  p22_481 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·481**: ⊢: R = S .⊃. R ∩̇ T = S ∩̇ T. -/
theorem p23_481 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r4 : RedAt G Ax (A2 a b) (capR a b χ θ)) : Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (capR a b ψ θ) (capR a b χ θ))) :=
  qtrace_predicative.mpr (p23_481_lines rich cc pa pb mm hψ hχ hθ r1 r2 r3 r4).prop
include rich cc pa pb hψ hχ hθ hη in
/-- **∗23·49**: ⊢: P ⋐ Q . R ⋐ S .⊃. P ∩̇ R ⋐ Q ∩̇ S. -/
theorem p23_49 (r1 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ η)) : Pr G Ax (.imp (.conj (SubR a b ψ χ) (SubR a b θ η)) (SubR a b (capR a b ψ θ) (capR a b χ η))) :=
  p22_49 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ hη r1 r2
/-! ## 5. ∗23·5 to ·59 -/
include rich cc pa pb hψ in
/-- ∗22·5, line (1), for relations. -/
theorem p23_5a (r1 : RedAt G Ax (A2 a b) (capR a b ψ ψ)) : Pr G Ax (CoexR a b (inR a b (capR a b ψ ψ)) (inR a b ψ)) :=
  p22_5a rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ r1
include rich cc pa pb mm hψ in
/-- **∗23·5**: ⊢. R ∩̇ R = R. -/
theorem p23_5 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (capR a b ψ ψ)) : Pr G Ax (EqR a b (capR a b ψ ψ) ψ) :=
  p22_5 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·51**: ⊢. R ∩̇ S = S ∩̇ R. -/
theorem p23_51 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ ψ)) : Pr G Ax (EqR a b (capR a b ψ χ) (capR a b χ ψ)) :=
  p22_51 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·52**: ⊢. (R ∩̇ S) ∩̇ T = R ∩̇ (S ∩̇ T). -/
theorem p23_52 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ θ)) (r3 : RedAt G Ax (A2 a b) (capR a b (capR a b ψ χ) θ)) (r4 : RedAt G Ax (A2 a b) (capR a b ψ (capR a b χ θ))) : Pr G Ax (EqR a b (capR a b (capR a b ψ χ) θ) (capR a b ψ (capR a b χ θ))) :=
  p22_52 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·54**: ⊢:. R = S .⊃: R ⋐ T .≡. S ⋐ T. -/
theorem p23_54 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) : Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b ψ θ) (SubR a b χ θ))) :=
  p22_54 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·55**: ⊢:. R = S .⊃: T ⋐ R .≡. T ⋐ S. -/
theorem p23_55 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) : Pr G Ax (.imp (EqR a b ψ χ) (.iff (SubR a b θ ψ) (SubR a b θ χ))) :=
  p22_55 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·551**: ⊢: R = S .⊃. R ⊍ T = S ⊍ T. -/
theorem p23_551 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (cupR a b ψ θ)) (r4 : RedAt G Ax (A2 a b) (cupR a b χ θ)) : Pr G Ax (.imp (EqR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b χ θ))) :=
  p22_551 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb mm hψ in
/-- **∗23·56**: ⊢. R ⊍ R = R. -/
theorem p23_56 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ ψ)) : Pr G Ax (EqR a b (cupR a b ψ ψ) ψ) :=
  p22_56 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·57**: ⊢. R ⊍ S = S ⊍ R. -/
theorem p23_57 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b χ ψ)) : Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b χ ψ)) :=
  p22_57 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2
include rich cc pa pb hψ hχ in
/-- **∗23·58**: ⊢. R ⋐ R ⊍ S . S ⋐ R ⊍ S. -/
theorem p23_58 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (.conj (SubR a b ψ (cupR a b ψ χ)) (SubR a b χ (cupR a b ψ χ))) :=
  p22_58 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1
include rich cc pa pb hψ hχ hθ in
/-- The lines of ∗22·59, for relations. -/
theorem p23_59_lines (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Lines22_59 G Ax (A2 a b) ψ χ θ :=
  p22_59 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1
include rich cc pa pb hψ hχ hθ in
/-- **∗23·59**: ⊢: R ⋐ T . S ⋐ T .≡. R ⊍ S ⋐ T. -/
theorem p23_59 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (.iff (.conj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (cupR a b ψ χ) θ)) :=
  qtrace_predicative.mpr (p23_59_lines rich cc pa pb hψ hχ hθ r1).prop
/-! ## 6. ∗23·6 to ·74 -/
include rich cc pa pb hψ hχ hx hy in
/-- The lines of ∗22·6, for relations at the names x and y. -/
theorem p23_6_lines (r : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Lines22_6 G Ax (A2 a b) (rat2 x y) ψ χ :=
  p22_6 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ (at_2 cc pa pb hx hy) r
include rich cc pa pb hψ hχ hx hy in
/-- **∗23·6**: ⊢:. x(R ⊍ S)y .≡: R ⋐ T . S ⋐ T .⊃_T . xTy. T is an apparent variable, so a predicative function
    ("where they are not being used as apparent variables", p. 226): T is x̂ŷ T!(x,y). -/
theorem p23_6 (r : RedAt G Ax (A2 a b) (cupR a b ψ χ)) :
    Pr G Ax (.iff (rat2 x y (inR a b (cupR a b ψ χ))) (.all (cl (A2 a b)) (upF (A2 a b) (rat2 x y) ψ χ))) :=
  qtrace_predicative.mpr (p23_6_lines rich cc pa pb hψ hχ hx hy r).prop
include rich cc pa pb hψ hχ hθ in
/-- **∗23·61**: ⊢: R ⋐ S .⊃. R ⋐ S ⊍ T. -/
theorem p23_61 (r1 : RedAt G Ax (A2 a b) (cupR a b χ θ)) : Pr G Ax (.imp (SubR a b ψ χ) (SubR a b ψ (cupR a b χ θ))) :=
  p22_61 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·62, for relations. -/
theorem p23_62_lines (r1 : RedAt G Ax (A2 a b) χ) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Lines22_62 G Ax (A2 a b) ψ χ (cupR a b ψ χ) (.disj (inR a b ψ) (inR a b χ)) χ :=
  p22_62 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·62**: ⊢: R ⋐ S .≡. R ⊍ S = S. -/
theorem p23_62 (r1 : RedAt G Ax (A2 a b) χ) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) : Pr G Ax (.iff (SubR a b ψ χ) (EqR a b (cupR a b ψ χ) χ)) :=
  qtrace_predicative.mpr (p23_62_lines rich cc pa pb mm hψ hχ r1 r2).prop
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·621, for relations. -/
theorem p23_621_lines (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Lines22_62 G Ax (A2 a b) ψ χ (capR a b ψ χ) (.conj (inR a b ψ) (inR a b χ)) ψ :=
  p22_621 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·621**: ⊢: R ⋐ S .≡. R ∩̇ S = R. -/
theorem p23_621 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (.iff (SubR a b ψ χ) (EqR a b (capR a b ψ χ) ψ)) :=
  qtrace_predicative.mpr (p23_621_lines rich cc pa pb mm hψ hχ r1 r2).prop
include rich cc pa pb mm hψ hχ in
/-- **∗23·63**: ⊢. R ⊍ (R ∩̇ S) = R. -/
theorem p23_63 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r3 : RedAt G Ax (A2 a b) (cupR a b ψ (capR a b ψ χ))) : Pr G Ax (EqR a b (cupR a b ψ (capR a b ψ χ)) ψ) :=
  p22_63 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3
include rich cc pa pb mm hψ hχ in
/-- **∗23·631**: ⊢. R ∩̇ (R ⊍ S) = R. -/
theorem p23_631 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r3 : RedAt G Ax (A2 a b) (capR a b ψ (cupR a b ψ χ))) : Pr G Ax (EqR a b (capR a b ψ (cupR a b ψ χ)) ψ) :=
  p22_631 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3
include rich cc pa pb mm hψ hχ in
/-- **∗23·632**: ⊢: R = S .⊃. R = R ∩̇ S. -/
theorem p23_632 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (capR a b ψ χ)) : Pr G Ax (.imp (EqR a b ψ χ) (EqR a b ψ (capR a b ψ χ))) :=
  p22_632 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·633**: ⊢: R ⋐ S .⊃. R ⊍ T = (R ∩̇ S) ⊍ T. -/
theorem p23_633 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r3 : RedAt G Ax (A2 a b) (cupR a b ψ θ)) (r4 : RedAt G Ax (A2 a b) (cupR a b (capR a b ψ χ) θ)) : Pr G Ax (.imp (SubR a b ψ χ) (EqR a b (cupR a b ψ θ) (cupR a b (capR a b ψ χ) θ))) :=
  p22_633 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ hθ in
/-- The lines of ∗22·64, for relations. -/
theorem p23_64_lines (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ ψ)) : Lines22_64 G Ax (A2 a b) ψ χ θ :=
  p22_64 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·64**: ⊢:. R ⋐ T .∨. S ⋐ T :⊃. R ∩̇ S ⋐ T. -/
theorem p23_64 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b χ ψ)) : Pr G Ax (.imp (.disj (SubR a b ψ θ) (SubR a b χ θ)) (SubR a b (capR a b ψ χ) θ)) :=
  qtrace_predicative.mpr (p23_64_lines rich cc pa pb mm hψ hχ hθ r1 r2).prop
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·65**: ⊢:. R ⋐ S .∨. R ⋐ T :⊃. R ⋐ S ⊍ T. -/
theorem p23_65 (r1 : RedAt G Ax (A2 a b) (cupR a b χ θ)) (r2 : RedAt G Ax (A2 a b) (cupR a b θ χ)) : Pr G Ax (.imp (.disj (SubR a b ψ χ) (SubR a b ψ θ)) (SubR a b ψ (cupR a b χ θ))) :=
  p22_65 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2
include rich cc pa pb hψ hχ hθ in
/-- **∗23·66**: ⊢: R ⋐ S .⊃. R ⊍ T ⋐ S ⊍ T. -/
theorem p23_66 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ θ)) (r2 : RedAt G Ax (A2 a b) (cupR a b χ θ)) : Pr G Ax (.imp (SubR a b ψ χ) (SubR a b (cupR a b ψ θ) (cupR a b χ θ))) :=
  p22_66 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- The lines of ∗22·68, for relations. -/
theorem p23_68_lines (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r3 : RedAt G Ax (A2 a b) (cupR a b χ θ)) (r4 : RedAt G Ax (A2 a b) (cupR a b (capR a b ψ χ) (capR a b ψ θ))) (r5 : RedAt G Ax (A2 a b) (capR a b ψ (cupR a b χ θ))) : Lines22_68 G Ax (A2 a b) (cupR a b (capR a b ψ χ) (capR a b ψ θ)) (capR a b ψ (cupR a b χ θ)) (.disj (inR a b (capR a b ψ χ)) (inR a b (capR a b ψ θ))) (.disj (.conj (inR a b ψ) (inR a b χ)) (.conj (inR a b ψ) (inR a b θ))) (.conj (inR a b ψ) (.disj (inR a b χ) (inR a b θ))) (.conj (inR a b ψ) (inR a b (cupR a b χ θ))) :=
  p22_68 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·68**: ⊢. (R ∩̇ S) ⊍ (R ∩̇ T) = R ∩̇ (S ⊍ T). -/
theorem p23_68 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b ψ θ)) (r3 : RedAt G Ax (A2 a b) (cupR a b χ θ)) (r4 : RedAt G Ax (A2 a b) (cupR a b (capR a b ψ χ) (capR a b ψ θ))) (r5 : RedAt G Ax (A2 a b) (capR a b ψ (cupR a b χ θ))) : Pr G Ax (EqR a b (cupR a b (capR a b ψ χ) (capR a b ψ θ)) (capR a b ψ (cupR a b χ θ))) :=
  qtrace_predicative.mpr (p23_68_lines rich cc pa pb mm hψ hχ hθ r1 r2 r3 r4 r5).prop
include rich cc pa pb mm hψ hχ hθ in
/-- The lines of ∗22·69, for relations. -/
theorem p23_69_lines (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ θ)) (r3 : RedAt G Ax (A2 a b) (capR a b χ θ)) (r4 : RedAt G Ax (A2 a b) (capR a b (cupR a b ψ χ) (cupR a b ψ θ))) (r5 : RedAt G Ax (A2 a b) (cupR a b ψ (capR a b χ θ))) : Lines22_68 G Ax (A2 a b) (capR a b (cupR a b ψ χ) (cupR a b ψ θ)) (cupR a b ψ (capR a b χ θ)) (.conj (inR a b (cupR a b ψ χ)) (inR a b (cupR a b ψ θ))) (.conj (.disj (inR a b ψ) (inR a b χ)) (.disj (inR a b ψ) (inR a b θ))) (.disj (inR a b ψ) (.conj (inR a b χ) (inR a b θ))) (.disj (inR a b ψ) (inR a b (capR a b χ θ))) :=
  p22_69 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·69**: ⊢. (R ⊍ S) ∩̇ (R ⊍ T) = R ⊍ (S ∩̇ T). -/
theorem p23_69 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ θ)) (r3 : RedAt G Ax (A2 a b) (capR a b χ θ)) (r4 : RedAt G Ax (A2 a b) (capR a b (cupR a b ψ χ) (cupR a b ψ θ))) (r5 : RedAt G Ax (A2 a b) (cupR a b ψ (capR a b χ θ))) : Pr G Ax (EqR a b (capR a b (cupR a b ψ χ) (cupR a b ψ θ)) (cupR a b ψ (capR a b χ θ))) :=
  qtrace_predicative.mpr (p23_69_lines rich cc pa pb mm hψ hχ hθ r1 r2 r3 r4 r5).prop
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·7**: ⊢. (R ⊍ S) ⊍ T = R ⊍ (S ⊍ T). -/
theorem p23_7 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b χ θ)) (r3 : RedAt G Ax (A2 a b) (cupR a b (cupR a b ψ χ) θ)) (r4 : RedAt G Ax (A2 a b) (cupR a b ψ (cupR a b χ θ))) : Pr G Ax (EqR a b (cupR a b (cupR a b ψ χ) θ) (cupR a b ψ (cupR a b χ θ))) :=
  p22_7 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb hψ hχ hθ hη in
/-- **∗23·72**: ⊢: P ⋐ R . Q ⋐ S .⊃. P ⊍ Q ⋐ R ⊍ S. -/
theorem p23_72 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b θ η)) : Pr G Ax (.imp (.conj (SubR a b ψ θ) (SubR a b χ η)) (SubR a b (cupR a b ψ χ) (cupR a b θ η))) :=
  p22_72 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ hη r1 r2
include rich cc pa pb mm hψ hχ hθ hη in
/-- **∗23·73**: ⊢: P = R . Q = S .⊃. P ⊍ Q = R ⊍ S. -/
theorem p23_73 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) θ) (r4 : RedAt G Ax (A2 a b) η) (r5 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r6 : RedAt G Ax (A2 a b) (cupR a b θ η)) : Pr G Ax (.imp (.conj (EqR a b ψ θ) (EqR a b χ η)) (EqR a b (cupR a b ψ χ) (cupR a b θ η))) :=
  p22_73 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ hη r1 r2 r3 r4 r5 r6
include rich cc pa pb mm hψ hχ hθ in
/-- The lines of ∗22·74, for relations. -/
theorem p23_74_lines (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b ψ θ)) : Lines22_74 G Ax (A2 a b) ψ χ θ :=
  p22_74 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ hθ r1 r2
include rich cc pa pb mm hψ hχ hθ in
/-- **∗23·74**: ⊢: P ∩̇ Q ⋐ R . P ∩̇ R ⋐ Q .≡. P ∩̇ Q = P ∩̇ R. -/
theorem p23_74 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (capR a b ψ θ)) : Pr G Ax (.iff (.conj (SubR a b (capR a b ψ χ) θ) (SubR a b (capR a b ψ θ) χ)) (EqR a b (capR a b ψ χ) (capR a b ψ θ))) :=
  qtrace_predicative.mpr (p23_74_lines rich cc pa pb mm hψ hχ hθ r1 r2).prop
/-! ## 7. ∗23·8 to ·93 -/
include rich cc pa pb mm hψ in
/-- **∗23·8**: ⊢. ∸(∸R) = R. -/
theorem p23_8 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b (negR a b ψ))) : Pr G Ax (EqR a b (negR a b (negR a b ψ)) ψ) :=
  p22_8 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ r1 r2 r3
include rich cc pa pb hψ hχ in
/-- **∗23·81, emended**: ⊢: R ⋐ S .≡. ∸S ⋐ ∸R. The page (p. 228) has "⊢: R ⋐ S .≡. ∸R ⋐ ∸S", which is no theorem
    (`star23_81_printed` in `Star23Negative`); ∗22·81 has the order given here. -/
theorem p23_81 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) (r2 : RedAt G Ax (A2 a b) (negR a b χ)) : Pr G Ax (.iff (SubR a b ψ χ) (SubR a b (negR a b χ) (negR a b ψ))) :=
  p22_81 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·811**: ⊢: R ⋐ ∸S .≡. S ⋐ ∸R. -/
theorem p23_811 (r1 : RedAt G Ax (A2 a b) χ) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b χ)) (r4 : RedAt G Ax (A2 a b) (negR a b (negR a b χ))) : Pr G Ax (.iff (SubR a b ψ (negR a b χ)) (SubR a b χ (negR a b ψ))) :=
  p22_811 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4
include rich cc pa pb hψ hχ hθ in
/-- **∗23·82**: ⊢: R ∩̇ S ⋐ T .≡. R ∸ T ⋐ ∸S. -/
theorem p23_82 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b θ)) (r3 : RedAt G Ax (A2 a b) (difR a b ψ θ)) (r4 : RedAt G Ax (A2 a b) (negR a b χ)) : Pr G Ax (.iff (SubR a b (capR a b ψ χ) θ) (SubR a b (difR a b ψ θ) (negR a b χ))) :=
  p22_82 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ hχ hθ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ in
/-- **∗23·83**: ⊢: R = S .≡. ∸R = ∸S. -/
theorem p23_83 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (negR a b ψ)) (r4 : RedAt G Ax (A2 a b) (negR a b χ)) : Pr G Ax (.iff (EqR a b ψ χ) (EqR a b (negR a b ψ) (negR a b χ))) :=
  p22_83 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ in
/-- **∗23·831**: ⊢: R = ∸S .≡. S = ∸R. -/
theorem p23_831 (r1 : RedAt G Ax (A2 a b) ψ) (r2 : RedAt G Ax (A2 a b) χ) (r3 : RedAt G Ax (A2 a b) (negR a b ψ)) (r4 : RedAt G Ax (A2 a b) (negR a b χ)) : Pr G Ax (.iff (EqR a b ψ (negR a b χ)) (EqR a b χ (negR a b ψ))) :=
  p22_831 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ in
/-- **∗23·84**: ⊢. ∸(R ∩̇ S) = ∸R ⊍ ∸S. -/
theorem p23_84 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b χ)) (r4 : RedAt G Ax (A2 a b) (negR a b (capR a b ψ χ))) (r5 : RedAt G Ax (A2 a b) (cupR a b (negR a b ψ) (negR a b χ))) : Pr G Ax (EqR a b (negR a b (capR a b ψ χ)) (cupR a b (negR a b ψ) (negR a b χ))) :=
  p22_84 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ in
/-- **∗23·85**: ⊢. R ∩̇ S = ∸(∸R ⊍ ∸S). -/
theorem p23_85 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b χ)) (r4 : RedAt G Ax (A2 a b) (negR a b (capR a b ψ χ))) (r5 : RedAt G Ax (A2 a b) (cupR a b (negR a b ψ) (negR a b χ))) (r6 : RedAt G Ax (A2 a b) (negR a b (cupR a b (negR a b ψ) (negR a b χ)))) : Pr G Ax (EqR a b (capR a b ψ χ) (negR a b (cupR a b (negR a b ψ) (negR a b χ)))) :=
  p22_85 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5 r6
include rich cc pa pb mm hψ hχ in
/-- **∗23·86**: ⊢. ∸(∸R ∩̇ ∸S) = R ⊍ S. -/
theorem p23_86 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b χ)) (r4 : RedAt G Ax (A2 a b) (capR a b (negR a b ψ) (negR a b χ))) (r5 : RedAt G Ax (A2 a b) (negR a b (capR a b (negR a b ψ) (negR a b χ)))) : Pr G Ax (EqR a b (negR a b (capR a b (negR a b ψ) (negR a b χ))) (cupR a b ψ χ)) :=
  p22_86 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ in
/-- **∗23·87**: ⊢. ∸R ∩̇ ∸S = ∸(R ⊍ S). -/
theorem p23_87 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (negR a b χ)) (r4 : RedAt G Ax (A2 a b) (capR a b (negR a b ψ) (negR a b χ))) (r5 : RedAt G Ax (A2 a b) (negR a b (capR a b (negR a b ψ) (negR a b χ)))) (r6 : RedAt G Ax (A2 a b) (negR a b (cupR a b ψ χ))) : Pr G Ax (EqR a b (capR a b (negR a b ψ) (negR a b χ)) (negR a b (cupR a b ψ χ))) :=
  p22_87 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5 r6
include rich cc pa pb hψ in
/-- **∗23·88**: ⊢. (x,y) . x(R ⊍ ∸R)y. -/
theorem p23_88 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ (negR a b ψ))) : Pr G Ax (allN (A2 a b) (inR a b (cupR a b ψ (negR a b ψ)))) :=
  p22_88 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ r1 r2
include rich cc pa pb hψ in
/-- **∗23·89**: ⊢. (x,y) . ∼{x(R ∸ R)y}. -/
theorem p23_89 (r1 : RedAt G Ax (A2 a b) (negR a b ψ)) (r2 : RedAt G Ax (A2 a b) (difR a b ψ ψ)) : Pr G Ax (allN (A2 a b) (.neg (inR a b (difR a b ψ ψ)))) :=
  p22_89 rich cc (pa2 pa pb) (three_2 rich cc pa pb) hψ r1 r2
include rich cc pa pb mm hψ hχ in
/-- **∗23·9**: ⊢. (R ⊍ S) ∸ S = R ∸ S. -/
theorem p23_9 (r1 : RedAt G Ax (A2 a b) (negR a b χ)) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r3 : RedAt G Ax (A2 a b) (difR a b (cupR a b ψ χ) χ)) (r4 : RedAt G Ax (A2 a b) (difR a b ψ χ)) : Pr G Ax (EqR a b (difR a b (cupR a b ψ χ) χ) (difR a b ψ χ)) :=
  p22_9 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·91, for relations. -/
theorem p23_91_lines (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (difR a b χ ψ)) (r4 : RedAt G Ax (A2 a b) (cupR a b ψ (difR a b χ ψ))) : Lines22_91 G Ax (A2 a b) ψ χ :=
  p22_91 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4
include rich cc pa pb mm hψ hχ in
/-- **∗23·91**: ⊢. R ⊍ S = R ⊍ (S ∸ R). -/
theorem p23_91 (r1 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b ψ)) (r3 : RedAt G Ax (A2 a b) (difR a b χ ψ)) (r4 : RedAt G Ax (A2 a b) (cupR a b ψ (difR a b χ ψ))) : Pr G Ax (EqR a b (cupR a b ψ χ) (cupR a b ψ (difR a b χ ψ))) :=
  qtrace_predicative.mpr (p23_91_lines rich cc pa pb mm hψ hχ r1 r2 r3 r4).prop
include rich cc pa pb mm hψ hχ in
/-- **∗23·92**: ⊢: R ⋐ S .⊃. S = R ⊍ (S ∸ R). -/
theorem p23_92 (r1 : RedAt G Ax (A2 a b) χ) (r2 : RedAt G Ax (A2 a b) (cupR a b ψ χ)) (r3 : RedAt G Ax (A2 a b) (negR a b ψ)) (r4 : RedAt G Ax (A2 a b) (difR a b χ ψ)) (r5 : RedAt G Ax (A2 a b) (cupR a b ψ (difR a b χ ψ))) : Pr G Ax (.imp (SubR a b ψ χ) (EqR a b χ (cupR a b ψ (difR a b χ ψ)))) :=
  p22_92 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ in
/-- The lines of ∗22·93, for relations. -/
theorem p23_93_lines (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b χ)) (r3 : RedAt G Ax (A2 a b) (difR a b ψ χ)) (r4 : RedAt G Ax (A2 a b) (negR a b (capR a b ψ χ))) (r5 : RedAt G Ax (A2 a b) (difR a b ψ (capR a b ψ χ))) : Lines22_93 G Ax (A2 a b) ψ χ :=
  p22_93 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hψ hχ r1 r2 r3 r4 r5
include rich cc pa pb mm hψ hχ in
/-- **∗23·93**: ⊢. R ∸ S = R ∸ (R ∩̇ S). -/
theorem p23_93 (r1 : RedAt G Ax (A2 a b) (capR a b ψ χ)) (r2 : RedAt G Ax (A2 a b) (negR a b χ)) (r3 : RedAt G Ax (A2 a b) (difR a b ψ χ)) (r4 : RedAt G Ax (A2 a b) (negR a b (capR a b ψ χ))) (r5 : RedAt G Ax (A2 a b) (difR a b ψ (capR a b ψ χ))) : Pr G Ax (EqR a b (difR a b ψ χ) (difR a b ψ (capR a b ψ χ))) :=
  qtrace_predicative.mpr (p23_93_lines rich cc pa pb mm hψ hχ r1 r2 r3 r4 r5).prop
/-! ## 8. ∗23·94 and ·95: a relation as apparent variable -/
section
variable (r1 : ∀ g, G g = some (cl (A2 a b)) → RedAt G Ax (A2 a b) (negR a b (lett (A2 a b) g)))
  (r2 : ∀ g, G g = some (cl (A2 a b)) → RedAt G Ax (A2 a b) (negR a b (negR a b (lett (A2 a b) g))))
include rich cc pa pb mm hf r1 r2
/-- The lines of ∗22·94, for relations, with f (c true) and with ∼f (c false). -/
theorem p23_94_lines (c : Bool) : Lines22_94 G Ax (A2 a b) f c :=
  p22_94 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hf c r1 r2
/-- **∗23·94**: ⊢: (R) . fR .≡. (R) . f(∸R). -/
theorem p23_94 : Pr G Ax (.iff (.all (cl (A2 a b)) (fV (A2 a b) f)) (.all (cl (A2 a b)) (fNegV (A2 a b) f))) :=
  qtrace_predicative.mpr (p23_94_lines rich cc pa pb mm hf r1 r2 true).prop
/-- The lines of ∗22·95, for relations. -/
theorem p23_95_lines : Lines22_95 G Ax (A2 a b) f :=
  p22_95 rich cc (pa2 pa pb) (three_2 rich cc pa pb) mm hf r1 r2
/-- **∗23·95**: ⊢: (∃R) . fR .≡. (∃R) . f(∸R). -/
theorem p23_95 : Pr G Ax (.iff (.ex (cl (A2 a b)) (fV (A2 a b) f)) (.ex (cl (A2 a b)) (fNegV (A2 a b) f))) :=
  qtrace_predicative.mpr (p23_95_lines rich cc pa pb mm hf r1 r2).prop
end
end Props
end M3

#print axioms M3.star23_01_read
#print axioms M3.star23_02
#print axioms M3.star23_03
#print axioms M3.star23_04
#print axioms M3.star23_05
#print axioms M3.star23_53
#print axioms M3.star23_71
#print axioms M3.star23_xRy
#print axioms M3.p23_1
#print axioms M3.p23_2
#print axioms M3.p23_3
#print axioms M3.p23_31
#print axioms M3.p23_32
#print axioms M3.p23_33
#print axioms M3.p23_34
#print axioms M3.p23_35
#print axioms M3.p23_351_lines
#print axioms M3.p23_351
#print axioms M3.p23_36
#print axioms M3.p23_37
#print axioms M3.p23_38
#print axioms M3.p23_39_lines
#print axioms M3.p23_39
#print axioms M3.p23_391_lines
#print axioms M3.p23_391
#print axioms M3.p23_392_lines
#print axioms M3.p23_392
#print axioms M3.p23_4
#print axioms M3.p23_4_lines
#print axioms M3.p23_41
#print axioms M3.p23_42
#print axioms M3.p23_43
#print axioms M3.p23_44
#print axioms M3.p23_45_lines
#print axioms M3.p23_45
#print axioms M3.p23_47
#print axioms M3.p23_48
#print axioms M3.p23_481_lines
#print axioms M3.p23_481
#print axioms M3.p23_49
#print axioms M3.p23_5a
#print axioms M3.p23_5
#print axioms M3.p23_51
#print axioms M3.p23_52
#print axioms M3.p23_54
#print axioms M3.p23_55
#print axioms M3.p23_551
#print axioms M3.p23_56
#print axioms M3.p23_57
#print axioms M3.p23_58
#print axioms M3.p23_59_lines
#print axioms M3.p23_59
#print axioms M3.p23_6_lines
#print axioms M3.p23_6
#print axioms M3.p23_61
#print axioms M3.p23_62_lines
#print axioms M3.p23_62
#print axioms M3.p23_621_lines
#print axioms M3.p23_621
#print axioms M3.p23_63
#print axioms M3.p23_631
#print axioms M3.p23_632
#print axioms M3.p23_633
#print axioms M3.p23_64_lines
#print axioms M3.p23_64
#print axioms M3.p23_65
#print axioms M3.p23_66
#print axioms M3.p23_68_lines
#print axioms M3.p23_68
#print axioms M3.p23_69_lines
#print axioms M3.p23_69
#print axioms M3.p23_7
#print axioms M3.p23_72
#print axioms M3.p23_73
#print axioms M3.p23_74_lines
#print axioms M3.p23_74
#print axioms M3.p23_8
#print axioms M3.p23_81
#print axioms M3.p23_811
#print axioms M3.p23_82
#print axioms M3.p23_83
#print axioms M3.p23_831
#print axioms M3.p23_84
#print axioms M3.p23_85
#print axioms M3.p23_86
#print axioms M3.p23_87
#print axioms M3.p23_88
#print axioms M3.p23_89
#print axioms M3.p23_9
#print axioms M3.p23_91_lines
#print axioms M3.p23_91
#print axioms M3.p23_92
#print axioms M3.p23_93_lines
#print axioms M3.p23_93
#print axioms M3.p23_94_lines
#print axioms M3.p23_94
#print axioms M3.p23_95_lines
#print axioms M3.p23_95
