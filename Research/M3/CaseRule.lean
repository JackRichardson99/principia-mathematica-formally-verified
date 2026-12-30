import Research.M3.ContractExists

/-
CC-124 · `GTrace` against `XTrace`: the question reduced to proof by cases on an
*elementary* proposition. Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`Cases`  : if ⊢ χ ⊃ p and ⊢ ∼χ ⊃ p, then ⊢ p; χ elementary, p any admissible formula
           (∗2·61 as a rule).
`Known`  : ⊢ (χ . φa) ∨ (∼χ . φb) .⊃. (∃x).φx; χ elementary, φ any admissible matrix.

`case_forms` : for `XTrace`, over any context with a supply of names, each of these is
equivalent to ∗1·2 at every admissible formula, and so to: `XTrace` proves every theorem
of `GTrace`. In `Known` it is *known* which of the two holds, since χ is elementary. So the
trouble with (∃x):(y).φ(x, y) is not to find out whether a or b is the right one. It is only
that one bound variable has to stand for the one or for the other, according to χ.

Two steps need no contraction.
* `sep` : to prove p one may assume φa ⊃ φb, if p follows from θa . ∼θb for every
  elementary θ. The quantifiers of φ are opened one at a time, each at the value given by
  (∃x) . φx ⊃ (y).φy (`drink_all`), which the scope definitions give in `XTrace`.
* `sep_two` : if θa . ∼θb, then (∃d) : φa ∨ φb .⊃. (θd ⊃ φa) . (∼θd ⊃ φb). So θd records
  which of φa, φb is true, although these are not elementary. Only then is `Cases` used
  to pass to (∃x).φx.

This does not decide whether `XTrace` has `Cases`.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.GenC M2.SectionB.GenP M2.SectionB.SupS M2.SectionB.G911X
open Principia.NoTaut.Package

variable {G : Ctx} {D U : F → Prop} {p q r s t χ : F}

/-- An elementary admissible formula. -/
structure El (G : Ctx) (p : F) : Prop where
  fine : Fine G p
  plain : Plain p
theorem El.neg (h : El G p) : El G (.neg p) := ⟨h.1.neg, h.2⟩

def Cases (G : Ctx) (D : F → Prop) : Prop := ∀ χ p, El G χ → Fine G p → D (χ ⇒ p) → D (.neg χ ⇒ p) → D p
def Known (G : Ctx) (D : F → Prop) : Prop := ∀ χ u a b, El G χ → Body G u → GenX.Uses 0 u → G a = some .ind → G b = some .ind →
  D ((χ & at' a u) ∨' (.neg χ & at' b u) ⇒ ex u)

/-! ## Consequences under hypotheses, without ∗1·2 -/

/-- What is closed under the theorems free of ∗1·2 and under detachment. -/
structure Log (G : Ctx) (U : F → Prop) : Prop where
  pc : ∀ {p q r s : F}, Fine G p → Fine G q → Fine G r → Fine G s → ∀ {A : Principia.Formula}, Principia.NoTaut.DerivesC A → U (Star10.tr (s4 p q r s) A)
  mp : ∀ {p q : F}, Fine G p → Fine G q → U p → U (p ⇒ q) → U q

namespace Log
variable (L : Log G U)
include L
theorem syl (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (h : U (p ⇒ q)) (k : U (q ⇒ r)) : U (p ⇒ r) :=
  L.mp (by fine) (by fine) k (L.mp (by fine) (by fine) h (L.pc hp hq hr hr (free_2_06 v0 v1 v2)))
theorem comm (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (h : U (p ⇒ q ⇒ r)) : U (q ⇒ p ⇒ r) :=
  L.mp (by fine) (by fine) h (L.pc hp hq hr hr (free_2_04 v0 v1 v2))
theorem weak (hp : Fine G p) (hq : Fine G q) (h : U q) : U (p ⇒ q) := L.mp hq (by fine) h (L.pc hp hq hq hq (free_2_02 v0 v1))
theorem id (hp : Fine G p) : U (p ⇒ p) := L.pc hp hp hp hp (free_2_08 v0)
/-- From p ⊃ (q ⊃ r) and r ⊃ s to p ⊃ (q ⊃ s). -/
theorem post (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s) (h : U (p ⇒ q ⇒ r)) (k : U (r ⇒ s)) : U (p ⇒ q ⇒ s) :=
  L.syl hp (by fine) (by fine) h (L.mp (by fine) (by fine) k (L.pc hq hr hs hs (free_2_05 v0 v1 v2)))
theorem mono_disj (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s) (h : U (p ⇒ r)) (k : U (q ⇒ s)) : U (p ∨' q ⇒ r ∨' s) :=
  L.syl (q := p ∨' s) (by fine) (by fine) (by fine) (L.mp (by fine) (by fine) k (L.pc hp hq hs hs (.sum v0 v1 v2)))
    (L.mp (by fine) (by fine) h (L.pc hp hr hs hs (free_2_38 v2 v0 v1)))
/-- From p ⊃ r and q ⊃ s to p ⊃ (q ⊃ r.s). -/
theorem both (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s) (h : U (p ⇒ r)) (k : U (q ⇒ s)) : U (p ⇒ q ⇒ r & s) := by
  have a : U (p ⇒ s ⇒ r & s) := L.syl hp hr (by fine) h (L.pc hr hs hs hs (free_3_2 v0 v1))
  exact L.comm hq hp (by fine) (L.syl hq hs (by fine) k (L.comm hp hs (by fine) a))
end Log

theorem Log.of (K : Kit G D) (sup : GenX.Supply G) : Log G D := ⟨fun {_ _ _ _} a b c d {_} e => K.pc sup a b c d e, fun _ _ h k => K.mp h k⟩
/-- An elementary hypothesis may be used any number of times (∗1·2 at elementary p). -/
theorem Log.under (L : Log G U) (hχ : El G χ) (dup : U (.neg χ ∨' .neg χ ⇒ .neg χ)) : Log G fun p => U (χ ⇒ p) where
  pc {_ _ _ _} a b c d {A} e := L.weak hχ.fine (by
    have hv := adm4 a b c d
    clear e
    induction A with
    | var i => exact ⟨hv.ready i, hv.good i⟩
    | neg _ ih => exact ih.neg
    | disj _ _ ih jh => exact ih.disj jh) (L.pc a b c d e)
  mp {p q} hp hq h k := by
    have c := hχ.fine
    have a : U (χ ⇒ χ ⇒ q) := L.syl c hp (by fine) h (L.comm c hp hq k)
    -- ∼χ ∨ (∼χ ∨ q) to ∼χ ∨ q
    have b : U ((.neg χ ∨' .neg χ) ∨' q) := L.mp (by fine) (by fine) a (L.pc c.neg c.neg hq hq (free_2_31 v0 v1 v2))
    exact L.mp (by fine) (by fine) b (L.mono_disj (by fine) hq c.neg hq dup (L.id hq))

section
variable (K : Kit G D) (sup : GenX.Supply G)
include K sup

omit sup in
theorem dupD (h : El G p) : D (p ∨' p ⇒ p) := K.ofX (.base (.pm12 h.2 h.1.ready))
theorem hypD (h : El G χ) : Log G fun p => D (χ ⇒ p) := (Log.of K sup).under h (dupD K h.neg)
/-- `Cases` under an elementary hypothesis. -/
theorem Cases.under (C : Cases G D) (h : El G χ) : Cases G fun p => D (χ ⇒ p) := fun ψ p hψ hp a b =>
  have L := Log.of K sup
  have c := h.fine; have d := hψ.fine
  C ψ (χ ⇒ p) hψ (by fine) (L.comm c d hp a) (L.comm c d.neg hp b)

/-! ## (∃x) . φx ⊃ (y).φy, and its companion -/

theorem unfold_ex {u c : F} (hu : Body G u) (ou : GenX.Uses 0 u) (hc : Fine G c) (h : D (ex u ∨' c)) : D (ex (u ∨' shift c)) :=
  K.mp h (K.step (.left (.negative .ext05)) (K.id' sup (.bind exist (hu.disj (Body.shift hc)) (.inl ou))))
theorem unfold_ex' {u c : F} (hu : Body G u) (ou : GenX.Uses 0 u) (hc : Fine G c) (h : D (c ∨' ex u)) : D (ex (shift c ∨' u)) :=
  K.mp h (K.step (.left (.negative .ext06)) (K.id' sup (.bind exist ((Body.shift hc).disj hu) (.inr ou))))
theorem drink_all {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) : D (ex (u ⇒ shift (every u))) := by
  have f := Fine.bind univ hu ou
  refine unfold_ex K sup hu.neg ou f ?_
  exact K.mp (K.id' sup f) (K.step (.left (.negative (.left (.base (.root .d01))))) (K.id' sup ((Fine.bind exist hu.neg ou).disj f)))
theorem drink_ex {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) : D (ex (shift (ex u) ⇒ u)) := by
  have f := Fine.bind exist hu ou
  exact unfold_ex' K sup hu ou f.neg (K.id' sup f)

/-! ## Steps inside a matrix -/

omit K sup in
theorem estep_apply {u w : F} (e : EStep u w) : ∀ s : Action, EStep (applyF s u) (applyF s w) := by
  induction e with
  | d01 => exact fun _ => .d01
  | d02 => exact fun _ => .d02
  | @e03 a p r => intro s; change EStep _ (.bind univ a (disj (applyF (under s) p) (applyF (under s) (shift r)))); rw [show applyF (under s) (shift r) = shift (applyF s r) from shift_comm s r]; exact .e03
  | @e04 a p r => intro s; change EStep _ (.bind univ a (disj (applyF (under s) (shift r)) (applyF (under s) p))); rw [show applyF (under s) (shift r) = shift (applyF s r) from shift_comm s r]; exact .e04
  | @e05 a p r => intro s; change EStep _ (.bind exist a (disj (applyF (under s) p) (applyF (under s) (shift r)))); rw [show applyF (under s) (shift r) = shift (applyF s r) from shift_comm s r]; exact .e05
  | @e06 a p r => intro s; change EStep _ (.bind exist a (disj (applyF (under s) (shift r)) (applyF (under s) p))); rw [show applyF (under s) (shift r) = shift (applyF s r) from shift_comm s r]; exact .e06
  | negative _ ih => exact fun s => .negative (ih s)
  | left _ ih => exact fun s => .left (ih s)
  | right _ ih => exact fun s => .right (ih s)
omit K sup in
theorem esteps_apply {u w : F} (e : ESteps u w) (s : Action) : ESteps (applyF s u) (applyF s w) := by
  induction e with
  | refl => exact .refl _
  | step e _ ih => exact .step (estep_apply e s) ih
omit K sup in
theorem esteps_body {u w : F} (e : ESteps u w) (h : Body G u) : Body G w := by
  induction e with
  | refl => exact h
  | step e _ ih =>
    have := estep_ready e h.body.1 h.body.2
    exact ih ⟨⟨this.1, this.2⟩, estep_good e h.good⟩
omit K sup in
theorem esteps_qc {u w : F} (e : ESteps u w) : qc w = qc u := by
  induction e with
  | refl => rfl
  | step e _ ih => exact ih.trans (estep_qc e)
omit sup in
theorem foldX {u w : F} (s : XSteps u w) (h : D w) : D u := by
  induction s with
  | refl => exact h
  | step e _ ih => exact K.step e (ih h)
/-- A formula and what the steps bring it to imply each other. -/
theorem steps_to {u w : F} (e : ESteps u w) (hw : Fine G w) : D (u ⇒ w) ∧ D (w ⇒ u) :=
  ⟨foldX K (xs_left _ (xs_neg e.toX)) (K.id' sup hw), foldX K (xs_right _ e.toX) (K.id' sup hw)⟩

omit K sup in
/-- A matrix with a quantifier in front, and its value at a name for the inner variable. -/
theorem body_in {q : Q} {V : F} {y : Nat} (hy : G y = some .ind) (h : Body G (.bind q .ind V)) : Body G (at' y V) :=
  ⟨⟨open_ty (B := push .ind emptyB) (Has.var hy) h.body.1, open_scope (n := 1) trivial h.body.2⟩,
    ⟨adm_apply (p := V) h.good.adm (plainAct_open y), nonvac_apply h.good.nonvac.2 _, ind_apply h.good.ind.2 _⟩⟩

/-! ## To prove p, assume φa ⊃ φb or separate a and b -/

theorem sep (C : Cases G D) {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) : ∀ (n : Nat) (u p : F), qc u ≤ n → Body G u → Fine G p →
    (∀ θ, Body G θ → Plain θ → D (at' a θ ⇒ .neg (at' b θ) ⇒ p)) → D ((at' a u ⇒ at' b u) ⇒ p) → D p := by
  have L := Log.of K sup
  have plain_case : ∀ (u p : F), Plain u → Body G u → Fine G p →
      (∀ θ, Body G θ → Plain θ → D (at' a θ ⇒ .neg (at' b θ) ⇒ p)) → D ((at' a u ⇒ at' b u) ⇒ p) → D p := by
    intro u p l hu hp h1 h2
    have x : El G (at' a u) := ⟨hu.at' ha, S10E.inst_plain l a⟩
    have y : El G (at' b u) := ⟨hu.at' hb, S10E.inst_plain l b⟩
    have fx := x.fine; have fy := y.fine
    refine C _ p x hp (C _ _ y (by fine) ?_ ?_) (L.syl (by fine) (by fine) hp (L.pc fx fy hp hp (free_2_21 v0 v1)) h2)
    · exact L.syl (by fine) hp (by fine) (L.syl fy (by fine) hp (L.pc fx fy hp hp (free_2_02 v0 v1)) h2) (L.pc fx hp hp hp (free_2_02 v0 v1))
    · exact L.comm fx (by fine) hp (h1 u hu l)
  intro n
  induction n with
  | zero => exact fun u p h hu => plain_case u p (plain_of (Nat.le_zero.mp h) hu.good.adm) hu
  | succ n ih =>
    intro u p h hu hp h1 h2
    rcases Nat.eq_zero_or_pos (qc u) with e | e
    · exact plain_case u p (plain_of e hu.good.adm) hu hp h1 h2
    obtain ⟨q, k, W, st⟩ := extract u e
    have hW := esteps_body st hu
    have hk : k = .ind := hW.good.ind.1
    subst hk
    have hq : qc W ≤ n := by have : qc W + 1 = qc u := esteps_qc st; omega
    -- φa ⊃ φb with the quantifier in front
    have fa := hW.at' ha; have fb := hW.at' hb
    have ua := hu.at' ha; have ub := hu.at' hb
    have sa := steps_to K sup (esteps_apply st (openA (free a))) fa
    have sb := steps_to K sup (esteps_apply st (openA (free b))) fb
    have h3 : D ((at' a (.bind q .ind W) ⇒ at' b (.bind q .ind W)) ⇒ p) :=
      L.syl (by fine) (by fine) hp (L.mono_disj fa.neg fb ua.neg ub (K.transp sup ua fa sa.1) sb.2) h2
    let A : F := applyF (under (openA (free a))) W
    let B : F := applyF (under (openA (free b))) W
    have ⟨bA, oA⟩ : Body G A ∧ GenX.Uses 0 A := body_of (q := q) fa
    have ⟨bB, oB⟩ : Body G B ∧ GenX.Uses 0 B := body_of (q := q) fb
    -- opened at a name e, with R, that e is the value sought, as one more hypothesis
    have go : ∀ (R : F), Body G R → GenX.Uses 0 R → D (ex R) →
        (∀ e, G e = some .ind → D ((at' e A ⇒ at' e B) ⇒ (at' e R ⇒ p))) → D p := by
      intro R bR oR dR step
      obtain ⟨e, he, f⟩ := sup (disj p R)
      refine K.mp dR (K.exE he (fun o => f (.inl o)) (fun o => f (.inr o)) oR ?_)
      have fR := bR.at' he
      refine ih (at' e W) (at' e R ⇒ p) (by rw [qc_apply]; exact hq) (body_in he hW) (by fine) (fun θ hθ l => ?_) ?_
      · have x := hθ.at' ha; have y := hθ.at' hb
        exact L.post x (by fine) hp (by fine) (h1 θ hθ l) (L.pc fR hp hp hp (free_2_02 v0 v1))
      · rw [open_two, open_two]; exact step e he
    cases q with
    | univ =>
      have fA : Fine G (every A) := fa
      have fB : Fine G (every B) := fb
      refine go (B ⇒ shift (every B)) (bB.neg.disj (Body.shift fB)) (.inl oB) (drink_all K sup bB oB) fun e he => ?_
      have x := bA.at' he; have y := bB.at' he
      have e1 : at' e (B ⇒ shift (every B)) = (at' e B ⇒ every B) := congrArg (F.disj _) (open_shift _ _)
      rw [e1]
      refine L.post (by fine) (by fine) (r := at' e A ⇒ every B) (by fine) hp (L.pc x y fB fB (free_2_06 v0 v1 v2)) ?_
      exact L.syl (by fine) (by fine) hp (L.mp (by fine) (by fine) (K.spec sup he bA oA) (L.pc fA x fB fB (free_2_06 v0 v1 v2))) h3
    | exist =>
      have fA : Fine G (ex A) := fa
      have fB : Fine G (ex B) := fb
      refine go (shift (ex A) ⇒ A) ((Body.shift fA).neg.disj bA) (.inr oA) (drink_ex K sup bA oA) fun e he => ?_
      have x := bA.at' he; have y := bB.at' he
      have e1 : at' e (shift (ex A) ⇒ A) = (ex A ⇒ at' e A) := congrArg (fun t => F.disj (.neg t) (at' e A)) (open_shift _ _)
      rw [e1]
      refine L.post (by fine) (by fine) (r := ex A ⇒ at' e B) (by fine) hp (L.pc fA x y y (free_2_05 v0 v1 v2)) ?_
      exact L.syl (by fine) (by fine) hp (L.mp (by fine) (by fine) (K.exI he bB) (L.pc fA y fB fB (free_2_05 v0 v1 v2))) h3

/-! ## When a and b are separated -/

omit K sup in
/-- (θd ⊃ p) . (∼θd ⊃ q). -/
abbrev record (θ p q : F) : F := (θ ⇒ shift p) & (.neg θ ⇒ shift q)

theorem sep_two (C : Cases G D) {u θ : F} (hu : Body G u) (ou : GenX.Uses 0 u) (hθ : Body G θ) (l : Plain θ) {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind)
    (ta : D (at' a u ∨' at' a u ⇒ at' a u)) (tb : D (at' b u ∨' at' b u ⇒ at' b u)) (oθ : GenX.Uses 0 θ) :
    D (at' a θ ⇒ .neg (at' b θ) ⇒ (at' a u ∨' at' b u ⇒ ex u)) := by
  have L := Log.of K sup
  have fE := Fine.bind exist hu ou
  have x := hu.at' ha; have y := hu.at' hb
  let P := at' a u; let R := at' b u
  have x : Fine G P := x
  have y : Fine G R := y
  let f := record θ P R
  have bf : Body G f := by
    have sx := Body.shift x; have sy := Body.shift y
    exact ((hθ.neg.disj sx).neg.disj (hθ.neg.neg.disj sy).neg).neg
  have of : GenX.Uses 0 f := .inl (.inl oθ)
  have fF := Fine.bind exist bf of
  have el : ∀ {d}, G d = some .ind → El G (at' d θ) := fun h => ⟨hθ.at' h, S10E.inst_plain l _⟩
  have ef : ∀ d, at' d f = ((at' d θ ⇒ P) & (.neg (at' d θ) ⇒ R)) := fun d => by
    show F.neg (disj (.neg (disj _ (at' d (shift P)))) (.neg (disj _ (at' d (shift R))))) = _
    rw [show at' d (shift P) = P from open_shift _ _, show at' d (shift R) = R from open_shift _ _]
    rfl
  -- what `record` says at a name d
  have i1 : ∀ {d}, G d = some .ind → D (at' d θ ⇒ P ⇒ at' d f) := fun {d} h => by
    have t := (el h).fine; rw [ef]
    exact L.comm x t (by fine) (L.both x t (by fine) (by fine) (L.pc t x x x (free_2_02 v0 v1)) (L.pc t y y y (free_2_24 v0 v1)))
  have i2 : ∀ {d}, G d = some .ind → D (.neg (at' d θ) ⇒ R ⇒ at' d f) := fun {d} h => by
    have t := (el h).fine; rw [ef]
    exact L.both (by fine) y (by fine) (by fine) (L.pc t x x x (free_2_21 v0 v1)) (L.pc t.neg y y y (free_2_02 v0 v1))
  have e1 : ∀ {d}, G d = some .ind → D (at' d θ ⇒ at' d f ⇒ P) := fun {d} h => by
    have t := (el h).fine; rw [ef]
    exact L.comm (by fine) t x (L.pc (p := at' d θ ⇒ P) (q := .neg (at' d θ) ⇒ R) (by fine) (by fine) x x (free_3_26 v0 v1))
  have e2 : ∀ {d}, G d = some .ind → D (.neg (at' d θ) ⇒ at' d f ⇒ R) := fun {d} h => by
    have t := (el h).fine; rw [ef]
    exact L.comm (by fine) t.neg y (L.pc (p := at' d θ ⇒ P) (q := .neg (at' d θ) ⇒ R) (by fine) (by fine) x x (free_3_27 v0 v1))
  -- ∗1·2 at the record, and from the record to (∃x).φx: here `Cases` is used
  have tf : ∀ {d}, G d = some .ind → D (at' d f ∨' at' d f ⇒ at' d f) := fun {d} h => by
    have fd := bf.at' h
    refine C _ _ (el h) (by fine) ?_ ?_
    · have N := hypD K sup (el h)
      exact N.syl (by fine) (by fine) fd (N.mono_disj fd fd x x (e1 h) (e1 h)) (N.syl (by fine) x fd (L.weak (el h).fine (by fine) ta) (i1 h))
    · have N := hypD K sup (el h).neg
      exact N.syl (by fine) (by fine) fd (N.mono_disj fd fd y y (e2 h) (e2 h)) (N.syl (by fine) y fd (L.weak (el h).neg.fine (by fine) tb) (i2 h))
  have out : ∀ {d}, G d = some .ind → D (at' d f ⇒ ex u) := fun {d} h => by
    have fd := bf.at' h
    refine C _ _ (el h) (by fine) ?_ ?_
    · exact (hypD K sup (el h)).syl fd x fE (e1 h) (L.weak (el h).fine (by fine) (K.exI ha hu))
    · exact (hypD K sup (el h).neg).syl fd y fE (e2 h) (L.weak (el h).neg.fine (by fine) (K.exI hb hu))
  -- under θa and ∼θb
  have A := el ha; have B := (el hb).neg
  have fA := A.fine; have fB := B.fine
  let V : F → Prop := fun p => D (at' a θ ⇒ .neg (at' b θ) ⇒ p)
  have LV : Log G V := (hypD K sup A).under B (L.weak fA (by fine) (dupD K B.neg))
  have CV : Cases G V := fun ψ p hψ hp h k => by
    have d := hψ.fine
    have LA := hypD K sup A
    exact Cases.under K sup C A ψ (.neg (at' b θ) ⇒ p) hψ (by fine) (LA.comm fB d hp h) (LA.comm fB d.neg hp k)
  have up : ∀ {p}, Fine G p → D p → V p := fun hp h => L.weak fA (by fine) (L.weak fB hp h)
  have atA : V (at' a θ) := L.pc fA fB fA fA (free_2_02 v1 v0)
  have atB : V (.neg (at' b θ)) := L.weak fA (by fine) (L.id fB)
  obtain ⟨d, hd, fr⟩ := sup (disj (at' a θ ⇒ .neg (at' b θ) ⇒ (P ∨' R ⇒ ex u)) (shift (ex f) ⇒ f))
  have fd := bf.at' hd
  have fT : Fine G (P ∨' R ⇒ ex u) := by fine
  -- φa ∨ φb gives the record at d, or at one of a, b
  have split : V (P ∨' R ⇒ at' d f ∨' ex f) := by
    have t := el hd; have ft := t.fine
    have gA : V (P ⇒ ex f) := LV.syl x (bf.at' ha) fF (LV.mp fA (by have := bf.at' ha; fine) atA (up (by have := bf.at' ha; fine) (i1 ha))) (up (by have := bf.at' ha; fine) (K.exI ha bf))
    have gB : V (R ⇒ ex f) := LV.syl y (bf.at' hb) fF (LV.mp fB (by have := bf.at' hb; fine) atB (up (by have := bf.at' hb; fine) (i2 hb))) (up (by have := bf.at' hb; fine) (K.exI hb bf))
    have dupV : ∀ {ψ}, El G ψ → V (.neg ψ ∨' .neg ψ ⇒ .neg ψ) := fun h => up (by have := h.fine; fine) (dupD K h.neg)
    refine CV _ _ t (by fine) ?_ ?_
    · have N := LV.under t (dupV t)
      exact N.mono_disj x y fd fF (up (by fine) (i1 hd)) (LV.weak ft (by fine) gB)
    · have N := LV.under t.neg (dupV t.neg)
      exact N.syl (by fine) (by fine) (by fine) (N.mono_disj x y fF fd (LV.weak ft.neg (by fine) gA) (up (by fine) (i2 hd)))
        (N.pc fF fd fd fd (.perm v0 v1))
  -- (∃f ⊃ f d) carries the second alternative back to d
  have main : V ((ex f ⇒ at' d f) ⇒ (P ∨' R ⇒ ex u)) := by
    have c1 : V (P ∨' R ⇒ (ex f ⇒ at' d f) ⇒ at' d f ∨' at' d f) :=
      LV.syl (by fine) (by fine) (by fine) split (LV.pc fd fF fd fd (free_2_8 v0 v1 v2))
    have c2 := LV.post (by fine) (by fine) (by fine) fE c1 (LV.syl (by fine) fd fE (up (by fine) (tf hd)) (up (by fine) (out hd)))
    exact LV.comm (by fine) (by fine) fE c2
  refine K.mp (drink_ex K sup bf of) (K.exE hd (fun o => fr (.inl o)) (fun o => fr (.inr o)) (.inr of) ?_)
  have e3 : at' d (shift (ex f) ⇒ f) = (ex f ⇒ at' d f) := congrArg (fun t => F.disj (.neg t) (at' d f)) (open_shift _ _)
  rw [e3]
  exact L.comm fA (by fine) (by fine) ((hypD K sup A).comm fB (by fine) fT main)

/-! ## ∗1·2 from proof by cases on an elementary proposition -/

omit K sup in
theorem act_same (t : T) : ∀ (k : Nat) (s d : Action), s.name = d.name → (∀ i, i ≠ k → s.idx i = d.idx i) → ¬ GenX.UsesT k t → act s t = act d t := by
  induction t with
  | free y => exact fun _ _ _ h _ _ => congrFun h y
  | bound i => exact fun _ _ _ _ h o => h i o
  | app f a ih jh => exact fun k s d h g o => congrArg₂ T.app (ih k s d h g fun x => o (.inl x)) (jh k s d h g fun x => o (.inr x))
  | all a t ih =>
    intro k s d h g o
    exact congrArg (T.all a) (ih (k+1) _ _ (funext fun y => congrArg liftT (congrFun h y))
      (fun i ne => match i with | 0 => rfl | i+1 => congrArg liftT (g i fun e => ne (congrArg Nat.succ e))) o)
omit K sup in
theorem apply_same (u : F) : ∀ (k : Nat) (s d : Action), s.name = d.name → (∀ i, i ≠ k → s.idx i = d.idx i) → ¬ GenX.Uses k u → applyF s u = applyF d u := by
  induction u with
  | atom t => exact fun k s d h g o => congrArg F.atom (act_same t k s d h g o)
  | neg _ ih => exact fun k s d h g o => congrArg F.neg (ih k s d h g o)
  | disj _ _ ih jh =>
    intro k s d h g o
    change F.disj _ _ = F.disj _ _
    rw [ih k s d h g fun x => o (.inl x), jh k s d h g fun x => o (.inr x)]
  | bind q a _ ih =>
    intro k s d h g o
    exact congrArg (F.bind q a) (ih (k+1) _ _ (funext fun y => congrArg liftT (congrFun h y))
      (fun i ne => match i with | 0 => rfl | i+1 => congrArg liftT (g i fun e => ne (congrArg Nat.succ e))) o)
omit K sup in
/-- With an idle variable, the values at a and at b are the same. -/
theorem idle_same (a b : Nat) (u : F) (o : ¬ GenX.Uses 0 u) : at' a u = at' b u :=
  apply_same u 0 _ _ rfl (fun i ne => match i with | 0 => (ne rfl).elim | _+1 => rfl) o

/-- φa ∨ φb .⊃. (∃x).φx, for the values of one matrix. -/
theorem two_of_cases (C : Cases G D) {u : F} (hu : Body G u) (ou : GenX.Uses 0 u) (t : ∀ c, G c = some .ind → D (at' c u ∨' at' c u ⇒ at' c u)) {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) :
    D (at' a u ∨' at' b u ⇒ ex u) := by
  have L := Log.of K sup
  have x := hu.at' ha; have y := hu.at' hb
  have fE := Fine.bind exist hu ou
  refine sep K sup C ha hb _ u _ (Nat.le_refl _) hu (by fine) (fun θ hθ l => ?_) ?_
  · by_cases o : GenX.Uses 0 θ
    · exact sep_two K sup C hu ou hθ l ha hb (t a ha) (t b hb) o
    · have e := idle_same a b θ o
      have z := hθ.at' ha
      rw [← e]
      exact L.pc z (q := at' a u ∨' at' b u ⇒ ex u) (by fine) z z (free_2_24 v0 v1)
  · have h : D ((at' a u ⇒ at' b u) ⇒ at' a u ∨' at' b u ⇒ at' b u ∨' at' b u) := L.pc x y y y (free_2_38 v2 v0 v1)
    exact L.post (by fine) (by fine) (by fine) fE h (L.syl (by fine) y fE (t b hb) (K.exI hb hu))

/-- **∗1·2 at every admissible formula, from cases on an elementary proposition.** -/
theorem taut_of_cases (C : Cases G D) : ∀ n (p : F), qc p ≤ n → Fine G p → D (p ∨' p ⇒ p) := by
  intro n
  induction n with
  | zero => exact fun p h o => K.ofX (.base (.pm12 (plain_of (Nat.le_zero.mp h) o.good.adm) o.ready))
  | succ n ih =>
    intro p h o
    rcases Nat.eq_zero_or_pos (qc p) with e | e
    · exact K.ofX (.base (.pm12 (plain_of e o.good.adm) o.ready))
    obtain ⟨q, k, W, s⟩ := extract p e
    obtain ⟨r, g, c⟩ := esteps_all s o.ready o.good
    refine foldX K (ESteps.con s) ?_
    have hk : k = .ind := g.ind.1
    subst hk
    have fW : Fine G (.bind q .ind W) := ⟨r, g⟩
    have ⟨hW, u⟩ := body_of fW
    have t : ∀ c, G c = some .ind → D (at' c W ∨' at' c W ⇒ at' c W) := fun c hc =>
      ih _ (by rw [qc_apply]; have : qc W + 1 = qc p := ‹_›; omega) (hW.at' hc)
    obtain ⟨z, hz, f⟩ := sup W
    have hz' := hW.at' hz
    cases q with
    | univ =>
      have sp := K.spec sup hz hW u
      exact K.genI hz (fun o => o.elim f f) f u (K.syl sup (fW.disj fW) (hz'.disj hz') hz' (K.mono_disj sup fW fW hz' hz' sp sp) (t z hz))
    | exist =>
      have uu : GenX.Uses 0 (W ∨' W) := .inl u
      have two : Two G D W W := fun a b ha hb => K.syl sup ((hW.at' ha).disj (hW.at' hb)) fW (Fine.bind exist (hW.disj hW) uu) (two_of_cases K sup C hW u t ha hb)
        (K.mono_ex sup hz f (fun o => o.elim f f) hW (hW.disj hW) u uu ((Log.of K sup).pc hz' hz' hz' hz' (free_2_2 v0 v0)))
      exact K.syl sup (fW.disj fW) (Fine.bind exist (hW.disj hW) uu) fW (medial_of_two K sup hW hW u u two)
        (K.mono_ex sup hz (fun o => o.elim f f) f (hW.disj hW) hW uu u (t z hz))
end

section
variable (K : Full2 G D) (sup : GenX.Supply G)
include K sup
/-- The converse: cases are one application of ∗1·2. -/
theorem cases_of_taut : Cases G D := fun _ _ hχ hp h k =>
  K.kit.mp (K.kit.id' sup hχ.fine) (cases' K sup hχ.fine.neg hχ.fine hp k h)
theorem known_of_taut : Known G D := fun χ u a b hχ hu ou ha hb => by
  have L := Log.of K.kit sup
  have c := hχ.fine; have x := hu.at' ha; have y := hu.at' hb
  have fE := Fine.bind exist hu ou
  exact cases' K sup (by fine) (by fine) fE
    (L.syl (by fine) x fE (L.pc c x x x (free_3_27 v0 v1)) (K.kit.exI ha hu))
    (L.syl (by fine) y fE (L.pc c.neg y y y (free_3_27 v0 v1)) (K.kit.exI hb hu))
end

section
variable (K : Kit G D) (sup : GenX.Supply G)
include K sup
/-- Cases from the one scheme `Known`. The value a with (∃x).φx ⊃ φa is taken twice,
    once for χ and once for ∼χ. -/
theorem cases_of_known (N : Known G D) : ∀ n (χ p : F), qc p ≤ n → El G χ → Fine G p → D (χ ⇒ p) → D (.neg χ ⇒ p) → D p := by
  have L := Log.of K sup
  have base : ∀ χ p, Plain p → El G χ → Fine G p → D (χ ⇒ p) → D (.neg χ ⇒ p) → D p := fun χ p l hχ hp h k => by
    have c := hχ.fine
    -- χ ∨ ∼χ to p ∨ p, both elementary
    exact L.mp (by fine) hp (L.mp (by fine) (by fine) (L.id c) (L.mono_disj c.neg c hp hp k h)) (dupD K ⟨hp, l⟩)
  intro n
  induction n with
  | zero => exact fun χ p h hχ hp => base χ p (plain_of (Nat.le_zero.mp h) hp.good.adm) hχ hp
  | succ n ih =>
    intro χ p hn hχ hp h k
    rcases Nat.eq_zero_or_pos (qc p) with e | e
    · exact base χ p (plain_of e hp.good.adm) hχ hp h k
    obtain ⟨q, i, W, st⟩ := extract p e
    obtain ⟨r, g, c⟩ := esteps_all st hp.ready hp.good
    have hi : i = .ind := g.ind.1
    subst hi
    have fW : Fine G (.bind q .ind W) := ⟨r, g⟩
    have ⟨hW, u⟩ := body_of fW
    have fχ := hχ.fine
    have s := steps_to K sup st fW
    refine L.mp fW hp ?_ s.2
    have h := L.syl fχ hp fW h s.1
    have k := L.syl fχ.neg hp fW k s.1
    cases q with
    | univ =>
      obtain ⟨z, hz, f⟩ := sup W
      have hz' := hW.at' hz
      have sp := K.spec sup hz hW u
      have := ih χ (at' z W) (by rw [qc_apply]; have : qc W + 1 = qc p := c; omega) hχ hz' (L.syl fχ fW hz' h sp) (L.syl fχ.neg fW hz' k sp)
      exact K.all hz f u this
    | exist =>
      have half : ∀ ψ, El G ψ → D (ψ ⇒ ex W) → ∀ z, G z = some .ind → D ((ex W ⇒ at' z W) ⇒ ψ ⇒ (ψ & at' z W)) := fun ψ hψ h z hz => by
        have hz' := hW.at' hz; have d := hψ.fine
        have M := hypD K sup hψ
        refine L.comm d (by fine) (by fine) ?_
        have a : D (ψ ⇒ (ex W ⇒ at' z W) ⇒ at' z W) := M.mp fW (by fine) h (L.weak d (by fine) (L.pc fW hz' hz' hz' (free_2_27 v0 v1)))
        exact M.syl (by fine) hz' (by fine) a (M.mp d (by fine) (L.id d) (L.weak d (by fine) (L.pc d hz' hz' hz' (free_3_2 v0 v1))))
      let f : F := shift (ex W) ⇒ W
      have dr : D (ex f) := drink_ex K sup hW u
      have bf : Body G f := (Body.shift fW).neg.disj hW
      have ef : ∀ z, at' z f = (ex W ⇒ at' z W) := fun z => congrArg (fun t => F.disj (.neg t) (at' z W)) (open_shift _ _)
      obtain ⟨b, hb, fb⟩ := sup (disj (ex W) f)
      refine K.mp dr (K.exE hb (fun o => fb (.inl o)) (fun o => fb (.inr o)) (.inr u) ?_)
      rw [ef]
      have fRb : Fine G (ex W ⇒ at' b W) := fW.neg.disj (hW.at' hb)
      obtain ⟨a, ha, fa⟩ := sup (disj ((ex W ⇒ at' b W) ⇒ ex W) f)
      refine K.mp dr (K.exE ha (fun o => fa (.inl o)) (fun o => fa (.inr o)) (.inr u) ?_)
      rw [ef]
      have x := hW.at' ha; have y := hW.at' hb
      -- (∃x).φx ⊃ φa, (∃x).φx ⊃ φb, χ ∨ ∼χ
      have A := half χ hχ h a ha
      have B := half (.neg χ) hχ.neg k b hb
      have cA : Fine G (χ & at' a W) := by fine
      have cB : Fine G (.neg χ & at' b W) := by fine
      have B' : D (.neg χ ⇒ (ex W ⇒ at' b W) ⇒ (.neg χ & at' b W)) := L.comm fRb fχ.neg cB B
      -- from χ ⊃ X and ∼χ ⊃ (R ⊃ Y) to R ⊃ Y ∨ X
      have join : D ((ex W ⇒ at' a W) ⇒ (χ & at' a W) ∨' ((ex W ⇒ at' b W) ⇒ (.neg χ & at' b W))) := by
        have j1 : D ((χ ⇒ (χ & at' a W)) ⇒ (χ & at' a W) ∨' .neg χ) := L.pc fχ.neg cA cA cA (.perm v0 v1)
        have j2 : D ((χ & at' a W) ∨' .neg χ ⇒ (χ & at' a W) ∨' ((ex W ⇒ at' b W) ⇒ (.neg χ & at' b W))) := L.mono_disj cA fχ.neg cA (by fine) (L.id cA) B'
        exact L.syl (by fine) (by fine) (by fine) A (L.syl (by fine) (by fine) (by fine) j1 j2)
      -- X ∨ (∼R ∨ Y) to ∼R ∨ (X ∨ Y)
      have j3 : D ((χ & at' a W) ∨' ((ex W ⇒ at' b W) ⇒ (.neg χ & at' b W)) ⇒ (ex W ⇒ at' b W) ⇒ (χ & at' a W) ∨' (.neg χ & at' b W)) :=
        L.pc cA fRb.neg cB cB (.assoc v0 v1 v2)
      exact L.post (by fine) fRb (by fine) fW (L.syl (by fine) (by fine) (by fine) join j3) (N χ W a b hχ hW u ha hb)
end

/-- **The open question as proof by cases on an elementary proposition**, over any context
    with a supply of names. This does not decide it. -/
theorem case_forms (sup : GenX.Supply G) :
    ((∀ u, GTrace G u → XTrace G u) ↔ Cases G (XTrace G)) ∧ ((∀ u, GTrace G u → XTrace G u) ↔ Known G (XTrace G)) := by
  have t := (xtrace_forms (G := G) sup).1
  have back : Cases G (XTrace G) → ∀ u, GTrace G u → XTrace G u := fun C => t.mpr fun p o => taut_of_cases kitX sup C _ p (Nat.le_refl _) o
  exact ⟨⟨fun h => cases_of_taut ⟨kitX, fun {p} => t.mp h p⟩ sup, back⟩,
    ⟨fun h => known_of_taut ⟨kitX, fun {p} => t.mp h p⟩ sup, fun N => back fun χ p hχ hp => cases_of_known kitX sup N _ χ p (Nat.le_refl _) hχ hp⟩⟩
end M3.InM2

#print axioms M3.InM2.El.neg
#print axioms M3.InM2.Log.syl
#print axioms M3.InM2.Log.comm
#print axioms M3.InM2.Log.weak
#print axioms M3.InM2.Log.id
#print axioms M3.InM2.Log.post
#print axioms M3.InM2.Log.mono_disj
#print axioms M3.InM2.Log.both
#print axioms M3.InM2.Log.of
#print axioms M3.InM2.Log.under
#print axioms M3.InM2.dupD
#print axioms M3.InM2.hypD
#print axioms M3.InM2.Cases.under
#print axioms M3.InM2.unfold_ex
#print axioms M3.InM2.unfold_ex'
#print axioms M3.InM2.drink_all
#print axioms M3.InM2.drink_ex
#print axioms M3.InM2.estep_apply
#print axioms M3.InM2.esteps_apply
#print axioms M3.InM2.esteps_body
#print axioms M3.InM2.esteps_qc
#print axioms M3.InM2.foldX
#print axioms M3.InM2.steps_to
#print axioms M3.InM2.body_in
#print axioms M3.InM2.sep
#print axioms M3.InM2.sep_two
#print axioms M3.InM2.act_same
#print axioms M3.InM2.apply_same
#print axioms M3.InM2.idle_same
#print axioms M3.InM2.two_of_cases
#print axioms M3.InM2.taut_of_cases
#print axioms M3.InM2.cases_of_taut
#print axioms M3.InM2.known_of_taut
#print axioms M3.InM2.cases_of_known
#print axioms M3.InM2.case_forms
