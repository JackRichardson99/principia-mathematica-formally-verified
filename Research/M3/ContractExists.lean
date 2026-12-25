import Research.M3.XTraceQuestion
import Research.M2.Star11Full
/-
CC-117 · ∗1·2 in `XTrace` at formulas (x)…(∃y)… with an elementary matrix.
Experimental, AI-drafted, pending review by Codex. M2 is not changed.

`XTrace` assumes ∗1·2 for elementary p only. It is proved here for every p that the
scope definitions bring to the form (x₁)…(xₘ)(∃y₁)…(∃yₙ) . elementary, for all m and n.
This settles the case (∃x)(∃w)A(x, w), named as open in
`CONSERVATIVITY-STAR-9-11.md` (CL-096), and with it the general ∗9·11 at matrices
(∃y₁)…(∃yₙ) . elementary.

The idea. From φ(a, c) ∨ φ(b, d) infer φ(a, c) ∨ φ(a, d) .∨. φ(b, c) ∨ φ(b, d). The
matrix φ(x, c) ∨ φ(x, d) is elementary, so the elementary ∗9·11 gives (∃x) . φ(x, c) ∨
φ(x, d). The two values of y are both kept until x has been found. No contraction of a
quantified formula is made: every quantifier is moved to the front by the scope
definitions first.

What is left of the question whether `GTrace` is stronger than `XTrace`: ∗1·2 at
(∃x)(y)φ(x, y) and beyond. The method stops there, since d in φ(b, d) is then chosen
after b, and one x must serve both.
-/
namespace M3.InM2
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Quant
open T F Q M2.SectionB.Scope921 M2.SectionB.XScope M2.SectionB.GenX M2.SectionB.GenC M2.SectionB.GenP M2.SectionB.SupS M2.SectionB.G911X
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop}

/-- (∃y₁)…(∃yₙ) before an elementary matrix. -/
inductive Exs : Nat → F → Prop
  | plain {u : F} : Plain u → Exs 0 u
  | ex {n : Nat} {u : F} : Exs n u → Exs (n+1) (.bind exist .ind u)
/-- (x₁)…(xₘ)(∃y₁)…(∃yₙ) before an elementary matrix. -/
inductive AllExs : F → Prop
  | exs {n : Nat} {u : F} : Exs n u → AllExs u
  | all {u : F} : AllExs u → AllExs (.bind univ .ind u)

theorem plain_apply {u : F} (h : Plain u) {s : Action} (k : PlainAct s) : Plain (applyF s u) := by
  induction u with
  | atom => exact plain_act h k
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim
theorem Exs.apply {n : Nat} {u : F} (h : Exs n u) : ∀ {s : Action}, PlainAct s → Exs n (applyF s u) := by
  induction h with
  | plain h => exact fun k => .plain (plain_apply h k)
  | ex _ ih => exact fun k => .ex (ih (plainAct_under k))
theorem AllExs.apply {u : F} (h : AllExs u) : ∀ {s : Action}, PlainAct s → AllExs (applyF s u) := by
  induction h with
  | exs h => exact fun k => .exs (h.apply k)
  | all _ ih => exact fun k => .all (ih (plainAct_under k))

/-- φ(x, y) with a name for y; x stays bound. -/
theorem open_two (a y : Nat) (V : F) : at' a (at' y V) = at' y (applyF (under (openA (free a))) V) := by
  let k : Action := ⟨free, fun | 0 => free y | 1 => free a | i+2 => bound i⟩
  have h1 : at' a (at' y V) = applyF k V := comp_formula ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | i+2 => rfl⟩ V
  have h2 : at' y (applyF (under (openA (free a))) V) = applyF k V := comp_formula ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | i+2 => rfl⟩ V
  rw [h1, h2]
/-- A matrix (∃y).φ(x, y), and φ(x, c). -/
theorem body_two {V : F} {y : Nat} (hy : G y = some .ind) (h : Body G (.bind exist .ind V)) (o : GenX.Uses 0 (.bind exist .ind V)) : Body G (at' y V) ∧ GenX.Uses 0 (at' y V) :=
  ⟨⟨⟨open_ty (B := push .ind emptyB) (Has.var hy) h.body.1, open_scope (n := 1) trivial h.body.2⟩,
    ⟨adm_apply (p := V) h.good.adm (plainAct_open y), nonvac_apply h.good.nonvac.2 _, ind_apply h.good.ind.2 _⟩⟩, uses_apply o rfl⟩
/-- Two matrices, two instances: φa ∨ ψb .⊃. (∃x) . φx ∨ ψx. -/
def Two (G : Ctx) (D : F → Prop) (u v : F) : Prop := ∀ a b, G a = some .ind → G b = some .ind →
  D (impliesF (disj (at' a u) (at' b v)) (.bind exist .ind (disj u v)))

section
variable (K : Kit G D) (sup : GenX.Supply G)
include K sup
theorem left2 {p q : F} (hp : Fine G p) (hq : Fine G q) : D (impliesF p (disj p q)) := K.pc sup hp hq hp hp (free_2_2 v0 v1)
theorem right2 {p q : F} (hp : Fine G p) (hq : Fine G q) : D (impliesF q (disj p q)) := K.pc sup hp hq hp hp (.add v0 v1)

theorem two_plain {u v : F} (hu : Body G u) (hv : Body G v) (pu : Plain u) (pv : Plain v) (o : GenX.Uses 0 u) : Two G D u v := by
  intro a b ha hb
  have h : D (impliesF (disj (at' a (disj u v)) (at' b (disj u v))) (.bind exist .ind (disj u v))) :=
    K.ofX (.base (.pm911 ⟨ha, hb, ⟨pu, pv⟩, (hu.disj hv).body, rfl, rfl⟩))
  have a1 := hu.at' ha; have a2 := hv.at' ha; have b1 := hu.at' hb; have b2 := hv.at' hb
  exact K.syl sup (a1.disj b2) ((a1.disj a2).disj (b1.disj b2)) (Fine.bind exist (hu.disj hv) (.inl o))
    (K.mono_disj sup a1 b2 (a1.disj a2) (b1.disj b2) (left2 K sup a1 a2) (right2 K sup b1 b2)) h
/-- One (∃y) is added on the left. -/
theorem two_left {V v : F} (hV : Body G (.bind exist .ind V)) (oV : GenX.Uses 0 (.bind exist .ind V)) (hv : Body G v)
    (ih : ∀ y, G y = some .ind → Two G D (at' y V) v) : Two G D (.bind exist .ind V) v := by
  intro a b ha hb
  -- (∃y).φ(a, y) .∨. ψb is (∃y) . φ(a, y) ∨ ψb
  have f1 : Fine G (.bind exist .ind (applyF (under (openA (free a))) V)) := hV.at' ha
  have ⟨bA, oA⟩ := body_of f1
  have fb := hv.at' hb
  have fR : Fine G (.bind exist .ind (disj (.bind exist .ind V) v)) := Fine.bind exist (hV.disj hv) (.inl oV)
  have oS : GenX.Uses 0 (disj (applyF (under (openA (free a))) V) (shift (at' b v))) := .inl oA
  obtain ⟨y, hy, fr⟩ := sup (disj (disj (.bind exist .ind (disj (.bind exist .ind V) v)) (disj (applyF (under (openA (free a))) V) (shift (at' b v)))) V)
  refine K.step (.left (.negative .ext05)) (K.exE hy (fun o => fr (.inl (.inl o))) (fun o => fr (.inl (.inr o))) oS ?_)
  have e : at' y (disj (applyF (under (openA (free a))) V) (shift (at' b v))) = disj (at' a (at' y V)) (at' b v) := by
    rw [open_two]; exact congrArg (F.disj _) (open_shift _ _)
  rw [e]
  have ⟨bY, oY⟩ := body_two hy hV oV
  obtain ⟨z, hz, fz⟩ := sup (disj (disj (at' y V) v) (.bind exist .ind V))
  have g1 := bY.at' hz; have g2 := hV.at' hz; have g3 := hv.at' hz
  have i : D (impliesF (at' z (at' y V)) (at' z (.bind exist .ind V))) := by
    rw [open_two]; exact K.exI hy (body_of (q := exist) g2).1
  exact K.syl sup ((bY.at' ha).disj fb) (Fine.bind exist (bY.disj hv) (.inl oY)) fR (ih y hy a b ha hb)
    (K.mono_ex sup hz (fun o => fz (.inl o)) (fun o => o.elim (fun o => fz (.inr o)) fun o => fz (.inl (.inr o))) (bY.disj hv) (hV.disj hv) (.inl oY) (.inl oV)
      (K.mono_disj sup g1 g3 g2 g3 i (K.id' sup g3)))
theorem two_swap {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (h : Two G D u v) : Two G D v u := by
  intro a b ha hb
  obtain ⟨z, hz, f⟩ := sup (disj u v)
  have perm : ∀ {p q : F}, Fine G p → Fine G q → D (impliesF (disj p q) (disj q p)) := fun hp hq => K.pc sup hp hq hp hp (.perm v0 v1)
  exact K.syl sup ((hv.at' ha).disj (hu.at' hb)) ((hu.at' hb).disj (hv.at' ha)) (Fine.bind exist (hv.disj hu) (.inr ou)) (perm (hv.at' ha) (hu.at' hb))
    (K.syl sup ((hu.at' hb).disj (hv.at' ha)) (Fine.bind exist (hu.disj hv) (.inl ou)) (Fine.bind exist (hv.disj hu) (.inr ou)) (h b a hb ha)
      (K.mono_ex sup hz f (fun o => f o.symm) (hu.disj hv) (hv.disj hu) (.inl ou) (.inr ou) (perm (hu.at' hz) (hv.at' hz))))
/-- **The law for all matrices (∃y₁)…(∃yₙ) . elementary.** -/
theorem two_exs : ∀ (n m : Nat) {u v : F}, Exs n u → Exs m v → Body G u → Body G v → GenX.Uses 0 u → GenX.Uses 0 v → Two G D u v
  | 0, 0, _, _, .plain pu, .plain pv, hu, hv, ou, _ => two_plain K sup hu hv pu pv ou
  | 0, m+1, _, _, eu, .ex ev, hu, hv, ou, ov => two_swap K sup hv hu ov <| two_left K sup hv ov hu fun y hy =>
      have ⟨h, o⟩ := body_two hy hv ov
      two_swap K sup hu h ou (two_exs 0 m eu (ev.apply (plainAct_open y)) hu h ou o)
  | n+1, m, _, _, .ex eu, ev, hu, hv, ou, ov => two_left K sup hu ou hv fun y hy =>
      have ⟨h, o⟩ := body_two hy hu ou
      two_exs n m (eu.apply (plainAct_open y)) ev h hv o ov

/-- (∃x).φx .∨. (∃x).ψx :⊃: (∃x) . φx ∨ ψx, from the law for two instances. -/
theorem medial_of_two {u v : F} (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (h : Two G D u v) :
    D (impliesF (disj (.bind exist .ind u) (.bind exist .ind v)) (.bind exist .ind (disj u v))) := by
  have fv := Fine.bind exist hv ov
  have fR : Fine G (.bind exist .ind (disj u v)) := Fine.bind exist (hu.disj hv) (.inl ou)
  obtain ⟨a, ha, f⟩ := sup (disj (.bind exist .ind (disj u v)) (disj u (shift (.bind exist .ind v))))
  refine K.step (.left (.negative .ext05)) (K.exE ha (fun o => f (.inl o)) (fun o => f (.inr o)) (.inl ou) ?_)
  have e : at' a (disj u (shift (.bind exist .ind v))) = disj (at' a u) (.bind exist .ind v) := congrArg (F.disj _) (open_shift _ _)
  rw [e]
  obtain ⟨b, hb, g⟩ := sup (disj (.bind exist .ind (disj u v)) (disj (shift (at' a u)) v))
  refine K.step (.left (.negative .ext06)) (K.exE hb (fun o => g (.inl o)) (fun o => g (.inr o)) (.inr ov) ?_)
  have e : at' b (disj (shift (at' a u)) v) = disj (at' a u) (at' b v) := congrArg (F.disj · (at' b v)) (open_shift _ _)
  rw [e]; exact h a b ha hb

/-- **∗1·2 at (∃y₁)…(∃yₙ) . elementary.** -/
theorem taut_exs : ∀ (n : Nat) {p : F}, Exs n p → Fine G p → D (impliesF (disj p p) p)
  | 0, _, .plain h, o => K.ofX (.base (.pm12 h o.ready))
  | n+1, _, .ex (u := u) h, o => by
    have ⟨hu, ou⟩ := body_of o
    obtain ⟨z, hz, f⟩ := sup u
    exact K.syl sup (o.disj o) (Fine.bind exist (hu.disj hu) (.inl ou)) o (medial_of_two K sup hu hu ou ou (two_exs K sup n n h h hu hu ou ou))
      (K.mono_ex sup hz (fun o => o.elim f f) f (hu.disj hu) hu (.inl ou) ou (taut_exs n (h.apply (plainAct_open z)) (hu.at' hz)))
/-- **∗1·2 at (x₁)…(xₘ)(∃y₁)…(∃yₙ) . elementary.** -/
theorem taut_allExs : ∀ (n : Nat) {p : F}, qc p ≤ n → AllExs p → Fine G p → D (impliesF (disj p p) p) := by
  intro n
  induction n with
  | zero =>
    intro p h _ o
    exact K.ofX (.base (.pm12 (plain_of (Nat.le_zero.mp h) o.good.adm) o.ready))
  | succ n ih =>
    intro p h k o
    cases k with
    | exs h => exact taut_exs K sup _ h o
    | @all u k =>
      have ⟨hu, ou⟩ := body_of o
      obtain ⟨z, hz, f⟩ := sup u
      have hz' := hu.at' hz
      have sp := K.spec sup hz hu ou
      exact K.genI hz (fun o => o.elim f f) f ou (K.syl sup (o.disj o) (hz'.disj hz') hz' (K.mono_disj sup o o hz' hz' sp sp)
        (ih (by rw [qc_apply]; exact Nat.le_of_succ_le_succ h) (k.apply (plainAct_open z)) hz'))
/-- **The same for every formula that the scope definitions bring to such a form.** -/
theorem taut_of_allExs {p w : F} (s : ESteps p w) (k : AllExs w) (o : Fine G p) : D (impliesF (disj p p) p) := by
  obtain ⟨r, g, _⟩ := esteps_all s o.ready o.good
  have back : ∀ {u w : F}, XSteps u w → D w → D u := fun s d => by
    induction s with
    | refl => exact d
    | step e _ ih => exact K.step e (ih d)
  exact back (ESteps.con s) (taut_allExs K sup _ (Nat.le_refl _) k ⟨r, g⟩)
end

/-- ∗1·2 in `XTrace` itself. -/
theorem xtrace_taut {p w : F} (sup : GenX.Supply G) (s : ESteps p w) (k : AllExs w) (o : Fine G p) : XTrace G (impliesF (disj p p) p) :=
  taut_of_allExs kitX sup s k o
/-- **∗9·11 in `XTrace` at every matrix (∃y₁)…(∃yₙ) . elementary**: φa ∨ φb .⊃. (∃x).φx. So the
    generalized ∗9·11 of `GTrace` adds nothing at these matrices. -/
theorem xtrace_911 {n : Nat} {W : F} (sup : GenX.Supply G) (h : Exs n W) (hW : Body G W) (o : GenX.Uses 0 W) {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) :
    XTrace G (impliesF (disj (at' a W) (at' b W)) (.bind exist .ind W)) := by
  have f := Fine.bind exist hW o
  have fa := hW.at' ha; have fb := hW.at' hb
  exact kitX.syl sup (fa.disj fb) (f.disj f) f (kitX.mono_disj sup fa fb f f (kitX.exI ha hW) (kitX.exI hb hW)) (taut_exs kitX sup _ (.ex h) f)
end M3.InM2

#print axioms M3.InM2.plain_apply
#print axioms M3.InM2.Exs.apply
#print axioms M3.InM2.AllExs.apply
#print axioms M3.InM2.open_two
#print axioms M3.InM2.body_two
#print axioms M3.InM2.left2
#print axioms M3.InM2.right2
#print axioms M3.InM2.two_plain
#print axioms M3.InM2.two_left
#print axioms M3.InM2.two_swap
#print axioms M3.InM2.two_exs
#print axioms M3.InM2.medial_of_two
#print axioms M3.InM2.taut_exs
#print axioms M3.InM2.taut_allExs
#print axioms M3.InM2.taut_of_allExs
#print axioms M3.InM2.xtrace_taut
#print axioms M3.InM2.xtrace_911
