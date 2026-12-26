import Research.M2.HistTable2

/-
CC-151, CC-152, CC-154 · ∗9·1 as the printed demonstrations of ∗9 use it.
Experimental, AI-drafted, pending review by Codex. No earlier calculus is changed.

PM 1910, p. 134, says that φx, ψx, p and q are to be elementary in ∗9. Line (3) of ∗9·21 and of ∗9·22,
p. 139, applies ∗9·1 to (∃y) : φx̂ ⊃ ψx̂ .⊃. φy ⊃ ψz. By ∗9·06 that is φx̂ ⊃ ψx̂ .⊃. (∃y) . φy ⊃ ψz, as line (5) writes
it. So the function is elementary in x, but for one part that does not contain x and is of the first order.
∗9·3, line (5), p. 140, uses ∗9·21 for φx̂ .∨. (y) . φy, where the case is the same.

`Prac`  : `HistX` with ∗9·1 at such functions, up to the definitions (`Apt`). **The historical
          practice calculus.** It is one reconstruction of the practice, not a rule that the text states.
`Line3` : `HistX` with ∗9·1 only at functions (∃y) . α(x) ∨ β(y), α and β elementary, the form of the two lines (3).

`Out 0 w` : x is in the scope of no quantifier of w.   `Flat w` : every quantifier of w stands before an
elementary matrix, so that the quantified parts are the "first-order propositions" of p. 133.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {S : F → F → Prop} {A : F → Prop} {p q r u v w a b : F} {x y z n : Nat} {k : Ty} {s : Action} {c : Q}

/-- The n-th bound variable is in the scope of no quantifier. -/
def Out : Nat → F → Prop
  | _, .atom _ => True
  | n, .neg p => Out n p
  | n, .disj p r => Out n p ∧ Out n r
  | n, .bind _ _ p => ¬ GenX.Uses (n+1) p
/-- Every quantifier stands before an elementary matrix. -/
def Flat : F → Prop
  | .atom _ => True
  | .neg p => Flat p
  | .disj p r => Flat p ∧ Flat r
  | .bind _ _ p => Plain p
/-- **The functions at which `Prac` allows ∗9·1.** The definitions lead from w to u, as from line (5) of ∗9·21 to line (3). -/
def Apt (u : F) : Prop := ∃ w, XSteps w u ∧ Out 0 w ∧ Flat w
/-- The functions of the two lines (3), and the elementary ones. -/
def Two (u : F) : Prop := Plain u ∨ ∃ (k : Ty) (a b : F), u = .bind exist k (disj a b) ∧ Plain a ∧ Plain b ∧ ¬ GenX.Uses 0 a ∧ ¬ GenX.Uses 1 b

abbrev Prac (G : Ctx) : F → Prop := HTrace XAtStep Apt G
abbrev Line3 (G : Ctx) : F → Prop := HTrace XAtStep Two G

theorem out_plain : ∀ {p : F}, Plain p → Out n p
  | .atom _, _ => trivial
  | .neg p, h => out_plain (p := p) h
  | .disj _ _, h => ⟨out_plain h.1, out_plain h.2⟩
  | .bind _ _ _, h => h.elim
theorem flat_plain : ∀ {p : F}, Plain p → Flat p
  | .atom _, _ => trivial
  | .neg p, h => flat_plain (p := p) h
  | .disj _ _, h => ⟨flat_plain h.1, flat_plain h.2⟩
  | .bind _ _ _, h => h.elim
theorem apt_plain (h : Plain u) : Apt u := ⟨u, .refl u, out_plain h, flat_plain h⟩
theorem out_idle (p : F) : ∀ {n}, ¬ GenX.Uses n p → Out n p := by
  induction p with
  | atom => exact fun _ => trivial
  | neg p ih => exact ih
  | disj p r ih jh => exact fun h => ⟨ih fun o => h (.inl o), jh fun o => h (.inr o)⟩
  | bind => exact id
theorem plain_un {p : F} (h : Plain p) : Plain (un p) := plain_sh (plainAct_open 0) h
theorem flat_apply {s : Action} (h : PlainAct s) : ∀ {p : F}, Flat p → Flat (applyF s p) := by
  intro p
  induction p generalizing s with
  | atom => exact fun _ => trivial
  | neg p ih => exact ih h
  | disj p r ih jh => exact fun f => ⟨ih h f.1, jh h f.2⟩
  | bind => exact fun f => plain_sh (plainAct_under h) f

theorem histX_line3 (h : HistX G p) : Line3 G p := h.mono id .inl
/-- **The two lines (3) are among the uses that `Prac` allows.** -/
theorem line3_prac (h : Line3 G p) : Prac G p := by
  refine h.mono id fun h => ?_
  rcases h with h | ⟨k, a, b, rfl, la, lb, ha, hb⟩
  · exact apt_plain h
  · refine ⟨disj (un a) (.bind exist k b), .step ?_ (.refl _), ⟨out_plain (plain_un la), hb⟩, flat_plain (plain_un la), lb⟩
    have := XAtStep.ext06 (a := k) (p := b) (r := un a)
    rwa [shift_eq ha] at this
theorem histX_prac (h : HistX G p) : Prac G p := line3_prac (histX_line3 h)
/-- Whatever functions are allowed, only valid formulas are proved. -/
theorem free_valid (d : HTrace XAtStep A G p) : Valid G p := by
  induction d with
  | pm12 a b => exact gtrace_valid (.base (.pm12 a b))
  | pm13 a b c d => exact gtrace_valid (.base (.pm13 a b c d))
  | pm14 a b c d => exact gtrace_valid (.base (.pm14 a b c d))
  | pm15 a b c d e f => exact gtrace_valid (.base (.pm15 a b c d e f))
  | pm16 a b c d e f => exact gtrace_valid (.base (.pm16 a b c d e f))
  | pm21 a b => exact gtrace_valid (.base (.pm21 a b))
  | pm91 _ b c => exact gtrace_valid (.base (.pm91 b c))
  | pm911 a => exact gtrace_valid (.base (.pm911 a))
  | detach _ _ ih jh => exact ih.mp jh
  | context s _ ih => exact (Valid.step s).mpr ih
  | unfoldDef s _ _ ih => exact (Valid.step s).mp ih
  | generalize a _ _ ih => exact ih.gen a

/-! ## What `Prac` cannot prove -/

mutual
/-- A variable whose quantifier comes out as ∃ is in the scope of no other quantifier. -/
def Ap : F → Prop
  | .atom _ => True
  | .neg p => Ap' p
  | .disj p r => Ap p ∧ Ap r
  | .bind .exist _ p => Out 0 p ∧ Ap p
  | .bind .univ _ p => Ap p
/-- The same for the negation of the formula. -/
def Ap' : F → Prop
  | .atom _ => True
  | .neg p => Ap p
  | .disj p r => Ap' p ∧ Ap' r
  | .bind .univ _ p => Out 0 p ∧ Ap' p
  | .bind .exist _ p => Ap' p
end
theorem out_under (s : Action) (p : F) : Out 0 (applyF (under s) p) ↔ Out 0 p := by
  induction p with
  | atom => exact Iff.rfl
  | neg p ih => exact ih
  | disj p r ih jh => exact and_congr ih jh
  | bind c k p =>
    refine not_congr ((usesF_act fun y o => uses_lift0 (uses_lift.mp o)).trans ⟨fun ⟨i, h, e⟩ => ?_, fun h => ⟨1, h, rfl⟩⟩)
    match i, h, e with
    | 0, _, e => cases (e : 0 = 1)
    | 1, h, _ => exact h
    | i+2, _, e => exact (uses_lift0 (uses_lift.mp e)).elim
theorem ap_apply (p : F) : ∀ s, (Ap (applyF s p) ↔ Ap p) ∧ (Ap' (applyF s p) ↔ Ap' p) := by
  induction p with
  | atom => exact fun _ => ⟨Iff.rfl, Iff.rfl⟩
  | neg p ih => exact fun s => ⟨(ih s).2, (ih s).1⟩
  | disj p r ih jh => exact fun s => ⟨and_congr (ih s).1 (jh s).1, and_congr (ih s).2 (jh s).2⟩
  | bind c k p ih =>
    intro s
    cases c with
    | univ => exact ⟨(ih _).1, and_congr (out_under s p) (ih _).2⟩
    | exist => exact ⟨and_congr (out_under s p) (ih _).1, (ih _).2⟩
theorem ap_plain : ∀ {p : F}, Plain p → Ap p ∧ Ap' p
  | .atom _, _ => ⟨trivial, trivial⟩
  | .neg p, h => ⟨(ap_plain (p := p) h).2, (ap_plain (p := p) h).1⟩
  | .disj _ _, h => ⟨⟨(ap_plain h.1).1, (ap_plain h.2).1⟩, (ap_plain h.1).2, (ap_plain h.2).2⟩
  | .bind _ _ _, h => h.elim
theorem ap_go (p : F) : (Ap p → Ap (go univ k p) ∧ (Out 0 p → Ap (go exist k p))) ∧
    (Ap' p → Ap' (go exist k p) ∧ (Out 0 p → Ap' (go univ k p))) := by
  induction p with
  | atom => exact ⟨fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩, fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | bind => exact ⟨fun h => ⟨h, fun e => ⟨e, h⟩⟩, fun h => ⟨h, fun e => ⟨e, h⟩⟩⟩
  | disj p r ih jh =>
    have up := fun q => ap_apply q (openA (free 0))
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]
        exact ⟨fun h => ⟨h, fun e => ⟨e, h⟩⟩, fun h => ⟨h, fun e => ⟨e, h⟩⟩⟩
      · simp only [go, hp, hr, ite_true, ite_false]
        exact ⟨fun h => ⟨⟨(ih.1 h.1).1, (up r).1.mpr h.2⟩, fun e => ⟨(ih.1 h.1).2 e.1, (up r).1.mpr h.2⟩⟩,
          fun h => ⟨⟨(ih.2 h.1).1, (up r).2.mpr h.2⟩, fun e => ⟨(ih.2 h.1).2 e.1, (up r).2.mpr h.2⟩⟩⟩
    · simp only [go, hp, ite_false]
      exact ⟨fun h => ⟨⟨(up p).1.mpr h.1, (jh.1 h.2).1⟩, fun e => ⟨(up p).1.mpr h.1, (jh.1 h.2).2 e.2⟩⟩,
        fun h => ⟨⟨(up p).2.mpr h.1, (jh.2 h.2).1⟩, fun e => ⟨(up p).2.mpr h.1, (jh.2 h.2).2 e.2⟩⟩⟩
theorem ap_sink (p : F) : (Ap p → Ap (sink univ k p) ∧ (Out 0 p → Ap (sink exist k p))) ∧
    (Ap' p → Ap' (sink exist k p) ∧ (Out 0 p → Ap' (sink univ k p))) := by
  unfold sink
  split
  · exact ap_go p
  · exact ⟨fun h => ⟨(ap_apply p _).1.mpr h, fun _ => (ap_apply p _).1.mpr h⟩, fun h => ⟨(ap_apply p _).2.mpr h, fun _ => (ap_apply p _).2.mpr h⟩⟩
theorem ap_inner : ∀ {p : F}, Flat p → Ap (inner p) ∧ Ap' (inner p)
  | .atom _, _ => ⟨trivial, trivial⟩
  | .neg p, h => ⟨(ap_inner (p := p) h).2, (ap_inner (p := p) h).1⟩
  | .disj _ _, h => ⟨⟨(ap_inner h.1).1, (ap_inner h.2).1⟩, (ap_inner h.1).2, (ap_inner h.2).2⟩
  | .bind c k p, h => by
    simp only [inner, inner_plain (show Plain p from h)]
    have o : Out 0 p := out_plain h
    have a := (ap_sink (k := k) p).1 (ap_plain h).1
    have b := (ap_sink (k := k) p).2 (ap_plain h).2
    cases c with
    | univ => exact ⟨a.1, b.2 o⟩
    | exist => exact ⟨a.2 o, b.1⟩
theorem out_inner : ∀ {p : F} {n}, Out n p → Out n (inner p)
  | .atom _, _, _ => trivial
  | .neg p, _, h => out_inner (p := p) h
  | .disj _ _, _, h => ⟨out_inner h.1, out_inner h.2⟩
  | .bind c k p, n, h => out_idle _ fun o => h ((inner_uses (.bind c k p) n).mp o)
theorem inner_steps (s : XSteps u w) : inner u = inner w := by
  induction s with
  | refl => rfl
  | step e _ ih => exact (inner_step e).trans ih

/-- **What every theorem of `Prac` is like:** in the pushed-in form, a variable whose quantifier comes out as ∃ is
    in the scope of no other quantifier. -/
theorem prac_ap (h : Prac G p) : Ap (inner p) := by
  have np : ∀ {p}, Plain p → Ap (inner p) := fun h => by rw [inner_plain h]; exact (ap_plain h).1
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | pm91 a _ _ =>
    obtain ⟨w, s, o, f⟩ := a
    simp only [inner, inner_apply, ← inner_steps s]
    exact ⟨(ap_apply _ _).2.mpr (ap_inner f).2, ((ap_sink _).1 (ap_inner f).1).2 (out_inner o)⟩
  | pm911 f =>
    have a := f.elementary
    simp only [inner, f.leftEq, f.rightEq, inner_apply, inner_plain a]
    exact ⟨⟨(ap_apply _ _).2.mpr (ap_plain a).2, (ap_apply _ _).2.mpr (ap_plain a).2⟩, ((ap_sink _).1 (ap_plain a).1).2 (out_plain a)⟩
  | detach _ _ _ jh => exact jh.2
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    show Ap (sink univ _ (inner (abstractF _ _)))
    rw [inner_apply]; exact ((ap_sink _).1 ((ap_apply _ _).1.mpr ih)).1

end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.out_plain
#print axioms M2.SectionB.Hist.flat_plain
#print axioms M2.SectionB.Hist.apt_plain
#print axioms M2.SectionB.Hist.out_idle
#print axioms M2.SectionB.Hist.plain_un
#print axioms M2.SectionB.Hist.flat_apply
#print axioms M2.SectionB.Hist.histX_line3
#print axioms M2.SectionB.Hist.line3_prac
#print axioms M2.SectionB.Hist.histX_prac
#print axioms M2.SectionB.Hist.free_valid
#print axioms M2.SectionB.Hist.out_under
#print axioms M2.SectionB.Hist.ap_apply
#print axioms M2.SectionB.Hist.ap_plain
#print axioms M2.SectionB.Hist.ap_go
#print axioms M2.SectionB.Hist.ap_sink
#print axioms M2.SectionB.Hist.ap_inner
#print axioms M2.SectionB.Hist.out_inner
#print axioms M2.SectionB.Hist.inner_steps
#print axioms M2.SectionB.Hist.prac_ap
