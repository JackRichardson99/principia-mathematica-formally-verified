import Research.M2.TraceWhole
/-
Duet, DU-019, 29 December 2026. A check of the claim "Trace = XTrace" (trace-xtrace/lean, built on 6c63e1f).
1. The six statements written out again in the project's own terms, without the abbreviation `Tr`.
2. Their hypotheses are met, by formulas and a context that are given.
3. Two consequences that the write-up has on paper or not at all.
4. The hypothesis of `trace_xtrace` fails at `blocks`, so the gap called C1 is real there.
AI-drafted. Changes no file of the project.
-/
set_option linter.unusedSimpArgs false
namespace Duet.TX
open M2 M2.SectionB T F Q
open M2.SectionB.Quant (Fine)
open M2.SectionB.S10E M2.SectionB.Star10 M2.SectionB.GenC M2.SectionB.GenP
open M2.SectionB.G911X (GTrace)
open M2.SectionB.XScope (XTrace XAtStep)
open M2.SectionB.Hist (Valid ev inner Free gtrace_valid)
open M2.SectionB.Words (XIn)
open M2.SectionB.Scope921 M2.SectionB.GenX
open M2.SectionB.Obs (rel2)
variable {G : Ctx} {p u w : F}

/-! ### 1. The statements -/
example : Trace Obs.ctxO .original Hist.blocks := Words.blocks_trace
example (sup : GenX.Supply G) (e : XAtStep u w) (h : Fine G u) : Trace G .original u ↔ Trace G .original w := Words.step_iff sup e h
example (sup : GenX.Supply G) (e : XAtStep u w) (h : Fine G u) :
    Trace G .original (impliesF u w) ∧ Trace G .original (impliesF w u) := Words.step_imp sup e h
example (sup : GenX.Supply G) (h : Fine G p) (f : Free (inner p)) : Trace G .original p ↔ Valid G p := Words.trace_free sup h f
example (sup : GenX.Supply G) (h : Fine G p)
    (one : ∀ x y k, k ≠ .ind → Occurs x p → Occurs y p → G x = some k → G y = some k → x = y) :
    XTrace G p ↔ Trace G .original p := Words.trace_xtrace sup h one
example (sup : GenX.Supply G) (h : Fine G p) (d : XIn (· = .ind) G p) : Trace G .original p := Words.trace_xind sup h d
example {K : Ty → Prop} (sup : GenX.Supply G) (h : Fine G p)
    (one : ∀ x y k, k ≠ .ind → K k → Occurs x p → Occurs y p → G x = some k → G y = some k → x = y)
    (d : XIn K G p) : Trace G .original p := Words.trace_of_xin sup h one d

/-! ### 2. Hypotheses that are met -/
/-- One relation, name 1. All other names are individuals. -/
def ctx1 : Ctx := fun n => if n = 1 then some rel2 else some .ind
/-- At most one name of each type other than individuals. -/
def OneEach (G : Ctx) : Prop := ∀ x y k, k ≠ .ind → G x = some k → G y = some k → x = y

theorem one1 : OneEach ctx1 := by
  intro x y k hk hx hy
  unfold ctx1 at hx hy
  by_cases a : x = 1 <;> by_cases b : y = 1 <;> simp_all
  all_goals first | exact absurd hx.symm hk | exact absurd hy.symm hk

/-- (∃x, y) : A(x, y) ∨ (u, v).∼A(u, v), one half of `blocks`. -/
abbrev half : F := .bind .exist .ind (.bind .exist .ind
  (.disj (Obs.A (bound 1) (bound 0)) (.bind .univ .ind (.bind .univ .ind (.neg (Obs.A (bound 1) (bound 0)))))))

theorem supply1 : GenX.Supply ctx1 := fun p => by
  obtain ⟨z, hz, nz⟩ := GenX.supplyO p
  refine ⟨z, ?_, nz⟩
  unfold Obs.ctxO at hz; unfold ctx1
  by_cases a : z = 1
  · simp [a, rel2] at hz
  · simp [a]

/-- `half` is admissible in `ctx1` and is a theorem of both calculi, so `trace_xtrace` is not about an empty class. -/
theorem half_fine : Fine ctx1 half := ⟨by rd, goodB_ok rfl⟩
theorem half_trace : Trace ctx1 .original half := by
  refine (Words.trace_free supply1 half_fine ?_).mpr fun V D ne s _ => ?_
  · simp [inner, Hist.sink, Hist.go, GenX.Uses, UsesT, Hist.un, instantiateF, applyF, Free, Hist.Free', Hist.cnt, flipQ, act, openA, under, liftT, ren]
  · show ∃ d, D .ind d ∧ ∃ e, D .ind e ∧ (V (app (app (s.name 1) d) e) ∨ ∀ f, D .ind f → ∀ g, D .ind g → ¬ V (app (app (s.name 1) f) g))
    by_cases h : ∃ d, D .ind d ∧ ∃ e, D .ind e ∧ V (app (app (s.name 1) d) e)
    · obtain ⟨d, hd, e, he, h⟩ := h; exact ⟨d, hd, e, he, .inl h⟩
    · obtain ⟨d, hd⟩ := ne .ind; exact ⟨d, hd, d, hd, .inr fun f hf g hg k => h ⟨f, hf, g, hg, k⟩⟩

/-! ### 3. Consequences -/
/-- In a context with one name at most of each other type the two calculi agree on **every** admissible formula. -/
theorem same (sup : GenX.Supply G) (o : OneEach G) (h : Fine G p) : XTrace G p ↔ Trace G .original p :=
  Words.trace_xtrace sup h fun x y k a _ _ b c => o x y k a b c
/-- Such a context exists. -/
theorem same1 : ∀ p, Fine ctx1 p → (XTrace ctx1 p ↔ Trace ctx1 .original p) := fun _ => same supply1 one1
/-- R6, which the write-up has on paper: there, "XTrace proves all of GTrace" and "Trace does" are one question. -/
theorem same_question (sup : GenX.Supply G) (o : OneEach G) :
    (∀ u, Fine G u → GTrace G u → XTrace G u) ↔ ∀ u, Fine G u → GTrace G u → Trace G .original u :=
  ⟨fun h u f g => (same sup o f).1 (h u f g), fun h u f g => (same sup o f).2 (h u f g)⟩

/-! ### 4. The gap -/
/-- `blocks` has two names of type `rel2`, so `trace_xtrace` does not apply to it. -/
theorem blocks_not_one : ¬ ∀ x y k, k ≠ .ind → Occurs x Hist.blocks → Occurs y Hist.blocks →
    Obs.ctxO x = some k → Obs.ctxO y = some k → x = y := fun h =>
  absurd (h 1 2 rel2 (by decide) (by simp [Occurs, Obs.A, Obs.B, FV]) (by simp [Occurs, Obs.A, Obs.B, FV]) rfl rfl) (by decide)
/-- Names 1 and 2 are functions of individuals, φ and ψ. All others are individuals. -/
def ctxFn : Ctx := fun n => if n = 1 ∨ n = 2 then some (.arr .ind .prop) else some .ind
/-- (∃x) : ∼φx ∨ ψx. Two letters φ and ψ already break the condition: it is about every type, not about relations only. -/
abbrev phiPsi : F := .bind .exist .ind (.disj (.neg (.atom (app (free 1) (bound 0)))) (.atom (app (free 2) (bound 0))))
theorem phiPsi_not_one : ¬ ∀ x y k, k ≠ .ind → Occurs x phiPsi → Occurs y phiPsi →
    ctxFn x = some k → ctxFn y = some k → x = y := fun h =>
  absurd (h 1 2 (.arr .ind .prop) (by decide) (by simp [Occurs, FV]) (by simp [Occurs, FV]) rfl rfl) (by decide)
end Duet.TX
#print axioms Duet.TX.half_trace
#print axioms Duet.TX.same
#print axioms Duet.TX.same1
#print axioms Duet.TX.same_question
#print axioms Duet.TX.supply1
#print axioms Duet.TX.one1
#print axioms Duet.TX.blocks_not_one
#print axioms Duet.TX.phiPsi_not_one
