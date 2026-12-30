import Research.M2.TypedInterpretation

/-
CL-096 · How much strength generalized ∗9·11 adds. Experimental, AI-drafted,
pending review by Codex.

Proved:
* the inclusions among the six calculi (`TraceS ⊆ Trace ⊆ XTrace ⊆ GTrace`,
  `TraceS ⊆ XTraceS ⊆ GTraceS ⊆ GTrace`, `XTraceS ⊆ XTrace`);
* `GTrace` is *exactly* `XTrace` plus contraction at admissible existentials:
  the two calculi derive the same formulas, given a supply of names (`gtrace_iff_xc`,
  hypothesis `Supply`);
* `GTrace` restricted to elementary ∗9·11 bodies, the calculus `GTraceP`, is conservative
  over `XTrace` (`plain_conservative`). That is no statement about `GTrace` itself.
Not proved: whether `GTrace` derives anything `XTrace` does not. By the
equivalence, that is the question whether `XTrace` derives contraction at
every admissible existential. Semantic soundness of either calculus would not
settle it, and none is claimed from compilation.
-/
namespace M2.SectionB.Cons911
open T F Q Scope921 XScope GenX GenC GenP SupS G911X G911S S911
open M2.TwoBinder M2.Soundness M2.ExpandsSemantics M2.ExistentialImport M2.TraceSoundness

variable {G : Ctx}

/-! ## The inclusions -/

theorem A_sub_C {u : F} (d : Trace G .original u) : XTrace G u := .base d
theorem C_sub_E {u : F} (d : XTrace G u) : GTrace G u := .ofX d
theorem B_sub_A {u : F} (d : TraceS G .original u) : Trace G .original u := d.toTrace
theorem B_sub_D {u : F} (d : TraceS G .original u) : XTraceS G u := .base d
theorem D_sub_C {u : F} (d : XTraceS G u) : XTrace G u := d.toX
theorem D_sub_GS {u : F} (d : XTraceS G u) : GTraceS G u := .base d
theorem GS_sub_E {u : F} (d : GTraceS G u) : GTrace G u := d.toG

/-! ## `GTrace` is `XTrace` plus contraction at admissible existentials -/

inductive XCTrace (G : Ctx) : F → Prop where
  | x {u : F} : XTrace G u → XCTrace G u
  | context {u w : F} : XAtStep u w → XCTrace G w → XCTrace G u
  | detach {u w : F} : XCTrace G u → XCTrace G (impliesF u w) → XCTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → XCTrace G u →
      XCTrace G (generalizeF y k u)
  | conE {W : F} : BodyAt G .ind W → Good (ex W) →
      XCTrace G (impliesF (disj (ex W) (ex W)) (ex W))

/-- The part of `g911_of_con` (#146) that needs no contraction. -/
theorem to_double (sup : Supply G) {W : F} (hW : BodyAt G .ind W) (gE : Good (ex W))
    {a b : Nat} (ha : G a = some .ind) (hb : G b = some .ind) :
    XTrace G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W))
      (disj (ex W) (ex W))) := by
  let E := ex W
  let Wa := instantiateF (free a) W
  let Wb := instantiateF (free b) W
  have rE : Ready G E := ⟨hW.1, hW.2⟩
  have ra : Ready G Wa := pm915_open hW (Has.var ha) True.intro
  have rb : Ready G Wb := pm915_open hW (Has.var hb) True.intro
  have ga : Good Wa := good_open gE a
  have gb : Good Wb := good_open gE b
  have e1 : XTrace G (impliesF Wa E) := .base (.pm91 ha hW)
  have e2 : XTrace G (impliesF Wb E) := .base (.pm91 hb hW)
  have s1 := XTrace.detach e2 (pm16_general sup ra ga rb gb rE gE)
  have s2 := XTrace.detach e1 (pm16_general sup rE gE ra ga rE gE)
  have p1 := pm14_general sup ra ga rE gE
  have rP := ready_disj ra rb
  have gP := good_disj ga gb
  have t1 := syll sup rP gP (ready_disj ra rE) (good_disj ga gE) (ready_disj rE ra) (good_disj gE ga) s1 p1
  exact syll sup rP gP (ready_disj rE ra) (good_disj gE ga) (ready_disj rE rE) (good_disj gE gE) t1 s2

theorem to_XC (sup : Supply G) {u : F} (d : GTrace G u) : XCTrace G u := by
  induction d with
  | base d => exact .x (.base d)
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | @g911 W a b hW gE ha hb _ _ _ =>
    have rE : Ready G (ex W) := ⟨hW.1, hW.2⟩
    have ra : Ready G (instantiateF (free a) W) := pm915_open hW (Has.var ha) True.intro
    have rb : Ready G (instantiateF (free b) W) := pm915_open hW (Has.var hb) True.intro
    have rP := ready_disj ra rb
    have gP := good_disj (good_open gE a) (good_open gE b)
    exact .detach (.x (to_double sup hW gE ha hb))
      (.detach (.conE hW gE) (.x (pm16_general sup (u := .neg _) rP (good_neg gP)
        (ready_disj rE rE) (good_disj gE gE) rE gE)))

theorem of_XC (sup : Supply G) {u : F} (d : XCTrace G u) : GTrace G u := by
  induction d with
  | x d => exact .ofX d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | conE hW gE =>
    obtain ⟨a, b, ha, hb, ne, fa, fb⟩ := two_fresh sup _
    exact con_existG hW gE ha hb ne fa fb

/-- **Exact strength.** With a supply of names, `GTrace` and `XTrace` with
    contraction at admissible existentials derive the same formulas. -/
theorem gtrace_iff_xc (sup : Supply G) {u : F} : GTrace G u ↔ XCTrace G u :=
  ⟨to_XC sup, of_XC sup⟩

/-! ## Fragment conservativity: elementary ∗9·11 adds nothing -/

inductive GTraceP (G : Ctx) : F → Prop where
  | x {u : F} : XTrace G u → GTraceP G u
  | context {u w : F} : XAtStep u w → GTraceP G w → GTraceP G u
  | detach {u w : F} : GTraceP G u → GTraceP G (impliesF u w) → GTraceP G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → GTraceP G u →
      GTraceP G (generalizeF y k u)
  | g911 {W : F} {a b : Nat} : BodyAt G .ind W → Plain W → G a = some .ind → G b = some .ind →
      GTraceP G (impliesF (disj (instantiateF (free a) W) (instantiateF (free b) W)) (ex W))

theorem plain_conservative {u : F} (d : GTraceP G u) : XTrace G u := by
  induction d with
  | x d => exact d
  | context e _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize hy occ _ ih => exact .generalize hy occ ih
  | g911 hW pl ha hb => exact .base (.pm911 ⟨ha, hb, pl, hW, rfl, rfl⟩)

end M2.SectionB.Cons911

#print axioms M2.SectionB.Cons911.A_sub_C
#print axioms M2.SectionB.Cons911.C_sub_E
#print axioms M2.SectionB.Cons911.B_sub_A
#print axioms M2.SectionB.Cons911.B_sub_D
#print axioms M2.SectionB.Cons911.D_sub_C
#print axioms M2.SectionB.Cons911.D_sub_GS
#print axioms M2.SectionB.Cons911.GS_sub_E
#print axioms M2.SectionB.Cons911.to_double
#print axioms M2.SectionB.Cons911.to_XC
#print axioms M2.SectionB.Cons911.of_XC
#print axioms M2.SectionB.Cons911.gtrace_iff_xc
#print axioms M2.SectionB.Cons911.plain_conservative
