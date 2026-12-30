import Research.M2.SectionB

/-
CL-038 · ∗9·3 without its conditional premise.

`SectionB.Scope93.finish_given_921` proves ∗9·3 (1910 p. 140) from one premise,
`need921`. That premise is ∗9·21 at the body φx ∨ (y).φy, which contains a
quantifier, and ∗9·3's demonstration uses it at step (4)→(5). The general ∗9·21
replay (`Scope934.both`) needs an elementary body (`Scope93.plain_boundary`).

Here `need921` is derived in `Trace` itself, following the printed ∗9·21 pattern
one level deeper.

1. Unfold `need921` by ∗9·01, ∗9·02, ∗9·04, ∗9·05, ∗9·06, ∗9·07 and ∗9·08 to its
   prenex form (z):(∃x):(t):(∃x′):(∃y′). M, where M is elementary. These are 13
   definitional steps (`chain`), all instances of existing `AtStep` cases.
2. Derive the prenex form as ∗9·21 is derived on p. 139: start from ∗2·1 at the
   instance x′ = x = z, y′ = t (which makes M an instance of ∼p ∨ p), introduce
   ∃y′ and ∃x′ by ∗9·1, generalize t by ∗9·13, introduce ∃x by ∗9·1, and
   generalize z by ∗9·13.
3. Fold back through the chain.

No `Trace` rule, `AtStep` case, `Expands` case or Lean axiom is added. The two
individual names are 0 (x, z) and 2 (t); 1 is the predicate. AI-drafted,
pending review.
-/
namespace M2.SectionB.Star93
open T F Q Scope921 Scope93

/-- The predicate applied to a bound index or a free individual name. -/
abbrev φ (i : Nat) := phi 0 i
abbrev fn (y : Nat) : F := .atom (app (free 1) (free y))

/-- ∗9·21's body here: (φx ∨ φt) ⊃ φx, at real variables a = 0 and b = 2. -/
abbrev core : F := impliesF (disj (fn 0) (fn 2)) (fn 0)

/-- Bodies for the five quantifier steps, innermost first. -/
abbrev bodyY2 : F := disj (.neg core) (impliesF (disj (fn 0) (φ 0)) (fn 0))
abbrev bodyX2 : F := ex (disj (.neg core) (impliesF (disj (φ 1) (φ 0)) (fn 0)))
abbrev afterT : F := every (ex (ex (disj (.neg (impliesF (disj (fn 0) (φ 2)) (fn 0)))
  (impliesF (disj (φ 1) (φ 0)) (fn 0)))))
abbrev bodyX1 : F := every (ex (ex (disj (.neg (impliesF (disj (φ 3) (φ 2)) (φ 3)))
  (impliesF (disj (φ 1) (φ 0)) (fn 0)))))
abbrev prenex : F := every (ex (every (ex (ex (disj (.neg (impliesF (disj (φ 3) (φ 2)) (φ 3)))
  (impliesF (disj (φ 1) (φ 0)) (φ 4)))))))

theorem pl {t : Nat} : Plain (φ t) := ⟨True.intro, True.intro⟩

/-- The body of the outer universal of `prenex`. -/
abbrev zbody : F := ex (every (ex (ex (disj (.neg (impliesF (disj (φ 3) (φ 2)) (φ 3)))
  (impliesF (disj (φ 1) (φ 0)) (φ 4))))))


/-- The thirteen definitional steps from `need921` to its prenex form. -/
theorem chain : ∃ f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : F,
    AtStep need921 f1 ∧ AtStep f1 f2 ∧ AtStep f2 f3 ∧ AtStep f3 f4 ∧ AtStep f4 f5 ∧
    AtStep f5 f6 ∧ AtStep f6 f7 ∧ AtStep f7 f8 ∧ AtStep f8 f9 ∧ AtStep f9 f10 ∧
    AtStep f10 f11 ∧ AtStep f11 f12 ∧ AtStep f12 prenex :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    .left (.negative (.binder (.left (.negative (.root (.d04 pl)))))),
    .left (.negative (.binder (.left (.root .d01)))),
    .left (.negative (.binder (.root (.d05 pl)))),
    .left (.root .d01),
    .left (.binder (.root .d02)),
    .right (.left (.negative (.binder (.root (.d04 pl))))),
    .right (.left (.root .d01)),
    .right (.left (.binder (.root .d01))),
    .right (.root .d08),
    .right (.binder (.binder (.root (.d05 pl)))),
    .root .d08,
    .binder (.binder (.root .d07)),
    .binder (.binder (.binder (.binder (.root (.d06 ⟨⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩⟩, ⟨True.intro, True.intro⟩⟩)))))⟩

/-- The prenex form, derived by the ∗9·21 pattern. -/
theorem prenex_traced (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hb : G 2 = some .ind) : Trace G .original prenex := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := chain
  have r0 := (ready_instance hp hx).1
  have r1 := step_ready s1 r0.1 r0.2
  have r2 := step_ready s2 r1.1 r1.2
  have r3 := step_ready s3 r2.1 r2.2
  have r4 := step_ready s4 r3.1 r3.2
  have r5 := step_ready s5 r4.1 r4.2
  have r6 := step_ready s6 r5.1 r5.2
  have r7 := step_ready s7 r6.1 r6.2
  have r8 := step_ready s8 r7.1 r7.2
  have r9 := step_ready s9 r8.1 r8.2
  have r10 := step_ready s10 r9.1 r9.2
  have r11 := step_ready s11 r10.1 r10.2
  have r12 := step_ready s12 r11.1 r11.2
  have r13 := step_ready s13 r12.1 r12.2
  -- Readiness of each body, by opening the prenex form one binder at a time.
  have bz : BodyAt G .ind zbody := r13
  have bx1 : BodyAt G .ind bodyX1 := pm915_open bz (Has.var hx) True.intro
  have bt : BodyAt G .ind (ex (ex (disj (.neg (impliesF (disj (fn 0) (φ 2)) (fn 0)))
      (impliesF (disj (φ 1) (φ 0)) (fn 0))))) := pm915_open bx1 (Has.var hx) True.intro
  have bx2 : BodyAt G .ind bodyX2 := pm915_open bt (Has.var hb) True.intro
  have by2 : BodyAt G .ind bodyY2 := pm915_open bx2 (Has.var hx) True.intro
  have rcc : Ready G (impliesF core core) := pm915_open by2 (Has.var hb) True.intro
  have rc : Ready G core := ⟨rcc.1.2, rcc.2.2⟩
  -- ∗2·1 at the identified instance, then the five quantifier steps.
  have one : Trace G .original (impliesF core core) := Trace.pm21 ⟨⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩⟩, ⟨True.intro, True.intro⟩⟩ rc
  have two : Trace G .original (ex bodyY2) := Trace.detach one (Trace.pm91 hb by2)
  have three : Trace G .original (ex bodyX2) := Trace.detach two (Trace.pm91 hx bx2)
  have occT : Occurs 2 (ex bodyX2) := .inl (.inl (.inr (.inr rfl)))
  have four : Trace G .original afterT := Trace.generalize hb occT three
  have five : Trace G .original (ex bodyX1) := Trace.detach four (Trace.pm91 hx bx1)
  have occZ : Occurs 0 (ex bodyX1) := .inr (.inr (.inr rfl))
  exact Trace.generalize hx occZ five

/-- ∗9·21 at the compound body φx ∨ (y).φy: the premise ∗9·3 needs. -/
theorem need921_traced (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hb : G 2 = some .ind) : Trace G .original need921 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12,
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := chain
  exact .context s1 (.context s2 (.context s3 (.context s4 (.context s5 (.context s6
    (.context s7 (.context s8 (.context s9 (.context s10 (.context s11 (.context s12
    (.context s13 (prenex_traced hp hx hb)))))))))))))

/-- ∗9·3, 1910 p. 140: (x).φx .∨. (x).φx : ⊃ . (x).φx, with no premise. -/
theorem pm93 (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hb : G 2 = some .ind) : Trace G .original goal93 :=
  finish_given_921 hp hx (need921_traced hp hx hb)

end M2.SectionB.Star93

#print axioms M2.SectionB.Star93.chain
#print axioms M2.SectionB.Star93.prenex_traced
#print axioms M2.SectionB.Star93.need921_traced
#print axioms M2.SectionB.Star93.pm93
