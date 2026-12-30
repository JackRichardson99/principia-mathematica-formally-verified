import Research.M2.TraceIStar9
import Research.M2.Star951

/-
CL-164, CL-165, CL-166 · Elementary predicate substitution for the 26 derived
∗9 assertions from ∗9·21 to ∗9·521 (∗9·2 is already schematic). Experimental
status: AI-drafted, pending review by Codex.

For each entry: `<name>_I` is the `TraceI` derivation (the verbatim copy in
`TraceIStar9.lean`) in the four-name context of `Generalize9`, stated with
the ORIGINAL goal of `SectionB.lean`, so the copy and the original prove the
same formula; `<name>_trace` erases it to the original calculus; and
`<name>_subst` is the substitution theorem: every admissible elementary
substitution that keeps the individual name 0 and puts 0 in no other image
carries the derivation to any target context. `pm93_subst` (∗9·3) has two
individuals, 0 and 2, and keeps both.
-/
namespace M2.SectionB.IndRecord.Subst9
open T F Q Rename9 RenameGen PredSubst

/-- Four names, as `Generalize9.ctx4`. -/
def ctxQ (a b c d : Option Ty) : Ctx
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => none
abbrev C21 : Ctx := ctxQ (some .ind) (some (.arr .ind .prop)) (some (.arr .ind .prop)) none
abbrev C23 : Ctx := ctxQ (some .ind) (some (.arr .ind .prop)) none none
abbrev C3 : Ctx := ctxQ (some .ind) (some .prop) (some (.arr .ind .prop)) none
abbrev C4 : Ctx := ctxQ (some .ind) (some .prop) (some (.arr .ind .prop)) (some .prop)
abbrev C93 : Ctx := ctxQ (some .ind) (some (.arr .ind .prop)) (some .ind) none

theorem only0 {b c d : Option Ty} (hb : b ≠ some .ind) (hc : c ≠ some .ind) (hd : d ≠ some .ind)
    {y : Nat} (h : ctxQ (some .ind) b c d y = some .ind) : y = 0 := by
  match y with
  | 0 => rfl
  | 1 => exact absurd h hb
  | 2 => exact absurd h hc
  | 3 => exact absurd h hd
  | n+4 => cases h

/-- Substitution out of a four-name context whose only individual is 0. -/
theorem subst0 {b c d : Option Ty} (hb : b ≠ some .ind) (hc : c ≠ some .ind) (hd : d ≠ some .ind)
    {G' : Ctx} {σ : Nat → T} (Ad : Admissible (ctxQ (some .ind) b c d) G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) {m : Method} {u : F} (t : TraceI (ctxQ (some .ind) b c d) m u) :
    TraceI G' m (applyF (sb σ) u) :=
  TraceI.subst Ad (fun y hy => by rw [only0 hb hc hd hy]; exact h0)
    (fun y hy => by rw [only0 hb hc hd hy]; exact hx) t

/-- ∗9·21. -/
theorem pm921_I : TraceI C21 .original (_root_.M2.SectionB.Scope921.target 0 1) := _root_.M2.SectionB.IndRecord.Scope921.traced (G := C21) 0 1 rfl rfl rfl
theorem pm921_trace : Trace C21 .original (_root_.M2.SectionB.Scope921.target 0 1) := pm921_I.toTrace
theorem pm921_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C21 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope921.target 0 1)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm921_I

/-- ∗9·22. -/
theorem pm922_I : TraceI C21 .original (_root_.M2.SectionB.Scope922.result 0 1) := (_root_.M2.SectionB.IndRecord.Scope922.traced_result (G := C21) 0 1 rfl rfl rfl).2
theorem pm922_trace : Trace C21 .original (_root_.M2.SectionB.Scope922.result 0 1) := pm922_I.toTrace
theorem pm922_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C21 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope922.result 0 1)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm922_I

/-- ∗9·23. -/
theorem pm923_I : TraceI C23 .original (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0))) := _root_.M2.SectionB.IndRecord.Identity.pm923 (G := C23) 0 rfl rfl
theorem pm923_trace : Trace C23 .original (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0))) := pm923_I.toTrace
theorem pm923_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C23 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 0 0)))) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm923_I

/-- ∗9·24. -/
theorem pm924_I : TraceI C23 .original (impliesF (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0))) := _root_.M2.SectionB.IndRecord.Identity.pm924 (G := C23) 0 rfl rfl
theorem pm924_trace : Trace C23 .original (impliesF (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0))) := pm924_I.toTrace
theorem pm924_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C23 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (impliesF (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0)) (_root_.M2.SectionB.Scope921.ex (_root_.M2.SectionB.Scope921.phi 0 0)))) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm924_I

/-- ∗9·25. -/
theorem pm925_I : TraceI C3 .original (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope925.c 0)) (disj _root_.M2.SectionB.Scope925.fixedP (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 1 0)))) := _root_.M2.SectionB.IndRecord.Scope925.pm925 (G := C3) rfl rfl rfl
theorem pm925_trace : Trace C3 .original (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope925.c 0)) (disj _root_.M2.SectionB.Scope925.fixedP (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 1 0)))) := pm925_I.toTrace
theorem pm925_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (impliesF (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope925.c 0)) (disj _root_.M2.SectionB.Scope925.fixedP (_root_.M2.SectionB.Scope921.every (_root_.M2.SectionB.Scope921.phi 1 0))))) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm925_I

/-- ∗9·32. -/
theorem pm932_I : TraceI C3 .original (_root_.M2.SectionB.Scope932.goal32) := _root_.M2.SectionB.IndRecord.Scope932.Printed.printed32 (G := C3) rfl rfl rfl
theorem pm932_trace : Trace C3 .original (_root_.M2.SectionB.Scope932.goal32) := pm932_I.toTrace
theorem pm932_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope932.goal32)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm932_I

/-- ∗9·33. -/
theorem pm933_I : TraceI C3 .original (_root_.M2.SectionB.Scope932.goal33) := _root_.M2.SectionB.IndRecord.Scope932.existential (G := C3) rfl rfl rfl
theorem pm933_trace : Trace C3 .original (_root_.M2.SectionB.Scope932.goal33) := pm933_I.toTrace
theorem pm933_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope932.goal33)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm933_I

/-- ∗9·34. -/
theorem pm934_I : TraceI C3 .original (_root_.M2.SectionB.Scope934.goal .univ) := (_root_.M2.SectionB.IndRecord.Scope934.add_routes (G := C3) rfl rfl rfl).1
theorem pm934_trace : Trace C3 .original (_root_.M2.SectionB.Scope934.goal .univ) := pm934_I.toTrace
theorem pm934_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope934.goal .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm934_I

/-- ∗9·35. -/
theorem pm935_I : TraceI C3 .original (_root_.M2.SectionB.Scope934.goal .exist) := (_root_.M2.SectionB.IndRecord.Scope934.add_routes (G := C3) rfl rfl rfl).2
theorem pm935_trace : Trace C3 .original (_root_.M2.SectionB.Scope934.goal .exist) := pm935_I.toTrace
theorem pm935_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope934.goal .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm935_I

/-- ∗9·36. -/
theorem pm936_I : TraceI C3 .original (_root_.M2.SectionB.Scope936.forward .univ) := (_root_.M2.SectionB.IndRecord.Scope936.reversals (G := C3) rfl rfl rfl).1
theorem pm936_trace : Trace C3 .original (_root_.M2.SectionB.Scope936.forward .univ) := pm936_I.toTrace
theorem pm936_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope936.forward .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm936_I

/-- ∗9·361. -/
theorem pm9361_I : TraceI C3 .original (_root_.M2.SectionB.Scope936.reverseF .univ) := (_root_.M2.SectionB.IndRecord.Scope936.reversals (G := C3) rfl rfl rfl).2.1
theorem pm9361_trace : Trace C3 .original (_root_.M2.SectionB.Scope936.reverseF .univ) := pm9361_I.toTrace
theorem pm9361_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope936.reverseF .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9361_I

/-- ∗9·37. -/
theorem pm937_I : TraceI C3 .original (_root_.M2.SectionB.Scope936.forward .exist) := (_root_.M2.SectionB.IndRecord.Scope936.reversals (G := C3) rfl rfl rfl).2.2.1
theorem pm937_trace : Trace C3 .original (_root_.M2.SectionB.Scope936.forward .exist) := pm937_I.toTrace
theorem pm937_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope936.forward .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm937_I

/-- ∗9·371. -/
theorem pm9371_I : TraceI C3 .original (_root_.M2.SectionB.Scope936.reverseF .exist) := (_root_.M2.SectionB.IndRecord.Scope936.reversals (G := C3) rfl rfl rfl).2.2.2
theorem pm9371_trace : Trace C3 .original (_root_.M2.SectionB.Scope936.reverseF .exist) := pm9371_I.toTrace
theorem pm9371_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C3 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope936.reverseF .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9371_I

/-- ∗9·4. -/
theorem pm94_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .univ)) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).1
theorem pm94_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .univ)) := pm94_I.toTrace
theorem pm94_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .univ))) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm94_I

/-- ∗9·401. -/
theorem pm9401_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .exist)) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).2.1
theorem pm9401_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .exist)) := pm9401_I.toTrace
theorem pm9401_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other (_root_.M2.SectionB.Scope94.boundP .exist))) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9401_I

/-- ∗9·41. -/
theorem pm941_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope94.other) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).2.2.1
theorem pm941_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope94.other) := pm941_I.toTrace
theorem pm941_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope94.other)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm941_I

/-- ∗9·411. -/
theorem pm9411_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope94.other) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).2.2.2.1
theorem pm9411_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope94.other) := pm9411_I.toTrace
theorem pm9411_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF _root_.M2.SectionB.Scope934.fixed (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope94.other)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9411_I

/-- ∗9·42. -/
theorem pm942_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).2.2.2.2.1
theorem pm942_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) := pm942_I.toTrace
theorem pm942_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .univ) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm942_I

/-- ∗9·421. -/
theorem pm9421_I : TraceI C4 .original (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) := (_root_.M2.SectionB.IndRecord.Scope94.assoc_routes (G := C4) rfl rfl rfl rfl).2.2.2.2.2
theorem pm9421_trace : Trace C4 .original (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other) := pm9421_I.toTrace
theorem pm9421_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope94.assocF (_root_.M2.SectionB.Scope94.boundP .exist) _root_.M2.SectionB.Scope934.fixed _root_.M2.SectionB.Scope94.other)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9421_I

/-- ∗9·5. -/
theorem pm95_I : TraceI C4 .original (_root_.M2.SectionB.Scope95.target95 .univ) := (_root_.M2.SectionB.IndRecord.Scope95.sum_routes (G := C4) rfl rfl rfl rfl).1
theorem pm95_trace : Trace C4 .original (_root_.M2.SectionB.Scope95.target95 .univ) := pm95_I.toTrace
theorem pm95_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope95.target95 .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm95_I

/-- ∗9·501. -/
theorem pm9501_I : TraceI C4 .original (_root_.M2.SectionB.Scope95.target95 .exist) := (_root_.M2.SectionB.IndRecord.Scope95.sum_routes (G := C4) rfl rfl rfl rfl).2
theorem pm9501_trace : Trace C4 .original (_root_.M2.SectionB.Scope95.target95 .exist) := pm9501_I.toTrace
theorem pm9501_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope95.target95 .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9501_I

/-- ∗9·51. -/
theorem pm951_I : TraceI C4 .original (_root_.M2.SectionB.Star951.target51 .univ) := (_root_.M2.SectionB.IndRecord.Star951.routes51 (G := C4) rfl rfl rfl rfl).1
theorem pm951_trace : Trace C4 .original (_root_.M2.SectionB.Star951.target51 .univ) := pm951_I.toTrace
theorem pm951_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Star951.target51 .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm951_I

/-- ∗9·511. -/
theorem pm9511_I : TraceI C4 .original (_root_.M2.SectionB.Star951.target51 .exist) := (_root_.M2.SectionB.IndRecord.Star951.routes51 (G := C4) rfl rfl rfl rfl).2
theorem pm9511_trace : Trace C4 .original (_root_.M2.SectionB.Star951.target51 .exist) := pm9511_I.toTrace
theorem pm9511_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Star951.target51 .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9511_I

/-- ∗9·52. -/
theorem pm952_I : TraceI C4 .original (_root_.M2.SectionB.Star951.target52 .univ) := (_root_.M2.SectionB.IndRecord.Star951.routes52 (G := C4) rfl rfl rfl rfl).1
theorem pm952_trace : Trace C4 .original (_root_.M2.SectionB.Star951.target52 .univ) := pm952_I.toTrace
theorem pm952_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Star951.target52 .univ)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm952_I

/-- ∗9·521. -/
theorem pm9521_I : TraceI C4 .original (_root_.M2.SectionB.Star951.target52 .exist) := (_root_.M2.SectionB.IndRecord.Star951.routes52 (G := C4) rfl rfl rfl rfl).2
theorem pm9521_trace : Trace C4 .original (_root_.M2.SectionB.Star951.target52 .exist) := pm9521_I.toTrace
theorem pm9521_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C4 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Star951.target52 .exist)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm9521_I

/-- ∗9·3 (two individuals, 0 and 2). -/
theorem pm93_I : TraceI C93 .original _root_.M2.SectionB.Scope93.goal93 := _root_.M2.SectionB.IndRecord.Star93.pm93 (G := C93) rfl rfl rfl
theorem pm93_trace : Trace C93 .original _root_.M2.SectionB.Scope93.goal93 := pm93_I.toTrace
theorem pm93_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C93 G' σ) (h0 : σ 0 = free 0)
    (h2 : σ 2 = free 2) (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) (hb : ∀ z, z ≠ 2 → ¬ FV 2 (σ z)) :
    TraceI G' .original (applyF (sb σ) _root_.M2.SectionB.Scope93.goal93) := by
  refine TraceI.subst Ad (fun y hy => ?_) (fun y hy => ?_) pm93_I
  · match y, hy with
    | 0, _ => exact h0
    | 2, _ => exact h2
    | 1, h => cases h
    | 3, h => cases h
    | n+4, h => cases h
  · match y, hy with
    | 0, _ => exact hx
    | 2, _ => exact hb
    | 1, h => cases h
    | 3, h => cases h
    | n+4, h => cases h

/-- ∗9·21 at coincident predicate names f = g (both name 1). -/
theorem pm921_coincident_I : TraceI C23 .original (_root_.M2.SectionB.Scope921.target 0 0) :=
  _root_.M2.SectionB.IndRecord.Scope921.traced (G := C23) 0 0 rfl rfl rfl
theorem pm921_coincident_subst {G' : Ctx} {σ : Nat → T} (Ad : Admissible C23 G' σ) (h0 : σ 0 = free 0)
    (hx : ∀ z, z ≠ 0 → ¬ FV 0 (σ z)) : TraceI G' .original (applyF (sb σ) (_root_.M2.SectionB.Scope921.target 0 0)) :=
  subst0 (by simp) (by simp) (by simp) Ad h0 hx pm921_coincident_I

/-! ## Pilot (CL-164): concrete substitutions

Target context: x (0) and b (2) individuals, a binary relation R (5), an
individual c (6), a predicate S (7) and a proposition q (8). R(c, ·) is the
elementary propositional function `app (free 5) (free 6)`. -/
namespace Pilot

def Gt : Ctx
  | 0 => some .ind | 2 => some .ind | 5 => some (.arr .ind (.arr .ind .prop)) | 6 => some .ind
  | 7 => some (.arr .ind .prop) | 8 => some .prop | _ => none

abbrev Rc : T := app (free 5) (free 6)
abbrev atR (i : Nat) : F := .atom (app Rc (bound i))
abbrev atS (i : Nat) : F := .atom (app (free 7) (bound i))

theorem fv0 {n : Nat} (h : n ≠ 0) : ¬ FV 0 (free n) := fun e => h e
theorem fvRc : ¬ FV 0 Rc := by simp [FV]

/-- f ↦ R(c, ·), for the one-predicate entries. -/
def σA : Nat → T | 1 => Rc | n => free n
theorem admA : Admissible C23 Gt σA where
  elem y := by match y with | 1 => exact ⟨trivial, trivial⟩ | 0 => trivial | n+2 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 2, e => cases e
    | 3, e => cases e
    | n+4, e => cases e
theorem hxA : ∀ z, z ≠ 0 → ¬ FV 0 (σA z) := by
  intro z hz; match z with | 0 => exact absurd rfl hz | 1 => exact fvRc | n+2 => exact fv0 hz

/-- f ↦ R(c, ·), g ↦ S. -/
def σB : Nat → T | 1 => Rc | 2 => free 7 | n => free n
theorem admB : Admissible C21 Gt σB where
  elem y := by match y with | 1 => exact ⟨trivial, trivial⟩ | 2 => trivial | 0 => trivial | n+3 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 2, e => cases e; exact .var rfl
    | 3, e => cases e
    | n+4, e => cases e
theorem hxB : ∀ z, z ≠ 0 → ¬ FV 0 (σB z) := by
  intro z hz
  match z with | 0 => exact absurd rfl hz | 1 => exact fvRc | 2 => exact fv0 (by decide) | n+3 => exact fv0 hz

/-- f ↦ R(c, ·) and g ↦ R(c, ·): two predicate names identified by substitution. -/
def σE : Nat → T | 1 => Rc | 2 => Rc | n => free n
theorem admE : Admissible C21 Gt σE where
  elem y := by match y with | 1 => exact ⟨trivial, trivial⟩ | 2 => exact ⟨trivial, trivial⟩ | 0 => trivial | n+3 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 2, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 3, e => cases e
    | n+4, e => cases e
theorem hxE : ∀ z, z ≠ 0 → ¬ FV 0 (σE z) := by
  intro z hz
  match z with | 0 => exact absurd rfl hz | 1 => exact fvRc | 2 => exact fvRc | n+3 => exact fv0 hz

/-- p ↦ S(c), f ↦ R(c, ·), r ↦ q. -/
def σC : Nat → T | 1 => app (free 7) (free 6) | 2 => Rc | 3 => free 8 | n => free n
theorem admC : Admissible C4 Gt σC where
  elem y := by
    match y with
    | 1 => exact ⟨trivial, trivial⟩ | 2 => exact ⟨trivial, trivial⟩ | 3 => trivial | 0 => trivial | n+4 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 2, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 3, e => cases e; exact .var rfl
    | n+4, e => cases e
theorem hxC : ∀ z, z ≠ 0 → ¬ FV 0 (σC z) := by
  intro z hz
  match z with
  | 0 => exact absurd rfl hz | 1 => simp [σC, FV] | 2 => exact fvRc | 3 => exact fv0 (by decide)
  | n+4 => exact fv0 hz

/-- ∗9·3's predicate φ (name 1) ↦ R(c, ·); x (0) and b (2) are kept. -/
def σD : Nat → T | 1 => Rc | n => free n
theorem admD : Admissible C93 Gt σD where
  elem y := by match y with | 1 => exact ⟨trivial, trivial⟩ | 0 => trivial | n+2 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)
    | 2, e => cases e; exact .var rfl
    | 3, e => cases e
    | n+4, e => cases e

/-- Elementary statement, ∗9·23: (x).R(c, x) ⊃ (x).R(c, x). -/
theorem pilot923 : TraceI Gt .original
    (impliesF (.bind univ .ind (atR 0)) (.bind univ .ind (atR 0))) :=
  pm923_subst admA rfl hxA

/-- Existential witness, ∗9·24: (∃x).R(c, x) ⊃ (∃x).R(c, x). -/
theorem pilot924 : TraceI Gt .original
    (impliesF (.bind exist .ind (atR 0)) (.bind exist .ind (atR 0))) :=
  pm924_subst admA rfl hxA

/-- Universal generalization, ∗9·21: (x)(R(c, x) ⊃ S x) ⊃ ((x)R(c, x) ⊃ (x)S x). -/
theorem pilot921 : TraceI Gt .original
    (impliesF (.bind univ .ind (impliesF (atR 0) (atS 0)))
      (impliesF (.bind univ .ind (atR 0)) (.bind univ .ind (atS 0)))) :=
  pm921_subst admB rfl hxB

/-- Coincident predicate names, ∗9·21 with f and g both R(c, ·). -/
theorem pilot921_coincident : TraceI Gt .original
    (impliesF (.bind univ .ind (impliesF (atR 0) (atR 0)))
      (impliesF (.bind univ .ind (atR 0)) (.bind univ .ind (atR 0)))) :=
  pm921_subst admE rfl hxE

/-- Mixed quantified expression, ∗9·5 and ∗9·501 at p ↦ S(c), f ↦ R(c, ·), r ↦ q. -/
theorem pilot95 : TraceI Gt .original (applyF (sb σC) (Scope95.target95 .univ)) ∧
    TraceI Gt .original (applyF (sb σC) (Scope95.target95 .exist)) :=
  ⟨pm95_subst admC rfl hxC, pm9501_subst admC rfl hxC⟩

/-- Nested quantifiers inside the derivation, ∗9·3 (its proof goes through the
    prenex form (x)(y)(φx ∨ φy)): (x)R(c, x) ∨ (x)R(c, x) ⊃ (x)R(c, x). -/
theorem pilot93 : TraceI Gt .original
    (impliesF (disj (.bind univ .ind (atR 0)) (.bind univ .ind (atR 0))) (.bind univ .ind (atR 0))) :=
  pm93_subst admD rfl rfl
    (fun z hz => by match z with | 0 => exact absurd rfl hz | 1 => exact fvRc | n+2 => exact fv0 hz)
    (fun z hz => by
      match z with
      | 2 => exact absurd rfl hz | 1 => simp [σD, FV] | 0 => simp [σD, FV]
      | n+3 => simp [σD, FV])

end Pilot

end M2.SectionB.IndRecord.Subst9

#print axioms M2.SectionB.IndRecord.Subst9.only0
#print axioms M2.SectionB.IndRecord.Subst9.subst0
#print axioms M2.SectionB.IndRecord.Subst9.pm921_I
#print axioms M2.SectionB.IndRecord.Subst9.pm921_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm921_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm922_I
#print axioms M2.SectionB.IndRecord.Subst9.pm922_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm922_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm923_I
#print axioms M2.SectionB.IndRecord.Subst9.pm923_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm923_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm924_I
#print axioms M2.SectionB.IndRecord.Subst9.pm924_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm924_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm925_I
#print axioms M2.SectionB.IndRecord.Subst9.pm925_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm925_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm932_I
#print axioms M2.SectionB.IndRecord.Subst9.pm932_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm932_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm933_I
#print axioms M2.SectionB.IndRecord.Subst9.pm933_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm933_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm934_I
#print axioms M2.SectionB.IndRecord.Subst9.pm934_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm934_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm935_I
#print axioms M2.SectionB.IndRecord.Subst9.pm935_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm935_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm936_I
#print axioms M2.SectionB.IndRecord.Subst9.pm936_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm936_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9361_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9361_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9361_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm937_I
#print axioms M2.SectionB.IndRecord.Subst9.pm937_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm937_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9371_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9371_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9371_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm94_I
#print axioms M2.SectionB.IndRecord.Subst9.pm94_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm94_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9401_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9401_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9401_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm941_I
#print axioms M2.SectionB.IndRecord.Subst9.pm941_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm941_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9411_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9411_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9411_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm942_I
#print axioms M2.SectionB.IndRecord.Subst9.pm942_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm942_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9421_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9421_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9421_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm95_I
#print axioms M2.SectionB.IndRecord.Subst9.pm95_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm95_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9501_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9501_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9501_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm951_I
#print axioms M2.SectionB.IndRecord.Subst9.pm951_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm951_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9511_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9511_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9511_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm952_I
#print axioms M2.SectionB.IndRecord.Subst9.pm952_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm952_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm9521_I
#print axioms M2.SectionB.IndRecord.Subst9.pm9521_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm9521_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm93_I
#print axioms M2.SectionB.IndRecord.Subst9.pm93_trace
#print axioms M2.SectionB.IndRecord.Subst9.pm93_subst
#print axioms M2.SectionB.IndRecord.Subst9.pm921_coincident_I
#print axioms M2.SectionB.IndRecord.Subst9.pm921_coincident_subst
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.fv0
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.fvRc
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.admA
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.hxA
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.admB
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.hxB
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.admE
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.hxE
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.admC
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.hxC
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.admD
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot923
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot924
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot921
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot921_coincident
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot95
#print axioms M2.SectionB.IndRecord.Subst9.Pilot.pilot93
