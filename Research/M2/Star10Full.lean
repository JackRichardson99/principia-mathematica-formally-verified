import Research.M2.QuantKit
import Research.M2.TypedGaps

/-
CC-006, CC-007, CC-008 · The propositions of ∗10, in printed order.
Experimental, AI-drafted, pending review by Codex. `Trace` and `Solution.lean`
are unchanged and no primitive is added.

Statements were read from the Project Gutenberg transcription of the 1910
edition, pp. 143–156. That is a transcription, not page images; Codex has
confirmed pp. 146 and 155 on the facsimile.

φ, ψ, χ, θ are u, v, w, t: matrices of an individual binder that are typed,
admissible and contain the bound variable (`Body`, `Uses 0`); they may be
compound and may contain quantifiers. p is any ready admissible formula.
The apparent variable is an individual.

`XTrace` results use no form of ∗1·2 at a quantified formula. The results
stated in `GTrace` use a hypothesis twice (Comp, ∗4·71, ∗4·76, ∗5·32), and so
use ∗1·2 at quantified formulas, which `GTrace` has through generalized ∗9·11.
Whether they hold in `XTrace` is not decided here.
-/
namespace M2.SectionB.S10
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant
open M2.TwoBinder
open Principia.NoTaut (DerivesC)
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop} {p u v w t : F} {y : Nat}

/-! ## Helpers -/

theorem at_neg (z : Nat) (a : F) : at' z (.neg a) = .neg (at' z a) := rfl
theorem at_disj (z : Nat) (a b : F) : at' z (.disj a b) = .disj (at' z a) (at' z b) := rfl
theorem at_shift (z : Nat) (a : F) : at' z (shift a) = a := open_shift _ a

/-- Compute an instance of a compound matrix. -/
macro "inst" : tactic => `(tactic| simp only [at_neg, at_disj, at_shift])

section rules
variable (K : Kit G D) (sup : Supply G)
include K sup

theorem monoAll (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (h : ∀ z, G z = some .ind → D (at' z u ⇒ at' z v)) : D (every u ⇒ every v) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup u v u v
  exact K.mono_all sup hz f1 f2 hu hv ou ov (h z hz)

theorem monoEx (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (h : ∀ z, G z = some .ind → D (at' z u ⇒ at' z v)) : D (ex u ⇒ ex v) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup u v u v
  exact K.mono_ex sup hz f1 f2 hu hv ou ov (h z hz)

theorem congB (q : Q) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (h : ∀ z, G z = some .ind → D (at' z u ⇔ at' z v)) : D (.bind q .ind u ⇔ .bind q .ind v) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup u v u v
  exact K.cong_bind sup q hz f1 f2 hu hv ou ov (h z hz)

/-- ∗10·11·21 with a fresh name supplied. -/
theorem allI (ou : GenX.Uses 0 u) (h : ∀ z, G z = some .ind → D (p ⇒ at' z u)) :
    D (p ⇒ every u) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup p u p u
  exact K.genI hz f1 f2 ou (h z hz)

/-- ∗10·11·23 with a fresh name supplied. -/
theorem exElim (ou : GenX.Uses 0 u) (h : ∀ z, G z = some .ind → D (at' z u ⇒ p)) :
    D (ex u ⇒ p) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup p u p u
  exact K.exE hz f1 f2 ou (h z hz)

/-- "∗4·2 . (Df)": two formulas related by definitional steps are equivalent. -/
theorem defEq {a b : F} (s : XSteps a b) (hb : Fine G b) : D (a ⇔ b) := by
  have h := K.iff_refl sup hb
  have run : ∀ {x z : F}, XSteps x z → D z → D x := fun s d => by
    induction s with
    | refl => exact d
    | step e _ ih => exact K.step e (ih d)
  exact run (xs_neg (xs_left _ (xs_neg (xs_left _ (xs_neg s)))))
    (run (xs_neg (xs_right _ (xs_neg (xs_right _ s)))) h)
end rules

/-- One definitional step. -/
theorem one {a b : F} (e : XAtStep a b) : XSteps a b := .step e (.refl _)

/-- Comp (∗3·43) as a rule, in `GTrace`. -/
theorem compG (sup : Supply G) {a b c : F} (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (h : GTrace G (a ⇒ b)) (k : GTrace G (a ⇒ c)) : GTrace G (a ⇒ b & c) :=
  .detach (kitG.conj sup (by fine) (by fine) h k)
    (pcG sup ha hb hc hc (Principia.PM_3_43 v0 v1 v2))

/-- ∗3·44 as a rule, in `GTrace`. -/
theorem caseG (sup : Supply G) {a b c : F} (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (h : GTrace G (b ⇒ a)) (k : GTrace G (c ⇒ a)) : GTrace G (b ∨' c ⇒ a) :=
  .detach (kitG.conj sup (by fine) (by fine) h k)
    (pcG sup ha hb hc hc (Principia.PM_3_44 v0 v1 v2))

section star10
variable (sup : Supply G)
include sup

/-! ## ∗10·01 to ∗10·26 -/

/-- p. 145: "in either case we have" (∃x).φx .≡. ∼(x).∼φx. In ∗9 this is a
    theorem; ∗10·01 makes it a definition only in the alternative method. -/
theorem pm1001 (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex u ⇔ .neg (every (.neg u))) := by
  have a : XTrace G (ex u ⇔ ex (.neg (.neg u))) := congB kitX sup exist hu (by fine) ou ou fun z hz => by
    have := hu.at' hz
    exact kitX.pc sup this this this this (free_4_13 v0)
  exact kitX.iff_trans sup (by fine) (by fine) (by fine) a
    (kitX.iff_symm sup (by fine) (by fine) (defEq kitX sup (one (.base (.root .d01))) (by fine)))

theorem pm101 (hy : G y = some .ind) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u ⇒ at' y u) := kitX.spec sup hy hu ou

/-- ∗10·11, as a rule: the name does not occur in the matrix. -/
theorem pm1011 (hy : G y = some .ind) (fu : ¬ Occurs y u) (ou : GenX.Uses 0 u)
    (h : XTrace G (at' y u)) : XTrace G (every u) := by
  have _ := sup; exact kitX.all hy fu ou h

theorem pm1012 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (shift p ∨' u) ⇒ p ∨' every u) :=
  pm1012_general sup (Fine.bind univ (by fine) (by uses)).ready (Fine.bind univ (by fine) (by uses)).good

/-- ∗10·13, as a rule. "φx̂ and ψx̂ take arguments of the same type" is the
    condition that both matrices are bodies of the individual binder in the
    same context, instantiated at one name y. -/
theorem pm1013 (hy : G y = some .ind) (hu : Body G u) (hv : Body G v)
    (h : XTrace G (at' y u)) (k : XTrace G (at' y v)) : XTrace G (at' y (u & v)) :=
  kitX.conj sup (hu.at' hy) (hv.at' hy) h k

/-- ∗10·14, by ∗10·1, ∗10·13 and ∗3·47. -/
theorem pm1014 (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u)
    (ov : GenX.Uses 0 v) : XTrace G (every u & every v ⇒ at' y u & at' y v) :=
  kitX.mono_conj sup (by fine) (by fine) (by fine) (by fine) (pm101 sup hy hu ou) (pm101 sup hy hv ov)

theorem pm102 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (shift p ∨' u) ⇔ p ∨' every u) := by
  refine kitX.iff sup (by fine) (by fine) (pm1012 sup hp hu ou) ?_
  refine allI kitX sup (by uses) fun z hz => ?_
  inst
  exact kitX.mono_disj sup hp (by fine) hp (by fine) (kitX.id' sup hp) (pm101 sup hz hu ou)

/-- ∗10·21, by ∗10·2 at ∼p. -/
theorem pm1021 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (shift p ⇒ u) ⇔ p ⇒ every u) := pm102 sup hp.neg hu ou

/-- The half of ∗10·22 that uses each hypothesis once. -/
theorem pm1022_conv (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every u & every v ⇒ every (u & v)) :=
  allI kitX sup (by uses) fun _ hz => pm1014 sup hz hu hv ou ov

theorem allL (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (every (u & v) ⇒ every u) :=
  monoAll kitX sup (by fine) hu (by uses) ou fun z hz => by
    have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (free_3_26 v0 v1)
theorem allR (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u & v) ⇒ every v) :=
  monoAll kitX sup (by fine) hv (by uses) ov fun z hz => by
    have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (free_3_27 v0 v1)

/-- ∗10·22. -/
theorem pm1022 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    GTrace G (every (u & v) ⇔ every u & every v) :=
  kitG.iff sup (by fine) (by fine)
    (compG sup (by fine) (by fine) (by fine) (.ofX (allL sup hu hv ou ov)) (.ofX (allR sup hu hv ou ov)))
    (.ofX (pm1022_conv sup hu hv ou ov))

/-- ∗10·23, by the printed route of the ∗9 method: ∗4·2 with ∗9·02 and ∗9·03. -/
theorem pm1023 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (u ⇒ shift p) ⇔ ex u ⇒ p) :=
  kitX.iff_symm sup (by fine) (by fine)
    (defEq kitX sup (.step (.left (.base (.root .d02))) (one .ext03)) (by fine))

/-- ∗10·24 is ∗9·1, in the unchanged calculus. -/
theorem pm1024 (hy : G y = some .ind) (hu : Body G u) :
    Trace G .original (at' y u ⇒ ex u) := by have _ := sup; exact .pm91 hy hu.body

theorem pm1025 (hu : Body G u) (ou : GenX.Uses 0 u) : XTrace G (every u ⇒ ex u) := by
  obtain ⟨z, hz, _⟩ := sup u
  exact kitX.syl sup (by fine) (by fine) (by fine) (pm101 sup hz hu ou) (.base (pm1024 sup hz hu))

/-- ∗10·252, by ∗4·2 and ∗9·02. -/
theorem pm10252 (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (.neg (ex u) ⇔ every (.neg u)) :=
  defEq kitX sup (one (.base (.root .d02))) (by fine)

/-- ∗10·253, by ∗4·2 and ∗9·01. -/
theorem pm10253 (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (.neg (every u) ⇔ ex (.neg u)) :=
  defEq kitX sup (one (.base (.root .d01))) (by fine)

theorem pm10251 (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every (.neg u) ⇒ .neg (every u)) :=
  kitX.syl sup (by fine) (by fine) (by fine) (pm1025 sup hu.neg ou)
    (kitX.bwd sup (by fine) (by fine) (pm10253 sup hu ou))

theorem pm1026 (hy : G y = some .ind) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) :
    XTrace G (every (u ⇒ v) & at' y u ⇒ at' y v) :=
  kitX.imp sup (by fine) (by fine) (by fine) (pm101 sup (u := u ⇒ v) hy (by fine) (by uses))

/-! ## ∗10·27 to ∗10·322 -/

theorem pm1027 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇒ v) ⇒ every u ⇒ every v) :=
  have h : Fine G (every (u ⇒ v) ⇒ every u ⇒ every v) := by fine
  pm1027_general sup h.ready h.good

/-- ∗10·28 (∗9·22) at every admissible pair of matrices. The witness of φ is
    the witness of ψ. -/
theorem pm1028 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇒ v) ⇒ ex u ⇒ ex v) := by
  refine kitX.comm sup (by fine) (by fine) (by fine) (exElim kitX sup ou fun z hz => ?_)
  have a := hu.at' hz; have b := hv.at' hz
  have s : XTrace G (every (u ⇒ v) ⇒ at' z u ⇒ at' z v) :=
    pm101 sup (u := u ⇒ v) hz (by fine) (by uses)
  exact kitX.comm sup (by fine) (by fine) (by fine)
    (kitX.syl sup (by fine) (by fine) (by fine) s
      (kitX.mp (.base (pm1024 sup hz hv)) (kitX.pc sup (p := at' z u) (q := at' z v) (r := ex v) (s := ex v)
        a b (by fine) (by fine) (free_2_05 v0 v1 v2))))

/-- ∗10·271, by ∗10·22, ∗10·27 and Comp. -/
theorem pm10271 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    GTrace G (every (u ⇔ v) ⇒ (every u ⇔ every v)) :=
  have hp : Fine G (every (u ⇔ v)) := by fine
  compG sup hp (by fine) (by fine)
    (.ofX (kitX.syl sup hp (by fine) (by fine)
      (allL sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1027 sup hu hv ou ov)))
    (.ofX (kitX.syl sup hp (by fine) (by fine)
      (allR sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1027 sup hv hu ov ou)))

/-- ∗10·281, by ∗10·22, ∗10·28 and Comp. -/
theorem pm10281 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    GTrace G (every (u ⇔ v) ⇒ (ex u ⇔ ex v)) :=
  have hp : Fine G (every (u ⇔ v)) := by fine
  compG sup hp (by fine) (by fine)
    (.ofX (kitX.syl sup hp (by fine) (by fine)
      (allL sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1028 sup hu hv ou ov)))
    (.ofX (kitX.syl sup hp (by fine) (by fine)
      (allR sup (u := u ⇒ v) (v := v ⇒ u) (by fine) (by fine) (by uses) (by uses)) (pm1028 sup hv hu ov ou)))

/-- ∗10·29, by ∗10·22, ∗4·76 and ∗10·271. -/
theorem pm1029 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) :
    GTrace G (every (u ⇒ v) & every (u ⇒ w) ⇔ every (u ⇒ v & w)) := by
  refine kitG.iff_trans sup (q := every ((u ⇒ v) & (u ⇒ w))) (by fine) (by fine) (by fine)
    (kitG.iff_symm sup (by fine) (by fine)
      (pm1022 sup (u := u ⇒ v) (v := u ⇒ w) (by fine) (by fine) (by uses) (by uses))) ?_
  refine congB kitG sup univ (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
  exact pcG sup a b c c (Principia.PM_4_76 v0 v1 v2)

/-- ∗10·3, by ∗10·22, Syll and ∗10·27. -/
theorem pm103 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇒ v) & every (v ⇒ w) ⇒ every (u ⇒ w)) := by
  refine kitX.syl sup (q := every ((u ⇒ v) & (v ⇒ w))) (by fine) (by fine) (by fine)
    (pm1022_conv sup (u := u ⇒ v) (v := v ⇒ w) (by fine) (by fine) (by uses) (by uses)) ?_
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
  exact kitX.pc sup a b c c (free_3_33 v0 v1 v2)

/-- ∗10·301, by ∗10·22, ∗4·22 and ∗10·27. -/
theorem pm10301 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇔ v) & every (v ⇔ w) ⇒ every (u ⇔ w)) := by
  refine kitX.syl sup (q := every ((u ⇔ v) & (v ⇔ w))) (by fine) (by fine) (by fine)
    (pm1022_conv sup (u := u ⇔ v) (v := v ⇔ w) (by fine) (by fine) (by uses) (by uses)) ?_
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
  exact kitX.pc sup a b c c (free_4_22 v0 v1 v2)

/-- ∗10·31, by Fact and ∗10·27. -/
theorem pm1031 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇒ v) ⇒ every (u & w ⇒ v & w)) := by
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
  exact kitX.pc sup a b c c (free_3_45 v0 v1 v2)

/-- ∗10·311, by ∗4·36 and ∗10·27. -/
theorem pm10311 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇔ v) ⇒ every (u & w ⇔ v & w)) := by
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
  exact kitX.pc sup a b c c (free_4_36 v0 v1 v2)

theorem allSwap (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇔ v) ⇒ every (v ⇔ u)) := by
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  have a := hu.at' hz; have b := hv.at' hz
  exact kitX.pc sup (p := at' z u ⇒ at' z v) (q := at' z v ⇒ at' z u) (r := at' z u) (s := at' z u)
    (by fine) (by fine) a a (free_3_22 v0 v1)

/-- ∗10·32. The printed proof uses ∗10·22 twice; this one exchanges the
    factors under the quantifier and stays in `XTrace`. -/
theorem pm1032 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇔ v) ⇔ every (v ⇔ u)) :=
  kitX.iff sup (by fine) (by fine) (allSwap sup hu hv ou ov) (allSwap sup hv hu ov ou)

/-- ∗10·321, by ∗10·32, Fact and ∗10·301. -/
theorem pm10321 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇔ v) & every (u ⇔ w) ⇒ every (v ⇔ w)) :=
  kitX.syl sup (q := every (v ⇔ u) & every (u ⇔ w)) (by fine) (by fine) (by fine)
    (kitX.mono_conj sup (by fine) (by fine) (by fine) (by fine) (allSwap sup hu hv ou ov)
      (kitX.id' sup (by fine)))
    (pm10301 sup hv hu hw ov ou ow)

/-- ∗10·322, by ∗10·32 and ∗10·301. -/
theorem pm10322 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) :
    XTrace G (every (v ⇔ u) & every (w ⇔ u) ⇒ every (v ⇔ w)) :=
  kitX.syl sup (q := every (v ⇔ u) & every (u ⇔ w)) (by fine) (by fine) (by fine)
    (kitX.mono_conj sup (by fine) (by fine) (by fine) (by fine) (kitX.id' sup (by fine))
      (allSwap sup hw hu ow ou))
    (pm10301 sup hv hu hw ov ou ow)

/-! ## ∗10·33 to ∗10·37: a constant part -/

theorem pm1033_conv (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (every u & p ⇒ every (u & shift p)) := by
  refine allI kitX sup (by uses) fun z hz => ?_
  inst
  exact kitX.mono_conj sup (by fine) hp (by fine) hp (pm101 sup hz hu ou) (kitX.id' sup hp)

/-- ∗10·33, by ∗10·1, ∗3·26, ∗3·27, Comp and Fact. -/
theorem pm1033 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    GTrace G (every (u & shift p) ⇔ every u & p) := by
  have hA : Fine G (every (u & shift p)) := by fine
  obtain ⟨z, hz, _⟩ := sup u
  have s : XTrace G (every (u & shift p) ⇒ at' z u & p) := by
    have := pm101 sup (u := u & shift p) hz (by fine) (by uses)
    simpa only [at_neg, at_disj, at_shift] using this
  have r : XTrace G (every (u & shift p) ⇒ p) := kitX.syl sup hA (by fine) hp s
    (kitX.pc sup (p := at' z u) (q := p) (r := p) (s := p) (by fine) hp hp hp (free_3_27 v0 v1))
  have l : XTrace G (every (u & shift p) ⇒ every u) :=
    monoAll kitX sup (by fine) hu (by uses) ou fun x hx => by
      have a := hu.at' hx
      inst
      exact kitX.pc sup a hp hp hp (free_3_26 v0 v1)
  exact kitG.iff sup hA (by fine) (compG sup hA (by fine) hp (.ofX l) (.ofX r))
    (.ofX (pm1033_conv sup hp hu ou))

/-- ∗10·34, by ∗9·05, ∗9·01 and ∗1·01. -/
theorem pm1034 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex (u ⇒ shift p) ⇔ every u ⇒ p) :=
  kitX.iff_symm sup (by fine) (by fine)
    (defEq kitX sup (.step (.left (.base (.root .d01))) (one .ext05)) (by fine))

/-- ∗10·35. The first half splits one instance p.φz between p and (∃x).φx, so
    it needs no Comp; the printed proof derives the two factors separately. -/
theorem pm1035 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex (shift p & u) ⇔ p & ex u) := by
  refine kitX.iff sup (by fine) (by fine) (exElim kitX sup (by uses) fun z hz => ?_)
    (kitX.imp sup hp (by fine) (by fine) (kitX.comm sup (by fine) hp (by fine)
      (exElim kitX sup ou fun z hz => ?_)))
  · inst
    exact kitX.mono_conj sup hp (by fine) hp (by fine) (kitX.id' sup hp) (.base (pm1024 sup hz hu))
  · have e : XTrace G (p & at' z u ⇒ ex (shift p & u)) := by
      have := pm1024 sup (u := shift p & u) hz (by fine)
      simp only [at_neg, at_disj, at_shift] at this
      exact .base this
    exact kitX.comm sup hp (by fine) (by fine) (kitX.exp sup hp (by fine) (by fine) e)

/-- ∗10·36, by ∗9·05. -/
theorem pm1036 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex (u ∨' shift p) ⇔ ex u ∨' p) :=
  kitX.iff_symm sup (by fine) (by fine) (defEq kitX sup (one .ext05) (by fine))

/-- ∗10·37. PM cites ∗10·36 at ∼p; the disjuncts stand in the other order here,
    which is ∗9·06. -/
theorem pm1037 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex (shift p ⇒ u) ⇔ p ⇒ ex u) :=
  kitX.iff_symm sup (by fine) (by fine) (defEq kitX sup (one (.ext06 (r := .neg p))) (by fine))

/-! ## ∗10·39 to ∗10·43 -/

/-- ∗10·39, by ∗10·22, ∗3·47 and ∗10·27. -/
theorem pm1039 (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) :
    XTrace G (every (u ⇒ w) & every (v ⇒ t) ⇒ every (u & v ⇒ w & t)) := by
  refine kitX.syl sup (q := every ((u ⇒ w) & (v ⇒ t))) (by fine) (by fine) (by fine)
    (pm1022_conv sup (u := u ⇒ w) (v := v ⇒ t) (by fine) (by fine) (by uses) (by uses)) ?_
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  exact kitX.pc sup (hu.at' hz) (hv.at' hz) (hw.at' hz) (ht.at' hz) (free_3_47 v0 v1 v2 v3)

/-- ∗10·4. The printed proof uses ∗10·39 twice and Comp; ∗4·38 under the
    quantifier gives it in `XTrace`. -/
theorem pm104 (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) :
    XTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u & v ⇔ w & t)) := by
  refine kitX.syl sup (q := every ((u ⇔ w) & (v ⇔ t))) (by fine) (by fine) (by fine)
    (pm1022_conv sup (u := u ⇔ w) (v := v ⇔ t) (by fine) (by fine) (by uses) (by uses)) ?_
  refine monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz => ?_
  exact kitX.pc sup (hu.at' hz) (hv.at' hz) (hw.at' hz) (ht.at' hz) (free_4_38 v0 v1 v2 v3)

/-- ∗10·41. The printed proof uses ∗3·44; monotonicity of ∨ suffices. -/
theorem pm1041 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (every u ∨' every v ⇒ every (u ∨' v)) :=
  allI kitX sup (by uses) fun _ hz => kitX.mono_disj sup (by fine) (by fine) (by fine) (by fine)
    (pm101 sup hz hu ou) (pm101 sup hz hv ov)

/-- ∗10·411, by ∗10·14, ∗4·39 and ∗10·11·21. -/
theorem pm10411 (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (_ow : GenX.Uses 0 w) (_ot : GenX.Uses 0 t) :
    XTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every (u ∨' v ⇔ w ∨' t)) :=
  allI kitX sup (by uses) fun z hz =>
    kitX.syl sup (by fine) (by fine) (by fine)
      (pm1014 sup (u := u ⇔ w) (v := v ⇔ t) hz (by fine) (by fine) (by uses) (by uses))
      (kitX.pc sup (hu.at' hz) (hv.at' hz) (hw.at' hz) (ht.at' hz) (free_4_39 v0 v1 v2 v3))

/-- ∗10·412, by ∗4·11 under the quantifier. The equivalence is asserted at each
    instance, so ∗10·271 is used only as a rule and ∗1·2 is not needed. -/
theorem pm10412 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (every (u ⇔ v) ⇔ every (.neg u ⇔ .neg v)) :=
  congB kitX sup univ (by fine) (by fine) (by uses) (by uses) fun z hz =>
    kitX.pc sup (hu.at' hz) (hv.at' hz) (hu.at' hz) (hu.at' hz) (free_4_11 v0 v1)

/-- ∗10·413, by ∗10·411 and ∗10·412. -/
theorem pm10413 (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) :
    XTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇒ v) ⇔ (w ⇒ t))) :=
  kitX.syl sup (q := every (.neg u ⇔ .neg w) & every (v ⇔ t)) (by fine) (by fine) (by fine)
    (kitX.mono_conj sup (by fine) (by fine) (by fine) (by fine)
      (kitX.fwd sup (by fine) (by fine) (pm10412 sup hu hw ou ow)) (kitX.id' sup (by fine)))
    (pm10411 sup hu.neg hv hw.neg ht ou ov ow ot)

/-- ∗10·414, by ∗10·413 (twice), ∗10·32, ∗10·4 and Comp. -/
theorem pm10414 (hu : Body G u) (hv : Body G v) (hw : Body G w) (ht : Body G t)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) (ot : GenX.Uses 0 t) :
    GTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((u ⇔ v) ⇔ (w ⇔ t))) := by
  have hA : Fine G (every (u ⇔ w)) := by fine
  have hB : Fine G (every (v ⇔ t)) := by fine
  have b : XTrace G (every (u ⇔ w) & every (v ⇔ t) ⇒ every ((v ⇒ u) ⇔ (t ⇒ w))) :=
    kitX.syl sup (by fine) (by fine) (by fine) (kitX.pc sup hA hB hA hA (free_3_22 v0 v1))
      (pm10413 sup hv hu ht hw ov ou ot ow)
  exact kitG.syl sup (by fine) (by fine) (by fine)
    (compG sup (by fine) (by fine) (by fine) (.ofX (pm10413 sup hu hv hw ht ou ov ow ot)) (.ofX b))
    (.ofX (pm104 sup (u := u ⇒ v) (v := v ⇒ u) (w := w ⇒ t) (t := t ⇒ w)
      (by fine) (by fine) (by fine) (by fine) (by uses) (by uses) (by uses) (by uses)))

/-- The half of ∗10·42 from the disjunction under the quantifier. -/
theorem pm1042_conv (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (ex (u ∨' v) ⇒ ex u ∨' ex v) :=
  exElim kitX sup (by uses) fun z hz => by
    have a := hu.at' hz; have b := hv.at' hz
    exact kitX.mono_disj sup a b (by fine) (by fine)
      (.base (pm1024 sup hz hu)) (.base (pm1024 sup hz hv))

/-- ∗10·42. PM goes through ∗10·22 and ∗10·253; this proof uses ∗10·28 and
    ∗3·44 directly. -/
theorem pm1042 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    GTrace G (ex u ∨' ex v ⇔ ex (u ∨' v)) := by
  refine kitG.iff sup (by fine) (by fine) (caseG sup (by fine) (by fine) (by fine)
    (.ofX (monoEx kitX sup hu (by fine) ou (by uses) fun z hz => ?_))
    (.ofX (monoEx kitX sup hv (by fine) ov (by uses) fun z hz => ?_)))
    (.ofX (pm1042_conv sup hu hv ou ov))
  · have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (free_2_2 v0 v1)
  · have a := hu.at' hz; have b := hv.at' hz
    exact kitX.pc sup a b a a (.add v0 v1)

/-- ∗10·43, by ∗10·1 and ∗5·32. -/
theorem pm1043 (hy : G y = some .ind) (hu : Body G u) (hv : Body G v)
    (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    GTrace G (every (u ⇔ v) & at' y u ⇔ every (u ⇔ v) & at' y v) := by
  have a := hu.at' hy; have b := hv.at' hy
  have hA : Fine G (every (u ⇔ v)) := by fine
  exact .detach (.ofX (pm101 sup (u := u ⇔ v) hy (by fine) (by uses)))
    (kitG.fwd sup (by fine) (by fine) (pcG sup hA a b b (Principia.PM_5_32 v0 v1 v2)))

/-! ## ∗10·5 to ∗10·57 -/

/-- ∗10·5, (1): by ∗3·26, ∗10·11 and ∗10·28. -/
theorem pm105_line1 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (ex (u & v) ⇒ ex u) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup u v u v
  have a := hu.at' hz; have b := hv.at' hz
  have l : XTrace G (every (u & v ⇒ u)) := pm1011 sup hz
    (fun o => o.elim (fun o => o.elim f1 f2) f1) (by uses)
    (kitX.pc sup a b a a (free_3_26 v0 v1))
  exact .detach l (pm1028 sup (by fine) hu (by uses) ou)

/-- ∗10·5, (2): by ∗3·27, ∗10·11 and ∗10·28. -/
theorem pm105_line2 (hu : Body G u) (hv : Body G v) (_ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    XTrace G (ex (u & v) ⇒ ex v) := by
  obtain ⟨z, hz, f1, f2, _⟩ := fresh4 sup u v u v
  have a := hu.at' hz; have b := hv.at' hz
  have l : XTrace G (every (u & v ⇒ v)) := pm1011 sup hz
    (fun o => o.elim (fun o => o.elim f1 f2) f2) (by uses)
    (kitX.pc sup a b a a (free_3_27 v0 v1))
  exact .detach l (pm1028 sup (by fine) hv (by uses) ov)

/-- **∗10·5 by the printed proof**: (1), (2) and Comp. Comp uses the
    hypothesis (∃x).φx.ψx twice, so this route is in `GTrace`. -/
theorem pm105_printed (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) :
    GTrace G (ex (u & v) ⇒ ex u & ex v) :=
  compG sup (by fine) (by fine) (by fine) (.ofX (pm105_line1 sup hu hv ou ov))
    (.ofX (pm105_line2 sup hu hv ou ov))

/-- **∗10·5 without Comp.** One witness z satisfies φ and ψ; φz gives
    (∃x).φx and ψz gives (∃x).ψx, each used once (∗10·24, ∗3·47, ∗10·23).
    Here z is shared by the two factors of the hypothesis, while each factor of
    the conclusion has its own quantifier. -/
theorem pm105 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (ex (u & v) ⇒ ex u & ex v) :=
  exElim kitX sup (by uses) fun z hz => by
    have a := hu.at' hz; have b := hv.at' hz
    exact kitX.mono_conj sup a b (by fine) (by fine)
      (.base (pm1024 sup hz hu)) (.base (pm1024 sup hz hv))

/-- ∗10·51, by ∗10·252 and ∗4·51 (with ∗1·01) under the quantifier. -/
theorem pm1051 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (.neg (ex (u & v)) ⇔ every (u ⇒ .neg v)) :=
  kitX.iff_trans sup (q := every (.neg (u & v))) (by fine) (by fine) (by fine)
    (pm10252 sup (by fine) (by uses))
    (congB kitX sup univ (by fine) (by fine) (by uses) (by uses) fun z hz =>
      kitX.pc sup (hu.at' hz) (hv.at' hz) (hu.at' hz) (hu.at' hz) (free_4_51 v0 v1))

/-- ∗10·52, by ∗5·5 and ∗10·23. -/
theorem pm1052 (hp : Fine G p) (hu : Body G u) (ou : GenX.Uses 0 u) :
    XTrace G (ex u ⇒ (every (u ⇒ shift p) ⇔ p)) := by
  have hE : Fine G (ex u) := by fine
  have h : XTrace G (ex u ⇒ ((ex u ⇒ p) ⇔ p)) := kitX.pc sup hE hp hp hp (free_5_5 v0 v1)
  refine kitX.mp h (kitX.fwd sup (by fine) (by fine)
    (kitX.cong_imp sup hE (by fine) hE (by fine) (kitX.iff_refl sup hE)
      (kitX.cong_iff sup (by fine) hp (by fine) hp
        (kitX.iff_symm sup (by fine) (by fine) (pm1023 sup hp hu ou)) (kitX.iff_refl sup hp))))

/-- ∗10·53, by ∗2·21, ∗10·27 and ∗10·252. -/
theorem pm1053 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    XTrace G (.neg (ex u) ⇒ every (u ⇒ v)) :=
  kitX.syl sup (q := every (.neg u)) (by fine) (by fine) (by fine)
    (kitX.fwd sup (by fine) (by fine) (pm10252 sup hu ou))
    (monoAll kitX sup (by fine) (by fine) (by uses) (by uses) fun z hz =>
      kitX.pc sup (hu.at' hz) (hv.at' hz) (hu.at' hz) (hu.at' hz) (free_2_21 v0 v1))

/-- ∗10·541, by Assoc under the quantifier and ∗10·2. -/
theorem pm10541 (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u)
    (_ov : GenX.Uses 0 v) : XTrace G (every (u ⇒ shift p ∨' v) ⇔ p ∨' every (u ⇒ v)) := by
  refine kitX.iff_trans sup (q := every (shift p ∨' (u ⇒ v))) (by fine) (by fine) (by fine)
    (congB kitX sup univ (by fine) (by fine) (by uses) (by uses) fun z hz => ?_)
    (pm102 sup hp (by fine) (by uses))
  have a := (hu.at' hz).neg; have b := hv.at' hz
  inst
  exact kitX.iff sup (by fine) (by fine) (kitX.pc sup a hp b b (.assoc v0 v1 v2))
    (kitX.pc sup hp a b b (.assoc v0 v1 v2))

/-- ∗10·542, by ∗10·541 at ∼p. -/
theorem pm10542 (hp : Fine G p) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u)
    (ov : GenX.Uses 0 v) : XTrace G (every (u ⇒ shift p ⇒ v) ⇔ p ⇒ every (u ⇒ v)) :=
  pm10541 sup hp.neg hu hv ou ov

/-- ∗10·55, by ∗4·71, ∗10·27, ∗10·281 and ∗5·32. -/
theorem pm1055 (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (_ov : GenX.Uses 0 v) :
    GTrace G (ex (u & v) & every (u ⇒ v) ⇔ ex u & every (u ⇒ v)) := by
  have hH : Fine G (every (u ⇒ v)) := by fine
  have hA : Fine G (ex (u & v)) := by fine
  have hB : Fine G (ex u) := by fine
  have l1 : GTrace G (every (u ⇒ v) ⇒ every (u ⇔ u & v)) :=
    monoAll kitG sup (by fine) (by fine) (by uses) (by uses) fun z hz => by
      have a := hu.at' hz; have b := hv.at' hz
      exact kitG.fwd sup (by fine) (by fine) (pcG sup a b b b (Principia.PM_4_71 v0 v1))
  have l2 : GTrace G (every (u ⇒ v) ⇒ (ex u ⇔ ex (u & v))) :=
    kitG.syl sup hH (by fine) (by fine) l1 (pm10281 sup hu (by fine) ou (by uses))
  have l3 : GTrace G (every (u ⇒ v) & ex u ⇔ every (u ⇒ v) & ex (u & v)) :=
    .detach l2 (kitG.fwd sup (by fine) (by fine) (pcG sup hH hB hA hA (Principia.PM_5_32 v0 v1 v2)))
  have sw {a b : F} (ha : Fine G a) (hb : Fine G b) : GTrace G (a & b ⇔ b & a) :=
    pcG sup ha hb hb hb (Principia.PM_4_3 v0 v1)
  exact kitG.iff_trans sup (by fine) (by fine) (by fine) (sw hA hH)
    (kitG.iff_trans sup (by fine) (by fine) (by fine) (kitG.iff_symm sup (by fine) (by fine) l3) (sw hH hB))

/-- ∗10·56, by ∗10·31, ∗10·28 and Imp. -/
theorem pm1056 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) :
    XTrace G (every (u ⇒ v) & ex (u & w) ⇒ ex (v & w)) :=
  kitX.imp sup (by fine) (by fine) (by fine)
    (kitX.syl sup (by fine) (by fine) (by fine) (pm1031 sup hu hv hw ou ov ow)
      (pm1028 sup (u := u & w) (v := v & w) (by fine) (by fine) (by uses) (by uses)))

/-- ∗10·57, by ∗10·51, Fact, ∗10·29, ∗5·61 and ∗5·6. -/
theorem pm1057 (hu : Body G u) (hv : Body G v) (hw : Body G w)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (ow : GenX.Uses 0 w) :
    GTrace G (every (u ⇒ v ∨' w) ⇒ every (u ⇒ v) ∨' ex (u & w)) := by
  have hA : Fine G (every (u ⇒ v ∨' w)) := by fine
  have hE : Fine G (ex (u & w)) := by fine
  have hC : Fine G (every (u ⇒ v)) := by fine
  have l1 : GTrace G (every (u ⇒ v ∨' w) & .neg (ex (u & w)) ⇒
      every (u ⇒ v ∨' w) & every (u ⇒ .neg w)) :=
    kitG.mono_conj sup hA (by fine) hA (by fine) (kitG.id' sup hA)
      (.ofX (kitX.fwd sup (by fine) (by fine) (pm1051 sup hu hw ou ow)))
  have l2 := kitG.fwd sup (by fine) (by fine)
    (pm1029 sup (u := u) (v := v ∨' w) (w := .neg w) hu (by fine) (by fine) ou (by uses) ow)
  have l3 : GTrace G (every (u ⇒ (v ∨' w) & .neg w) ⇒ every (u ⇒ v)) :=
    monoAll kitG sup (by fine) (by fine) (by uses) (by uses) fun z hz => by
      have a := hu.at' hz; have b := hv.at' hz; have c := hw.at' hz
      have e : GTrace G ((at' z v ∨' at' z w) & .neg (at' z w) ⇒ at' z v & .neg (at' z w)) :=
        kitG.fwd sup (by fine) (by fine) (pcG sup b c c c (Principia.PM_5_61 v0 v1))
      have f : GTrace G (at' z v & .neg (at' z w) ⇒ at' z v) :=
        kitG.pc sup b c.neg b b (free_3_26 v0 v1)
      exact kitG.mono_disj sup a.neg (by fine) a.neg b (kitG.id' sup a.neg)
        (kitG.syl sup (by fine) (by fine) b e f)
  have l4 : GTrace G (every (u ⇒ v ∨' w) & .neg (ex (u & w)) ⇒ every (u ⇒ v)) :=
    kitG.syl sup (by fine) (by fine) hC l1 (kitG.syl sup (by fine) (by fine) hC l2 l3)
  have l5 : GTrace G (every (u ⇒ v ∨' w) ⇒ ex (u & w) ∨' every (u ⇒ v)) :=
    .detach l4 (kitG.fwd sup (by fine) (by fine) (pcG sup hA hE hC hC (Principia.PM_5_6 v0 v1 v2)))
  exact kitG.syl sup hA (by fine) (by fine) l5 (kitG.pc sup hE hC hC hC (.perm v0 v1))

end star10
end M2.SectionB.S10

#print axioms M2.SectionB.S10.at_neg
#print axioms M2.SectionB.S10.at_disj
#print axioms M2.SectionB.S10.at_shift
#print axioms M2.SectionB.S10.monoAll
#print axioms M2.SectionB.S10.monoEx
#print axioms M2.SectionB.S10.congB
#print axioms M2.SectionB.S10.allI
#print axioms M2.SectionB.S10.exElim
#print axioms M2.SectionB.S10.defEq
#print axioms M2.SectionB.S10.one
#print axioms M2.SectionB.S10.compG
#print axioms M2.SectionB.S10.caseG
#print axioms M2.SectionB.S10.pm1001
#print axioms M2.SectionB.S10.pm101
#print axioms M2.SectionB.S10.pm1011
#print axioms M2.SectionB.S10.pm1012
#print axioms M2.SectionB.S10.pm1013
#print axioms M2.SectionB.S10.pm1014
#print axioms M2.SectionB.S10.pm102
#print axioms M2.SectionB.S10.pm1021
#print axioms M2.SectionB.S10.pm1022_conv
#print axioms M2.SectionB.S10.allL
#print axioms M2.SectionB.S10.allR
#print axioms M2.SectionB.S10.pm1022
#print axioms M2.SectionB.S10.pm1023
#print axioms M2.SectionB.S10.pm1024
#print axioms M2.SectionB.S10.pm1025
#print axioms M2.SectionB.S10.pm10252
#print axioms M2.SectionB.S10.pm10253
#print axioms M2.SectionB.S10.pm10251
#print axioms M2.SectionB.S10.pm1026
#print axioms M2.SectionB.S10.pm1027
#print axioms M2.SectionB.S10.pm1028
#print axioms M2.SectionB.S10.pm10271
#print axioms M2.SectionB.S10.pm10281
#print axioms M2.SectionB.S10.pm1029
#print axioms M2.SectionB.S10.pm103
#print axioms M2.SectionB.S10.pm10301
#print axioms M2.SectionB.S10.pm1031
#print axioms M2.SectionB.S10.pm10311
#print axioms M2.SectionB.S10.allSwap
#print axioms M2.SectionB.S10.pm1032
#print axioms M2.SectionB.S10.pm10321
#print axioms M2.SectionB.S10.pm10322
#print axioms M2.SectionB.S10.pm1033_conv
#print axioms M2.SectionB.S10.pm1033
#print axioms M2.SectionB.S10.pm1034
#print axioms M2.SectionB.S10.pm1035
#print axioms M2.SectionB.S10.pm1036
#print axioms M2.SectionB.S10.pm1037
#print axioms M2.SectionB.S10.pm1039
#print axioms M2.SectionB.S10.pm104
#print axioms M2.SectionB.S10.pm1041
#print axioms M2.SectionB.S10.pm10411
#print axioms M2.SectionB.S10.pm10412
#print axioms M2.SectionB.S10.pm10413
#print axioms M2.SectionB.S10.pm10414
#print axioms M2.SectionB.S10.pm1042_conv
#print axioms M2.SectionB.S10.pm1042
#print axioms M2.SectionB.S10.pm1043
#print axioms M2.SectionB.S10.pm105_line1
#print axioms M2.SectionB.S10.pm105_line2
#print axioms M2.SectionB.S10.pm105_printed
#print axioms M2.SectionB.S10.pm105
#print axioms M2.SectionB.S10.pm1051
#print axioms M2.SectionB.S10.pm1052
#print axioms M2.SectionB.S10.pm1053
#print axioms M2.SectionB.S10.pm10541
#print axioms M2.SectionB.S10.pm10542
#print axioms M2.SectionB.S10.pm1055
#print axioms M2.SectionB.S10.pm1056
#print axioms M2.SectionB.S10.pm1057
