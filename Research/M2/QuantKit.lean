import Research.M2.Star10Advance
import Research.M2.ContractionPackage

/-
CC-003, CC-004 · Derived quantifier rules and congruence, without a new
primitive. Experimental, AI-drafted, pending review by Codex.

`Kit G D` lists what a calculus `D` must offer: it contains `XTrace` and is
closed under detachment, the extended definitional steps and generalization.
`XTrace` and `GTrace` both do (`kitX`, `kitG`), so each rule below holds in
both. No field is a replacement rule: replacement is proved.

`Fine G p`  : p is ready in G and admissible (`Good`).
`Body G u`  : the same for the matrix of an individual binder.
`Uses 0 u`  : the bound variable occurs in u (∗9·13 generalizes a name that
              occurs, so a vacuous binder is outside these results).
-/
namespace M2.SectionB.Quant
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10
open M2.TwoBinder
open Principia (Formula)
open Principia.NoTaut (DerivesC)

variable {G : Ctx} {D : F → Prop}

/-! ## Notation -/

/-- p . q, by ∗3·01. -/
abbrev conjF (p q : F) : F := .neg (disj (.neg p) (.neg q))
/-- p ≡ q, by ∗4·01. -/
abbrev iffF (p q : F) : F := conjF (impliesF p q) (impliesF q p)
/-- φy. -/
abbrev at' (y : Nat) (u : F) : F := instantiateF (free y) u

scoped infixr:60 " ⇒ " => impliesF
scoped infixr:66 " & " => conjF
scoped infix:55 " ⇔ " => iffF
scoped infixr:64 " ∨' " => F.disj

/-! ## Side conditions -/

structure Fine (G : Ctx) (p : F) : Prop where
  ready : Ready G p
  good : Good p

structure Body (G : Ctx) (u : F) : Prop where
  body : BodyAt G .ind u
  good : Good u

theorem Fine.neg {p : F} (h : Fine G p) : Fine G (.neg p) := ⟨h.ready, good_neg h.good⟩
theorem Fine.disj {p q : F} (h : Fine G p) (k : Fine G q) : Fine G (.disj p q) :=
  ⟨ready_disj h.ready k.ready, good_disj h.good k.good⟩
theorem Fine.bind {u : F} (q : Q) (h : Body G u) (o : GenX.Uses 0 u) : Fine G (.bind q .ind u) :=
  ⟨h.body, ⟨h.good.adm, ⟨o, h.good.nonvac⟩, ⟨rfl, h.good.ind⟩⟩⟩
theorem Body.neg {u : F} (h : Body G u) : Body G (.neg u) := ⟨h.body, good_neg h.good⟩
theorem Body.disj {u v : F} (h : Body G u) (k : Body G v) : Body G (.disj u v) :=
  ⟨⟨⟨h.body.1, k.body.1⟩, h.body.2, k.body.2⟩, good_disj h.good k.good⟩
theorem Body.shift {p : F} (h : Fine G p) : Body G (shift p) :=
  ⟨⟨apply_ty (weak_maps G emptyB .ind) h.ready.1, apply_scope (weak_fits 0) h.ready.2⟩,
    ⟨adm_apply h.good.adm plainAct_weak, nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩
theorem Body.at' {u : F} {y : Nat} (h : Body G u) (hy : G y = some .ind) : Fine G (at' y u) :=
  ⟨pm915_open h.body (Has.var hy) True.intro,
    ⟨adm_apply h.good.adm (plainAct_open y), nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩⟩

/-- Find an occurrence of the bound variable in a compound matrix. -/
syntax "uses" : tactic
macro_rules
  | `(tactic| uses) => `(tactic| first
      | assumption
      | exact Or.inl (by uses)
      | exact Or.inr (by uses))

/-- Discharge `Fine`, `Body` and `Uses` goals for compound formulas. -/
macro "fine" : tactic => `(tactic|
  repeat' (first
    | assumption
    | apply Fine.disj
    | apply Fine.neg
    | apply Fine.bind
    | apply Body.disj
    | apply Body.neg
    | apply Body.shift
    | apply Body.at'
    | uses))

/-! ## Propositional schemata at admissible formulas -/

def s4 (p q r s : F) : Nat → F
  | 0 => p | 1 => q | 2 => r | _ => s

theorem adm4 {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s) :
    Adm G (s4 p q r s) where
  ready i := by match i with
    | 0 => exact hp.ready
    | 1 => exact hq.ready
    | 2 => exact hr.ready
    | _+3 => exact hs.ready
  good i := by match i with
    | 0 => exact hp.good
    | 1 => exact hq.good
    | 2 => exact hr.good
    | _+3 => exact hs.good

abbrev v0 : Formula := .var 0
abbrev v1 : Formula := .var 1
abbrev v2 : Formula := .var 2
abbrev v3 : Formula := .var 3

/-- A Section A schema derivable without ∗1·2, at four admissible formulas. -/
theorem pcX (sup : Supply G) {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (hs : Fine G s) {A : Formula} (d : DerivesC A) : XTrace G (tr (s4 p q r s) A) :=
  liftC sup (adm4 hp hq hr hs) d

/-- Any Section A theorem, at four admissible formulas; in `GTrace`. -/
theorem pcG (sup : Supply G) {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (hs : Fine G s) {A : Formula} (d : Principia.Derives A) : GTrace G (tr (s4 p q r s) A) :=
  liftA sup (adm4 hp hq hr hs) d

/-! ## The kit -/

structure Kit (G : Ctx) (D : F → Prop) : Prop where
  ofX : ∀ {u}, XTrace G u → D u
  mp : ∀ {u w}, D u → D (u ⇒ w) → D w
  step : ∀ {u w}, XAtStep u w → D w → D u
  gen : ∀ {u y}, G y = some .ind → Occurs y u → D u → D (generalizeF y .ind u)

theorem kitX : Kit G (XTrace G) := ⟨id, .detach, .context, .generalize⟩
theorem kitG : Kit G (GTrace G) := ⟨.ofX, .detach, .context, .generalize⟩

namespace Kit
variable (K : Kit G D) (sup : Supply G)
include K sup

theorem pc {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    {A : Formula} (d : DerivesC A) : D (tr (s4 p q r s) A) := K.ofX (pcX sup hp hq hr hs d)

/-- ∗2·08. -/
theorem id' {p : F} (hp : Fine G p) : D (p ⇒ p) := K.ofX (pm21_general sup hp.ready hp.good)

/-- Syllogism as a rule (∗2·06 and detachment twice). -/
theorem syl {p q r : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (h : D (p ⇒ q)) (k : D (q ⇒ r)) : D (p ⇒ r) :=
  K.mp k (K.mp h (K.pc sup hp hq hr hr (Principia.NoTaut.Package.free_2_06 v0 v1 v2)))

/-- ∗3·03, ∗10·13: from two assertions, their product. -/
theorem conj {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D p) (k : D q) : D (p & q) :=
  K.mp k (K.mp h (K.pc sup hp hq hp hp (Principia.NoTaut.Package.free_3_2 v0 v1)))

theorem iff {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇒ q)) (k : D (q ⇒ p)) :
    D (p ⇔ q) := K.conj sup (by fine) (by fine) h k

theorem left {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p & q)) : D p :=
  K.mp h (K.pc sup hp hq hp hp (Principia.NoTaut.Package.free_3_26 v0 v1))
theorem right {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p & q)) : D q :=
  K.mp h (K.pc sup hp hq hp hp (Principia.NoTaut.Package.free_3_27 v0 v1))
theorem fwd {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇔ q)) : D (p ⇒ q) :=
  K.left sup (by fine) (by fine) h
theorem bwd {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇔ q)) : D (q ⇒ p) :=
  K.right sup (by fine) (by fine) h

/-- ∗2·04 as a rule: exchange two hypotheses. -/
theorem comm {p q r : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (h : D (p ⇒ q ⇒ r)) : D (q ⇒ p ⇒ r) :=
  K.mp h (K.pc sup hp hq hr hr (Principia.NoTaut.Package.free_2_04 v0 v1 v2))

/-- ∗3·31 and ∗3·3 as rules. -/
theorem imp {p q r : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (h : D (p ⇒ q ⇒ r)) : D (p & q ⇒ r) :=
  K.mp h (K.pc sup hp hq hr hr (Principia.NoTaut.Package.free_3_31 v0 v1 v2))
theorem exp {p q r : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (h : D (p & q ⇒ r)) : D (p ⇒ q ⇒ r) :=
  K.mp h (K.pc sup hp hq hr hr (Principia.NoTaut.Package.free_3_3 v0 v1 v2))

/-- Transposition as a rule (∗2·16). -/
theorem transp {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇒ q)) : D (.neg q ⇒ .neg p) :=
  K.mp h (K.pc sup hp hq hp hp (Principia.NoTaut.Package.free_2_16 v0 v1))

/-! ## The four quantifier rules -/

/-- ∗10·1: (x).φx ⊃ φy. -/
theorem spec {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) (o : GenX.Uses 0 u) :
    D (every u ⇒ at' y u) := K.ofX (pm101_general sup hy hu.body (Fine.bind univ hu o).good)

omit sup in
/-- ∗10·24: φy ⊃ (∃x).φx. -/
theorem exI {u : F} {y : Nat} (hy : G y = some .ind) (hu : Body G u) :
    D (at' y u ⇒ ex u) := K.ofX (.base (.pm91 hy hu.body))

omit sup in
/-- ∗10·11 at a name that does not occur in the matrix. -/
theorem all {u : F} {z : Nat} (hz : G z = some .ind) (fu : ¬ Occurs z u) (o : GenX.Uses 0 u)
    (h : D (at' z u)) : D (every u) := by
  have := K.gen hz (occurs_open o z) h
  rwa [show generalizeF z .ind (at' z u) = every u from
    congrArg (F.bind univ .ind) (close_open_fresh fu)] at this

omit sup in
/-- ∗10·11·21, the passage from p ⊃ φz to p ⊃ (x).φx; z in neither p nor φ. -/
theorem genI {p u : F} {z : Nat} (hz : G z = some .ind) (fp : ¬ Occurs z p) (fu : ¬ Occurs z u)
    (o : GenX.Uses 0 u) (h : D (p ⇒ at' z u)) : D (p ⇒ every u) := by
  have g := K.gen hz (show Occurs z (disj (.neg p) (at' z u)) from .inr (occurs_open o z)) h
  have e : generalizeF z .ind (p ⇒ at' z u) = every (disj (shift (.neg p)) u) := by
    show F.bind univ .ind (disj (.neg (abstractF z p)) (abstractF z (at' z u))) = _
    rw [show abstractF z p = shift p from close_fresh0 fp, close_open_fresh fu]; rfl
  rw [e] at g
  exact K.step .ext04 g

omit sup in
/-- ∗10·11·23, the passage from φz ⊃ p to (∃x).φx ⊃ p; z in neither p nor φ. -/
theorem exE {p u : F} {z : Nat} (hz : G z = some .ind) (fp : ¬ Occurs z p) (fu : ¬ Occurs z u)
    (o : GenX.Uses 0 u) (h : D (at' z u ⇒ p)) : D (ex u ⇒ p) := by
  have g := K.gen hz (show Occurs z (disj (.neg (at' z u)) p) from .inl (occurs_open o z)) h
  have e : generalizeF z .ind (at' z u ⇒ p) = every (disj (.neg u) (shift p)) := by
    show F.bind univ .ind (disj (.neg (abstractF z (at' z u))) (abstractF z p)) = _
    rw [show abstractF z p = shift p from close_fresh0 fp, close_open_fresh fu]
  rw [e] at g
  exact K.step (.left (.base (.root .d02))) (K.step .ext03 g)

/-! ## Congruence as derived rules (CC-004)

Each takes derivable equivalences and returns a derivable equivalence. The
premise of a quantifier rule is the equivalence *at a name that occurs in
neither matrix*, which is uniform derivability; see `QuantControls` for why
the premise at a name that occurs elsewhere, or as a hypothesis, is not enough. -/

theorem iff_refl {p : F} (hp : Fine G p) : D (p ⇔ p) := K.iff sup hp hp (K.id' sup hp) (K.id' sup hp)
theorem iff_symm {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇔ q)) : D (q ⇔ p) :=
  K.iff sup hq hp (K.bwd sup hp hq h) (K.fwd sup hp hq h)
theorem iff_trans {p q r : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r)
    (h : D (p ⇔ q)) (k : D (q ⇔ r)) : D (p ⇔ r) :=
  K.iff sup hp hr (K.syl sup hp hq hr (K.fwd sup hp hq h) (K.fwd sup hq hr k))
    (K.syl sup hr hq hp (K.bwd sup hq hr k) (K.bwd sup hp hq h))

theorem cong_neg {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ⇔ q)) :
    D (.neg p ⇔ .neg q) :=
  K.iff sup (by fine) (by fine) (K.transp sup hq hp (K.bwd sup hp hq h))
    (K.transp sup hp hq (K.fwd sup hp hq h))

/-- Monotonicity of ∨ (∗3·48), from ∗1·4 and ∗1·6. -/
theorem mono_disj {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇒ r)) (k : D (q ⇒ s)) : D (p ∨' q ⇒ r ∨' s) := by
  have a : D (p ∨' q ⇒ p ∨' s) := K.mp k (K.pc sup hp hq hs hs (.sum v0 v1 v2))
  have b : D (p ∨' s ⇒ s ∨' p) := K.pc sup hp hs hs hs (.perm v0 v1)
  have c : D (s ∨' p ⇒ s ∨' r) := K.mp h (K.pc sup hs hp hr hr (.sum v0 v1 v2))
  have d : D (s ∨' r ⇒ r ∨' s) := K.pc sup hs hr hr hr (.perm v0 v1)
  exact K.syl sup (by fine) (by fine) (by fine) a (K.syl sup (by fine) (by fine) (by fine) b
    (K.syl sup (by fine) (by fine) (by fine) c d))

/-- Monotonicity of the product (∗3·47). -/
theorem mono_conj {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇒ r)) (k : D (q ⇒ s)) : D (p & q ⇒ r & s) :=
  K.transp sup (by fine) (by fine) (K.mono_disj sup (by fine) (by fine) (by fine) (by fine)
    (K.transp sup hp hr h) (K.transp sup hq hs k))

theorem cong_disj {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇔ r)) (k : D (q ⇔ s)) : D (p ∨' q ⇔ r ∨' s) :=
  K.iff sup (by fine) (by fine)
    (K.mono_disj sup hp hq hr hs (K.fwd sup hp hr h) (K.fwd sup hq hs k))
    (K.mono_disj sup hr hs hp hq (K.bwd sup hp hr h) (K.bwd sup hq hs k))

theorem cong_imp {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇔ r)) (k : D (q ⇔ s)) : D ((p ⇒ q) ⇔ (r ⇒ s)) :=
  K.cong_disj sup (by fine) hq (by fine) hs (K.cong_neg sup hp hr h) k

theorem cong_conj {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇔ r)) (k : D (q ⇔ s)) : D ((p & q) ⇔ (r & s)) :=
  K.cong_neg sup (by fine) (by fine) (K.cong_disj sup (by fine) (by fine) (by fine) (by fine)
    (K.cong_neg sup hp hr h) (K.cong_neg sup hq hs k))

theorem cong_iff {p q r s : F} (hp : Fine G p) (hq : Fine G q) (hr : Fine G r) (hs : Fine G s)
    (h : D (p ⇔ r)) (k : D (q ⇔ s)) : D ((p ⇔ q) ⇔ (r ⇔ s)) :=
  K.cong_conj sup (by fine) (by fine) (by fine) (by fine)
    (K.cong_imp sup hp hq hr hs h k) (K.cong_imp sup hq hp hs hr k h)

/-- From ⊢ φz ⊃ ψz, ⊢ (x).φx ⊃ (x).ψx. -/
theorem mono_all {u v : F} {z : Nat} (hz : G z = some .ind) (fu : ¬ Occurs z u) (fv : ¬ Occurs z v)
    (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (h : D (at' z u ⇒ at' z v)) : D (every u ⇒ every v) :=
  K.genI hz fu fv ov (K.syl sup (by fine) (by fine) (by fine) (K.spec sup hz hu ou) h)

/-- From ⊢ φz ⊃ ψz, ⊢ (∃x).φx ⊃ (∃x).ψx. The witness of the conclusion is the
    witness of the hypothesis, named z. -/
theorem mono_ex {u v : F} {z : Nat} (hz : G z = some .ind) (fu : ¬ Occurs z u) (fv : ¬ Occurs z v)
    (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v)
    (h : D (at' z u ⇒ at' z v)) : D (ex u ⇒ ex v) :=
  K.exE hz fv fu ou (K.syl sup (by fine) (by fine) (by fine) h (K.exI hz hv))

theorem cong_bind (q : Q) {u v : F} {z : Nat} (hz : G z = some .ind)
    (fu : ¬ Occurs z u) (fv : ¬ Occurs z v) (hu : Body G u) (hv : Body G v)
    (ou : GenX.Uses 0 u) (ov : GenX.Uses 0 v) (h : D (at' z u ⇔ at' z v)) :
    D (.bind q .ind u ⇔ .bind q .ind v) := by
  have f := K.fwd sup (by fine) (by fine) h
  have b := K.bwd sup (by fine) (by fine) h
  cases q with
  | univ =>
    exact K.iff sup (by fine) (by fine) (K.mono_all sup hz fu fv hu hv ou ov f)
      (K.mono_all sup hz fv fu hv hu ov ou b)
  | exist =>
    exact K.iff sup (by fine) (by fine) (K.mono_ex sup hz fu fv hu hv ou ov f)
      (K.mono_ex sup hz fv fu hv hu ov ou b)

end Kit

/-- A name occurring in none of four formulas. -/
theorem fresh4 (sup : Supply G) (p q r s : F) :
    ∃ z, G z = some .ind ∧ ¬ Occurs z p ∧ ¬ Occurs z q ∧ ¬ Occurs z r ∧ ¬ Occurs z s := by
  obtain ⟨z, hz, h⟩ := sup (.disj (.disj p q) (.disj r s))
  exact ⟨z, hz, fun o => h (.inl (.inl o)), fun o => h (.inl (.inr o)),
    fun o => h (.inr (.inl o)), fun o => h (.inr (.inr o))⟩

/-! ## Replacement of derivable equivalents in any context (CC-003) -/

/-- `Repl D u w`: w is u with some subformulas replaced. At a leaf the two
    formulas are derivably equivalent; a binder is crossed at a name that
    occurs in neither matrix, so a leaf may mention the variables bound above
    it only through such names. -/
inductive Repl (G : Ctx) (D : F → Prop) : F → F → Prop where
  | leaf {p q : F} : D (p ⇔ q) → Repl G D p q
  | same (p : F) : Repl G D p p
  | neg {p q : F} : Repl G D p q → Repl G D (.neg p) (.neg q)
  | disj {p q r s : F} : Repl G D p r → Repl G D q s → Repl G D (.disj p q) (.disj r s)
  | bind {u v : F} {z : Nat} (q : Q) : G z = some .ind → ¬ Occurs z u → ¬ Occurs z v →
      Repl G D (at' z u) (at' z v) → Repl G D (.bind q .ind u) (.bind q .ind v)

theorem body_of {q : Q} {u : F} (h : Fine G (.bind q .ind u)) : Body G u ∧ GenX.Uses 0 u :=
  ⟨⟨h.ready, ⟨h.good.adm, h.good.nonvac.2, h.good.ind.2⟩⟩, h.good.nonvac.1⟩

/-- **Replacement of equivalents.** Both formulas must be admissible; the
    replaced leaves may stand at any depth, any number of times, under any
    quantifiers. Derived: no replacement primitive is used. -/
theorem Repl.sound (K : Kit G D) (sup : Supply G) {u w : F} (r : Repl G D u w)
    (hu : Fine G u) (hw : Fine G w) : D (u ⇔ w) := by
  induction r with
  | leaf h => exact h
  | same p => exact K.iff_refl sup hu
  | neg _ ih =>
    exact K.cong_neg sup ⟨hu.ready, ⟨hu.good.adm, hu.good.nonvac, hu.good.ind⟩⟩
      ⟨hw.ready, ⟨hw.good.adm, hw.good.nonvac, hw.good.ind⟩⟩
      (ih ⟨hu.ready, ⟨hu.good.adm, hu.good.nonvac, hu.good.ind⟩⟩
        ⟨hw.ready, ⟨hw.good.adm, hw.good.nonvac, hw.good.ind⟩⟩)
  | disj _ _ ih jh =>
    have l {a b : F} (h : Fine G (.disj a b)) : Fine G a ∧ Fine G b :=
      ⟨⟨⟨h.ready.1.1, h.ready.2.1⟩, ⟨h.good.adm.1, h.good.nonvac.1, h.good.ind.1⟩⟩,
        ⟨⟨h.ready.1.2, h.ready.2.2⟩, ⟨h.good.adm.2, h.good.nonvac.2, h.good.ind.2⟩⟩⟩
    exact K.cong_disj sup (l hu).1 (l hu).2 (l hw).1 (l hw).2 (ih (l hu).1 (l hw).1)
      (jh (l hu).2 (l hw).2)
  | bind q hz fu fv _ ih =>
    have ⟨bu, ou⟩ := body_of hu
    have ⟨bv, ov⟩ := body_of hw
    exact K.cong_bind sup q hz fu fv bu bv ou ov (ih (bu.at' hz) (bv.at' hz))

/-- Replacement in an asserted formula. -/
theorem Repl.transport (K : Kit G D) (sup : Supply G) {u w : F} (r : Repl G D u w)
    (hu : Fine G u) (hw : Fine G w) (h : D u) : D w :=
  K.mp h (K.fwd sup hu hw (r.sound K sup hu hw))

end M2.SectionB.Quant

#print axioms M2.SectionB.Quant.Fine.neg
#print axioms M2.SectionB.Quant.Fine.disj
#print axioms M2.SectionB.Quant.Fine.bind
#print axioms M2.SectionB.Quant.Body.neg
#print axioms M2.SectionB.Quant.Body.disj
#print axioms M2.SectionB.Quant.Body.shift
#print axioms M2.SectionB.Quant.Body.at'
#print axioms M2.SectionB.Quant.adm4
#print axioms M2.SectionB.Quant.pcX
#print axioms M2.SectionB.Quant.pcG
#print axioms M2.SectionB.Quant.kitX
#print axioms M2.SectionB.Quant.kitG
#print axioms M2.SectionB.Quant.Kit.pc
#print axioms M2.SectionB.Quant.Kit.id'
#print axioms M2.SectionB.Quant.Kit.syl
#print axioms M2.SectionB.Quant.Kit.conj
#print axioms M2.SectionB.Quant.Kit.iff
#print axioms M2.SectionB.Quant.Kit.left
#print axioms M2.SectionB.Quant.Kit.right
#print axioms M2.SectionB.Quant.Kit.fwd
#print axioms M2.SectionB.Quant.Kit.bwd
#print axioms M2.SectionB.Quant.Kit.comm
#print axioms M2.SectionB.Quant.Kit.imp
#print axioms M2.SectionB.Quant.Kit.exp
#print axioms M2.SectionB.Quant.Kit.transp
#print axioms M2.SectionB.Quant.Kit.spec
#print axioms M2.SectionB.Quant.Kit.exI
#print axioms M2.SectionB.Quant.Kit.all
#print axioms M2.SectionB.Quant.Kit.genI
#print axioms M2.SectionB.Quant.Kit.exE
#print axioms M2.SectionB.Quant.Kit.iff_refl
#print axioms M2.SectionB.Quant.Kit.iff_symm
#print axioms M2.SectionB.Quant.Kit.iff_trans
#print axioms M2.SectionB.Quant.Kit.cong_neg
#print axioms M2.SectionB.Quant.Kit.mono_disj
#print axioms M2.SectionB.Quant.Kit.mono_conj
#print axioms M2.SectionB.Quant.Kit.cong_disj
#print axioms M2.SectionB.Quant.Kit.cong_imp
#print axioms M2.SectionB.Quant.Kit.cong_conj
#print axioms M2.SectionB.Quant.Kit.cong_iff
#print axioms M2.SectionB.Quant.Kit.mono_all
#print axioms M2.SectionB.Quant.Kit.mono_ex
#print axioms M2.SectionB.Quant.Kit.cong_bind
#print axioms M2.SectionB.Quant.fresh4
#print axioms M2.SectionB.Quant.body_of
#print axioms M2.SectionB.Quant.Repl.sound
#print axioms M2.SectionB.Quant.Repl.transport
