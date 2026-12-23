import Research.M2.Star10Full

/-
CC-003, CC-004 · Replacement under a hypothesis, replacement of one occurrence
in `XTrace`, semantic replacement, and controls for invalid replacements.
Experimental, AI-drafted, pending review by Codex. No primitive is added.

Four notions are kept apart:
1. `Repl` (QuantKit): the equivalence is *derivable*; the replaced formula is
   then derivably equivalent. `XTrace` and `GTrace`.
2. `ReplH`: the equivalence follows from a hypothesis H; then H implies the
   equivalence of the whole formulas. `GTrace`, since H is used at every leaf.
3. `Mono1`: one occurrence, one direction, under a hypothesis H. `XTrace`.
4. `SRepl`: the two formulas are *true together* under every assignment.
   A semantic fact; it yields no derivation (`TermSpec.valid_not_derivable`).
-/
namespace M2.SectionB.Quant
open T F Q Scope921 XScope GenX GenC GenP SupS G911X RouteA Obs S911 Star10 S10 Typed
open M2.TwoBinder
open Principia.NoTaut.Package

variable {G : Ctx} {p q r s u v w H : F}

/-! ## 2. Replacement under a hypothesis, in `GTrace` -/

inductive ReplH (G : Ctx) (H : F) : F → F → Prop where
  | leaf {p q : F} : GTrace G (H ⇒ (p ⇔ q)) → ReplH G H p q
  | same (p : F) : ReplH G H p p
  | neg {p q : F} : ReplH G H p q → ReplH G H (.neg p) (.neg q)
  | disj {p q r s : F} : ReplH G H p r → ReplH G H q s → ReplH G H (.disj p q) (.disj r s)
  /-- The crossing name z must not occur in H: H may not mention the variable
      that the binder captures. -/
  | bind {u v : F} {z : Nat} (q : Q) : G z = some .ind → ¬ Occurs z H → ¬ Occurs z u →
      ¬ Occurs z v → ReplH G H (at' z u) (at' z v) → ReplH G H (.bind q .ind u) (.bind q .ind v)

theorem fine_neg_inv (h : Fine G (.neg p)) : Fine G p :=
  ⟨h.ready, ⟨h.good.adm, h.good.nonvac, h.good.ind⟩⟩
theorem fine_disj_inv (h : Fine G (.disj p q)) : Fine G p ∧ Fine G q :=
  ⟨⟨⟨h.ready.1.1, h.ready.2.1⟩, ⟨h.good.adm.1, h.good.nonvac.1, h.good.ind.1⟩⟩,
    ⟨⟨h.ready.1.2, h.ready.2.2⟩, ⟨h.good.adm.2, h.good.nonvac.2, h.good.ind.2⟩⟩⟩

/-- **Replacement under a hypothesis**, with a leaf justified by H. -/
theorem ReplH.sound (sup : Supply G) (hH : Fine G H) {u w : F} (d : ReplH G H u w)
    (hu : Fine G u) (hw : Fine G w) : GTrace G (H ⇒ (u ⇔ w)) := by
  induction d with
  | leaf h => exact h
  | same p =>
    exact .detach (kitG.iff_refl sup hu) (kitG.pc sup (p := H) (q := p ⇔ p) (r := H) (s := H)
      hH (by fine) hH hH (.add (.neg v0) v1))
  | @neg p q _ ih =>
    have a := fine_neg_inv hu; have b := fine_neg_inv hw
    exact kitG.syl sup hH (by fine) (by fine) (ih a b)
      (kitG.fwd sup (by fine) (by fine) (kitG.pc sup a b a a (free_4_11 v0 v1)))
  | @disj p q r s _ _ ih jh =>
    have ⟨a, b⟩ := fine_disj_inv hu; have ⟨c, d⟩ := fine_disj_inv hw
    exact kitG.syl sup hH (by fine) (by fine)
      (compG sup hH (by fine) (by fine) (ih a c) (jh b d))
      (kitG.pc sup a b c d (free_4_39 v0 v1 v2 v3))
  | @bind u v z q hz fH fu fv _ ih =>
    have ⟨bu, ou⟩ := body_of hu
    have ⟨bv, ov⟩ := body_of hw
    have g : GTrace G (H ⇒ every (u ⇔ v)) := kitG.genI (u := u ⇔ v) hz fH
      (fun o => by rcases o with (o | o) | (o | o) <;> first | exact fu o | exact fv o)
      (by uses) (ih (bu.at' hz) (bv.at' hz))
    cases q with
    | univ => exact kitG.syl sup hH (by fine) (by fine) g (pm10271 sup bu bv ou ov)
    | exist => exact kitG.syl sup hH (by fine) (by fine) g (pm10281 sup bu bv ou ov)

/-- A pointwise equivalence asserted *for every individual* may be used at any
    leaf, at any name: H is (x)(φx ≡ ψx). -/
theorem ReplH.point (sup : Supply G) (hu : Body G u) (hv : Body G v) (ou : GenX.Uses 0 u)
    {y : Nat} (hy : G y = some .ind) : ReplH G (every (u ⇔ v)) (at' y u) (at' y v) :=
  .leaf (.ofX (pm101 sup (u := u ⇔ v) hy (by fine) (by uses)))

/-! ## 3. One occurrence, one direction, in `XTrace` -/

/-- `Mono1 G H u w`: one replaced occurrence, with H used once. Negation
    exchanges the two formulas; the other disjunct is unchanged. -/
inductive Mono1 (G : Ctx) (H : F) : F → F → Prop where
  | leaf {p q : F} : XTrace G (H ⇒ p ⇒ q) → Mono1 G H p q
  | neg {p q : F} : Mono1 G H q p → Mono1 G H (.neg p) (.neg q)
  | left {p q r : F} : Mono1 G H p q → Mono1 G H (.disj p r) (.disj q r)
  | right {p q r : F} : Mono1 G H p q → Mono1 G H (.disj r p) (.disj r q)
  | bind {u v : F} {z : Nat} (q : Q) : G z = some .ind → ¬ Occurs z H → ¬ Occurs z u →
      ¬ Occurs z v → Mono1 G H (at' z u) (at' z v) → Mono1 G H (.bind q .ind u) (.bind q .ind v)

/-- **Replacement of one occurrence** needs no form of ∗1·2. -/
theorem Mono1.sound (sup : Supply G) (hH : Fine G H) {u w : F} (d : Mono1 G H u w) :
    Fine G u → Fine G w → XTrace G (H ⇒ u ⇒ w) := by
  induction d with
  | leaf h => exact fun _ _ => h
  | neg _ ih =>
    intro hu hw
    have a := fine_neg_inv hu; have b := fine_neg_inv hw
    exact kitX.syl sup hH (by fine) (by fine) (ih b a) (kitX.pc sup b a a a (free_2_16 v0 v1))
  | @left p q r _ ih =>
    intro hu hw
    have ⟨a, c⟩ := fine_disj_inv hu; have ⟨b, _⟩ := fine_disj_inv hw
    exact kitX.syl sup hH (by fine) (by fine) (ih a b) (kitX.pc sup c a b b (free_2_38 v0 v1 v2))
  | @right p q r _ ih =>
    intro hu hw
    have ⟨c, a⟩ := fine_disj_inv hu; have ⟨_, b⟩ := fine_disj_inv hw
    exact kitX.syl sup hH (by fine) (by fine) (ih a b) (kitX.pc sup c a b b (.sum v0 v1 v2))
  | @bind u v z q hz fH fu fv _ ih =>
    intro hu hw
    have ⟨bu, ou⟩ := body_of hu
    have ⟨bv, ov⟩ := body_of hw
    have g : XTrace G (H ⇒ every (u ⇒ v)) := kitX.genI (u := u ⇒ v) hz fH
      (fun o => o.elim fu fv) (by uses) (ih (bu.at' hz) (bv.at' hz))
    cases q with
    | univ => exact kitX.syl sup hH (by fine) (by fine) g (pm1027 sup bu bv ou ov)
    | exist => exact kitX.syl sup hH (by fine) (by fine) g (pm1028 sup bu bv ou ov)

/-! ## 4. Semantic replacement -/

variable {α : Type}

/-- The two formulas have the same truth value under every assignment to the
    bound variables, for one valuation of the names. -/
def SEq (σ : Nat → TV α) (p q : F) : Prop := ∀ ρ, tF σ p ρ ↔ tF σ q ρ

inductive SRepl (σ : Nat → TV α) : F → F → Prop where
  | leaf {p q : F} : SEq σ p q → SRepl σ p q
  | neg {p q : F} : SRepl σ p q → SRepl σ (.neg p) (.neg q)
  | disj {p q r s : F} : SRepl σ p r → SRepl σ q s → SRepl σ (.disj p q) (.disj r s)
  | bind {u v : F} (q : Q) (k : Ty) : SRepl σ u v → SRepl σ (.bind q k u) (.bind q k v)

/-- Semantic replacement, at every type of variable. The leaves must agree
    under *every* assignment; agreement under one is not enough
    (`pointwise_at_one_name_fails`). -/
theorem SRepl.sound {σ : Nat → TV α} {u w : F} (d : SRepl σ u w) : SEq σ u w := by
  induction d with
  | leaf h => exact h
  | neg _ ih => exact fun ρ => not_congr (ih ρ)
  | disj _ _ ih jh => exact fun ρ => or_congr (ih ρ) (jh ρ)
  | bind q k _ ih =>
    intro ρ
    cases q with
    | univ => exact forall_congr' fun _ => ih _
    | exist => exact exists_congr fun _ => ih _

/-! ## Controls: replacements that must fail -/

/-- Two individuals; names 1 and 2 are relations, every other name n is e n. -/
def σB (RA RB : Bool → Bool → Prop) (e : Nat → Bool) : Nat → TV Bool := fun n =>
  if n = 1 then some ⟨rel2, (RA : Dom Bool rel2)⟩
  else if n = 2 then some ⟨rel2, (RB : Dom Bool rel2)⟩ else some ⟨.ind, (e n : Dom Bool .ind)⟩

theorem σB_models (RA RB : Bool → Bool → Prop) (e : Nat → Bool) : TModels ctxO (σB RA RB e) := by
  intro i a h
  by_cases h1 : i = 1
  · subst h1; cases h; exact ⟨RA, rfl⟩
  · by_cases h2 : i = 2
    · subst h2; cases h; exact ⟨RB, rfl⟩
    · have : a = .ind := by simp [ctxO, h1, h2] at h; exact h.symm
      subst this; exact ⟨e i, by simp [σB, h1, h2]⟩

abbrev none' : Nat → TV Bool := fun _ => none

theorem refute {u : F} (RA RB : Bool → Bool → Prop) (e : Nat → Bool)
    (h : ¬ tF (σB RA RB e) u none') : ¬ GTrace ctxO u := fun d =>
  h (tgsound true d _ (σB_models RA RB e) _)

/-- φx is A(x,x), ψx is B(x,x). -/
abbrev phiA : F := .atom (app (app (free 1) (bound 0)) (bound 0))
abbrev psiB : F := .atom (app (app (free 2) (bound 0)) (bound 0))
abbrev atA (a b : T) : F := .atom (app (app (free 1) a) b)

/-! The propositions below are what the formulas say over the two individuals;
    they are definitionally equal to the interpretations, and `decide` settles
    them. -/
abbrev cI (p q : Prop) : Prop := ¬ p ∨ q
abbrev cA (p q : Prop) : Prop := ¬ (¬ p ∨ ¬ q)
abbrev cE (p q : Prop) : Prop := cA (cI p q) (cI q p)

/-- **The equivalence at one name is not enough**, for (x): φa ≡ ψa does not
    imply (x).φx ≡ (x).ψx. The hypothesis must be general in the variable. -/
theorem pointwise_at_one_name_fails :
    ¬ GTrace ctxO ((at' 3 phiA ⇔ at' 3 psiB) ⇒ (every phiA ⇔ every psiB)) :=
  refute (fun _ _ => True) (fun a _ => a = true) (fun _ => true)
    (fun h => absurd (show cI (cE True (true = true)) (cE (∀ _ : Bool, True) (∀ x : Bool, x = true)) from h) (by decide))

/-- The same for (∃x). -/
theorem pointwise_at_one_name_fails_ex :
    ¬ GTrace ctxO ((at' 3 phiA ⇔ at' 3 psiB) ⇒ (ex phiA ⇔ ex psiB)) :=
  refute (fun _ _ => False) (fun a _ => a = true) (fun _ => false)
    (fun h => absurd (show cI (cE False (false = true)) (cE (∃ _ : Bool, False) (∃ x : Bool, x = true)) from h) (by decide))

/-- **Generalizing a variable of the hypothesis fails**: φz ⊃ (x).φx. This is
    why `genI` asks that z not occur in p. -/
theorem generalize_hypothesis_variable_fails : ¬ GTrace ctxO (at' 3 phiA ⇒ every phiA) :=
  refute (fun a _ => a = true) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cI (true = true) (∀ x : Bool, x = true) from h) (by decide))

/-- **Capture.** At the name 3, A(x,x) and A(x,3) have the same instance, so
    their equivalence there is derivable; yet (x).A(x,x) ≡ (x).A(x,3) is not.
    The crossing name occurs in A(x,3), which `cong_bind` forbids. -/
theorem capture_premise : GTrace ctxO (at' 3 phiA ⇔ at' 3 (atA (bound 0) (free 3))) := by
  have h : Fine ctxO (at' 3 phiA) := ⟨by rd, goodB_ok rfl⟩
  exact kitG.iff_refl supplyO h
theorem capture_fails :
    ¬ GTrace ctxO (every phiA ⇔ every (atA (bound 0) (free 3))) :=
  refute (fun a b => a = b) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cE (∀ x : Bool, x = x) (∀ x : Bool, x = true) from h) (by decide))

/-- **Order of quantifiers**: (x)(∃y).A(x,y) does not imply (∃y)(x).A(x,y). -/
theorem quantifier_exchange_fails :
    ¬ GTrace ctxO (every (ex (atA (bound 1) (bound 0))) ⇒ ex (every (atA (bound 0) (bound 1)))) :=
  refute (fun a b => a = b) (fun _ _ => False) (fun _ => true)
    (fun h => absurd (show cI (∀ x : Bool, ∃ y : Bool, x = y) (∃ y : Bool, ∀ x : Bool, x = y) from h) (by decide))

/-- **Polarity**: an implication may not replace under a negation in the same
    direction. -/
theorem wrong_polarity_fails :
    ¬ GTrace ctxO (every (phiA ⇒ psiB) ⇒ every (.neg phiA) ⇒ every (.neg psiB)) :=
  refute (fun _ _ => False) (fun _ _ => True) (fun _ => true)
    (fun h => absurd (show cI (∀ _ : Bool, cI False True) (cI (∀ _ : Bool, ¬ False) (∀ _ : Bool, ¬ True)) from h) (by decide))

/-- **Witnesses are not shared**: from (∃x).φx and (∃x).ψx one may not pass to
    (∃x).φx.ψx. This is PM's remark that the converse of ∗10·5 is false. -/
theorem pm105_converse_not_derivable :
    ¬ GTrace ctxO (ex phiA & ex psiB ⇒ ex (phiA & psiB)) :=
  refute (fun a _ => a = true) (fun a _ => a = false) (fun _ => true)
    (fun h => absurd (show cI (cA (∃ x : Bool, x = true) (∃ x : Bool, x = false)) (∃ x : Bool, cA (x = true) (x = false)) from h) (by decide))

/-- The countermodel itself: two individuals, φ true of one only and ψ of the
    other only. The consequent of ∗10·5 holds and its antecedent fails. -/
theorem pm105_countermodel :
    let σ := σB (fun a _ => a = true) (fun a _ => a = false) (fun _ => true)
    TModels ctxO σ ∧ tF σ (ex phiA) none' ∧ tF σ (ex psiB) none' ∧
      tF σ (ex phiA & ex psiB) none' ∧ ¬ tF σ (ex (phiA & psiB)) none' :=
  ⟨σB_models _ _ _, ⟨true, rfl⟩, ⟨false, rfl⟩,
    fun h => h.elim (fun k => k ⟨true, rfl⟩) (fun k => k ⟨false, rfl⟩),
    fun h => absurd (show ∃ x : Bool, cA (x = true) (x = false) from h) (by decide)⟩

/-- Two elements are needed: over one individual the converse is true. -/
theorem pm105_converse_one_individual (σ : Nat → TV Unit) (u v : F) (ρ : Nat → TV Unit) :
    tF σ (ex u & ex v ⇒ ex (u & v)) ρ := by
  show ¬ ¬ (¬ (∃ x : Unit, _) ∨ ¬ (∃ x : Unit, _)) ∨ ∃ x : Unit, ¬ (¬ tF σ u _ ∨ ¬ tF σ v _)
  by_cases a : tF σ u (tcons (some ⟨.ind, ()⟩) ρ)
  · by_cases b : tF σ v (tcons (some ⟨.ind, ()⟩) ρ)
    · exact .inr ⟨(), fun h => h.elim (· a) (· b)⟩
    · exact .inl fun h => h (.inr fun ⟨_, k⟩ => b k)
  · exact .inl fun h => h (.inl fun ⟨_, k⟩ => a k)

/-! ## A worked replacement, to exercise the theorems -/

/-- Inside (x)(∃y).∼∼A(x,y) the double negation is removed under both
    quantifiers. The leaf mentions both bound variables, through names. -/
theorem nested_example : XTrace ctxO
    (every (ex (.neg (.neg (atA (bound 1) (bound 0))))) ⇔ every (ex (atA (bound 1) (bound 0)))) := by
  have f1 : Fine ctxO (every (ex (.neg (.neg (atA (bound 1) (bound 0)))))) := ⟨by rd, goodB_ok rfl⟩
  have f2 : Fine ctxO (every (ex (atA (bound 1) (bound 0)))) := ⟨by rd, goodB_ok rfl⟩
  refine Repl.sound kitX supplyO (.bind (z := 3) univ rfl (by simp [Occurs, FV]) (by simp [Occurs, FV])
    (.bind (z := 4) exist rfl (by simp [Occurs, FV, applyF, act, under, openA, liftT, ren])
      (by simp [Occurs, FV, applyF, act, under, openA, liftT, ren]) (.leaf ?_))) f1 f2
  have a : Fine ctxO (atA (free 3) (free 4)) := ⟨by rd, goodB_ok rfl⟩
  exact kitX.iff_symm supplyO (by fine) (by fine) (kitX.pc supplyO a a a a (free_4_13 v0))

/-! ## Certificates that the replacement theorems are not vacuous

Registered in `NONVACUITY-REGISTRY.csv`. Each applies one theorem to a concrete
replacement between two different formulas. -/

abbrev A3 : F := atA (bound 0) (free 3)
theorem A3_body : Body ctxO A3 := ⟨by unfold BodyAt; rd, goodB_ok rfl⟩
theorem A34 : Fine ctxO (atA (free 3) (free 4)) := ⟨by rd, goodB_ok rfl⟩

theorem replH_example : GTrace ctxO (every (A3 ⇔ .neg (.neg A3)) ⇒
    ((at' 4 A3 ∨' atA (free 3) (free 4)) ⇔ (at' 4 (.neg (.neg A3)) ∨' atA (free 3) (free 4)))) := by
  have a := A3_body; have b := A34
  have o : GenX.Uses 0 A3 := usesB_ok rfl
  have h4 : ctxO 4 = some .ind := rfl
  have c := a.at' h4; have d := a.neg.neg.at' h4
  exact ReplH.sound supplyO (by fine) (.disj (ReplH.point supplyO a a.neg.neg o h4) (.same _))
    (c.disj b) (d.disj b)

theorem mono1_example : XTrace ctxO (atA (free 3) (free 4) ⇒
    .neg (atA (free 3) (free 4)) ⇒ .neg (atA (free 4) (free 3))) := by
  have a := A34
  have b : Fine ctxO (atA (free 4) (free 3)) := ⟨by rd, goodB_ok rfl⟩
  exact Mono1.sound supplyO a (.neg (.leaf (kitX.pc supplyO b a a a (free_2_02 v0 v1)))) a.neg b.neg

theorem srepl_example : SEq (σB (fun a b => a = b) (fun _ _ => False) (fun _ => true))
    (every (.neg (.neg A3))) (every A3) :=
  SRepl.sound (.bind univ .ind (.leaf fun _ => Classical.not_not))

end M2.SectionB.Quant

#print axioms M2.SectionB.Quant.fine_neg_inv
#print axioms M2.SectionB.Quant.fine_disj_inv
#print axioms M2.SectionB.Quant.ReplH.sound
#print axioms M2.SectionB.Quant.ReplH.point
#print axioms M2.SectionB.Quant.Mono1.sound
#print axioms M2.SectionB.Quant.SRepl.sound
#print axioms M2.SectionB.Quant.σB_models
#print axioms M2.SectionB.Quant.refute
#print axioms M2.SectionB.Quant.pointwise_at_one_name_fails
#print axioms M2.SectionB.Quant.pointwise_at_one_name_fails_ex
#print axioms M2.SectionB.Quant.generalize_hypothesis_variable_fails
#print axioms M2.SectionB.Quant.capture_premise
#print axioms M2.SectionB.Quant.capture_fails
#print axioms M2.SectionB.Quant.quantifier_exchange_fails
#print axioms M2.SectionB.Quant.wrong_polarity_fails
#print axioms M2.SectionB.Quant.pm105_converse_not_derivable
#print axioms M2.SectionB.Quant.pm105_countermodel
#print axioms M2.SectionB.Quant.pm105_converse_one_individual
#print axioms M2.SectionB.Quant.nested_example
#print axioms M2.SectionB.Quant.A3_body
#print axioms M2.SectionB.Quant.A34
#print axioms M2.SectionB.Quant.replH_example
#print axioms M2.SectionB.Quant.mono1_example
#print axioms M2.SectionB.Quant.srepl_example
