import Research.M3.Star14
/-
CC-104 · More about the elimination of descriptions.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Descriptions` proved that elimination keeps types, commutes with substitution and is
correct in every structure. Here descriptions are removed one at a time, in any order:

* `Step d e` removes one, anywhere, also inside the φ of another (nested descriptions);
* every order ends (`step_wf`), stops only when none is left (`step_or_done`), and ends in the
  same formula, namely `elim d` (`steps_unique`): not merely an equivalent one;
* provable equivalence of the parts gives provable equivalence of the whole, for every
  context (`DEqv`, `deqv_*`, `deqv_iff`): compositionality;
* renaming (`dthm_rename`), substitution for a described variable (`dthm_open`);
* `capture`: putting a formula under a description without displacing its variables gives
  another proposition, so the displacement in `dapply` is not idle.

What is *not* proved: that these properties are PM's. PM have no proof theory of scope;
they state conventions (pp. 181–182).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

/-! ## 1. One description at a time -/

/-- "φx .≡ₓ. x = b", φ containing descriptions still. -/
abbrev dIsThe (a : RTy) (φ : DF) : DF := .bind .univ a (.iff (dapply (under weak) φ) (.base (identT a (bound 0) (bound 1))))
theorem elim_dIsThe (a : RTy) (φ : DF) : elim (dIsThe a φ) = isThe a (elim φ) := by
  show RF.all a (.iff (elim (dapply (under weak) φ)) _) = _
  rw [elim_apply]; rfl
/-- One use of ∗14·01 or ∗14·02, anywhere. -/
inductive Step : DF → DF → Prop
  | scope {a φ ψ} : Step (.scope a φ ψ) (.bind .exist a (.conj (dIsThe a φ) ψ))
  | exist {a φ} : Step (.E a φ) (.bind .exist a (dIsThe a φ))
  | neg {d e} : Step d e → Step (.neg d) (.neg e)
  | left {d e f} : Step d e → Step (.disj d f) (.disj e f)
  | right {d e f} : Step d e → Step (.disj f d) (.disj f e)
  | bind {k a d e} : Step d e → Step (.bind k a d) (.bind k a e)
  | cond {a d e ψ} : Step d e → Step (.scope a d ψ) (.scope a e ψ)
  | body {a φ d e} : Step d e → Step (.scope a φ d) (.scope a φ e)
  | condE {a d e} : Step d e → Step (.E a d) (.E a e)
/-- **A step does not change the result.** -/
theorem step_elim {d e : DF} (h : Step d e) : elim d = elim e := by
  induction h with
  | scope =>
    show RF.ex _ (.conj (isThe _ _) _) = RF.ex _ (.conj (elim (dIsThe _ _)) _)
    rw [elim_dIsThe]
  | exist =>
    show RF.ex _ (isThe _ _) = RF.ex _ (elim (dIsThe _ _))
    rw [elim_dIsThe]
  | neg _ ih => exact congrArg RF.neg ih
  | left _ ih => exact congrArg (fun p => RF.disj p _) ih
  | right _ ih => exact congrArg (fun p => RF.disj _ p) ih
  | bind _ ih => exact congrArg (RF.bind _ _) ih
  | cond _ ih => exact congrArg (fun p => RF.ex _ (.conj (isThe _ p) _)) ih
  | body _ ih => exact congrArg (fun p => RF.ex _ (.conj (isThe _ _) p)) ih
  | condE _ ih => exact congrArg (fun p => RF.ex _ (isThe _ p)) ih

/-- No description is left. -/
def Plain : DF → Prop
  | .base _ => True
  | .neg d => Plain d
  | .disj d e => Plain d ∧ Plain e
  | .bind _ _ d => Plain d
  | .scope _ _ _ => False
  | .E _ _ => False
theorem step_or_done : ∀ d : DF, Plain d ∨ ∃ e, Step d e
  | .base _ => .inl trivial
  | .neg d => (step_or_done d).imp id fun ⟨_, h⟩ => ⟨_, .neg h⟩
  | .disj d e => (step_or_done d).elim (fun h => (step_or_done e).imp (⟨h, ·⟩) fun ⟨_, k⟩ => ⟨_, .right k⟩) fun ⟨_, h⟩ => .inr ⟨_, .left h⟩
  | .bind _ _ d => (step_or_done d).imp id fun ⟨_, h⟩ => ⟨_, .bind h⟩
  | .scope _ _ _ => .inr ⟨_, .scope⟩
  | .E _ _ => .inr ⟨_, .exist⟩
theorem plain_stops {d e : DF} (h : Step d e) : ¬ Plain d := by
  induction h with
  | scope => exact id
  | exist => exact id
  | neg _ ih => exact ih
  | left _ ih => exact fun k => ih k.1
  | right _ ih => exact fun k => ih k.2
  | bind _ ih => exact ih
  | cond => exact id
  | body => exact id
  | condE => exact id
/-- A description is written out twice in "φx .≡. x = b": so the number of descriptions
    may grow at a step. This weight does not. -/
def weight : DF → Nat
  | .base _ => 0
  | .neg d => weight d
  | .disj d e => weight d + weight e
  | .bind _ _ d => weight d
  | .scope _ φ ψ => 1 + 2 * weight φ + weight ψ
  | .E _ φ => 1 + 2 * weight φ
theorem weight_apply : ∀ (d : DF) (s : Action), weight (dapply s d) = weight d
  | .base _, _ => rfl
  | .neg d, s => weight_apply d s
  | .disj d e, s => by show weight _ + weight _ = _; rw [weight_apply d, weight_apply e]; rfl
  | .bind _ _ d, _ => weight_apply d _
  | .scope _ φ ψ, _ => by show 1 + 2 * weight _ + weight _ = _; rw [weight_apply φ, weight_apply ψ]; rfl
  | .E _ φ, _ => by show 1 + 2 * weight _ = _; rw [weight_apply φ]; rfl
theorem step_weight {d e : DF} (h : Step d e) : weight e < weight d := by
  induction h with
  | @scope a φ ψ =>
    show weight (dapply (under weak) φ) + 0 + (0 + weight (dapply (under weak) φ)) + weight ψ < 1 + 2 * weight φ + weight ψ
    rw [weight_apply]; omega
  | @exist a φ =>
    show weight (dapply (under weak) φ) + 0 + (0 + weight (dapply (under weak) φ)) < 1 + 2 * weight φ
    rw [weight_apply]; omega
  | neg _ ih => exact ih
  | left _ ih => exact Nat.add_lt_add_right ih _
  | right _ ih => exact Nat.add_lt_add_left ih _
  | bind _ ih => exact ih
  | cond _ ih => simp only [weight]; omega
  | body _ ih => simp only [weight]; omega
  | condE _ ih => simp only [weight]; omega
/-- **Every order of elimination ends.** -/
theorem step_wf : WellFounded fun e d => Step d e := Subrelation.wf (fun h => step_weight h) (measure weight).wf
inductive Steps : DF → DF → Prop
  | done {d} : Steps d d
  | more {d e f} : Step d e → Steps e f → Steps d f
theorem steps_elim {d e : DF} (h : Steps d e) : elim d = elim e := by
  induction h with
  | done => rfl
  | more s _ ih => exact (step_elim s).trans ih
theorem steps_end (d : DF) : ∃ e, Steps d e ∧ Plain e := by
  induction step_wf.apply d with
  | intro d _ ih =>
    rcases step_or_done d with h | ⟨e, h⟩
    · exact ⟨d, .done, h⟩
    · obtain ⟨f, k, p⟩ := ih e h; exact ⟨f, .more h k, p⟩
/-- **All orders end in the same formula**, that of `elim`. -/
theorem steps_unique {d e f : DF} (h : Steps d e) (k : Steps d f) : elim e = elim f := (steps_elim h).symm.trans (steps_elim k)
/-- Types are kept at each step. -/
theorem step_typed {d e : DF} (h : Step d e) : ∀ {B : RCtx}, DTyped G B d → DTyped G B e := by
  have the : ∀ {a : RTy} {φ : DF} {B : RCtx}, Predicative a → DTyped G (rpush a B) φ → DTyped G (rpush a B) (dIsThe a φ) := fun {a φ B} pa h =>
    have l := dtyped_apply (rmaps_under (weak_rmaps a B) a) h
    have i : DTyped G (rpush a (rpush a B)) (.base (identT a (bound 0) (bound 1))) := q_ident pa (.idx rfl) (.idx rfl)
    ⟨pa, ⟨l, i⟩, i, l⟩
  induction h with
  | scope => exact fun h => ⟨h.1, the h.1 h.2.1, h.2.2⟩
  | exist => exact fun h => ⟨h.1, the h.1 h.2⟩
  | neg _ ih => exact fun h => ih h
  | left _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | right _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | bind _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | cond _ ih => exact fun h => ⟨h.1, ih h.2.1, h.2.2⟩
  | body _ ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩
  | condE _ ih => exact fun h => ⟨h.1, ih h.2⟩

/-! ## 2. Compositionality -/

/-- d and e are true together in every structure of the theory, whatever their loose
    variables. For closed formulas this is provable equivalence, `deqv_iff`. -/
def DEqv (G : RCtx) (Ax : RF → Prop) (d e : DF) : Prop :=
  ∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → ∀ σ, M.Mod G σ → ∀ ρ, dtru M σ d ρ ↔ dtru M σ e ρ
theorem deqv_neg {d e : DF} (h : DEqv G Ax d e) : DEqv G Ax (.neg d) (.neg e) := fun M v σ m ρ => not_congr (h M v σ m ρ)
theorem deqv_disj {d e d' e' : DF} (h : DEqv G Ax d e) (k : DEqv G Ax d' e') : DEqv G Ax (.disj d d') (.disj e e') := fun M v σ m ρ => or_congr (h M v σ m ρ) (k M v σ m ρ)
theorem deqv_bind {q : Q} {d e : DF} (h : DEqv G Ax d e) : DEqv G Ax (.bind q a d) (.bind q a e) := fun M v σ m ρ => by
  cases q with
  | univ => exact forall_congr' fun _ => imp_congr .rfl (h M v σ m _)
  | exist => exact exists_congr fun _ => and_congr .rfl (h M v σ m _)
theorem deqv_scope {φ φ' ψ ψ' : DF} (h : DEqv G Ax φ φ') (k : DEqv G Ax ψ ψ') : DEqv G Ax (.scope a φ ψ) (.scope a φ' ψ') := fun M v σ m _ =>
  exists_congr fun _ => and_congr .rfl (and_congr (forall_congr' fun _ => imp_congr .rfl (iff_congr (h M v σ m _) .rfl)) (k M v σ m _))
theorem deqv_E {φ φ' : DF} (h : DEqv G Ax φ φ') : DEqv G Ax (.E a φ) (.E a φ') := fun M v σ m _ =>
  exists_congr fun _ => and_congr .rfl (forall_congr' fun _ => imp_congr .rfl (iff_congr (h M v σ m _) .rfl))
theorem deqv_iff (rich : Rich G) (cl : Closed Predicative G Ax) {d e : DF} (hd : DTyped G rnil d) (he : DTyped G rnil e) (h : DEqv G Ax d e) : DThm G Ax (.iff d e) :=
  d_valid rich cl ⟨⟨hd, he⟩, he, hd⟩ fun M v σ m ρ => (d_iff _ _ _ _).mpr (h M v σ m ρ)
theorem deqv_of {d e : DF} (h : DThm G Ax (.iff d e)) (M : Str) (v : ∀ w, HTrace G Ax w → M.Valid G w) (σ : Nat → M.D) (m : M.Mod G σ) (ρ : Nat → M.D) : dtru M σ d ρ ↔ dtru M σ e ρ :=
  (d_iff _ _ _ _).mp ((elim_true σ _ ρ).mp (v _ h σ m ρ))
/-- A description inside the φ of another may be replaced by any equivalent condition. -/
theorem nested {φ φ' ψ χ : DF} (h : DEqv G Ax φ φ') : DEqv G Ax (.scope a (.scope b φ ψ) χ) (.scope a (.scope b φ' ψ) χ) :=
  deqv_scope (deqv_scope h fun _ _ _ _ _ => .rfl) fun _ _ _ _ _ => .rfl

/-! ## 3. Renaming and substitution -/

/-- Names may be changed, one to one or not, if types are kept. -/
theorem dthm_rename (rich : Rich G) (cl : Closed Predicative G Ax) {r : Nat → Nat} (h : ∀ y a, G y = some a → G (r y) = some a) {d : DF} (o : DTyped G rnil d) (k : DThm G Ax d) : DThm G Ax (dapply (renA r) d) :=
  d_valid rich cl (dtyped_apply (renA_maps h rnil) o) fun M v σ m ρ => by
    rw [← elim_true, elim_apply]
    exact (tru_apply (σ := fun y => σ (r y)) ⟨fun _ => rfl, fun _ => rfl⟩).mpr (v _ k _ (fun y a e => m _ _ (h y a e)) ρ)
/-- ∗10·1 with descriptions in the formula: from (x) . d infer d at y. -/
theorem dthm_open {d : DF} {y : Nat} (hy : G y = some a) (h : DTyped G rnil (.bind .univ a d)) (k : DThm G Ax (.bind .univ a d)) : DThm G Ax (dapply (openA (free y)) d) := by
  show HTrace G Ax (elim _)
  rw [elim_apply]
  exact qtrace_predicative.mp (.mp (qtrace_predicative.mpr k) (.inst hy (elim_typed h.2) h.1))
/-- The wrong elimination, in which ψ is not displaced when it is put under a second
    description, identifies two variables: "x = y" becomes "x = x". -/
theorem capture : elim (.scope a (.base (.atom (bound 0))) (.base (rapply weak (identT a (bound 0) (free 0))))) ≠
    elim (.scope a (.base (.atom (bound 0))) (.base (identT a (bound 0) (free 0)))) := fun h => by
  have h := (RF.neg.inj (RF.bind.inj h).2.2)
  have h := RF.neg.inj (RF.disj.inj h).2
  have h : identT a (bound 1) (free 0) = identT a (bound 0) (free 0) := h
  have h := RF.neg.inj (RF.disj.inj (RF.bind.inj h).2.2).1
  cases h
end M3

#print axioms M3.elim_dIsThe
#print axioms M3.step_elim
#print axioms M3.step_or_done
#print axioms M3.plain_stops
#print axioms M3.weight_apply
#print axioms M3.step_weight
#print axioms M3.step_wf
#print axioms M3.steps_elim
#print axioms M3.steps_end
#print axioms M3.steps_unique
#print axioms M3.step_typed
#print axioms M3.deqv_neg
#print axioms M3.deqv_disj
#print axioms M3.deqv_bind
#print axioms M3.deqv_scope
#print axioms M3.deqv_E
#print axioms M3.deqv_iff
#print axioms M3.deqv_of
#print axioms M3.nested
#print axioms M3.dthm_rename
#print axioms M3.dthm_open
#print axioms M3.capture
