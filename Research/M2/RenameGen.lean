import Research.M2.Rename9

/-
CL-137, CL-138 · Generalization-sensitive traces and non-injective renaming.
Experimental status: AI-drafted, pending review by Codex.

`Trace.rename` (#162) needs the renaming to be injective, and uses that at
exactly one rule, generalization (`rn_abstract`). This module finds the exact
condition at that rule and builds on it.

* `GenSafe π y u`: π does not identify the generalized name y with any other
  name free in the premise u. That is the condition, and it is about collisions
  between y and every free name of u, not only about other generalized names.
  `rn_abstract_gen` replaces `rn_abstract` under it.
* `TraceR R`, the companion relation: `Trace` with the generalization rule
  restricted to the steps `(y, u)` satisfying R, and no other change. It
  records which names are generalized over which formulas. `TraceR.erase` and
  `TraceR.ofTrace` show that `TraceR (fun _ _ => True)` is `Trace`, so no
  rule and no strength is added.
* `TraceR.rename`: any type-preserving renaming that is `GenSafe` at every
  recorded step carries a derivation to one. It recovers `Trace.rename`
  (`rename_of_injective`).
* `Trace.rename_any`: when the target context has an unbounded supply of names
  of every type declared in the source context, every type-preserving renaming
  carries a trace to a trace, injective or not. At each generalization the
  generalized name is first moved to a fresh name of the same type, and then
  `GenSafe` holds by freshness. This needs no record of the derivation.

The existing `Trace` is not changed.
-/
namespace M2.SectionB.RenameGen
open T F Q Rename9

/-! ## The condition at a generalization step -/

/-- π does not identify the generalized name y with any other name free in u. -/
def GenSafe (π : Nat → Nat) (y : Nat) (u : F) : Prop :=
  ∀ z, Occurs z u → π z = π y → z = y

theorem genSafe_of_injective {π : Nat → Nat} (inj : ∀ a b, π a = π b → a = b) (y : Nat) (u : F) :
    GenSafe π y u := fun _ _ e => inj _ _ e

/-- `rn_act` with the hypothesis on names asked only for the names free in t. -/
theorem rn_act_occ (π : Nat → Nat) {t : T} : ∀ {s s' : Action},
    (∀ y, FV y t → s'.name (π y) = act (rn π) (s.name y)) →
    (∀ i, s'.idx i = act (rn π) (s.idx i)) →
    act (rn π) (act s t) = act s' (act (rn π) t) := by
  induction t with
  | free y => intro s s' hn _; exact (hn y rfl).symm
  | bound i => intro s s' _ hi; exact (hi i).symm
  | app f a ih jh =>
    intro s s' hn hi
    exact congrArg₂ app (ih (fun y h => hn y (Or.inl h)) hi) (jh (fun y h => hn y (Or.inr h)) hi)
  | all k t ih =>
    intro s s' hn hi
    show all k (act (under (rn π)) (act (under s) t)) = all k (act (under s') (act (under (rn π)) t))
    rw [act_under_rn, act_under_rn]
    apply congrArg (all k); apply ih
    · intro y hy; show liftT (s'.name (π y)) = act (rn π) (liftT (s.name y))
      rw [hn y hy, rn_lift]
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (rn π) (liftT (s.idx j)); rw [hi j, rn_lift]

theorem rn_applyF_occ (π : Nat → Nat) {u : F} : ∀ {s s' : Action},
    (∀ y, Occurs y u → s'.name (π y) = act (rn π) (s.name y)) →
    (∀ i, s'.idx i = act (rn π) (s.idx i)) →
    applyF (rn π) (applyF s u) = applyF s' (applyF (rn π) u) := by
  induction u with
  | atom t => intro s s' hn hi; exact congrArg F.atom (rn_act_occ π hn hi)
  | neg _ ih => intro s s' hn hi; exact congrArg F.neg (ih hn hi)
  | disj _ _ ih jh =>
    intro s s' hn hi
    show F.disj _ _ = F.disj _ _
    rw [ih (fun y h => hn y (Or.inl h)) hi, jh (fun y h => hn y (Or.inr h)) hi]
  | bind q k _ ih =>
    intro s s' hn hi
    show F.bind q k (applyF (under (rn π)) (applyF (under s) _)) =
      F.bind q k (applyF (under s') (applyF (under (rn π)) _))
    rw [applyF_under_rn, applyF_under_rn]
    apply congrArg (F.bind q k); apply ih
    · intro y hy; show liftT (s'.name (π y)) = act (rn π) (liftT (s.name y))
      rw [hn y hy, rn_lift]
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (rn π) (liftT (s.idx j)); rw [hi j, rn_lift]

/-- **The step lemma.** Under `GenSafe`, renaming commutes with abstraction. -/
theorem rn_abstract_gen (π : Nat → Nat) (y : Nat) (u : F) (h : GenSafe π y u) :
    applyF (rn π) (abstractF y u) = abstractF (π y) (applyF (rn π) u) := by
  apply rn_applyF_occ π _ (fun _ => rfl)
  intro z hz
  show (if π z = π y then bound 0 else free (π z)) = act (rn π) (if z = y then bound 0 else free z)
  by_cases e : z = y
  · subst e; simp [act]; rfl
  · have e' : π z ≠ π y := fun c => e (h z hz c)
    simp [e, e', act, rn]

/-- Two actions that agree on the names free in u, and on every index, act alike on u. -/
theorem act_ext_occ {t : T} : ∀ {s d : Action}, (∀ y, FV y t → s.name y = d.name y) →
    (∀ i, s.idx i = d.idx i) → act s t = act d t := by
  induction t with
  | free y => intro s d hn _; exact hn y rfl
  | bound i => intro s d _ hi; exact hi i
  | app f a ih jh =>
    intro s d hn hi
    exact congrArg₂ app (ih (fun y h => hn y (Or.inl h)) hi) (jh (fun y h => hn y (Or.inr h)) hi)
  | all k t ih =>
    intro s d hn hi
    apply congrArg (all k); apply ih
    · intro y hy; exact congrArg liftT (hn y hy)
    · intro i; cases i with
      | zero => rfl
      | succ j => exact congrArg liftT (hi j)

theorem applyF_ext_occ {u : F} : ∀ {s d : Action}, (∀ y, Occurs y u → s.name y = d.name y) →
    (∀ i, s.idx i = d.idx i) → applyF s u = applyF d u := by
  induction u with
  | atom t => intro s d hn hi; exact congrArg F.atom (act_ext_occ hn hi)
  | neg _ ih => intro s d hn hi; exact congrArg F.neg (ih hn hi)
  | disj _ _ ih jh =>
    intro s d hn hi
    show F.disj _ _ = F.disj _ _
    rw [ih (fun y h => hn y (Or.inl h)) hi, jh (fun y h => hn y (Or.inr h)) hi]
  | bind q k _ ih =>
    intro s d hn hi
    apply congrArg (F.bind q k); apply ih
    · intro y hy; exact congrArg liftT (hn y hy)
    · intro i; cases i with
      | zero => rfl
      | succ j => exact congrArg liftT (hi j)

/-- Renamings that agree on the free names of u rename u alike. -/
theorem rn_congr {π σ : Nat → Nat} {u : F} (h : ∀ y, Occurs y u → π y = σ y) :
    applyF (rn π) u = applyF (rn σ) u :=
  applyF_ext_occ (fun y hy => congrArg free (h y hy)) (fun _ => rfl)

/-- Composition of renamings. -/
theorem rn_comp_act (σ π : Nat → Nat) (t : T) : act (rn σ) (act (rn π) t) = act (rn (σ ∘ π)) t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all k t ih =>
    show all k (act (under (rn σ)) (act (under (rn π)) t)) = all k (act (under (rn (σ ∘ π))) t)
    rw [act_under_rn, act_under_rn, act_under_rn, ih]

theorem rn_comp (σ π : Nat → Nat) (u : F) : applyF (rn σ) (applyF (rn π) u) = applyF (rn (σ ∘ π)) u := by
  induction u with
  | atom t => exact congrArg F.atom (rn_comp_act σ π t)
  | neg _ ih => exact congrArg F.neg ih
  | disj _ _ ih jh => show F.disj _ _ = F.disj _ _; rw [ih, jh]
  | bind q k _ ih =>
    show F.bind q k (applyF (under (rn σ)) (applyF (under (rn π)) _)) = F.bind q k (applyF (under (rn (σ ∘ π))) _)
    rw [applyF_under_rn, applyF_under_rn, applyF_under_rn, ih]

/-! ## A bound on the free names of a formula -/

def tMax : T → Nat
  | free y => y + 1
  | bound _ => 0
  | app f a => max (tMax f) (tMax a)
  | all _ t => tMax t

def fMax : F → Nat
  | .atom t => tMax t
  | .neg p => fMax p
  | .disj p r => max (fMax p) (fMax r)
  | .bind _ _ p => fMax p

theorem fv_lt {y : Nat} {t : T} (h : FV y t) : y < tMax t := by
  induction t with
  | free z => show y < z + 1; have : z = y := h; omega
  | bound => exact h.elim
  | app f a ih jh => show y < max _ _; rcases h with h | h
                     · have := ih h; omega
                     · have := jh h; omega
  | all _ t ih => exact ih h

theorem occurs_lt {y : Nat} {u : F} (h : Occurs y u) : y < fMax u := by
  induction u with
  | atom t => exact fv_lt h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => show y < max _ _; rcases h with h | h
                      · have := ih h; omega
                      · have := jh h; omega
  | bind _ _ _ ih => exact ih h

/-! ## The companion relation that records generalization steps -/

/-- `Trace` with each generalization step `(y, u)` also required to satisfy R.
    Every other rule is copied unchanged. -/
inductive TraceR (R : Nat → F → Prop) (G : Ctx) : Method → F → Prop where
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : Fits911 G i j k u l r →
      TraceR R G .original (impliesF (disj l r) (.bind exist k u))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceR R G .original (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceR R G .original (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceR R G .original (impliesF (disj u v) (disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceR R G .original (impliesF v (disj u v))
  | pm12 {u : F} : Plain u → Ready G u → TraceR R G .original (impliesF (disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → TraceR R G .original (disj (.neg u) u)
  | pm91 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      TraceR R G .original (impliesF (instantiateF (free y) u) (.bind exist k u))
  | detach {u w : F} : TraceR R G .original u → TraceR R G .original (impliesF u w) →
      TraceR R G .original w
  | fold {u w : F} : Expands u w → TraceR R G .original w → TraceR R G .original u
  | foldLeft {u w z : F} : Expands u w → TraceR R G .original (disj w z) →
      TraceR R G .original (disj u z)
  | context {u w : F} : AtStep u w → TraceR R G .original w → TraceR R G .original u
  | unfoldDef {u w : F} : AtStep u w → Ready G u → TraceR R G .original u →
      TraceR R G .original w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → R y u →
      TraceR R G .original u → TraceR R G .original (generalizeF y k u)
  | pm101 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      TraceR R G .alternative (impliesF (.bind univ k u) (instantiateF (free y) u))

/-- **Erasure.** A recorded derivation is a `Trace` derivation. -/
theorem TraceR.erase {R : Nat → F → Prop} {G : Ctx} {m : Method} {u : F}
    (d : TraceR R G m u) : Trace G m u := by
  induction d with
  | pm911 f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ _ ih => exact .generalize hy ho ih
  | pm101 a b => exact .pm101 a b

/-- **Preservation of derivability.** Every `Trace` derivation is recorded under
    the trivial restriction; with `erase`, `TraceR (fun _ _ => True)` is `Trace`. -/
theorem TraceR.ofTrace {G : Ctx} {m : Method} {u : F} (d : Trace G m u) :
    TraceR (fun _ _ => True) G m u := by
  induction d with
  | pm911 f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ ih => exact .generalize hy ho trivial ih
  | pm101 a b => exact .pm101 a b

theorem trace_iff_traceR_true {G : Ctx} {m : Method} {u : F} :
    Trace G m u ↔ TraceR (fun _ _ => True) G m u := ⟨TraceR.ofTrace, TraceR.erase⟩

/-- A weaker restriction records more derivations. -/
theorem TraceR.mono {R S : Nat → F → Prop} (h : ∀ y u, R y u → S y u) {G : Ctx} {m : Method} {u : F}
    (d : TraceR R G m u) : TraceR S G m u := by
  induction d with
  | pm911 f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho hr _ ih => exact .generalize hy ho (h _ _ hr) ih
  | pm101 a b => exact .pm101 a b

/-- The recorded steps after renaming by π. -/
def imageR (π : Nat → Nat) (R : Nat → F → Prop) : Nat → F → Prop :=
  fun y' u' => ∃ y u, R y u ∧ y' = π y ∧ u' = applyF (rn π) u

/-! ## Renaming a recorded derivation -/

section
variable {G G' : Ctx} {π : Nat → Nat}

/-- **Renaming with recorded generalizations.** A type-preserving renaming that
    is `GenSafe` at every recorded generalization step carries a recorded
    derivation to a recorded derivation. No injectivity is assumed. -/
theorem TraceR.rename {R : Nat → F → Prop} (safe : ∀ y u, R y u → GenSafe π y u)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : TraceR R G m u) : TraceR (imageR π R) G' m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    show TraceR _ G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]; exact .pm911 (fits911_rn hG f)
  | pm16 a b c d e f =>
    exact .pm16 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm15 a b c d e f =>
    exact .pm15 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm14 a b c d => exact .pm14 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm13 a b c d => exact .pm13 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm12 a b => exact .pm12 (plain_rn π a) (ready_rn hG b)
  | pm21 a b => exact .pm21 (plain_rn π a) (ready_rn hG b)
  | pm91 hy hb =>
    have := TraceR.pm91 (R := imageR π R) (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceR _ G' _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (expands_rn π e) ih
  | foldLeft e _ ih => exact .foldLeft (expands_rn π e) ih
  | context e _ ih => exact .context (atStep_rn π e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (atStep_rn π e) (ready_rn hG r) ih
  | @generalize u y k hy ho hr _ ih =>
    have := TraceR.generalize (hG _ _ hy) (occurs_rn π ho) ⟨y, u, hr, rfl, rfl⟩ ih
    show TraceR _ G' _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, rn_abstract_gen π y u (safe y u hr)]; exact this
  | pm101 hy hb =>
    have := TraceR.pm101 (R := imageR π R) (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show TraceR _ G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

/-- The `Trace` form: a renaming that is safe at every recorded step. -/
theorem trace_of_recorded {R : Nat → F → Prop} (safe : ∀ y u, R y u → GenSafe π y u)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : TraceR R G m u) : Trace G' m (applyF (rn π) u) := (d.rename safe hG).erase

/-- **Correspondence.** `Trace.rename` of #162 is the injective case. -/
theorem rename_of_injective (inj : ∀ a b, π a = π b → a = b)
    (hG : ∀ y k, G y = some k → G' (π y) = some k) {m : Method} {u : F}
    (d : Trace G m u) : Trace G' m (applyF (rn π) u) :=
  trace_of_recorded (fun y u _ => genSafe_of_injective inj y u) hG (TraceR.ofTrace d)

end

/-! ## Arbitrary type-preserving renaming, given a supply of fresh names -/

/-- G has names of type k beyond every bound. -/
def Supply (G : Ctx) (k : Ty) : Prop := ∀ n, ∃ y, n ≤ y ∧ G y = some k

/-- **Non-injective renaming.** If the target context has an unbounded supply of
    names of every type that the source context declares, every type-preserving
    renaming, injective or not, carries a trace to a trace. At each
    generalization over y, y is first sent to a name of its type beyond every
    name free in the renamed premise; then `GenSafe` holds and the result is
    the renamed conclusion. -/
theorem Trace.rename_any {G G' : Ctx}
    (supply : ∀ y k, G y = some k → Supply G' k) {m : Method} {u : F}
    (d : Trace G m u) : ∀ (π : Nat → Nat), (∀ y k, G y = some k → G' (π y) = some k) →
      Trace G' m (applyF (rn π) u) := by
  induction d with
  | pm911 f =>
    intro π hG
    show Trace G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn]; exact .pm911 (fits911_rn hG f)
  | pm16 a b c d e f =>
    intro π hG
    exact .pm16 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm15 a b c d e f =>
    intro π hG
    exact .pm15 (plain_rn π a) (plain_rn π b) (plain_rn π c) (ready_rn hG d) (ready_rn hG e) (ready_rn hG f)
  | pm14 a b c d => intro π hG; exact .pm14 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm13 a b c d => intro π hG; exact .pm13 (plain_rn π a) (plain_rn π b) (ready_rn hG c) (ready_rn hG d)
  | pm12 a b => intro π hG; exact .pm12 (plain_rn π a) (ready_rn hG b)
  | pm21 a b => intro π hG; exact .pm21 (plain_rn π a) (ready_rn hG b)
  | pm91 hy hb =>
    intro π hG
    have := Trace.pm91 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (applyF (rn π) _)) (F.bind _ _ (applyF (under (rn π)) _)))
    rw [applyF_under_rn, rn_instantiate]; exact this
  | detach _ _ ih jh => intro π hG; exact .detach (ih π hG) (jh π hG)
  | fold e _ ih => intro π hG; exact .fold (expands_rn π e) (ih π hG)
  | foldLeft e _ ih => intro π hG; exact .foldLeft (expands_rn π e) (ih π hG)
  | context e _ ih => intro π hG; exact .context (atStep_rn π e) (ih π hG)
  | unfoldDef e r _ ih => intro π hG; exact .unfoldDef (atStep_rn π e) (ready_rn hG r) (ih π hG)
  | @generalize u y k hy ho _ ih =>
    intro π hG
    obtain ⟨y', hy'n, hy'G⟩ := supply y k hy (fMax (applyF (rn π) u))
    let π' : Nat → Nat := fun z => if z = y then y' else π z
    have hG' : ∀ z k', G z = some k' → G' (π' z) = some k' := by
      intro z k' hz
      by_cases e : z = y
      · subst e; rw [hy] at hz; cases hz; simp [π', hy'G]
      · simp only [π', e, ite_false]; exact hG z k' hz
    have prem := ih π' hG'
    have occ : Occurs y' (applyF (rn π') u) := by
      have := occurs_rn π' ho; simpa [π'] using this
    have safe : GenSafe π' y u := by
      intro z hz e
      by_cases hne : z = y
      · exact hne
      · have e1 : π' z = π z := by simp [π', hne]
        have e2 : π' y = y' := by simp [π']
        have lt := occurs_lt (occurs_rn π hz)
        rw [e1, e2] at e
        omega
    have step := Trace.generalize hy'G occ prem
    have eq1 : abstractF y' (applyF (rn π') u) = applyF (rn π') (abstractF y u) := by
      rw [rn_abstract_gen π' y u safe]; simp [π']
    have eq2 : applyF (rn π') (abstractF y u) = applyF (rn π) (abstractF y u) := by
      apply rn_congr
      intro z hz
      have := ((close_names z y u).mp hz).2
      simp [π', this]
    show Trace G' _ (F.bind _ _ (applyF (under (rn π)) (abstractF _ _)))
    rw [applyF_under_rn, ← eq2, ← eq1]; exact step
  | pm101 hy hb =>
    intro π hG
    have := Trace.pm101 (G := G') (hG _ _ hy) (bodyAt_rn hG hb)
    show Trace G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (rn π)) _))) (applyF (rn π) _))
    rw [applyF_under_rn, rn_instantiate]; exact this

/-! ## Negative controls: weaker conditions do not suffice -/

/-- The map that identifies the names 1 and 3 and fixes every other name. -/
def ident13 : Nat → Nat
  | 3 => 1
  | n => n

/-- `p ∨ r` with p the name 1 and r the name 3. -/
abbrev pr13 : F := disj (.atom (free 1)) (.atom (free 3))

/-- Generalizing over 3 in p ∨ r, with π identifying 1 and 3: π is injective on
    the generalized names (there is one, 3), yet the step is not safe, because
    it collides 3 with the free name 1. -/
theorem injective_on_generalized_not_enough :
    (∀ a b, a = 3 → b = 3 → ident13 a = ident13 b → a = b) ∧ ¬ GenSafe ident13 3 pr13 := by
  refine ⟨fun a b ha hb _ => ha.trans hb.symm, fun h => ?_⟩
  have := h 1 (Or.inl rfl) rfl
  cases this

/-- And there the step lemma fails: renaming does not commute with abstraction. -/
theorem unsafe_step_fails :
    applyF (rn ident13) (abstractF 3 pr13) ≠ abstractF (ident13 3) (applyF (rn ident13) pr13) := by
  intro h
  change disj (.atom (free 1)) (.atom (bound 0)) = disj (.atom (bound 0)) (.atom (bound 0)) at h
  injection h with h1 _
  injection h1 with h2
  cases h2

/-- Capture cannot occur: renaming a free name never touches a bound index,
    even when the new name is the one being generalized elsewhere. -/
theorem bound_untouched (π : Nat → Nat) (i : Nat) : act (rn π) (bound i) = bound i := rfl

/-- Without injectivity, renaming does not reflect occurrence: identifying two
    names can make a third formula look the same as another. -/
theorem identification_not_injective_on_formulas :
    applyF (rn ident13) (.atom (free 1)) = applyF (rn ident13) (.atom (free 3)) := rfl

end M2.SectionB.RenameGen

#print axioms M2.SectionB.RenameGen.genSafe_of_injective
#print axioms M2.SectionB.RenameGen.rn_abstract_gen
#print axioms M2.SectionB.RenameGen.rn_congr
#print axioms M2.SectionB.RenameGen.rn_comp
#print axioms M2.SectionB.RenameGen.occurs_lt
#print axioms M2.SectionB.RenameGen.TraceR.erase
#print axioms M2.SectionB.RenameGen.TraceR.ofTrace
#print axioms M2.SectionB.RenameGen.trace_iff_traceR_true
#print axioms M2.SectionB.RenameGen.TraceR.mono
#print axioms M2.SectionB.RenameGen.TraceR.rename
#print axioms M2.SectionB.RenameGen.trace_of_recorded
#print axioms M2.SectionB.RenameGen.rename_of_injective
#print axioms M2.SectionB.RenameGen.Trace.rename_any
#print axioms M2.SectionB.RenameGen.injective_on_generalized_not_enough
#print axioms M2.SectionB.RenameGen.unsafe_step_fails
#print axioms M2.SectionB.RenameGen.bound_untouched
#print axioms M2.SectionB.RenameGen.identification_not_injective_on_formulas
