import Research.M2.PrefixComplete

/-
CC-133, CC-135, second round · The exact strength of `HistX`.
Experimental, AI-drafted, pending review by Codex. No calculus is changed.

`HistX` has ∗9·1 and ∗9·11 at elementary functions, and ∗9·03 to ∗9·06 with any side formula, so that
the order of the quantifiers in a prefix is not fixed. What stays fixed is the formula in which every
quantifier has been pushed in as far as the definitions let it go (`inner`). `histX_iff`:

  `HistX` proves an admissible p iff `GTrace` proves p, at most one quantifier of p comes out
  as ∃, and in `inner p` no quantifier that comes out as ∀ stands in the scope of that ∃.

`histX_of_free` is the half that decides examples: it is enough that p itself has no ∀ under an ∃.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G B : Ctx} {p q r u v w a b : F} {x y z n : Nat} {k : Ty} {s : Action} {c : Q}

/-! ## Which bound variables an action keeps -/

theorem uses_ren {t : T} : ∀ {n : Nat} {f : Nat → Nat}, UsesT n (ren f t) ↔ ∃ i, UsesT i t ∧ f i = n := by
  induction t with
  | free y => exact ⟨False.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | bound i => exact fun {n f} => ⟨fun h => ⟨i, rfl, h⟩, fun ⟨j, h, e⟩ => by cases (h : i = j); exact e⟩
  | app a b ih jh =>
    intro n f
    refine (or_congr ih jh).trans ⟨?_, ?_⟩
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩)
      · exact ⟨i, .inl h, e⟩
      · exact ⟨i, .inr h, e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  | all a t ih =>
    intro n f
    refine ih.trans ⟨?_, ?_⟩
    · rintro ⟨i, h, e⟩
      cases i with
      | zero => cases e
      | succ i => exact ⟨i, h, Nat.succ.inj e⟩
    · rintro ⟨i, h, e⟩
      exact ⟨i+1, h, congrArg Nat.succ e⟩
theorem uses_lift {t : T} : UsesT (n+1) (liftT t) ↔ UsesT n t :=
  uses_ren.trans ⟨fun ⟨i, h, e⟩ => by cases e; exact h, fun h => ⟨n, h, rfl⟩⟩
theorem uses_lift0 {t : T} : ¬ UsesT 0 (liftT t) := fun h => by
  obtain ⟨i, _, e⟩ := uses_ren.mp h; cases e
theorem usesT_act {t : T} : ∀ {n : Nat} {s : Action}, (∀ y, ¬ UsesT n (s.name y)) → (UsesT n (act s t) ↔ ∃ i, UsesT i t ∧ UsesT n (s.idx i)) := by
  induction t with
  | free y => exact fun h => ⟨fun k => (h y k).elim, fun ⟨_, k, _⟩ => k.elim⟩
  | bound i => exact fun _ => ⟨fun h => ⟨i, rfl, h⟩, fun ⟨j, h, e⟩ => by cases (h : i = j); exact e⟩
  | app a b ih jh =>
    intro n s h
    refine (or_congr (ih h) (jh h)).trans ⟨?_, ?_⟩
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩)
      · exact ⟨i, .inl h, e⟩
      · exact ⟨i, .inr h, e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  | all a t ih =>
    intro n s h
    refine (ih (n := n+1) (s := under s) fun y o => h y (uses_lift.mp o)).trans ⟨?_, ?_⟩
    · rintro ⟨i, h, e⟩
      cases i with
      | zero => cases (e : 0 = n+1)
      | succ i => exact ⟨i, h, uses_lift.mp e⟩
    · rintro ⟨i, h, e⟩
      exact ⟨i+1, h, uses_lift.mpr e⟩
theorem usesF_act : ∀ {p : F} {n : Nat} {s : Action}, (∀ y, ¬ UsesT n (s.name y)) → (GenX.Uses n (applyF s p) ↔ ∃ i, GenX.Uses i p ∧ UsesT n (s.idx i)) := by
  intro p
  induction p with
  | atom t => exact usesT_act
  | neg p ih => exact ih
  | disj a b ih jh =>
    intro n s h
    refine (or_congr (ih h) (jh h)).trans ⟨?_, ?_⟩
    · rintro (⟨i, h, e⟩ | ⟨i, h, e⟩)
      · exact ⟨i, .inl h, e⟩
      · exact ⟨i, .inr h, e⟩
    · rintro ⟨i, h | h, e⟩
      · exact .inl ⟨i, h, e⟩
      · exact .inr ⟨i, h, e⟩
  | bind q k p ih =>
    intro n s h
    refine (ih (n := n+1) (s := under s) fun y o => h y (uses_lift.mp o)).trans ⟨?_, ?_⟩
    · rintro ⟨i, h, e⟩
      cases i with
      | zero => cases (e : 0 = n+1)
      | succ i => exact ⟨i, h, uses_lift.mp e⟩
    · rintro ⟨i, h, e⟩
      exact ⟨i+1, h, uses_lift.mpr e⟩
/-- Under a binder every action keeps the bound variable. -/
theorem uses_under (s : Action) (p : F) : GenX.Uses 0 (applyF (under s) p) ↔ GenX.Uses 0 p :=
  (usesF_act fun _ => uses_lift0).trans ⟨fun ⟨i, h, e⟩ => by
    cases i with
    | zero => exact h
    | succ i => exact (uses_lift0 e).elim, fun h => ⟨0, h, rfl⟩⟩
theorem uses_shift (p : F) : GenX.Uses (n+1) (shift p) ↔ GenX.Uses n p :=
  (usesF_act fun _ => id).trans ⟨fun ⟨i, h, e⟩ => by cases Nat.succ.inj (e : i+1 = n+1); exact h, fun h => ⟨n, h, rfl⟩⟩
theorem not_uses_shift (p : F) : ¬ GenX.Uses 0 (shift p) := fun h => by
  obtain ⟨i, _, e⟩ := (usesF_act (p := p) (s := weak) (n := 0) fun _ => id).mp h
  cases (e : i+1 = 0)

/-- Take away an idle binder. The name 0 is only a filler: nothing is put in its place. -/
def un (p : F) : F := instantiateF (free 0) p
theorem un_shift (p : F) : un (shift p) = p := open_shift _ _
theorem shift_eq : ∀ {t : F}, ¬ GenX.Uses 0 t → shift (un t) = t := by
  have ht : ∀ {t : T} {s : Action}, (∀ y, s.name y = free y) → (∀ i, UsesT i t → s.idx i = bound i) → act s t = t := by
    intro t
    induction t with
    | free y => exact fun h _ => h y
    | bound i => exact fun _ h => h i rfl
    | app a b ih jh => exact fun h k => congrArg₂ app (ih h fun i o => k i (.inl o)) (jh h fun i o => k i (.inr o))
    | all a t ih => exact fun h k => congrArg (T.all a) (ih (fun y => congrArg liftT (h y)) fun i o => by cases i with
        | zero => rfl
        | succ i => exact congrArg liftT (k i o))
  have hf : ∀ {p : F} {s : Action}, (∀ y, s.name y = free y) → (∀ i, GenX.Uses i p → s.idx i = bound i) → applyF s p = p := by
    intro p
    induction p with
    | atom t => exact fun h k => congrArg F.atom (ht h k)
    | neg p ih => exact fun h k => congrArg F.neg (ih h k)
    | disj a b ih jh => exact fun h k => by rw [applyF, ih h fun i o => k i (.inl o), jh h fun i o => k i (.inr o)]
    | bind q k p ih => exact fun h g => congrArg (F.bind q k) (ih (fun y => congrArg liftT (h y)) fun i o => by cases i with
        | zero => rfl
        | succ i => exact congrArg liftT (g i o))
  intro p h
  let c : Action := ⟨free, fun | 0 => free 0 | i+1 => bound (i+1)⟩
  refine (comp_formula (s := openA (free 0)) (d := weak) (c := c) ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩ p).trans (hf (fun _ => rfl) fun i o => ?_)
  cases i with
  | zero => exact (h o).elim
  | succ i => rfl
theorem un_apply (s : Action) (h : ¬ GenX.Uses 0 p) : applyF s (un p) = un (applyF (under s) p) := by
  conv => rhs; rw [← shift_eq h]
  rw [shift_comm, un_shift]

/-! ## Pushing the quantifiers in -/

open Classical in
/-- Push a quantifier that binds something into the only disjunct where it does, as far as it goes. -/
noncomputable def go : Q → Ty → F → F
  | c, k, .neg p => .neg (go (flipQ c) k p)
  | c, k, .disj p r =>
    if GenX.Uses 0 p then (if GenX.Uses 0 r then .bind c k (.disj p r) else .disj (go c k p) (un r)) else .disj (un p) (go c k r)
  | c, k, .atom t => .bind c k (.atom t)
  | c, k, .bind d j p => .bind c k (.bind d j p)
open Classical in
/-- The same, an idle quantifier being dropped. -/
noncomputable def sink (c : Q) (k : Ty) (p : F) : F := if GenX.Uses 0 p then go c k p else un p
/-- **Every quantifier pushed in as far as ∗9·01 to ∗9·06 let it go.** -/
noncomputable def inner : F → F
  | .atom t => .atom t
  | .neg p => .neg (inner p)
  | .disj p r => .disj (inner p) (inner r)
  | .bind c k p => sink c k (inner p)

theorem go_apply : ∀ (p : F) (c : Q) (s : Action), GenX.Uses 0 p → applyF s (go c k p) = go c k (applyF (under s) p) := by
  intro p
  induction p with
  | atom | bind => exact fun _ _ _ => rfl
  | neg p ih => exact fun c s h => congrArg F.neg (ih _ s h)
  | disj p r ih jh =>
    intro c s h
    have up := uses_under s p
    have ur := uses_under s r
    simp only [go, applyF]
    by_cases hp : GenX.Uses 0 p
    · have hp' := up.mpr hp
      by_cases hr : GenX.Uses 0 r
      · have hr' := ur.mpr hr
        simp only [hp, hr, hp', hr', ite_true, applyF]
      · have hr' : ¬ _ := hr ∘ ur.mp
        simp only [hp, hr, hp', hr', ite_true, ite_false, applyF, ih c s hp, un_apply s hr]
    · have hp' : ¬ _ := hp ∘ up.mp
      simp only [hp, hp', ite_false, applyF, un_apply s hp, jh c s (h.resolve_left hp)]
theorem sink_apply (c : Q) (s : Action) (p : F) : applyF s (sink c k p) = sink c k (applyF (under s) p) := by
  unfold sink
  by_cases h : GenX.Uses 0 p
  · have h' := (uses_under s p).mpr h
    simp only [h, h', ite_true, go_apply p c s h]
  · have h' : ¬ _ := h ∘ (uses_under s p).mp
    simp only [h, h', ite_false, un_apply s h]
theorem inner_apply (p : F) : ∀ s, inner (applyF s p) = applyF s (inner p) := by
  induction p with
  | atom => exact fun _ => rfl
  | neg p ih => exact fun s => congrArg F.neg (ih s)
  | disj p r ih jh => exact fun s => by simp only [inner, applyF, ih, jh]
  | bind c k p ih => exact fun s => by simp only [inner, applyF, ih, sink_apply]
theorem inner_plain : ∀ {p : F}, Plain p → inner p = p
  | .atom _, _ => rfl
  | .neg p, h => congrArg F.neg (inner_plain (p := p) h)
  | .disj p r, h => by simp only [inner, inner_plain h.1, inner_plain h.2]
  | .bind _ _ _, h => h.elim

theorem sink_neg (p : F) : sink c k (.neg p) = .neg (sink (flipQ c) k p) := by
  unfold sink
  by_cases h : GenX.Uses 0 p
  · have : GenX.Uses 0 (.neg p) := h
    simp only [h, this, ite_true, go]
  · have : ¬ GenX.Uses 0 (.neg p) := h
    simp only [h, this, ite_false]; rfl
theorem sink_left (c : Q) (p r : F) : sink c k (.disj p (shift r)) = .disj (sink c k p) r := by
  have n := not_uses_shift r
  unfold sink
  by_cases h : GenX.Uses 0 p
  · have : GenX.Uses 0 (.disj p (shift r)) := .inl h
    simp only [h, this, n, ite_true, ite_false, go, un_shift]
  · have : ¬ GenX.Uses 0 (.disj p (shift r)) := fun o => o.elim h n
    simp only [h, this, ite_false]; exact congrArg (F.disj (un p)) (un_shift r)
theorem sink_right (c : Q) (p r : F) : sink c k (.disj (shift r) p) = .disj r (sink c k p) := by
  have n := not_uses_shift r
  unfold sink
  by_cases h : GenX.Uses 0 p
  · have : GenX.Uses 0 (.disj (shift r) p) := .inr h
    simp only [h, this, n, ite_true, ite_false, go, un_shift]
  · have : ¬ GenX.Uses 0 (.disj (shift r) p) := fun o => o.elim n h
    simp only [h, this, ite_false]; exact congrArg (F.disj · (un p)) (un_shift r)
/-- **No definition changes the pushed-in form**, whatever its side formula. -/
theorem inner_step (e : XAtStep u w) : inner u = inner w := by
  have base : ∀ {u w}, AtStep u w → inner u = inner w := fun e => by
    induction e with
    | root d =>
      cases d with
      | d01 => exact (sink_neg (c := exist) _).symm
      | d02 => exact (sink_neg (c := univ) _).symm
      | d03 | d05 => simp only [inner, inner_apply]; exact (sink_left _ _ _).symm
      | d04 | d06 => simp only [inner, inner_apply]; exact (sink_right _ _ _).symm
      | d07 => simp only [inner, inner_apply]; rw [sink_right, ← sink_apply]; exact (sink_left _ _ _).symm
      | d08 => simp only [inner, inner_apply]; rw [sink_left, ← sink_apply]; exact (sink_right _ _ _).symm
    | bothUniv | bothExist => simp only [inner, applyF, inner_apply]; rw [← sink_apply]; exact (sink_left _ _ _).symm
    | negative _ ih | left _ ih | right _ ih | binder _ ih => simp only [inner, ih]
  induction e with
  | base e => exact base e
  | ext03 | ext05 => simp only [inner, inner_apply]; exact (sink_left _ _ _).symm
  | ext04 | ext06 => simp only [inner, inner_apply]; exact (sink_right _ _ _).symm
  | negative _ ih | left _ ih | right _ ih | binder _ ih => simp only [inner, ih]

/-! ## No ∀ under an ∃ -/

mutual
/-- No quantifier that comes out as ∀ stands in the scope of one that comes out as ∃. -/
def Free : F → Prop
  | .atom _ => True
  | .neg p => Free' p
  | .disj p r => Free p ∧ Free r
  | .bind .exist _ p => (cnt p).2 = 0 ∧ Free p
  | .bind .univ _ p => Free p
/-- The same for the negation of the formula. -/
def Free' : F → Prop
  | .atom _ => True
  | .neg p => Free p
  | .disj p r => Free' p ∧ Free' r
  | .bind .univ _ p => (cnt p).1 = 0 ∧ Free' p
  | .bind .exist _ p => Free' p
end
theorem free_apply (p : F) : ∀ s, (Free (applyF s p) ↔ Free p) ∧ (Free' (applyF s p) ↔ Free' p) := by
  induction p with
  | atom => exact fun _ => ⟨Iff.rfl, Iff.rfl⟩
  | neg p ih => exact fun s => ⟨(ih s).2, (ih s).1⟩
  | disj p r ih jh => exact fun s => ⟨and_congr (ih s).1 (jh s).1, and_congr (ih s).2 (jh s).2⟩
  | bind c k p ih =>
    intro s
    cases c with
    | univ => exact ⟨(ih _).1, by simp only [applyF, Free', cnt_apply, (ih _).2]⟩
    | exist => exact ⟨by simp only [applyF, Free, cnt_apply, (ih _).1], (ih _).2⟩
theorem free_plain : ∀ {p : F}, Plain p → Free p ∧ Free' p
  | .atom _, _ => ⟨trivial, trivial⟩
  | .neg p, h => ⟨(free_plain (p := p) h).2, (free_plain (p := p) h).1⟩
  | .disj _ _, h => ⟨⟨(free_plain h.1).1, (free_plain h.2).1⟩, (free_plain h.1).2, (free_plain h.2).2⟩
  | .bind _ _ _, h => h.elim
theorem free_go (p : F) : (Free p → Free (go univ k p) ∧ ((cnt p).2 = 0 → Free (go exist k p))) ∧
    (Free' p → Free' (go exist k p) ∧ ((cnt p).1 = 0 → Free' (go univ k p))) := by
  induction p with
  | atom => exact ⟨fun _ => ⟨trivial, fun _ => ⟨rfl, trivial⟩⟩, fun _ => ⟨trivial, fun _ => ⟨rfl, trivial⟩⟩⟩
  | neg p ih => exact ⟨ih.2, ih.1⟩
  | bind => exact ⟨fun h => ⟨h, fun e => ⟨e, h⟩⟩, fun h => ⟨h, fun e => ⟨e, h⟩⟩⟩
  | disj p r ih jh =>
    have up := fun q => free_apply q (openA (free 0))
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]
        exact ⟨fun h => ⟨h, fun e => ⟨e, h⟩⟩, fun h => ⟨h, fun e => ⟨e, h⟩⟩⟩
      · simp only [go, hp, hr, ite_true, ite_false, cnt]
        exact ⟨fun h => ⟨⟨(ih.1 h.1).1, (up r).1.mpr h.2⟩, fun e => ⟨(ih.1 h.1).2 (by omega), (up r).1.mpr h.2⟩⟩,
          fun h => ⟨⟨(ih.2 h.1).1, (up r).2.mpr h.2⟩, fun e => ⟨(ih.2 h.1).2 (by omega), (up r).2.mpr h.2⟩⟩⟩
    · simp only [go, hp, ite_false, cnt]
      exact ⟨fun h => ⟨⟨(up p).1.mpr h.1, (jh.1 h.2).1⟩, fun e => ⟨(up p).1.mpr h.1, (jh.1 h.2).2 (by omega)⟩⟩,
        fun h => ⟨⟨(up p).2.mpr h.1, (jh.2 h.2).1⟩, fun e => ⟨(up p).2.mpr h.1, (jh.2 h.2).2 (by omega)⟩⟩⟩
theorem free_sink (h : Free p) : Free (sink univ k p) ∧ ((cnt p).2 = 0 → Free (sink exist k p)) := by
  unfold sink
  split
  · exact (free_go p).1 h
  · exact ⟨(free_apply p _).1.mpr h, fun _ => (free_apply p _).1.mpr h⟩
theorem cnt_go (p : F) : cnt (go exist k p) = ((cnt p).1 + 1, (cnt p).2) ∧ cnt (go univ k p) = ((cnt p).1, (cnt p).2 + 1) := by
  have up := fun q => cnt_apply (openA (free 0)) q
  induction p with
  | atom | bind => exact ⟨rfl, rfl⟩
  | neg p ih => simp only [go, flipQ, cnt, ih.1, ih.2, and_self]
  | disj p r ih jh =>
    by_cases hp : GenX.Uses 0 p
    · by_cases hr : GenX.Uses 0 r
      · simp only [go, hp, hr, ite_true]; exact ⟨rfl, rfl⟩
      · simp only [go, hp, hr, ite_true, ite_false, cnt, ih.1, ih.2, un, up]
        exact ⟨Prod.ext (by simp only; omega) (by simp only), Prod.ext (by simp only) (by simp only; omega)⟩
    · simp only [go, hp, ite_false, cnt, jh.1, jh.2, un, up]
      exact ⟨Prod.ext (by simp only; omega) (by simp only), Prod.ext (by simp only) (by simp only; omega)⟩

/-- **What every theorem of `HistX` is like.** -/
theorem histX_free (h : HistX G p) : Free (inner p) := by
  have np : ∀ {p}, Plain p → Free (inner p) := fun h => by rw [inner_plain h]; exact (free_plain h).1
  induction h with
  | pm12 a _ => exact np ⟨⟨a, a⟩, a⟩
  | pm13 a b _ _ => exact np ⟨b, a, b⟩
  | pm14 a b _ _ => exact np ⟨⟨a, b⟩, b, a⟩
  | pm15 a b d _ _ _ => exact np ⟨⟨a, b, d⟩, b, a, d⟩
  | pm16 a b d _ _ _ => exact np ⟨⟨b, d⟩, ⟨a, b⟩, a, d⟩
  | pm21 a _ => exact np ⟨a, a⟩
  | pm91 a _ _ =>
    simp only [inner, inner_apply, inner_plain a]
    exact ⟨(free_apply _ _).2.mpr (free_plain a).2, (free_sink (free_plain a).1).2 (by rw [cnt_plain a])⟩
  | pm911 f =>
    have a := f.elementary
    simp only [inner, f.leftEq, f.rightEq, inner_apply, inner_plain a]
    exact ⟨⟨(free_apply _ _).2.mpr (free_plain a).2, (free_apply _ _).2.mpr (free_plain a).2⟩, (free_sink (free_plain a).1).2 (by rw [cnt_plain a])⟩
  | detach _ _ _ jh => exact jh.2
  | context s _ ih => rw [inner_step s]; exact ih
  | unfoldDef s _ _ ih => rw [← inner_step s]; exact ih
  | generalize _ _ _ ih =>
    show Free (sink univ _ (inner (abstractF _ _)))
    rw [inner_apply]; exact (free_sink ((free_apply _ _).1.mpr ih)).1

/-! ## The converse -/

/-- If p has no ∀ under an ∃ and has a ∀, it can be brought to the front. -/
theorem pull (p : F) (i : IndOnly p) :
    (Free p → 0 < (cnt p).2 → ∃ w, ESteps p (every w) ∧ Free w ∧ (cnt w).1 = (cnt p).1) ∧
    (Free' p → 0 < (cnt p).1 → ∃ w, ESteps p (ex w) ∧ Free' w ∧ (cnt w).2 = (cnt p).2) := by
  induction p with
  | atom => exact ⟨fun _ h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.lt_irrefl 0)⟩
  | neg p ih =>
    refine ⟨fun h c => ?_, fun h c => ?_⟩
    · obtain ⟨w, s, f, e⟩ := (ih i).2 h c
      exact ⟨.neg w, s.neg.tail .d02, f, e⟩
    · obtain ⟨w, s, f, e⟩ := (ih i).1 h c
      exact ⟨.neg w, s.neg.tail .d01, f, e⟩
  | disj p r ih jh =>
    refine ⟨fun h c => ?_, fun h c => ?_⟩
    · by_cases k : 0 < (cnt p).2
      · obtain ⟨w, s, f, e⟩ := (ih i.1).1 h.1 k
        exact ⟨_, (s.left _).tail .e03, ⟨f, (free_apply r _).1.mpr h.2⟩, by simp only [cnt, cnt_apply, e]⟩
      · obtain ⟨w, s, f, e⟩ := (jh i.2).1 h.2 (by simp only [cnt] at c; omega)
        exact ⟨_, (s.right _).tail .e04, ⟨(free_apply p _).1.mpr h.1, f⟩, by simp only [cnt, cnt_apply, e]⟩
    · by_cases k : 0 < (cnt p).1
      · obtain ⟨w, s, f, e⟩ := (ih i.1).2 h.1 k
        exact ⟨_, (s.left _).tail .e05, ⟨f, (free_apply r _).2.mpr h.2⟩, by simp only [cnt, cnt_apply, e]⟩
      · obtain ⟨w, s, f, e⟩ := (jh i.2).2 h.2 (by simp only [cnt] at c; omega)
        exact ⟨_, (s.right _).tail .e06, ⟨(free_apply p _).2.mpr h.1, f⟩, by simp only [cnt, cnt_apply, e]⟩
  | bind c k p _ =>
    cases i.1
    cases c with
    | univ =>
      refine ⟨fun h _ => ⟨p, .refl _, h, rfl⟩, fun h c => absurd c ?_⟩
      have := h.1; simp only [cnt]; omega
    | exist =>
      refine ⟨fun h c => absurd c ?_, fun h _ => ⟨p, .refl _, h, rfl⟩⟩
      have := h.1; simp only [cnt]; omega

theorem xstep_ready (e : XAtStep u w) : ∀ {B : Ctx} {n : Nat}, Typed G B u → Scope n u → Typed G B w ∧ Scope n w := by
  induction e with
  | base e => exact step_ready e
  | ext03 | ext05 => exact fun ht hs => ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩, hs.1, apply_scope (weak_fits _) hs.2⟩
  | ext04 | ext06 => exact fun ht hs => ⟨⟨apply_ty (weak_maps _ _ _) ht.1, ht.2⟩, apply_scope (weak_fits _) hs.1, hs.2⟩
  | negative _ ih | binder _ ih => exact fun ht hs => ih ht hs
  | left _ ih => exact fun ht hs => ⟨⟨(ih ht.1 hs.1).1, ht.2⟩, (ih ht.1 hs.1).2, hs.2⟩
  | right _ ih => exact fun ht hs => ⟨⟨ht.1, (ih ht.2 hs.2).1⟩, hs.1, (ih ht.2 hs.2).2⟩

/-- **A valid admissible formula with at most one ∃, and no ∀ under it, is a theorem of `HistX`**, and
    of `XTrace`. -/
theorem histX_of_free (sup : GenX.Supply G) : ∀ n p, GenX.qc p ≤ n → Fine G p → (cnt p).1 ≤ 1 → Free p → Valid G p → HistX G p ∧ XTrace G p := by
  have two : ∀ {p}, Hist G p → HistX G p ∧ XTrace G p := fun h => ⟨hist_histX h, .base (hist_trace h)⟩
  intro n
  induction n with
  | zero =>
    exact fun p h o _ _ v => two (hist_complete sup id 0 p h o (by rw [List.length_eq_zero_iff.mp ((pre_length p).trans (Nat.le_zero.mp h))]; rfl) v)
  | succ n ih =>
    intro p h o c f v
    by_cases e : 0 < (cnt p).2
    · obtain ⟨w, s, fw, cw⟩ := (pull p o.good.ind).1 f e
      obtain ⟨rw', gw', a2⟩ := esteps_all s o.ready o.good
      have a1 : Fine G (every w) := ⟨rw', gw'⟩
      have keep : ∀ {u w}, XSteps u w → (Valid G u → Valid G w) ∧ (HistX G w ∧ XTrace G w → HistX G u ∧ XTrace G u) := fun s => by
        induction s with
        | refl => exact ⟨id, id⟩
        | step e _ ih => exact ⟨fun v => ih.1 ((Valid.step e).mp v), fun d => ⟨.context e (ih.2 d).1, .context e (ih.2 d).2⟩⟩
      obtain ⟨a3, a4⟩ := keep s.toX
      have ⟨bw, ow⟩ := body_of a1
      obtain ⟨z, hz, nz⟩ := sup w
      refine a4 ?_
      have a2 : GenX.qc w + 1 = GenX.qc p := a2
      have d := ih (at' z w) (by rw [GenX.qc_apply]; omega) (bw.at' hz) (by rw [cnt_apply, cw]; exact c) ((free_apply w _).1.mpr fw)
        fun V D ne s g => (ev_at z).mpr (a3 v V D ne s g _ (g z _ hz))
      have g : generalizeF z .ind (at' z w) = every w := congrArg (F.bind univ .ind) (close_open_fresh nz)
      exact ⟨g ▸ HTrace.generalize hz (occurs_open ow z) d.1, g ▸ XTrace.generalize hz (occurs_open ow z) d.2⟩
    · refine two (hist_complete sup id _ p (Nat.le_refl _) o ?_ v)
      have := cnt_qc p
      have l := pre_length p
      match m : pre p with
      | [] => rfl
      | [.exist] | [.univ] => rfl
      | _ :: _ :: _ => rw [m] at l; simp only [List.length_cons] at l; omega

/-! ## Back from the pushed-in form -/

theorem inner_uses (p : F) : ∀ n, GenX.Uses n (inner p) ↔ GenX.Uses n p := by
  have hun : ∀ {q : F} {n}, ¬ GenX.Uses 0 q → (GenX.Uses n (un q) ↔ GenX.Uses (n+1) q) := fun {q n} h => by
    conv => rhs; rw [← shift_eq h]
    exact (uses_shift _).symm
  have hgo : ∀ (q : F) (c : Q) (k : Ty) (n : Nat), GenX.Uses 0 q → (GenX.Uses n (go c k q) ↔ GenX.Uses (n+1) q) := by
    intro q
    induction q with
    | atom | bind => exact fun _ _ _ _ => Iff.rfl
    | neg q ih => exact fun c k n h => ih _ k n h
    | disj q r ih jh =>
      intro c k n h
      by_cases hq : GenX.Uses 0 q
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hq, hr, ite_true]; exact Iff.rfl
        · simp only [go, hq, hr, ite_true, ite_false]; exact or_congr (ih c k n hq) (hun hr)
      · simp only [go, hq, ite_false]; exact or_congr (hun hq) (jh c k n (h.resolve_left hq))
  induction p with
  | atom => exact fun _ => Iff.rfl
  | neg p ih => exact ih
  | disj p r ih jh => exact fun n => or_congr (ih n) (jh n)
  | bind c k p ih =>
    intro n
    refine Iff.trans ?_ (ih (n+1))
    show GenX.Uses n (sink c k (inner p)) ↔ _
    unfold sink
    split
    · next h => exact hgo _ c k n h
    · next h => exact hun h

/-- With no idle quantifier, the pushed-in form leads back to the formula by the definitions. -/
theorem inner_back (p : F) (nv : NonVac p) : XSteps (inner p) p := by
  have tr : ∀ {u w z}, XSteps u w → XSteps w z → XSteps u z := fun s t => by
    induction s with
    | refl => exact t
    | step e _ ih => exact .step e (ih t)
  have map : ∀ {f : F → F}, (∀ {u w}, XAtStep u w → XAtStep (f u) (f w)) → ∀ {u w}, XSteps u w → XSteps (f u) (f w) := by
    intro f hf u w s
    induction s with
    | refl => exact .refl _
    | step e _ ih => exact .step (hf e) ih
  have hgo : ∀ (q : F) (c : Q) (k : Ty), GenX.Uses 0 q → XSteps (go c k q) (.bind c k q) := by
    intro q
    induction q with
    | atom | bind => exact fun _ _ _ => .refl _
    | neg q ih =>
      intro c k h
      refine tr (map .negative (ih _ k h)) (.step ?_ (.refl _))
      cases c with
      | univ => exact .base (.root .d02)
      | exist => exact .base (.root .d01)
    | disj q r ih jh =>
      intro c k h
      by_cases hq : GenX.Uses 0 q
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hq, hr, ite_true]; exact .refl _
        · simp only [go, hq, hr, ite_true, ite_false]
          refine tr (map .left (ih c k hq)) (.step (w := .bind c k (disj q (shift (un r)))) ?_ (by rw [shift_eq hr]; exact .refl _))
          cases c with
          | univ => exact .ext03
          | exist => exact .ext05
      · simp only [go, hq, ite_false]
        refine tr (map .right (jh c k (h.resolve_left hq))) (.step (w := .bind c k (disj (shift (un q)) r)) ?_ (by rw [shift_eq hq]; exact .refl _))
        cases c with
        | univ => exact .ext04
        | exist => exact .ext06
  induction p with
  | atom => exact .refl _
  | neg p ih => exact map .negative (ih nv)
  | disj p r ih jh => exact tr (map .left (ih nv.1)) (map .right (jh nv.2))
  | bind c k p ih =>
    have h := (inner_uses p 0).mpr nv.1
    show XSteps (sink c k (inner p)) _
    simp only [sink, h, ite_true]
    exact tr (hgo _ c k h) (map .binder (ih nv.2))

theorem inner_fine (hy : G y = some .ind) (h : Fine G p) : Fine G (inner p) ∧ cnt (inner p) = cnt p := by
  have pl : PlainAct (openA (free 0)) := plainAct_open 0
  have hgood : ∀ (q : F) (c : Q), Good q → GenX.Uses 0 q → Good (go c .ind q) := by
    have down : ∀ {q : F}, Good q → Good (un q) := fun h => ⟨adm_apply h.adm pl, nonvac_apply h.nonvac _, ind_apply h.ind _⟩
    intro q
    induction q with
    | atom | bind => exact fun _ h u => ⟨h.adm, ⟨u, h.nonvac⟩, rfl, h.ind⟩
    | neg q ih => exact fun c h u => have k := ih (flipQ c) ⟨h.adm, h.nonvac, h.ind⟩ u; ⟨k.adm, k.nonvac, k.ind⟩
    | disj q r ih jh =>
      intro c h u
      have gq : Good q := ⟨h.adm.1, h.nonvac.1, h.ind.1⟩
      have gr : Good r := ⟨h.adm.2, h.nonvac.2, h.ind.2⟩
      by_cases hq : GenX.Uses 0 q
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hq, hr, ite_true]; exact ⟨h.adm, ⟨u, h.nonvac⟩, rfl, h.ind⟩
        · simp only [go, hq, hr, ite_true, ite_false]
          have k := ih c gq hq; have l := down gr
          exact ⟨⟨k.adm, l.adm⟩, ⟨k.nonvac, l.nonvac⟩, k.ind, l.ind⟩
      · simp only [go, hq, ite_false]
        have k := jh c gr (u.resolve_left hq); have l := down gq
        exact ⟨⟨l.adm, k.adm⟩, ⟨l.nonvac, k.nonvac⟩, l.ind, k.ind⟩
  -- typing: an idle binder may be opened at any name, so at y
  have hun : ∀ {q : F} {B : Ctx} {n : Nat}, ¬ GenX.Uses 0 q → Typed G (push .ind B) q → Scope (n+1) q → Typed G B (un q) ∧ Scope n (un q) := fun {q B n} h t s => by
    have e : un q = instantiateF (free y) q := by
      conv => rhs; rw [← shift_eq h]
      exact (open_shift _ _).symm
    rw [e]
    exact ⟨apply_ty ⟨fun _ _ h => .var h, fun i k h => by
      cases i with
      | zero => cases h; exact .var hy
      | succ i => exact .idx h⟩ t, apply_scope ⟨fun _ => trivial, fun i h => by
      cases i with
      | zero => trivial
      | succ i => exact Nat.lt_of_succ_lt_succ h⟩ s⟩
  have hty : ∀ (q : F) (c : Q) (B : Ctx) (n : Nat), GenX.Uses 0 q → Typed G (push .ind B) q → Scope (n+1) q → Typed G B (go c .ind q) ∧ Scope n (go c .ind q) := by
    intro q
    induction q with
    | atom | bind => exact fun _ _ _ _ t s => ⟨t, s⟩
    | neg q ih => exact fun c B n u t s => ih (flipQ c) B n u t s
    | disj q r ih jh =>
      intro c B n u t s
      by_cases hq : GenX.Uses 0 q
      · by_cases hr : GenX.Uses 0 r
        · simp only [go, hq, hr, ite_true]; exact ⟨t, s⟩
        · simp only [go, hq, hr, ite_true, ite_false]
          have k := ih c B n hq t.1 s.1; have l := hun hr t.2 s.2
          exact ⟨⟨k.1, l.1⟩, k.2, l.2⟩
      · simp only [go, hq, ite_false]
        have k := jh c B n (u.resolve_left hq) t.2 s.2; have l := hun hq t.1 s.1
        exact ⟨⟨l.1, k.1⟩, l.2, k.2⟩
  have main : ∀ (p : F) (B : Ctx) (n : Nat), Good p → Typed G B p → Scope n p → (Typed G B (inner p) ∧ Scope n (inner p)) ∧ Good (inner p) ∧ cnt (inner p) = cnt p := by
    intro p
    induction p with
    | atom => exact fun _ _ g t s => ⟨⟨t, s⟩, g, rfl⟩
    | neg p ih => exact fun B n g t s => have k := ih B n ⟨g.adm, g.nonvac, g.ind⟩ t s; ⟨k.1, ⟨k.2.1.adm, k.2.1.nonvac, k.2.1.ind⟩, by simp only [inner, cnt, k.2.2]⟩
    | disj p r ih jh =>
      intro B n g t s
      have k := ih B n ⟨g.adm.1, g.nonvac.1, g.ind.1⟩ t.1 s.1
      have l := jh B n ⟨g.adm.2, g.nonvac.2, g.ind.2⟩ t.2 s.2
      exact ⟨⟨⟨k.1.1, l.1.1⟩, k.1.2, l.1.2⟩, ⟨⟨k.2.1.adm, l.2.1.adm⟩, ⟨k.2.1.nonvac, l.2.1.nonvac⟩, k.2.1.ind, l.2.1.ind⟩, by simp only [inner, cnt, k.2.2, l.2.2]⟩
    | bind c k p ih =>
      intro B n g t s
      cases g.ind.1
      have l := ih (push .ind B) (n+1) ⟨g.adm, g.nonvac.2, g.ind.2⟩ t s
      have u := (inner_uses p 0).mpr g.nonvac.1
      have e : inner (.bind c .ind p) = go c .ind (inner p) := by show sink _ _ _ = _; simp only [sink, u, ite_true]
      rw [e]
      refine ⟨hty _ c B n u l.1.1 l.1.2, hgood _ c l.2.1 u, ?_⟩
      cases c with
      | univ => rw [(cnt_go _).2, l.2.2]; rfl
      | exist => rw [(cnt_go _).1, l.2.2]; rfl
  have k := main p _ _ h.good h.ready.1 h.ready.2
  exact ⟨⟨k.1, k.2.1⟩, k.2.2⟩

/-- `HistX` proves only what is valid. -/
theorem histX_valid (d : HistX G p) : Valid G p := by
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

/-- **What `HistX` proves, exactly.** For these formulas `XTrace` and `GTrace` prove no more. -/
theorem histX_iff (sup : GenX.Supply G) (h : Fine G p) :
    (HistX G p ↔ Valid G p ∧ (cnt p).1 ≤ 1 ∧ Free (inner p)) ∧ (HistX G p ↔ GTrace G p ∧ (cnt p).1 ≤ 1 ∧ Free (inner p)) ∧ (HistX G p → XTrace G p) := by
  have main : Valid G p → (cnt p).1 ≤ 1 → Free (inner p) → HistX G p ∧ XTrace G p := fun v c f => by
    obtain ⟨y, hy, _⟩ := sup p
    obtain ⟨hi, ci⟩ := inner_fine hy h
    have s := inner_back p h.good.nonvac
    have keep : ∀ {u w}, XSteps u w → (Valid G w → Valid G u) ∧ (Ready G u → HistX G u → HistX G w) ∧ (XTrace G (w ⇒ p) → XTrace G (u ⇒ p)) := fun s => by
      induction s with
      | refl => exact ⟨id, fun _ => id, id⟩
      | step e _ ih => exact ⟨fun v => (Valid.step e).mpr (ih.1 v), fun r d => ih.2.1 (xstep_ready e r.1 r.2) (.unfoldDef e r d),
          fun d => .context (.left (.negative e)) (ih.2.2 d)⟩
    have k := histX_of_free sup _ _ (Nat.le_refl _) hi (by rw [ci]; exact c) f ((keep s).1 v)
    exact ⟨(keep s).2.1 hi.ready k.1, .detach k.2 ((keep s).2.2 (.base (trace_id sup h)))⟩
  have down : HistX G p → Valid G p ∧ (cnt p).1 ≤ 1 ∧ Free (inner p) := fun d => ⟨histX_valid d, histX_cnt d, histX_free d⟩
  have x : HistX G p → XTrace G p := fun d => have k := down d; (main k.1 k.2.1 k.2.2).2
  exact ⟨⟨down, fun k => (main k.1 k.2.1 k.2.2).1⟩, ⟨fun d => ⟨.ofX (x d), (down d).2⟩, fun k => (main (gtrace_valid k.1) k.2.1 k.2.2).1⟩, x⟩

/-- (∃x):(y). ∼A(x, y) ∨ A(x, y). One ∃, but the ∀ under it cannot be brought out: both variables are in both disjuncts. -/
abbrev locked : F := ex (every (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0))))
/-- **`HistX` does not prove every theorem of `Trace` with one ∃.** -/
theorem histX_locked : Tr Obs.ctxO locked ∧ (cnt locked).1 = 1 ∧ ¬ HistX Obs.ctxO locked := by
  have fine : Fine Obs.ctxO locked := ⟨by rd, goodB_ok rfl⟩
  have ⟨b, o⟩ := body_of fine
  refine ⟨?_, rfl, fun d => ?_⟩
  · obtain ⟨x, hx, _⟩ := supplyO (.atom (free 0))
    have ⟨c, oc⟩ := body_of (b.at' hx)
    refine .detach (hist_trace (hist_complete supplyO id _ _ (Nat.le_refl _) (b.at' hx) rfl fun V D _ s _ d _ => ?_)) (.pm91 (y := x) hx b.body)
    exact (Classical.em _).symm
  · have f := histX_free d
    have e : inner locked = locked := by
      have u0 : GenX.Uses 0 (Obs.A (bound 1) (bound 0)) := .inr rfl
      have u1 : GenX.Uses 0 (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0))) := .inr u0
      have u0' : GenX.Uses 0 (.neg (Obs.A (bound 1) (bound 0))) := u0
      have e1 : sink univ .ind (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0))) = every (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0))) := by
        simp only [sink, u1, ite_true, go, u0, u0']
      show sink exist .ind (sink univ .ind (inner _)) = _
      rw [inner_plain (show Plain (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0))) by pl), e1]
      simp only [sink, show GenX.Uses 0 (every (disj (.neg (Obs.A (bound 1) (bound 0))) (Obs.A (bound 1) (bound 0)))) from o, ite_true, go]
    rw [e] at f
    exact absurd f.1 (by decide)
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.uses_ren
#print axioms M2.SectionB.Hist.uses_lift
#print axioms M2.SectionB.Hist.uses_lift0
#print axioms M2.SectionB.Hist.usesT_act
#print axioms M2.SectionB.Hist.usesF_act
#print axioms M2.SectionB.Hist.uses_under
#print axioms M2.SectionB.Hist.uses_shift
#print axioms M2.SectionB.Hist.not_uses_shift
#print axioms M2.SectionB.Hist.un_shift
#print axioms M2.SectionB.Hist.shift_eq
#print axioms M2.SectionB.Hist.un_apply
#print axioms M2.SectionB.Hist.go_apply
#print axioms M2.SectionB.Hist.sink_apply
#print axioms M2.SectionB.Hist.inner_apply
#print axioms M2.SectionB.Hist.inner_plain
#print axioms M2.SectionB.Hist.sink_neg
#print axioms M2.SectionB.Hist.sink_left
#print axioms M2.SectionB.Hist.sink_right
#print axioms M2.SectionB.Hist.inner_step
#print axioms M2.SectionB.Hist.free_apply
#print axioms M2.SectionB.Hist.free_plain
#print axioms M2.SectionB.Hist.free_go
#print axioms M2.SectionB.Hist.free_sink
#print axioms M2.SectionB.Hist.cnt_go
#print axioms M2.SectionB.Hist.histX_free
#print axioms M2.SectionB.Hist.pull
#print axioms M2.SectionB.Hist.xstep_ready
#print axioms M2.SectionB.Hist.histX_of_free
#print axioms M2.SectionB.Hist.inner_uses
#print axioms M2.SectionB.Hist.inner_back
#print axioms M2.SectionB.Hist.inner_fine
#print axioms M2.SectionB.Hist.histX_valid
#print axioms M2.SectionB.Hist.histX_iff
#print axioms M2.SectionB.Hist.histX_locked
