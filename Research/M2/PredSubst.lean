import Research.M2.RenameGen

/-
CL-150, CL-151 · Substitution of elementary terms for proposition and
predicate names, and preservation of derivations. Experimental status:
AI-drafted, pending review by Codex.

A substitution σ sends each name to a term. It is *admissible* from G to G'
when every image is an elementary closed term (built from names by
application: no quantifier, no bound index) of the name's type in G'. So a
proposition name may be replaced by an elementary proposition such as f x or
R(a, b), and a predicate name of type ind → prop by an elementary propositional
function such as R(c, ·) (a binary relation applied to one argument). Formula
substitution (a compound formula for a proposition name) is not covered; see
`GENERAL-PREDICATE-SUBSTITUTION.md`.

* Well-formedness: substitution keeps `Plain`, typing (`Has`, `Typed`),
  scope, `Ready`, `BodyAt`, the definitional expansions and `AtStep`.
* Commutation: with lifting, shifting, instantiation, and with abstraction of
  a name x when x is not substituted and occurs in no image of a name free in
  the formula (capture avoidance).
* Composition: `sb_comp`.
* `TraceW`, a companion of `Trace` that records the generalized names (with
  their formulas) and the witness names of ∗9·1, ∗9·11 and ∗10·1. Erasure and
  the trivial record make it equivalent to `Trace`.
* `TraceW.subst`: an admissible substitution that leaves every recorded
  witness and generalized name in place, and introduces no generalized name
  into the image of a name free in the generalized formula, carries a
  recorded derivation to a `Trace` derivation.
* Controls: the side conditions cannot be dropped (`capture_breaks`, and the
  witness obstruction of `SubstLevels`), and the theorem is not vacuous (two
  examples).
-/
namespace M2.SectionB.PredSubst
open T F Q Rename9 RenameGen

/-! ## Elementary closed terms -/

/-- Built from names by application: no quantifier and no bound index. -/
def Elem : T → Prop
  | free _ => True
  | bound _ => False
  | app f a => Elem f ∧ Elem a
  | all _ _ => False

theorem ren_elem {t : T} (h : Elem t) (r : Nat → Nat) : ren r t = t := by
  induction t with
  | free => rfl
  | bound => exact h.elim
  | app f a ih jh => exact congrArg₂ app (ih h.1) (jh h.2)
  | all => exact h.elim

theorem act_elem {t : T} (h : Elem t) {s : Action} (hn : ∀ y, FV y t → s.name y = free y) :
    act s t = t := by
  induction t with
  | free y => exact hn y rfl
  | bound => exact h.elim
  | app f a ih jh => exact congrArg₂ app (ih h.1 (fun y hy => hn y (Or.inl hy))) (jh h.2 (fun y hy => hn y (Or.inr hy)))
  | all => exact h.elim

theorem elem_plain {t : T} (h : Elem t) : PlainTerm t := by
  induction t with
  | free => trivial
  | bound => exact h.elim
  | app f a ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

theorem elem_scoped {t : T} (h : Elem t) (n : Nat) : Scoped n t := by
  induction t with
  | free => trivial
  | bound => exact h.elim
  | app f a ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

theorem elem_has {G B B' : Ctx} {t : T} {k : Ty} (h : Has G B t k) (e : Elem t) : Has G B' t k := by
  induction h with
  | var x => exact .var x
  | idx _ => exact e.elim
  | ap _ _ ih jh => exact .ap (ih e.1) (jh e.2)
  | quant _ _ => exact e.elim

/-! ## The substitution action -/

def sb (σ : Nat → T) : Action := ⟨σ, bound⟩

structure Admissible (G G' : Ctx) (σ : Nat → T) : Prop where
  elem : ∀ y, Elem (σ y)
  typed : ∀ y k, G y = some k → Has G' emptyB (σ y) k

section
variable {σ : Nat → T} (A : ∀ y, Elem (σ y))
include A

theorem act_under_sb (t : T) : act (under (sb σ)) t = act (sb σ) t := by
  apply act_ext
  · intro y; exact ren_elem (A y) _
  · intro i; cases i <;> rfl

theorem applyF_under_sb (u : F) : applyF (under (sb σ)) u = applyF (sb σ) u := by
  apply applyF_ext
  · intro y; exact ren_elem (A y) _
  · intro i; cases i <;> rfl

theorem sb_lift (t : T) : act (sb σ) (liftT t) = liftT (act (sb σ) t) :=
  commute (sb σ) (sb σ) Nat.succ Nat.succ (fun y => (ren_elem (A y) _).symm) (fun _ => rfl) t

/-- Substitution commutes with an action s, given s' acting on the images,
    asked only for the names free in t. -/
theorem sb_act_occ {t : T} : ∀ {s s' : Action},
    (∀ y, FV y t → act s' (σ y) = act (sb σ) (s.name y)) →
    (∀ i, s'.idx i = act (sb σ) (s.idx i)) →
    act (sb σ) (act s t) = act s' (act (sb σ) t) := by
  induction t with
  | free y => intro s s' hn _; exact (hn y rfl).symm
  | bound i => intro s s' _ hi; exact (hi i).symm
  | app f a ih jh =>
    intro s s' hn hi
    exact congrArg₂ app (ih (fun y h => hn y (Or.inl h)) hi) (jh (fun y h => hn y (Or.inr h)) hi)
  | all k t ih =>
    intro s s' hn hi
    show all k (act (under (sb σ)) (act (under s) t)) = all k (act (under s') (act (under (sb σ)) t))
    rw [act_under_sb A, act_under_sb A]
    apply congrArg (all k); apply ih
    · intro y hy
      show act (under s') (σ y) = act (sb σ) (liftT (s.name y))
      rw [sb_lift A, ← hn y hy, ← weaken_act]
      exact (congrArg (act (under s')) (ren_elem (A y) Nat.succ)).symm
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (sb σ) (liftT (s.idx j)); rw [hi j, sb_lift A]

theorem sb_applyF_occ {u : F} : ∀ {s s' : Action},
    (∀ y, Occurs y u → act s' (σ y) = act (sb σ) (s.name y)) →
    (∀ i, s'.idx i = act (sb σ) (s.idx i)) →
    applyF (sb σ) (applyF s u) = applyF s' (applyF (sb σ) u) := by
  induction u with
  | atom t => intro s s' hn hi; exact congrArg F.atom (sb_act_occ A hn hi)
  | neg _ ih => intro s s' hn hi; exact congrArg F.neg (ih hn hi)
  | disj _ _ ih jh =>
    intro s s' hn hi
    show F.disj _ _ = F.disj _ _
    rw [ih (fun y h => hn y (Or.inl h)) hi, jh (fun y h => hn y (Or.inr h)) hi]
  | bind q k _ ih =>
    intro s s' hn hi
    show F.bind q k (applyF (under (sb σ)) (applyF (under s) _)) =
      F.bind q k (applyF (under s') (applyF (under (sb σ)) _))
    rw [applyF_under_sb A, applyF_under_sb A]
    apply congrArg (F.bind q k); apply ih
    · intro y hy
      show act (under s') (σ y) = act (sb σ) (liftT (s.name y))
      rw [sb_lift A, ← hn y hy, ← weaken_act]
      exact (congrArg (act (under s')) (ren_elem (A y) Nat.succ)).symm
    · intro i; cases i with
      | zero => rfl
      | succ j => show liftT (s'.idx j) = act (sb σ) (liftT (s.idx j)); rw [hi j, sb_lift A]

theorem sb_shift (u : F) : applyF (sb σ) (shift u) = shift (applyF (sb σ) u) :=
  sb_applyF_occ A (fun y _ => act_elem (A y) (fun _ _ => rfl)) (fun _ => rfl)

theorem sb_insertOuter (u : F) : applyF (sb σ) (insertOuter u) = insertOuter (applyF (sb σ) u) :=
  sb_applyF_occ A (fun y _ => act_elem (A y) (fun _ _ => rfl)) (fun i => by cases i <;> rfl)

theorem sb_instantiate (v : T) (u : F) :
    applyF (sb σ) (instantiateF v u) = instantiateF (act (sb σ) v) (applyF (sb σ) u) :=
  sb_applyF_occ A (fun y _ => act_elem (A y) (fun _ _ => rfl)) (fun i => by cases i <;> rfl)

/-- **Capture-avoiding abstraction.** If x is not substituted and occurs in no
    image of a name free in u, substitution commutes with abstracting x. -/
theorem sb_abstract (x : Nat) (u : F) (hx : σ x = free x)
    (hc : ∀ z, Occurs z u → z ≠ x → ¬ FV x (σ z)) :
    applyF (sb σ) (abstractF x u) = abstractF x (applyF (sb σ) u) := by
  apply sb_applyF_occ A _ (fun _ => rfl)
  intro z hz
  show act (closeA x) (σ z) = act (sb σ) (if z = x then bound 0 else free z)
  by_cases e : z = x
  · subst e; rw [hx]; simp [act, closeA]; rfl
  · simp only [e, ite_false]
    show act (closeA x) (σ z) = σ z
    apply act_elem (A z)
    intro y hy
    show (if y = x then bound 0 else free y) = free y
    have : y ≠ x := fun h => hc z hz e (h ▸ hy)
    simp [this]

/-! ## Side conditions -/

theorem plainTerm_sb {t : T} (h : PlainTerm t) : PlainTerm (act (sb σ) t) := by
  induction t with
  | free y => exact elem_plain (A y)
  | bound => trivial
  | app f a ih jh => exact ⟨ih h.1, jh h.2⟩
  | all => exact h.elim

theorem plain_sb {u : F} (h : Plain u) : Plain (applyF (sb σ) u) := by
  induction u with
  | atom t => exact plainTerm_sb A h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim

theorem occurs_sb {x : Nat} {u : F} (hx : σ x = free x) (h : Occurs x u) :
    Occurs x (applyF (sb σ) u) := by
  have ht : ∀ {t : T}, FV x t → FV x (act (sb σ) t) := by
    intro t
    induction t with
    | free y => intro e; have : y = x := e; subst this; show FV y (σ y); rw [hx]; rfl
    | bound => intro e; exact e.elim
    | app f a ih jh => intro e; exact e.elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
    | all k t ih => intro e; show FV x (act (under (sb σ)) t); rw [act_under_sb A]; exact ih e
  induction u with
  | atom t => exact ht h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact h.elim (fun l => .inl (ih l)) (fun r => .inr (jh r))
  | bind q k _ ih => show Occurs x (applyF (under (sb σ)) _); rw [applyF_under_sb A]; exact ih h

theorem expands_sb {u w : F} (e : Expands u w) :
    Expands (applyF (sb σ) u) (applyF (sb σ) w) := by
  cases e with
  | d01 => show Expands (F.neg (F.bind _ _ (applyF (under (sb σ)) _))) (F.bind _ _ (F.neg (applyF (under (sb σ)) _)))
           exact .d01
  | d02 => exact .d02
  | d03 h =>
    show Expands (disj (F.bind _ _ (applyF (under (sb σ)) _)) _) (F.bind _ _ (disj (applyF (under (sb σ)) _) (applyF (under (sb σ)) (shift _))))
    rw [applyF_under_sb A, applyF_under_sb A, sb_shift A]; exact .d03 (plain_sb A h)
  | d04 h =>
    show Expands (disj _ (F.bind _ _ (applyF (under (sb σ)) _))) (F.bind _ _ (disj (applyF (under (sb σ)) (shift _)) (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A, applyF_under_sb A, sb_shift A]; exact .d04 (plain_sb A h)
  | d05 h =>
    show Expands (disj (F.bind _ _ (applyF (under (sb σ)) _)) _) (F.bind _ _ (disj (applyF (under (sb σ)) _) (applyF (under (sb σ)) (shift _))))
    rw [applyF_under_sb A, applyF_under_sb A, sb_shift A]; exact .d05 (plain_sb A h)
  | d06 h =>
    show Expands (disj _ (F.bind _ _ (applyF (under (sb σ)) _))) (F.bind _ _ (disj (applyF (under (sb σ)) (shift _)) (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A, applyF_under_sb A, sb_shift A]; exact .d06 (plain_sb A h)
  | d07 =>
    show Expands (disj (F.bind _ _ (applyF (under (sb σ)) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
      (F.bind _ _ (applyF (under (sb σ)) (F.bind _ _ (disj (shift _) (insertOuter _)))))
    rw [applyF_under_sb A, applyF_under_sb A, applyF_under_sb A]
    show Expands _ (F.bind _ _ (F.bind _ _ (applyF (under (sb σ)) (disj (shift _) (insertOuter _)))))
    rw [applyF_under_sb A]
    show Expands _ (F.bind _ _ (F.bind _ _ (disj (applyF (sb σ) (shift _)) (applyF (sb σ) (insertOuter _)))))
    rw [sb_shift A, sb_insertOuter A]; exact .d07
  | d08 =>
    show Expands (disj (F.bind _ _ (applyF (under (sb σ)) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
      (F.bind _ _ (applyF (under (sb σ)) (F.bind _ _ (disj (insertOuter _) (shift _)))))
    rw [applyF_under_sb A, applyF_under_sb A, applyF_under_sb A]
    show Expands _ (F.bind _ _ (F.bind _ _ (applyF (under (sb σ)) (disj (insertOuter _) (shift _)))))
    rw [applyF_under_sb A]
    show Expands _ (F.bind _ _ (F.bind _ _ (disj (applyF (sb σ) (insertOuter _)) (applyF (sb σ) (shift _)))))
    rw [sb_shift A, sb_insertOuter A]; exact .d08

theorem atStep_sb {u w : F} (e : AtStep u w) :
    AtStep (applyF (sb σ) u) (applyF (sb σ) w) := by
  induction e with
  | root d => exact .root (expands_sb A d)
  | bothUniv =>
    show AtStep (disj (F.bind _ _ (applyF (under (sb σ)) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
      (F.bind _ _ (applyF (under (sb σ)) (disj _ (shift (F.bind _ _ _)))))
    rw [applyF_under_sb A, applyF_under_sb A, applyF_under_sb A]
    show AtStep _ (F.bind _ _ (disj _ (applyF (sb σ) (shift _))))
    rw [sb_shift A]
    show AtStep _ (F.bind _ _ (disj _ (shift (F.bind _ _ (applyF (under (sb σ)) _)))))
    rw [applyF_under_sb A]; exact .bothUniv
  | bothExist =>
    show AtStep (disj (F.bind _ _ (applyF (under (sb σ)) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
      (F.bind _ _ (applyF (under (sb σ)) (disj _ (shift (F.bind _ _ _)))))
    rw [applyF_under_sb A, applyF_under_sb A, applyF_under_sb A]
    show AtStep _ (F.bind _ _ (disj _ (applyF (sb σ) (shift _))))
    rw [sb_shift A]
    show AtStep _ (F.bind _ _ (disj _ (shift (F.bind _ _ (applyF (under (sb σ)) _)))))
    rw [applyF_under_sb A]; exact .bothExist
  | negative _ ih => exact .negative ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | binder _ ih =>
    show AtStep (F.bind _ _ (applyF (under (sb σ)) _)) (F.bind _ _ (applyF (under (sb σ)) _))
    rw [applyF_under_sb A, applyF_under_sb A]; exact .binder ih

end

/-! ## Typing -/

section
variable {G G' : Ctx} {σ : Nat → T} (Ad : Admissible G G' σ)
include Ad

theorem has_sb {B : Ctx} {t : T} {a : Ty} (h : Has G B t a) : Has G' B (act (sb σ) t) a := by
  induction h with
  | var e => exact elem_has (Ad.typed _ _ e) (Ad.elem _)
  | idx e => exact .idx e
  | ap _ _ ih jh => exact .ap ih jh
  | quant _ ih => show Has G' _ (all _ (act (under (sb σ)) _)) _; rw [act_under_sb Ad.elem]; exact .quant ih

theorem typed_sb {B : Ctx} {u : F} (h : Typed G B u) : Typed G' B (applyF (sb σ) u) := by
  induction u generalizing B with
  | atom t => exact has_sb Ad h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind q k _ ih => show Typed G' _ (applyF (under (sb σ)) _); rw [applyF_under_sb Ad.elem]; exact ih h

theorem scope_sb {n : Nat} {u : F} (h : Scope n u) : Scope n (applyF (sb σ) u) :=
  apply_scope ⟨fun y => elem_scoped (Ad.elem y) n, fun _ h => h⟩ h

theorem ready_sb {u : F} (h : Ready G u) : Ready G' (applyF (sb σ) u) := ⟨typed_sb Ad h.1, scope_sb Ad h.2⟩

theorem bodyAt_sb {k : Ty} {u : F} (h : BodyAt G k u) : BodyAt G' k (applyF (sb σ) u) :=
  ⟨typed_sb Ad h.1, scope_sb Ad h.2⟩

/-- A name left in place keeps its type. -/
theorem kept_typed {y : Nat} {k : Ty} (hy : G y = some k) (hσ : σ y = free y) : G' y = some k := by
  have := Ad.typed y k hy
  rw [hσ] at this
  cases this with
  | var e => exact e

theorem fits911_sb {i j : Nat} {k : Ty} {u l r : F} (hi : σ i = free i) (hj : σ j = free j)
    (h : Fits911 G i j k u l r) :
    Fits911 G' i j k (applyF (sb σ) u) (applyF (sb σ) l) (applyF (sb σ) r) where
  leftTy := kept_typed Ad h.leftTy hi
  rightTy := kept_typed Ad h.rightTy hj
  elementary := plain_sb Ad.elem h.elementary
  body := bodyAt_sb Ad h.body
  leftEq := by rw [h.leftEq, sb_instantiate Ad.elem]; show instantiateF (σ i) _ = _; rw [hi]
  rightEq := by rw [h.rightEq, sb_instantiate Ad.elem]; show instantiateF (σ j) _ = _; rw [hj]
end

/-! ## Composition -/

theorem sb_comp_act (σ τ : Nat → T) (A : ∀ y, Elem (σ y)) (B : ∀ y, Elem (τ y)) (t : T) :
    act (sb τ) (act (sb σ) t) = act (sb (fun y => act (sb τ) (σ y))) t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all k t ih =>
    show all k (act (under (sb τ)) (act (under (sb σ)) t)) = all k (act (under (sb _)) t)
    have C : ∀ y, Elem (act (sb τ) (σ y)) := by
      intro y
      have : ∀ {s : T}, Elem s → Elem (act (sb τ) s) := by
        intro s hs
        induction s with
        | free z => exact B z
        | bound => exact hs.elim
        | app f a ih jh => exact ⟨ih hs.1, jh hs.2⟩
        | all => exact hs.elim
      exact this (A y)
    rw [act_under_sb B, act_under_sb A, act_under_sb C, ih]

/-! ## The recording companion -/

/-- `Trace`, recording each generalization step (R y u) and each witness name
    of ∗9·11, ∗9·1 and ∗10·1 (W y). Every rule is otherwise unchanged. -/
inductive TraceW (R : Nat → F → Prop) (W : Nat → Prop) (G : Ctx) : Method → F → Prop where
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : W i → W j → Fits911 G i j k u l r →
      TraceW R W G .original (impliesF (disj l r) (.bind exist k u))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceW R W G .original (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      TraceW R W G .original (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceW R W G .original (impliesF (disj u v) (disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      TraceW R W G .original (impliesF v (disj u v))
  | pm12 {u : F} : Plain u → Ready G u → TraceW R W G .original (impliesF (disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → TraceW R W G .original (disj (.neg u) u)
  | pm91 {u : F} {y : Nat} {k : Ty} : W y → G y = some k → BodyAt G k u →
      TraceW R W G .original (impliesF (instantiateF (free y) u) (.bind exist k u))
  | detach {u w : F} : TraceW R W G .original u → TraceW R W G .original (impliesF u w) →
      TraceW R W G .original w
  | fold {u w : F} : Expands u w → TraceW R W G .original w → TraceW R W G .original u
  | foldLeft {u w z : F} : Expands u w → TraceW R W G .original (disj w z) →
      TraceW R W G .original (disj u z)
  | context {u w : F} : AtStep u w → TraceW R W G .original w → TraceW R W G .original u
  | unfoldDef {u w : F} : AtStep u w → Ready G u → TraceW R W G .original u →
      TraceW R W G .original w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → R y u →
      TraceW R W G .original u → TraceW R W G .original (generalizeF y k u)
  | pm101 {u : F} {y : Nat} {k : Ty} : W y → G y = some k → BodyAt G k u →
      TraceW R W G .alternative (impliesF (.bind univ k u) (instantiateF (free y) u))

theorem TraceW.erase {R : Nat → F → Prop} {W : Nat → Prop} {G : Ctx} {m : Method} {u : F}
    (d : TraceW R W G m u) : Trace G m u := by
  induction d with
  | pm911 _ _ f => exact .pm911 f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 _ a b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ _ ih => exact .generalize hy ho ih
  | pm101 _ a b => exact .pm101 a b

theorem TraceW.ofTrace {G : Ctx} {m : Method} {u : F} (d : Trace G m u) :
    TraceW (fun _ _ => True) (fun _ => True) G m u := by
  induction d with
  | pm911 f => exact .pm911 trivial trivial f
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a b => exact .pm91 trivial a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold e ih
  | foldLeft e _ ih => exact .foldLeft e ih
  | context e _ ih => exact .context e ih
  | unfoldDef e r _ ih => exact .unfoldDef e r ih
  | generalize hy ho _ ih => exact .generalize hy ho trivial ih
  | pm101 a b => exact .pm101 trivial a b

theorem trace_iff_traceW {G : Ctx} {m : Method} {u : F} :
    Trace G m u ↔ TraceW (fun _ _ => True) (fun _ => True) G m u := ⟨TraceW.ofTrace, TraceW.erase⟩

/-! ## Preservation of derivations -/

/-- **Substitution.** An admissible substitution that leaves every recorded
    witness name and generalized name in place, and puts no generalized name
    into the image of a name free in the generalized formula, carries a
    recorded derivation to a `Trace` derivation of the substituted formula. -/
theorem TraceW.subst {R : Nat → F → Prop} {W : Nat → Prop} {G G' : Ctx} {σ : Nat → T}
    (Ad : Admissible G G' σ) (hw : ∀ y, W y → σ y = free y)
    (hg : ∀ y u, R y u → σ y = free y ∧ ∀ z, Occurs z u → z ≠ y → ¬ FV y (σ z))
    {m : Method} {u : F} (d : TraceW R W G m u) : Trace G' m (applyF (sb σ) u) := by
  have A := Ad.elem
  induction d with
  | pm911 wi wj f =>
    show Trace G' _ (F.disj (F.neg _) (F.bind _ _ (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A]; exact .pm911 (fits911_sb Ad (hw _ wi) (hw _ wj) f)
  | pm16 a b c d e f =>
    exact .pm16 (plain_sb A a) (plain_sb A b) (plain_sb A c) (ready_sb Ad d) (ready_sb Ad e) (ready_sb Ad f)
  | pm15 a b c d e f =>
    exact .pm15 (plain_sb A a) (plain_sb A b) (plain_sb A c) (ready_sb Ad d) (ready_sb Ad e) (ready_sb Ad f)
  | pm14 a b c d => exact .pm14 (plain_sb A a) (plain_sb A b) (ready_sb Ad c) (ready_sb Ad d)
  | pm13 a b c d => exact .pm13 (plain_sb A a) (plain_sb A b) (ready_sb Ad c) (ready_sb Ad d)
  | pm12 a b => exact .pm12 (plain_sb A a) (ready_sb Ad b)
  | pm21 a b => exact .pm21 (plain_sb A a) (ready_sb Ad b)
  | @pm91 u y k wy hy hb =>
    have := Trace.pm91 (G := G') (kept_typed Ad hy (hw y wy)) (bodyAt_sb Ad hb)
    show Trace G' _ (F.disj (F.neg (applyF (sb σ) _)) (F.bind _ _ (applyF (under (sb σ)) _)))
    rw [applyF_under_sb A, sb_instantiate A]; show Trace G' _ (impliesF (instantiateF (σ y) _) _)
    rw [hw y wy]; exact this
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ ih => exact .fold (expands_sb A e) ih
  | foldLeft e _ ih => exact .foldLeft (expands_sb A e) ih
  | context e _ ih => exact .context (atStep_sb A e) ih
  | unfoldDef e r _ ih => exact .unfoldDef (atStep_sb A e) (ready_sb Ad r) ih
  | @generalize u y k hy ho hr _ ih =>
    obtain ⟨hσ, hc⟩ := hg y u hr
    have := Trace.generalize (kept_typed Ad hy hσ) (occurs_sb A hσ ho) ih
    show Trace G' _ (F.bind _ _ (applyF (under (sb σ)) (abstractF _ _)))
    rw [applyF_under_sb A, sb_abstract A y u hσ hc]; exact this
  | @pm101 u y k wy hy hb =>
    have := Trace.pm101 (G := G') (kept_typed Ad hy (hw y wy)) (bodyAt_sb Ad hb)
    show Trace G' _ (F.disj (F.neg (F.bind _ _ (applyF (under (sb σ)) _))) (applyF (sb σ) _))
    rw [applyF_under_sb A, sb_instantiate A]; show Trace G' _ (impliesF _ (instantiateF (σ y) _))
    rw [hw y wy]; exact this

/-- A derivation with no witness step and no generalization step: every
    admissible substitution carries it to a derivation. -/
theorem subst_propositional {G G' : Ctx} {σ : Nat → T} (Ad : Admissible G G' σ)
    {m : Method} {u : F} (d : TraceW (fun _ _ => False) (fun _ => False) G m u) :
    Trace G' m (applyF (sb σ) u) :=
  TraceW.subst Ad (fun _ h => h.elim) (fun _ _ h => h.elim) d

/-! ## Controls -/

namespace Examples

/-- p, a proposition name (1). -/
def ctxP : Ctx | 1 => some .prop | _ => none
/-- x (0), an individual, and f (2), a predicate. -/
def ctxFX : Ctx | 0 => some .ind | 2 => some (.arr .ind .prop) | _ => none

/-- Put f x for p. -/
def σ1 : Nat → T | 1 => app (free 2) (free 0) | n => free n

theorem adm1 : Admissible ctxP ctxFX σ1 where
  elem y := by
    match y with
    | 1 => exact ⟨trivial, trivial⟩
    | 0 => trivial
    | n+2 => trivial
  typed y k e := by
    match y, e with
    | 1, e => cases e; exact .ap (.var rfl) (.var rfl)

/-- ∗2·1 at p, then f x for p: ∼f x ∨ f x. No witness or generalization step. -/
theorem lem_p : TraceW (fun _ _ => False) (fun _ => False) ctxP .original (disj (.neg (.atom (free 1))) (.atom (free 1))) :=
  .pm21 trivial ⟨.var rfl, trivial⟩

theorem lem_fx : Trace ctxFX .original (disj (.neg (.atom (app (free 2) (free 0)))) (.atom (app (free 2) (free 0)))) :=
  subst_propositional adm1 lem_p

/-- x (0), f (2). -/
def ctxF : Ctx | 0 => some .ind | 2 => some (.arr .ind .prop) | _ => none
/-- x (0), a binary relation R (5) and an individual c (6). -/
def ctxR : Ctx | 0 => some .ind | 5 => some (.arr .ind (.arr .ind .prop)) | 6 => some .ind | _ => none

/-- Put the elementary propositional function R(c, ·) for f. -/
def σ2 : Nat → T | 2 => app (free 5) (free 6) | n => free n

theorem adm2 : Admissible ctxF ctxR σ2 where
  elem y := by
    match y with
    | 2 => exact ⟨trivial, trivial⟩
    | 0 => trivial
    | 1 => trivial
    | n+3 => trivial
  typed y k e := by
    match y, e with
    | 0, e => cases e; exact .var rfl
    | 2, e => cases e; exact .ap (.var rfl) (.var rfl)

abbrev fx : F := .atom (app (free 2) (free 0))

/-- (x). ∼f x ∨ f x, recorded: one generalization, over x. -/
theorem all_lem_f : TraceW (fun y _ => y = 0) (fun _ => False) ctxF .original
    (generalizeF 0 .ind (disj (.neg fx) fx)) :=
  .generalize rfl (Or.inr (Or.inr rfl)) rfl (.pm21 ⟨trivial, trivial⟩ ⟨.ap (.var rfl) (.var rfl), ⟨trivial, trivial⟩⟩)

/-- So (x). ∼R(c, x) ∨ R(c, x), by substitution through a generalization. -/
theorem all_lem_R : Trace ctxR .original
    (.bind univ .ind (disj (.neg (.atom (app (app (free 5) (free 6)) (bound 0))))
      (.atom (app (app (free 5) (free 6)) (bound 0))))) :=
  TraceW.subst adm2 (fun _ h => h.elim) (fun y u (h : y = 0) => by
      subst h
      refine ⟨rfl, fun z hz hz0 hfv => ?_⟩
      match z, hz0, hfv with
      | 2, _, hfv => exact (hfv.elim (fun h => by cases h) (fun h => by cases h))
      | 1, _, hfv => cases hfv
      | n+3, _, hfv => cases hfv) all_lem_f

/-- **Capture.** Putting R(x, ·) for f, with x the generalized name, does not
    commute with abstracting x: the side condition cannot be dropped. -/
def σ3 : Nat → T | 2 => app (free 5) (free 0) | n => free n

theorem capture_breaks :
    applyF (sb σ3) (abstractF 0 fx) ≠ abstractF 0 (applyF (sb σ3) fx) := by
  intro h; cases h

end Examples

end M2.SectionB.PredSubst

#print axioms M2.SectionB.PredSubst.act_under_sb
#print axioms M2.SectionB.PredSubst.sb_lift
#print axioms M2.SectionB.PredSubst.sb_applyF_occ
#print axioms M2.SectionB.PredSubst.sb_shift
#print axioms M2.SectionB.PredSubst.sb_insertOuter
#print axioms M2.SectionB.PredSubst.sb_instantiate
#print axioms M2.SectionB.PredSubst.sb_abstract
#print axioms M2.SectionB.PredSubst.plain_sb
#print axioms M2.SectionB.PredSubst.occurs_sb
#print axioms M2.SectionB.PredSubst.expands_sb
#print axioms M2.SectionB.PredSubst.atStep_sb
#print axioms M2.SectionB.PredSubst.has_sb
#print axioms M2.SectionB.PredSubst.typed_sb
#print axioms M2.SectionB.PredSubst.ready_sb
#print axioms M2.SectionB.PredSubst.bodyAt_sb
#print axioms M2.SectionB.PredSubst.fits911_sb
#print axioms M2.SectionB.PredSubst.sb_comp_act
#print axioms M2.SectionB.PredSubst.TraceW.erase
#print axioms M2.SectionB.PredSubst.TraceW.ofTrace
#print axioms M2.SectionB.PredSubst.trace_iff_traceW
#print axioms M2.SectionB.PredSubst.TraceW.subst
#print axioms M2.SectionB.PredSubst.subst_propositional
#print axioms M2.SectionB.PredSubst.Examples.lem_fx
#print axioms M2.SectionB.PredSubst.Examples.all_lem_R
#print axioms M2.SectionB.PredSubst.Examples.capture_breaks
