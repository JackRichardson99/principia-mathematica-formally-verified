import Research.M2.Binding

/- Volume I, Section B. A simple-type reconstruction, not a ramified calculus. -/
namespace M2.SectionB
open T

inductive Q where
  | univ | exist

inductive F where
  | atom (p : T)
  | neg (p : F)
  | disj (p r : F)
  | bind (q : Q) (a : Ty) (p : F)

-- A simultaneous action on names and indices. Crossing a binder fixes
-- index zero and weakens the images of every older reference.
structure Action where
  name : Nat → T
  idx : Nat → T

def under (s : Action) : Action where
  name y := liftT (s.name y)
  idx
    | 0 => bound 0
    | i+1 => liftT (s.idx i)

def act (s : Action) : T → T
  | free y => s.name y
  | bound i => s.idx i
  | app f t => app (act s f) (act s t)
  | all a t => all a (act (under s) t)

def applyF (s : Action) : F → F
  | .atom t => .atom (act s t)
  | .neg p => .neg (applyF s p)
  | .disj p r => .disj (applyF s p) (applyF s r)
  | .bind q a p => .bind q a (applyF (under s) p)

def closeA (x : Nat) : Action where
  name y := if y = x then bound 0 else free y
  idx i := bound (i+1)

def openA (v : T) : Action where
  name := free
  idx
    | 0 => v
    | i+1 => bound i

abbrev abstractF (x : Nat) := applyF (closeA x)
abbrev instantiateF (v : T) := applyF (openA v)

theorem commute (s d : Action) (r k : Nat → Nat)
    (hn : ∀ y, d.name y = ren k (s.name y))
    (hi : ∀ i, d.idx (r i) = ren k (s.idx i)) (t : T) :
    act d (ren r t) = ren k (act s t) := by
  induction t generalizing s d r k with
  | free y => exact hn y
  | bound i => exact hi i
  | app f a ih jh => exact congrArg₂ app (ih s d r k hn hi) (jh s d r k hn hi)
  | all a t ih =>
    apply congrArg (all a)
    apply ih (under s) (under d) (up r) (up k)
    · intro y
      exact (congrArg liftT (hn y)).trans
        (square _ Nat.succ k (up k) Nat.succ (fun _ => rfl))
    · intro i
      cases i with
      | zero => rfl
      | succ n =>
        exact (congrArg liftT (hi n)).trans
          (square _ Nat.succ k (up k) Nat.succ (fun _ => rfl))

theorem weaken_act (s : Action) (t : T) :
    act (under s) (liftT t) = liftT (act s t) :=
  commute s (under s) Nat.succ Nat.succ (fun _ => rfl) (fun _ => rfl) t

structure Inverse (s d : Action) : Prop where
  names : ∀ y, act d (s.name y) = free y
  indices : ∀ i, act d (s.idx i) = bound i

variable {s d : Action} {G B D : Ctx} {a b : Ty} {x n m : Nat} {t v : T} {p r : F}

theorem inverse_under (h : Inverse s d) : Inverse (under s) (under d) where
  names y := (weaken_act d (s.name y)).trans (congrArg liftT (h.names y))
  indices i := by
    cases i with
    | zero => rfl
    | succ j => exact (weaken_act d (s.idx j)).trans (congrArg liftT (h.indices j))

theorem inverse_term (h : Inverse s d) (u : T) : act d (act s u) = u := by
  induction u generalizing s d with
  | free y => exact h.names y
  | bound i => exact h.indices i
  | app f a ih jh => exact congrArg₂ app (ih h) (jh h)
  | all k u ih => exact congrArg (all k) (ih (inverse_under h))

theorem inverse_formula (h : Inverse s d) (u : F) :
    applyF d (applyF s u) = u := by
  induction u generalizing s d with
  | atom w => exact congrArg F.atom (inverse_term h w)
  | neg _ ih => exact congrArg F.neg (ih h)
  | disj l r ih jh => rw [applyF, applyF, ih h, jh h]
  | bind q k _ ih => exact congrArg (F.bind q k) (ih (inverse_under h))

theorem open_close (y : Nat) (u : F) :
    instantiateF (free y) (abstractF y u) = u := by
  apply inverse_formula
  constructor
  · intro z
    change act (openA (free y)) (if z = y then bound 0 else free z) = free z
    split
    · subst z; rfl
    · rfl
  · intro i; rfl

def Typed (G B : Ctx) : F → Prop
  | .atom t => Has G B t .prop
  | .neg p => Typed G B p
  | .disj p r => Typed G B p ∧ Typed G B r
  | .bind _ a p => Typed G (push a B) p

def Scope (n : Nat) : F → Prop
  | .atom t => Scoped n t
  | .neg p => Scope n p
  | .disj p r => Scope n p ∧ Scope n r
  | .bind _ _ p => Scope (n+1) p

def Occurs (x : Nat) : F → Prop
  | .atom t => FV x t
  | .neg p => Occurs x p
  | .disj p r => Occurs x p ∨ Occurs x r
  | .bind _ _ p => Occurs x p

structure Maps (s : Action) (G B D : Ctx) : Prop where
  names : ∀ y k, G y = some k → Has G D (s.name y) k
  indices : ∀ i k, B i = some k → Has G D (s.idx i) k

theorem maps_under (h : Maps s G B D) (k : Ty) :
    Maps (under s) G (push k B) (push k D) where
  names y c e := ren_ty (h.names y c e) Nat.succ _ (fun _ => rfl)
  indices i c e := by
    cases i with
    | zero => exact .idx e
    | succ j => exact ren_ty (h.indices j c e) Nat.succ _ (fun _ => rfl)

theorem act_ty (h : Maps s G B D) (ht : Has G B t a) :
    Has G D (act s t) a := by
  induction ht generalizing s D with
  | var e => exact h.names _ _ e
  | idx e => exact h.indices _ _ e
  | ap _ _ ih jh => exact .ap (ih h) (jh h)
  | quant _ ih => exact .quant (ih (maps_under h _))

theorem apply_ty (h : Maps s G B D) (ht : Typed G B p) :
    Typed G D (applyF s p) := by
  induction p generalizing s B D with
  | atom => exact act_ty h ht
  | neg _ ih => exact ih h ht
  | disj _ _ ih jh => exact ⟨ih h ht.1, jh h ht.2⟩
  | bind _ k _ ih => exact ih (maps_under h k) ht

theorem close_ty (hx : G x = some a) (ht : Typed G B p) :
    Typed G (push a B) (abstractF x p) := by
  apply apply_ty _ ht
  constructor
  · intro y k e
    change Has G (push a B) (if y = x then bound 0 else free y) k
    split
    · subst y; exact .idx (hx.symm.trans e)
    · exact .var e
  · intro i k e; exact .idx e

theorem open_ty (hv : Has G B v a) (ht : Typed G (push a B) p) :
    Typed G B (instantiateF v p) := by
  apply apply_ty _ ht
  constructor
  · intro y k e; exact .var e
  · intro i k e
    cases i with
    | zero =>
      have eq : a = k := Option.some.inj e
      subst k; exact hv
    | succ j => exact .idx e

structure Fits (s : Action) (n m : Nat) : Prop where
  names : ∀ y, Scoped m (s.name y)
  indices : ∀ i, i < n → Scoped m (s.idx i)

theorem weak_scope (h : Scoped m t) : Scoped (m+1) (liftT t) :=
  ren_scope m (m+1) Nat.succ t (fun _ hi => Nat.succ_lt_succ hi) h

theorem fits_under (h : Fits s n m) : Fits (under s) (n+1) (m+1) where
  names y := weak_scope (h.names y)
  indices i e := by
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact weak_scope (h.indices j (Nat.lt_of_succ_lt_succ e))

theorem act_scope (h : Fits s n m) (ht : Scoped n t) : Scoped m (act s t) := by
  induction t generalizing s n m with
  | free y => exact h.names y
  | bound i => exact h.indices i ht
  | app _ _ ih jh => exact ⟨ih h ht.1, jh h ht.2⟩
  | all _ _ ih => exact ih (fits_under h) ht

theorem apply_scope (h : Fits s n m) (ht : Scope n p) :
    Scope m (applyF s p) := by
  induction p generalizing s n m with
  | atom => exact act_scope h ht
  | neg _ ih => exact ih h ht
  | disj _ _ ih jh => exact ⟨ih h ht.1, jh h ht.2⟩
  | bind _ _ _ ih => exact ih (fits_under h) ht

theorem close_scope (y : Nat) (ht : Scope n p) : Scope (n+1) (abstractF y p) := by
  apply apply_scope _ ht
  constructor
  · intro z
    change Scoped (n+1) (if z = y then bound 0 else free z)
    split
    · exact Nat.zero_lt_succ _
    · exact True.intro
  · intro i e; exact Nat.succ_lt_succ e

theorem open_scope (hv : Scoped n v) (ht : Scope (n+1) p) :
    Scope n (instantiateF v p) := by
  apply apply_scope _ ht
  constructor
  · intro y; exact True.intro
  · intro i e
    cases i with
    | zero => exact hv
    | succ j => exact Nat.lt_of_succ_lt_succ e

open F Q

def weak : Action := ⟨free, fun i => bound (i+1)⟩
abbrev shift := applyF weak
abbrev insertOuter := applyF (under weak)

-- Restrict the separate p in 03–06 to the elementary case. In particular
-- a mixed pair must use 07 or 08, even if its existential occurs first.
def PlainTerm : T → Prop
  | free _ | bound _ => True
  | app f t => PlainTerm f ∧ PlainTerm t
  | all _ _ => False

def Plain : F → Prop
  | .atom t => PlainTerm t
  | .neg p => Plain p
  | .disj p r => Plain p ∧ Plain r
  | .bind _ _ _ => False

-- Left side retains printed grouping. Right side records one definitional step.
-- In 07/08 insert the universal outside the existing existential, preserving #0.
inductive Expands : F → F → Prop where
  | d01 {a : Ty} {p : F} : Expands (F.neg (F.bind univ a p)) (F.bind exist a (F.neg p))
  | d02 {a : Ty} {p : F} : Expands (F.neg (F.bind exist a p)) (F.bind univ a (F.neg p))
  | d03 {a : Ty} {p r : F} : Plain r → Expands (disj (F.bind univ a p) r) (F.bind univ a (disj p (shift r)))
  | d04 {a : Ty} {p r : F} : Plain r → Expands (disj r (F.bind univ a p)) (F.bind univ a (disj (shift r) p))
  | d05 {a : Ty} {p r : F} : Plain r → Expands (disj (F.bind exist a p) r) (F.bind exist a (disj p (shift r)))
  | d06 {a : Ty} {p r : F} : Plain r → Expands (disj r (F.bind exist a p)) (F.bind exist a (disj (shift r) p))
  | d07 {a b : Ty} {p r : F} : Expands (disj (F.bind univ a p) (F.bind exist b r))
      (F.bind univ a (F.bind exist b (disj (shift p) (insertOuter r))))
  | d08 {a b : Ty} {p r : F} : Expands (disj (F.bind exist b r) (F.bind univ a p))
      (F.bind univ a (F.bind exist b (disj (insertOuter r) (shift p))))

theorem weak_maps (G B : Ctx) (k : Ty) : Maps weak G B (push k B) where
  names _ _ h := .var h
  indices _ _ h := .idx h

theorem weak_fits (n : Nat) : Fits weak n (n+1) where
  names _ := True.intro
  indices _ h := Nat.succ_lt_succ h

theorem expand_ty (e : Expands p r) (h : Typed G B p) : Typed G B r := by
  cases e with
  | d01 | d02 => exact h
  | d03 | d05 => exact ⟨h.1, apply_ty (weak_maps _ _ _) h.2⟩
  | d04 | d06 => exact ⟨apply_ty (weak_maps _ _ _) h.1, h.2⟩
  | d07 => exact ⟨apply_ty (weak_maps _ _ _) h.1,
                   apply_ty (maps_under (weak_maps _ _ _) _) h.2⟩
  | d08 => exact ⟨apply_ty (maps_under (weak_maps _ _ _) _) h.1,
                   apply_ty (weak_maps _ _ _) h.2⟩

theorem expand_scope (e : Expands p r) (h : Scope n p) : Scope n r := by
  cases e with
  | d01 | d02 => exact h
  | d03 | d05 => exact ⟨h.1, apply_scope (weak_fits n) h.2⟩
  | d04 | d06 => exact ⟨apply_scope (weak_fits n) h.1, h.2⟩
  | d07 => exact ⟨apply_scope (weak_fits (n+1)) h.1,
                   apply_scope (fits_under (weak_fits n)) h.2⟩
  | d08 => exact ⟨apply_scope (fits_under (weak_fits n)) h.1,
                   apply_scope (weak_fits (n+1)) h.2⟩

-- Characterize the names that survive an action.
structure Tracks (s : Action) (y : Nat) (C : Prop) : Prop where
  names : ∀ z, FV y (s.name z) ↔ z = y ∧ C
  indices : ∀ i, ¬ FV y (s.idx i)

variable {C : Prop}

theorem tracks_under (h : Tracks s x C) : Tracks (under s) x C where
  names z := (fv_ren x Nat.succ _).trans (h.names z)
  indices i := by
    cases i with
    | zero => exact fun e => e
    | succ j => exact fun e => h.indices j ((fv_ren x Nat.succ _).mp e)

theorem distribute {A B C : Prop} :
    ((A ∧ C) ∨ (B ∧ C)) ↔ ((A ∨ B) ∧ C) := by
  constructor
  · rintro (⟨p,q⟩ | ⟨p,q⟩)
    · exact ⟨.inl p,q⟩
    · exact ⟨.inr p,q⟩
  · rintro ⟨p | p,q⟩
    · exact .inl ⟨p,q⟩
    · exact .inr ⟨p,q⟩

theorem track_term (h : Tracks s x C) (u : T) :
    FV x (act s u) ↔ FV x u ∧ C := by
  induction u generalizing s with
  | free y => exact h.names y
  | bound i => exact ⟨fun e => False.elim (h.indices i e), fun e => False.elim e.1⟩
  | app _ _ ih jh => exact (or_congr (ih h) (jh h)).trans distribute
  | all _ _ ih => exact ih (tracks_under h)

theorem track_formula (h : Tracks s x C) (u : F) :
    Occurs x (applyF s u) ↔ Occurs x u ∧ C := by
  induction u generalizing s with
  | atom w => exact track_term h w
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact (or_congr (ih h) (jh h)).trans distribute
  | bind _ _ _ ih => exact ih (tracks_under h)

theorem close_names (y z : Nat) (u : F) :
    Occurs y (abstractF z u) ↔ Occurs y u ∧ y ≠ z := by
  apply track_formula
  constructor
  · intro i
    change FV y (if i = z then bound 0 else free i) ↔ i = y ∧ y ≠ z
    split
    · next e => exact ⟨fun f => False.elim f, fun h => False.elim (h.2 (h.1.symm.trans e))⟩
    · next e => exact ⟨fun f => ⟨f, fun k => e ((show i = y from f).trans k)⟩, fun h => h.1⟩
  · intro i h; exact h

theorem weak_tracks (y : Nat) : Tracks weak y True where
  names _ := ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩
  indices _ h := h

theorem kept (h : Tracks s x True) (u : F) : Occurs x (applyF s u) ↔ Occurs x u :=
  (track_formula h u).trans ⟨fun k => k.1, fun k => ⟨k, True.intro⟩⟩

theorem expand_names (e : Expands p r) (y : Nat) : Occurs y r ↔ Occurs y p := by
  cases e with
  | d01 | d02 => exact Iff.rfl
  | d03 | d05 => exact or_congr Iff.rfl (kept (weak_tracks y) _)
  | d04 | d06 => exact or_congr (kept (weak_tracks y) _) Iff.rfl
  | d07 => exact or_congr (kept (weak_tracks y) _) (kept (tracks_under (weak_tracks y)) _)
  | d08 => exact or_congr (kept (tracks_under (weak_tracks y)) _) (kept (weak_tracks y) _)

-- Assertion is a judgement, not another proposition in F.
abbrev emptyB : Ctx := fun _ => none
abbrev Hyp := F → Prop
def Ready (G : Ctx) (p : F) := Typed G emptyB p ∧ Scope 0 p
def Independent (H : Hyp) (x : Nat) := ∀ u, H u → ¬ Occurs x u
abbrev generalizeF (x : Nat) (a : Ty) (p : F) :=
  F.bind univ a (abstractF x p)

-- Minimal test calculus. Left addition supplies a uniform example.
-- The expansion relation is kept separate from these inference rules.
inductive Assert (G : Ctx) (H : Hyp) : F → Prop where
  | hyp {u : F} : H u → Ready G u → Assert G H u
  | add {u w : F} : Ready G u → Assert G H w → Assert G H (.disj u w)
  | pm913 {y : Nat} {k : Ty} {u : F} : G y = some k → Occurs y u → Independent H y →
      Assert G H u → Assert G H (generalizeF y k u)

variable {H : Hyp}

theorem assertion_ready (h : Assert G H p) : Ready G p := by
  induction h with
  | hyp _ e => exact e
  | add e _ ih => exact ⟨⟨e.1, ih.1⟩, ⟨e.2, ih.2⟩⟩
  | pm913 e _ _ _ ih => exact ⟨close_ty e ih.1, close_scope _ ih.2⟩

theorem pm913_uniform (hx : G x = some a) (hp : Ready G p) (hocc : Occurs x p)
    (hi : Independent H x) (hr : Assert G H r) :
    Assert G H (generalizeF x a (.disj p r)) :=
  .pm913 hx (.inl hocc) hi (.add hp hr)

theorem pm913_blocked (hp : H p) (ho : Occurs x p) : ¬ Independent H x :=
  fun h => h p hp ho

theorem typing_insufficient (hx : G x = some Ty.prop) :
    Ready G (.atom (free x)) ∧ ¬ Assert G (fun _ => False) (.atom (free x)) := by
  refine ⟨⟨Has.var hx, True.intro⟩, ?_⟩
  intro h
  cases h with
  | hyp e _ => exact e

-- Even a typed open assumption cannot license its own universal closure.
theorem instance_only (hx : G x = some Ty.prop) :
    Assert G (fun u => u = .atom (free x)) (.atom (free x)) ∧
    ¬ Assert G (fun u => u = .atom (free x)) (generalizeF x Ty.prop (.atom (free x))) := by
  have ha : Ready G (.atom (free x)) := ⟨Has.var hx, True.intro⟩
  have noGen : ∀ u, Assert G (fun w => w = .atom (free x)) u → Occurs x u := by
    intro u hu
    induction hu with
    | hyp e _ => change Occurs x _; cases e; exact rfl
    | add _ _ ih => exact .inr ih
    | @pm913 y k w _ _ hi _ ih =>
      have ne : x ≠ y := by
        intro e
        subst y
        exact hi (.atom (free x)) rfl rfl
      exact (close_names x y w).mpr ⟨ih, ne⟩
  refine ⟨.hyp rfl ha, ?_⟩
  intro h
  exact ((close_names x x (.atom (free x))).mp (noGen (generalizeF x Ty.prop (.atom (free x))) h)).2 rfl

-- Executable-by-reduction regressions: #0 is local, #1 is ambient.
example : abstractF 7 (.bind exist .ind (.atom (app (app (free 7) (bound 0)) (bound 1)))) =
    .bind exist .ind (.atom (app (app (bound 1) (bound 0)) (bound 2))) := rfl

example : Expands
    (.disj (.bind exist .ind (.atom (app (bound 1) (bound 0))))
           (.bind univ .ind (.atom (app (free 4) (bound 0)))))
    (.bind univ .ind (.bind exist .ind
      (.disj (.atom (app (bound 2) (bound 0))) (.atom (app (free 4) (bound 1)))))) :=
  .d08

example : Expands
    (.disj (.bind univ .ind (.atom (app (free 4) (bound 0))))
           (.bind exist .ind (.atom (app (bound 1) (bound 0)))))
    (.bind univ .ind (.bind exist .ind
      (.disj (.atom (app (free 4) (bound 1))) (.atom (app (bound 2) (bound 0)))))) :=
  .d07

theorem expansion_unique {u : F} (e : Expands p r) (f : Expands p u) : r = u := by
  cases e <;> cases f <;> first | rfl | (simp only [Plain] at *)

-- From an independent assumption q obtain ∀x. x ∨ q for x of simple type prop.
theorem independent_example (hx : G x = some Ty.prop) {y : Nat}
    (hy : G y = some Ty.prop) (hne : y ≠ x) :
    Assert G (fun u => u = .atom (free y))
      (generalizeF x Ty.prop (.disj (.atom (free x)) (.atom (free y)))) := by
  refine pm913_uniform (p := .atom (free x)) (r := .atom (free y)) hx ⟨Has.var hx, True.intro⟩ rfl ?_ ?_
  · intro u hu
    change u = F.atom (free y) at hu
    subst u
    exact hne
  · exact .hyp rfl ⟨Has.var hy, True.intro⟩

example : Expands (.disj (.bind univ .ind (.atom (app (free 4) (bound 0))))
    (.atom (app (free 5) (free 7))))
    (.bind univ .ind (.disj (.atom (app (free 4) (bound 0)))
      (.atom (app (free 5) (free 7))))) :=
  .d03 ⟨True.intro, True.intro⟩

-- Resolve a spelling shadowed by an inner binder before closing the outer name.
example : abstractF 7 (.atom (resolve (env [9])
    (.ap (.var 7) (.quant 7 .ind (.ap (.var 7) (.var 9)))))) =
    .atom (app (bound 0) (all .ind (app (bound 0) (bound 2)))) := rfl

/-- Preserve all old free assignments. The index stack and the hypothesis
    predicate are separate parameters, held fixed throughout transport. -/
def Extends (G D : Ctx) := ∀ y k, G y = some k → D y = some k

theorem extend_term (ext : Extends G D) (ht : Has G B t a) : Has D B t a := by
  induction ht with
  | var hx => exact .var (ext _ _ hx)
  | idx hi => exact .idx hi
  | ap _ _ f u => exact .ap f u
  | quant _ ih => exact .quant ih

theorem extend_typed (ext : Extends G D) (ht : Typed G B p) : Typed D B p := by
  induction p generalizing B with
  | atom => exact extend_term ext ht
  | neg _ ih => exact ih ht
  | disj _ _ ih jh => exact ⟨ih ht.1, jh ht.2⟩
  | bind _ _ _ ih => exact ih ht

theorem extend_assert (ext : Extends G D) (h : Assert G H p) : Assert D H p := by
  induction h with
  | hyp hu ready => exact .hyp hu ⟨extend_typed ext ready.1, ready.2⟩
  | add ready _ ih => exact .add ⟨extend_typed ext ready.1, ready.2⟩ ih
  | pm913 hy occ indep _ ih => exact .pm913 (ext _ _ hy) occ indep ih

/-- Reordering the signature preserves assertions, including generalization.
    Adding hypotheses would require checking independence again. -/
theorem perm_assert {ds es : Lexical} (order : ds.Perm es)
    (ok : readFree ds = some G) (h : Assert G H p) :
    ∃ d, readFree es = some d ∧ Assert d H p := by
  cases hd : readFree es with
  | none =>
    have bad := (perm_reject order).mpr hd
    rw [ok] at bad
    cases bad
  | some d =>
    refine ⟨d, rfl, extend_assert ?_ h⟩
    intro y k hy
    exact (perm_lookup order ok hd [] y k).mp hy

/-- Uniqueness is relative to one fixed simple signature and index stack. -/
theorem simple_unique (h : Has G B t a) (other : Has G B t b) : a = b := by
  induction h generalizing b with
  | var hx =>
    cases other with
    | var hy => exact Option.some.inj (hx.symm.trans hy)
  | idx hx =>
    cases other with
    | idx hy => exact Option.some.inj (hx.symm.trans hy)
  | ap _ _ ih _ =>
    cases other with
    | ap hf _ => exact (Ty.arr.inj (ih hf)).2
  | quant _ _ =>
    cases other
    rfl

/-- Simple-type probe for ∗9·14 and the note on ∗10·121. Significance
    here means Ready. The function term stays fixed, even if partially applied. -/
theorem pm914_fixed {f : T} (hf : Has G emptyB f (.arr a .prop))
    (sf : Scoped 0 f) (hv : Has G emptyB v b) (sv : Scoped 0 v) :
    Ready G (.atom (app f v)) ↔ a = b := by
  constructor
  · intro ready
    have ht : Has G emptyB (app f v) .prop := ready.1
    cases ht with
    | ap fn arg => exact (Ty.arr.inj (simple_unique hf fn)).1.trans (simple_unique arg hv)
  · intro e
    cases e
    exact ⟨Has.ap hf hv, sf, sv⟩

theorem pm914_two {f : T} (ht : Has G emptyB t a) (hv : Has G emptyB v b)
    (left : Ready G (.atom (app f t))) (right : Ready G (.atom (app f v))) : a = b := by
  have hl : Has G emptyB (app f t) .prop := left.1
  have hr : Has G emptyB (app f v) .prop := right.1
  cases hl with
  | ap fn arg =>
    cases hr with
    | ap gn arg' =>
      exact (simple_unique ht arg).trans
        ((Ty.arr.inj (simple_unique fn gn)).1.trans (simple_unique arg' hv))

/-- A hypothesis asserting P(x) need not assert P(y) in this calculus.
    Both instances are significant. Keep the hypothesis fixed. -/
theorem pm914_hyp {y z : Nat} (hf : G z = some (.arr a .prop))
    (hx : G x = some a) (hy : G y = some a) (ne : y ≠ x) :
    let px := F.atom (app (free z) (free x))
    let py := F.atom (app (free z) (free y))
    Assert G (fun w => w = px) px ∧ Ready G py ∧ ¬ Assert G (fun w => w = px) py := by
  intro px py
  have rx : Ready G px := (pm914_fixed (Has.var hf) True.intro (Has.var hx) True.intro).mpr rfl
  have ry : Ready G py := (pm914_fixed (Has.var hf) True.intro (Has.var hy) True.intro).mpr rfl
  refine ⟨.hyp rfl rx, ry, ?_⟩
  intro bad
  change Assert G (fun w => w = px) (F.atom (app (free z) (free y))) at bad
  cases bad with
  | hyp e _ =>
    change F.atom (app (free z) (free y)) = F.atom (app (free z) (free x)) at e
    cases e
    exact ne rfl

-- After R takes one individual, its remaining argument must be an
-- individual too. A propositional argument is already well typed on its own.
example (hr : G 0 = some (.arr .ind (.arr .ind .prop)))
    (hi : G 1 = some .ind) (hp : G 2 = some .prop) :
    Ready G (.atom (app (app (free 0) (free 1)) (free 1))) ∧
    ¬ Ready G (.atom (app (app (free 0) (free 1)) (free 2))) := by
  have hf : Has G emptyB (app (free 0) (free 1)) (.arr .ind .prop) :=
    Has.ap (Has.var hr) (Has.var hi)
  have sf : Scoped 0 (app (free 0) (free 1)) := ⟨True.intro, True.intro⟩
  refine ⟨(pm914_fixed hf sf (Has.var hi) True.intro).mpr rfl, ?_⟩
  intro h
  have impossible := (pm914_fixed hf sf (Has.var hp) True.intro).mp h
  cases impossible

/-- Two local signatures suffice when they agree inside one larger
    signature. No equality of context functions is needed. -/
theorem common_signature {E : Ctx} {f : T} (ge : Extends G E) (de : Extends D E)
    (ht : Has G emptyB t a) (hv : Has D emptyB v b)
    (left : Ready G (.atom (app f t))) (right : Ready D (.atom (app f v))) : a = b :=
  pm914_two (f := f) (extend_term ge ht) (extend_term de hv)
    ⟨extend_typed ge left.1, left.2⟩ ⟨extend_typed de right.1, right.2⟩

-- Incompatible readings of the same two symbols. This tests the
-- fixed-signature proviso, not ramified orders or reducibility.
def probeSig (k : Ty) : Ctx
  | 0 => some (.arr k .prop)
  | 1 => some k
  | _ => none

theorem same_symbols (a b : Ty) (diff : a ≠ b) :
    Ready (probeSig a) (.atom (app (free 0) (free 1))) ∧
    Ready (probeSig b) (.atom (app (free 0) (free 1))) ∧
    ¬ ∃ E, Extends (probeSig a) E ∧ Extends (probeSig b) E := by
  have ok (k : Ty) : Ready (probeSig k) (.atom (app (free 0) (free 1))) :=
    ⟨Has.ap (a := k) (Has.var rfl) (Has.var rfl), True.intro, True.intro⟩
  refine ⟨ok a, ok b, ?_⟩
  rintro ⟨E, ge, de⟩
  exact diff (common_signature (f := free 0) (t := free 1) (v := free 1)
    ge de (Has.var rfl) (Has.var rfl) (ok a) (ok b))

example := same_symbols (.arr .ind .prop) (.arr .prop .prop) (by intro e; cases e)

/-- A simple, syntactic probe for ∗9·15 / ∗10·122. The proposed slot is
    index zero. The free name witnessing an instance is supplied explicitly. -/
def BodyAt (G : Ctx) (a : Ty) (u : F) :=
  Typed G (push a emptyB) u ∧ Scope 1 u

theorem pm915_open (hu : BodyAt G a p) (hv : Has G emptyB v a)
    (sv : Scoped 0 v) : Ready G (instantiateF v p) :=
  ⟨open_ty hv hu.1, open_scope sv hu.2⟩

theorem pm915_instance (hx : G x = some a) :
    Ready G p ↔ ∃ u, BodyAt G a u ∧ ¬ Occurs x u ∧ instantiateF (free x) u = p := by
  constructor
  · intro hp
    refine ⟨abstractF x p, ⟨close_ty hx hp.1, close_scope x hp.2⟩, ?_, open_close x p⟩
    intro occurs
    exact ((close_names x x p).mp occurs).2 rfl
  · rintro ⟨u, hu, _, e⟩
    exact e ▸ pm915_open hu (Has.var hx) True.intro

/-- Freshness keeps a free occurrence already in the body from passing
    for an occurrence introduced by opening. Marking is an extra convention. -/
def MarkedAt (G : Ctx) (a : Ty) (x : Nat) (u : F) :=
  BodyAt G a u ∧ ¬ Occurs x u ∧ Occurs x (instantiateF (free x) u)

theorem pm915_marked (hx : G x = some a) :
    Ready G p ∧ Occurs x p ↔ ∃ u, MarkedAt G a x u ∧ instantiateF (free x) u = p := by
  constructor
  · rintro ⟨hp, occ⟩
    obtain ⟨u, hu, fresh, e⟩ := (pm915_instance hx).mp hp
    exact ⟨u, ⟨hu, fresh, e.symm ▸ occ⟩, e⟩
  · rintro ⟨u, ⟨hu, fresh, occ⟩, e⟩
    exact ⟨(pm915_instance hx).mpr ⟨u, hu, fresh, e⟩, e ▸ occ⟩

theorem pm915_constant {y : Nat} (hx : G x = some a) (hy : G y = some .prop)
    (ne : y ≠ x) :
    (∃ u, BodyAt G a u ∧ ¬ Occurs x u ∧ instantiateF (free x) u = .atom (free y)) ∧
    ¬ ∃ u, MarkedAt G a x u ∧ instantiateF (free x) u = .atom (free y) := by
  refine ⟨(pm915_instance hx).mp ⟨Has.var hy, True.intro⟩, ?_⟩
  intro marked
  exact ne ((pm915_marked hx).mpr marked).2

/-- The action pair only needs to invert names other than the witness. -/
structure Away (x : Nat) (s d : Action) : Prop where
  names : ∀ y, y ≠ x → act d (s.name y) = free y
  indices : ∀ i, act d (s.idx i) = bound i

theorem away_under (h : Away x s d) : Away x (under s) (under d) where
  names y ne := (weaken_act d (s.name y)).trans (congrArg liftT (h.names y ne))
  indices i := by
    cases i with
    | zero => rfl
    | succ j => exact (weaken_act d (s.idx j)).trans (congrArg liftT (h.indices j))

theorem away_term (h : Away x s d) (fresh : ¬ FV x t) : act d (act s t) = t := by
  induction t generalizing s d with
  | free y => exact h.names y fresh
  | bound i => exact h.indices i
  | app f u ih jh =>
    exact congrArg₂ app (ih h (fun o => fresh (.inl o))) (jh h (fun o => fresh (.inr o)))
  | all k _ ih => exact congrArg (all k) (ih (away_under h) fresh)

theorem away_formula (h : Away x s d) (fresh : ¬ Occurs x p) :
    applyF d (applyF s p) = p := by
  induction p generalizing s d with
  | atom t => exact congrArg F.atom (away_term h fresh)
  | neg _ ih => exact congrArg F.neg (ih h fresh)
  | disj _ _ ih jh =>
    rw [applyF, applyF, ih h (fun o => fresh (.inl o)), jh h (fun o => fresh (.inr o))]
  | bind q k _ ih => exact congrArg (F.bind q k) (ih (away_under h) fresh)

theorem close_open_fresh (fresh : ¬ Occurs x p) :
    abstractF x (instantiateF (free x) p) = p := by
  refine away_formula (x := x) ?_ fresh
  constructor
  · intro y ne
    change (if y = x then bound 0 else free y) = free y
    split
    · contradiction
    · rfl
  · intro i
    cases i with
    | zero =>
      change (if x = x then bound 0 else free x) = bound 0
      split
      · rfl
      · contradiction
    | succ j => rfl

/-- Uniqueness concerns syntax at a specified fresh name, not extensional
    uniqueness of a function from one value. -/
theorem fresh_body_unique (hp : ¬ Occurs x p) (hr : ¬ Occurs x r)
    (same : instantiateF (free x) p = instantiateF (free x) r) : p = r :=
  (close_open_fresh hp).symm.trans ((congrArg (abstractF x) same).trans (close_open_fresh hr))

/-- Both bodies are typed and scoped. The second already contains the
    witness free, so opening loses the difference between slot and name. -/
theorem opening_collision (hx : G x = some .prop) :
    let u := F.atom (bound 0)
    let w := F.atom (free x)
    BodyAt G .prop u ∧ BodyAt G .prop w ∧ u ≠ w ∧
      instantiateF (free x) u = instantiateF (free x) w := by
  intro u w
  refine ⟨⟨Has.idx rfl, Nat.zero_lt_succ 0⟩, ⟨Has.var hx, True.intro⟩, ?_, rfl⟩
  intro e
  change F.atom (bound 0) = F.atom (free x) at e
  cases e

/-- In this grammar no constant supplies an individual in the empty
    signature. A quantified term can still have propositional type. -/
theorem empty_term_type (ht : Has emptyB emptyB t a) : a = .prop := by
  have aux : ∀ {D : Ctx} {u : T} {k : Ty}, Has emptyB D u k → D = emptyB → k = .prop := by
    intro D u k h
    induction h with
    | var hx => cases hx
    | idx hi =>
      intro e
      rw [e] at hi
      cases hi
    | ap _ _ ih _ =>
      intro e
      have impossible := ih e
      cases impossible
    | quant _ _ => exact fun _ => rfl
  exact aux ht rfl

/-- A genuine slot under a predicate binder. In an empty signature
    the body exists but no closed individual term can fill it. -/
def testBody : F :=
  .bind univ (.arr .ind .prop) (.atom (app (bound 0) (bound 1)))

theorem body_no_argument :
    BodyAt emptyB .ind testBody ∧ ¬ ∃ v, Has emptyB emptyB v .ind := by
  constructor
  · exact ⟨Has.ap (a := .ind) (Has.idx rfl) (Has.idx rfl),
      Nat.zero_lt_succ 1, Nat.lt_succ_self 1⟩
  · rintro ⟨v, hv⟩
    have impossible := empty_term_type hv
    cases impossible

theorem body_with_argument (hx : G x = some .ind) :
    Ready G (instantiateF (free x) testBody) ∧
    instantiateF (free x) testBody =
      .bind univ (.arr .ind .prop) (.atom (app (bound 0) (free x))) := by
  have ext : Extends emptyB G := by
    intro y k h
    cases h
  have ready : BodyAt G .ind testBody :=
    ⟨extend_typed ext body_no_argument.1.1, body_no_argument.1.2⟩
  exact ⟨pm915_open ready (Has.var hx) True.intro, rfl⟩

/-- The right disjunct of ∗9·05 stays outside the witness substitution. -/
theorem open_shift (v : T) (u : F) : instantiateF v (shift u) = u := by
  apply inverse_formula
  exact ⟨fun _ => rfl, fun _ => rfl⟩

abbrev impliesF (u w : F) := F.disj (.neg u) w

inductive Method where
  | original | alternative

/-- One definition expanded in a specified formula context. -/
inductive AtStep : F → F → Prop where
  | root {u w} : Expands u w → AtStep u w
  -- ∗9·3 after (5) uses ∗9·03 with a universally quantified right
  -- operand. Keep this additional case separate from elementary Expands.
  | bothUniv {a b : Ty} {u w : F} :
      AtStep (disj (.bind univ a u) (.bind univ b w))
        (.bind univ a (disj u (shift (.bind univ b w))))
  -- ∗9·31 after (4) uses ∗9·05 with an existential on the right.
  | bothExist {a b : Ty} {u w : F} :
      AtStep (disj (.bind exist a u) (.bind exist b w))
        (.bind exist a (disj u (shift (.bind exist b w))))
  -- CL-052, experimental. ∗9·31 (3)→(4) prints (∗9·03·02): ∗9·03 with an
  -- existential separate operand. The narrowest case: a universal on the
  -- left, an existential on the right, kept whole and lifted under the binder.
  | univExist {a b : Ty} {u w : F} :
      AtStep (disj (.bind univ a u) (.bind exist b w))
        (.bind univ a (disj u (shift (.bind exist b w))))
  | negative {u w} : AtStep u w → AtStep (.neg u) (.neg w)
  | left {u w z} : AtStep u w → AtStep (disj u z) (disj w z)
  | right {u w z} : AtStep u w → AtStep (disj z u) (disj z w)
  | binder {u w q k} : AtStep u w → AtStep (.bind q k u) (.bind q k w)

theorem step_ready (e : AtStep p r) (ht : Typed G B p) (hs : Scope n p) :
    Typed G B r ∧ Scope n r := by
  induction e generalizing B n with
  | root d => exact ⟨expand_ty d ht, expand_scope d hs⟩
  | bothUniv =>
    exact ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩,
      hs.1, apply_scope (weak_fits _) hs.2⟩
  | bothExist =>
    exact ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩,
      hs.1, apply_scope (weak_fits _) hs.2⟩
  | univExist =>
    exact ⟨⟨ht.1, apply_ty (weak_maps _ _ _) ht.2⟩,
      hs.1, apply_scope (weak_fits _) hs.2⟩
  | negative _ ih => exact ih ht hs
  | left _ ih =>
    obtain ⟨t', s'⟩ := ih ht.1 hs.1
    exact ⟨⟨t', ht.2⟩, s', hs.2⟩
  | right _ ih =>
    obtain ⟨t', s'⟩ := ih ht.2 hs.2
    exact ⟨⟨ht.1, t'⟩, hs.1, s'⟩
  | binder _ ih => exact ih ht hs

/-- ∗9·11 (1910 p. 136). Both instances must come from the very
    body under the existential. Mere equality of types does not suffice. -/
structure Fits911 (G : Ctx) (i j : Nat) (k : Ty) (u l r : F) : Prop where
  leftTy : G i = some k
  rightTy : G j = some k
  elementary : Plain u
  body : BodyAt G k u
  leftEq : l = instantiateF (free i) u
  rightEq : r = instantiateF (free j) u

theorem fits911_ready {i j : Nat} {u l : F} (h : Fits911 G i j a u l r) :
    Ready G (impliesF (disj l r) (.bind exist a u)) := by
  have hl : Ready G l := h.leftEq.symm ▸ pm915_open h.body (Has.var h.leftTy) True.intro
  have hr : Ready G r := h.rightEq.symm ▸ pm915_open h.body (Has.var h.rightTy) True.intro
  exact ⟨⟨⟨hl.1, hr.1⟩, h.body.1⟩, ⟨hl.2, hr.2⟩, h.body.2⟩

/-- A small proof trace for pp. 136–140 and 144. Each method admits only
    the inputs needed for this comparison. No Lean axiom is introduced.
    The implication is object syntax, separate from Assert. -/
inductive Trace (G : Ctx) : Method → F → Prop where
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : Fits911 G i j k u l r →
      Trace G .original (impliesF (disj l r) (.bind exist k u))
  -- ∗1·3 (Add), elementary inputs only.
  -- First-edition ∗1·5, p. 101. The third operand stays on the right.
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      Trace G .original (impliesF (impliesF v w) (impliesF (disj u v) (disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      Trace G .original (impliesF (disj u (disj v w)) (disj v (disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      Trace G .original (impliesF (disj u v) (disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v →
      Trace G .original (impliesF v (disj u v))
  | pm12 {u : F} : Plain u → Ready G u → Trace G .original (impliesF (disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → Trace G .original (disj (.neg u) u)
  | pm91 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      Trace G .original (impliesF (instantiateF (free y) u) (.bind exist k u))
  | detach {u w : F} : Trace G .original u → Trace G .original (impliesF u w) →
      Trace G .original w
  | fold {u w : F} : Expands u w → Trace G .original w → Trace G .original u
  | foldLeft {u w z : F} : Expands u w → Trace G .original (disj w z) →
      Trace G .original (disj u z)
  | context {u w : F} : AtStep u w → Trace G .original w → Trace G .original u
  -- Expand a checked definition in an asserted formula. This direction
  -- requires readiness of the source, inherited by the target via step_ready.
  | unfoldDef {u w : F} : AtStep u w → Ready G u → Trace G .original u →
      Trace G .original w
  -- Trace has no open hypothesis constructor.
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u →
      Trace G .original u → Trace G .original (generalizeF y k u)
  | pm101 {u : F} {y : Nat} {k : Ty} : G y = some k → BodyAt G k u →
      Trace G .alternative (impliesF (.bind univ k u) (instantiateF (free y) u))

theorem pm92_matrix (v : T) (u : F) :
    instantiateF v (disj (.neg u) (shift (instantiateF v u))) =
      disj (.neg (instantiateF v u)) (instantiateF v u) :=
  congrArg (F.disj (.neg (instantiateF v u))) (open_shift v (instantiateF v u))

/-- ∗9·2, p. 138. Apply ∗9·1 to the entire disjunction. Only the left
    disjunct varies. Read ∗9·05 and then ∗9·01 backwards. -/
theorem pm92_derived (hx : G x = some a) (hp : BodyAt G a p)
    (plain : Plain (instantiateF (free x) p)) :
    Trace G .original (impliesF (.bind univ a p) (instantiateF (free x) p)) := by
  let z := instantiateF (free x) p
  let m := disj (.neg p) (shift z)
  have rz : Ready G z := pm915_open hp (Has.var hx) True.intro
  have rm : BodyAt G a m :=
    ⟨⟨hp.1, apply_ty (weak_maps G emptyB a) rz.1⟩,
      ⟨hp.2, apply_scope (weak_fits 0) rz.2⟩⟩
  have line1 := Trace.pm21 plain rz
  have line2 := Trace.pm91 hx rm
  change Trace G .original (impliesF (instantiateF (free x) (disj (.neg p) (shift z)))
    (.bind exist a m)) at line2
  rw [pm92_matrix (free x) p] at line2
  have line3 := Trace.detach line1 line2
  have line4 : Trace G .original (disj (.bind exist a (.neg p)) z) :=
    Trace.fold (.d05 plain) line3
  exact Trace.foldLeft .d01 line4

theorem pm101_primitive (hx : G x = some a) (hp : BodyAt G a p) :
    Trace G .alternative (impliesF (.bind univ a p) (instantiateF (free x) p)) := by
  fail_if_success exact Trace.pm91 hx hp
  exact Trace.pm101 hx hp

theorem pm92_ready (hx : G x = some a) (hp : BodyAt G a p) :
    Ready G (impliesF (.bind univ a p) (instantiateF (free x) p)) := by
  have rz := pm915_open hp (Has.var hx) True.intro
  exact ⟨⟨hp.1, rz.1⟩, ⟨hp.2, rz.2⟩⟩

/-- At a universal right disjunct the ∗9·08 tree starts with ∀, so
    no one-step expansion to the ∗9·05 tree is possible. -/
theorem pm92_no_fold (a b : Ty) (u w z : F) :
    ¬ Expands (disj (.bind exist a u) (.bind univ b w)) (.bind exist a z) := by
  intro bad
  have clash := expansion_unique bad Expands.d08
  cases clash

/-- The formula is still well formed and available via the alternative
    postulate. Only the particular ∗9·05 step in the trace is excluded. -/
theorem pm92_quantified (hx : G x = some .ind) :
    let z := instantiateF (free x) testBody
    let goal := impliesF (.bind univ .ind testBody) z
    Ready G goal ∧ Trace G .alternative goal ∧
    ¬ Expands (disj (.bind exist .ind (.neg testBody)) z)
      (.bind exist .ind (disj (.neg testBody) (shift z))) := by
  have ext : Extends emptyB G := by
    intro y k h
    cases h
  have hp : BodyAt G .ind testBody :=
    ⟨extend_typed ext body_no_argument.1.1, body_no_argument.1.2⟩
  intro z goal
  refine ⟨pm92_ready hx hp, pm101_primitive hx hp, ?_⟩
  exact pm92_no_fold .ind (.arr .ind .prop) (.neg testBody)
    (.atom (app (bound 0) (free x))) _

/-- Both binders have the same type. Shifting both sides passes typing
    and scope but wrongly binds both occurrences to the universal. -/
theorem d08_capture_control :
    let atom0 := F.atom (bound 0)
    let atom1 := F.atom (bound 1)
    let src := disj (.bind exist .prop atom0) (.bind univ .prop atom0)
    let nest := fun u => F.bind univ .prop (.bind exist .prop u)
    Expands src (nest (disj atom0 atom1)) ∧
    Ready emptyB (nest (disj atom1 atom1)) ∧
    ¬ Expands src (nest (disj atom1 atom1)) := by
  intro atom0 atom1 src nest
  have ok : Expands src (nest (disj atom0 atom1)) :=
    Expands.d08 (p := atom0) (r := atom0)
  refine ⟨ok, ⟨⟨Has.idx rfl, Has.idx rfl⟩, Nat.lt_succ_self 1, Nat.lt_succ_self 1⟩, ?_⟩
  intro bad
  have clash := expansion_unique ok bad
  change F.bind univ .prop (.bind exist .prop (disj (.atom (bound 0)) (.atom (bound 1)))) =
    F.bind univ .prop (.bind exist .prop (disj (.atom (bound 1)) (.atom (bound 1)))) at clash
  cases clash

/- Scope audit for ∗9·21 (4)–(7), 1910 p. 139. The two predicate
    symbols take individuals. The integers below are binder indices. -/
namespace Scope921

abbrev phi (uF : Nat) (i : Nat) := F.atom (app (free (uF.succ)) (bound i))
abbrev psi (uG : Nat) (i : Nat) := F.atom (app (free (uG.succ)) (bound i))
abbrev lhs (uF uG : Nat) := F.neg (impliesF ((phi uF) 0) ((psi uG) 0))
abbrev ex (u : F) := F.bind exist .ind u
abbrev every (u : F) := F.bind univ .ind u

-- Innermost first at (4): y, x, z. The antecedent mentions only x.
abbrev line4 (uF uG : Nat) := every (ex (ex (disj (shift (lhs uF uG)) (impliesF ((phi uF) 0) ((psi uG) 2)))))
abbrev line5 (uF uG : Nat) := every (ex (disj (lhs uF uG) (ex (impliesF ((phi uF) 0) ((psi uG) 2)))))
abbrev right6 (uF uG : Nat) := every (ex (impliesF ((phi uF) 0) ((psi uG) 1)))
abbrev line6 (uF uG : Nat) := disj (ex (lhs uF uG)) (right6 uF uG)
abbrev right7 (uF uG : Nat) := disj (ex (.neg ((phi uF) 0))) (every ((psi uG) 0))
abbrev line7 (uF uG : Nat) := disj (ex (lhs uF uG)) (right7 uF uG)

-- Expands checks a single redex. For (4)–(5) and (6)–(7) show
-- exactly the enclosing context in which the fold is made.
theorem fold06 (uF uG : Nat) :
    Expands (disj (lhs uF uG) (ex (impliesF ((phi uF) 0) ((psi uG) 2))))
      (ex (disj (.neg (impliesF ((phi uF) 1) ((psi uG) 1))) (impliesF ((phi uF) 0) ((psi uG) 2)))) :=
  .d06 (by exact ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩)

theorem outer08 (uF uG : Nat) : Expands (line6 uF uG) (line5 uF uG) :=
  Expands.d08 (p := ex (impliesF ((phi uF) 0) ((psi uG) 1))) (r := (lhs uF uG))

theorem inner08 (uF uG : Nat) : Expands (right7 uF uG) (right6 uF uG) :=
  Expands.d08 (p := (psi uG) 0) (r := .neg ((phi uF) 0))

theorem distinct_lines (uF uG : Nat) : (line6 uF uG) ≠ (line7 uF uG) := by
  intro h
  cases h

theorem ready4 (uF uG : Nat) (hf : G (uF.succ) = some (.arr .ind .prop)) (hg : G (uG.succ) = some (.arr .ind .prop)) :
    Ready G (line4 uF uG) := by
  exact ⟨⟨⟨Has.ap (Has.var hf) (Has.idx rfl), Has.ap (Has.var hg) (Has.idx rfl)⟩,
      Has.ap (Has.var hf) (Has.idx rfl), Has.ap (Has.var hg) (Has.idx rfl)⟩,
    ⟨⟨True.intro, (show 1 < 3 by decide)⟩, True.intro, (show 1 < 3 by decide)⟩,
    ⟨True.intro, (show 0 < 3 by decide)⟩, True.intro, (show 2 < 3 by decide)⟩

-- Positive predicate names may coincide. Reserve 0 for the individual. Each ∗9·1 application
-- opens a chosen slot at z. Other copies of z remain free.
abbrev fz (uF : Nat) := F.atom (app (free (uF.succ)) (free 0))
abbrev gz (uG : Nat) := F.atom (app (free (uG.succ)) (free 0))
abbrev atZ (uF uG : Nat) := impliesF (fz uF) (gz uG)
abbrev line1 (uF uG : Nat) := impliesF (atZ uF uG) (atZ uF uG)
abbrev slotY (uF uG : Nat) := impliesF (atZ uF uG) (impliesF ((phi uF) 0) (gz uG))
abbrev line2 (uF uG : Nat) := ex (slotY uF uG)
abbrev slotX (uF uG : Nat) := ex (impliesF (impliesF ((phi uF) 1) ((psi uG) 1)) (impliesF ((phi uF) 0) (gz uG)))
abbrev line3 (uF uG : Nat) := ex (slotX uF uG)

theorem selective (uF uG : Nat) :
    instantiateF (free 0) (slotY uF uG) = (line1 uF uG) ∧ instantiateF (free 0) (slotX uF uG) = (line2 uF uG) ∧
    generalizeF 0 .ind (line3 uF uG) = (line4 uF uG) ∧ abstractF 0 (line1 uF uG) ≠ (slotY uF uG) ∧
    abstractF 0 (line2 uF uG) ≠ (slotX uF uG) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    have occ : Occurs 0 (slotY uF uG) := .inl (.inl (.inr rfl))
    exact ((close_names 0 0 (line1 uF uG)).mp (h.symm ▸ occ)).2 rfl
  · intro h
    have occ : Occurs 0 (slotX uF uG) := .inr (.inr (.inr rfl))
    exact ((close_names 0 0 (line2 uF uG)).mp (h.symm ▸ occ)).2 rfl

theorem first_four (uF uG : Nat) (hf : G (uF.succ) = some (.arr .ind .prop)) (hg : G (uG.succ) = some (.arr .ind .prop))
    (hz : G 0 = some .ind) : Trace G .original (line4 uF uG) := by
  have body : BodyAt G .ind (ex (ex (disj (shift (lhs uF uG)) (impliesF ((phi uF) 0) ((psi uG) 2))))) :=
    (ready4 uF uG) hf hg
  have bx : BodyAt G .ind (slotX uF uG) := pm915_open body (Has.var hz) True.intro
  have bySlot : BodyAt G .ind (slotY uF uG) := pm915_open bx (Has.var hz) True.intro
  have start : Ready G (line1 uF uG) := pm915_open bySlot (Has.var hz) True.intro
  -- ∗2·08 is ∗2·1 after unfolding implication.
  have h1 : Trace G .original (line1 uF uG) :=
    Trace.pm21 (u := (atZ uF uG)) ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩
      ⟨start.1.2, start.2.2⟩
  have h2 : Trace G .original (line2 uF uG) := Trace.detach h1 (Trace.pm91 hz bySlot)
  have h3 : Trace G .original (line3 uF uG) := Trace.detach h2 (Trace.pm91 hz bx)
  have occ : Occurs 0 (line3 uF uG) := .inr (.inr (.inr rfl))
  exact Trace.generalize hz occ h3

abbrev target (uF uG : Nat) := impliesF (every (impliesF ((phi uF) 0) ((psi uG) 0)))
  (impliesF (every ((phi uF) 0)) (every ((psi uG) 0)))
abbrev interim (uF uG : Nat) := disj (ex (lhs uF uG)) (impliesF (every ((phi uF) 0)) (every ((psi uG) 0)))

theorem steps (uF uG : Nat) :
    AtStep (target uF uG) (interim uF uG) ∧ AtStep (interim uF uG) (line7 uF uG) ∧ AtStep (line7 uF uG) (line6 uF uG) ∧
    AtStep (line6 uF uG) (line5 uF uG) ∧ AtStep (line5 uF uG) (line4 uF uG) :=
  ⟨.left (.root .d01), .right (.left (.root .d01)), .right (.root (inner08 uF uG)),
   .root (outer08 uF uG), .binder (.binder (.root (fold06 uF uG)))⟩

theorem traced (uF uG : Nat) (hf : G (uF.succ) = some (.arr .ind .prop)) (hg : G (uG.succ) = some (.arr .ind .prop))
    (hz : G 0 = some .ind) : Trace G .original (target uF uG) := by
  obtain ⟨outer, inner, s7, s6, s5⟩ := (steps uF uG)
  have h5 := Trace.context s5 ((first_four uF uG) hf hg hz)
  have h6 := Trace.context s6 h5
  have h7 := Trace.context s7 h6
  exact Trace.context outer (Trace.context inner h7)

theorem all_ready (uF uG : Nat) (hf : G (uF.succ) = some (.arr .ind .prop)) (hg : G (uG.succ) = some (.arr .ind .prop)) :
    Ready G (target uF uG) ∧ Ready G (interim uF uG) ∧ Ready G (line7 uF uG) ∧ Ready G (line6 uF uG) ∧
    Ready G (line5 uF uG) ∧ Ready G (line4 uF uG) := by
  have t : Ready G (target uF uG) := by
    have f : Has G (push .ind emptyB) (app (free (uF.succ)) (bound 0)) .prop :=
      Has.ap (Has.var hf) (Has.idx rfl)
    have g : Has G (push .ind emptyB) (app (free (uG.succ)) (bound 0)) .prop :=
      Has.ap (Has.var hg) (Has.idx rfl)
    have sc : True ∧ 0 < 1 := ⟨True.intro, Nat.zero_lt_succ 0⟩
    exact ⟨⟨⟨f,g⟩, f,g⟩, ⟨sc,sc⟩, sc,sc⟩
  obtain ⟨outer, inner, s7, s6, s5⟩ := (steps uF uG)
  have i := step_ready outer t.1 t.2
  have r7 := step_ready inner i.1 i.2
  have r6 := step_ready s7 r7.1 r7.2
  have r5 := step_ready s6 r6.1 r6.2
  exact ⟨t, i, r7, r6, r5, step_ready s5 r5.1 r5.2⟩

end Scope921

namespace Scope922
open Scope921

-- At ∗9·22 the real name 0 plays the role of y. The first witness
-- replaces the final ψ argument, leaving φ(y) in the consequent.
abbrev fy (uF : Nat) := F.atom (app (free (uF.succ)) (free 0))
abbrev gy (uG : Nat) := F.atom (app (free (uG.succ)) (free 0))
abbrev atY (uF uG : Nat) := impliesF (fy uF) (gy uG)
abbrev bodyZ (uF uG : Nat) := impliesF (atY uF uG) (impliesF (fy uF) ((psi uG) 0))
abbrev bodyX (uF uG : Nat) := ex (impliesF (impliesF ((phi uF) 1) ((psi uG) 1)) (impliesF (fy uF) ((psi uG) 0)))
abbrev s4 (uF uG : Nat) := every (ex (ex (disj (shift (lhs uF uG)) (impliesF ((phi uF) 2) ((psi uG) 0)))))
abbrev s5 (uF uG : Nat) := every (ex (disj (lhs uF uG) (ex (impliesF ((phi uF) 2) ((psi uG) 0)))))
abbrev rhs6 (uF uG : Nat) := every (ex (impliesF ((phi uF) 1) ((psi uG) 0)))
abbrev s6 (uF uG : Nat) := disj (ex (lhs uF uG)) (rhs6 uF uG)
abbrev rhs7 (uF uG : Nat) := disj (every (.neg ((phi uF) 0))) (ex ((psi uG) 0))
abbrev s7 (uF uG : Nat) := disj (ex (lhs uF uG)) (rhs7 uF uG)
abbrev before7 (uF uG : Nat) := disj (ex (lhs uF uG)) (impliesF (ex ((phi uF) 0)) (ex ((psi uG) 0)))
abbrev result (uF uG : Nat) := impliesF (every (impliesF ((phi uF) 0) ((psi uG) 0)))
  (impliesF (ex ((phi uF) 0)) (ex ((psi uG) 0)))

theorem order_check (uF uG : Nat) :
    instantiateF (free 0) (bodyZ uF uG) = impliesF (atY uF uG) (atY uF uG) ∧
    instantiateF (free 0) (bodyX uF uG) = ex (bodyZ uF uG) ∧
    generalizeF 0 .ind (ex (bodyX uF uG)) = (s4 uF uG) ∧
    Expands (rhs7 uF uG) (rhs6 uF uG) ∧ ¬ Expands (rhs7 uF uG) (Scope921.right6 uF uG) := by
  have correct : Expands (rhs7 uF uG) (rhs6 uF uG) :=
    Expands.d07 (p := .neg ((phi uF) 0)) (r := (psi uG) 0)
  refine ⟨rfl, rfl, rfl, correct, ?_⟩
  intro bad
  have clash := expansion_unique correct bad
  cases clash

theorem route (uF uG : Nat) :
    AtStep (result uF uG) (before7 uF uG) ∧ AtStep (before7 uF uG) (s7 uF uG) ∧ AtStep (s7 uF uG) (s6 uF uG) ∧
    AtStep (s6 uF uG) (s5 uF uG) ∧ AtStep (s5 uF uG) (s4 uF uG) := by
  have outside : Expands (s6 uF uG) (s5 uF uG) :=
    Expands.d08 (p := ex (impliesF ((phi uF) 1) ((psi uG) 0))) (r := (lhs uF uG))
  have inside : Expands (disj (lhs uF uG) (ex (impliesF ((phi uF) 2) ((psi uG) 0))))
      (ex (disj (shift (lhs uF uG)) (impliesF ((phi uF) 2) ((psi uG) 0)))) :=
    .d06 (by exact ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩)
  exact ⟨.left (.root .d01), .right (.left (.root .d02)),
    .right (.root (order_check uF uG).2.2.2.1), .root outside, .binder (.binder (.root inside))⟩

theorem traced_result (uF uG : Nat) (hf : G (uF.succ) = some (.arr .ind .prop)) (hg : G (uG.succ) = some (.arr .ind .prop))
    (hy : G 0 = some .ind) : Ready G (result uF uG) ∧ Trace G .original (result uF uG) := by
  -- Quantifier choice changes syntax but not the simple typing or scope checks.
  have t : Ready G (result uF uG) := ((all_ready uF uG) hf hg).1
  obtain ⟨a1,a2,a3,a4,a5⟩ := (route uF uG)
  have i := step_ready a1 t.1 t.2
  have r7 := step_ready a2 i.1 i.2
  have r6 := step_ready a3 r7.1 r7.2
  have r5 := step_ready a4 r6.1 r6.2
  have r4 : Ready G (s4 uF uG) := step_ready a5 r5.1 r5.2
  have body : BodyAt G .ind (ex (ex (disj (shift (lhs uF uG)) (impliesF ((phi uF) 2) ((psi uG) 0))))) := r4
  have bx : BodyAt G .ind (bodyX uF uG) := pm915_open body (Has.var hy) True.intro
  have bz : BodyAt G .ind (bodyZ uF uG) := pm915_open bx (Has.var hy) True.intro
  have start : Ready G (impliesF (atY uF uG) (atY uF uG)) := pm915_open bz (Has.var hy) True.intro
  have h1 : Trace G .original (impliesF (atY uF uG) (atY uF uG)) :=
    Trace.pm21 (u := (atY uF uG)) ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩
      ⟨start.1.2, start.2.2⟩
  have h2 : Trace G .original (ex (bodyZ uF uG)) := Trace.detach h1 (Trace.pm91 hy bz)
  have h3 : Trace G .original (ex (bodyX uF uG)) := Trace.detach h2 (Trace.pm91 hy bx)
  have occ : Occurs 0 (ex (bodyX uF uG)) := .inr (.inl (.inr rfl))
  have h4 : Trace G .original (s4 uF uG) := Trace.generalize hy occ h3
  exact ⟨t, Trace.context a1 (Trace.context a2 (Trace.context a3
    (Trace.context a4 (Trace.context a5 h4))))⟩

end Scope922

namespace Identity
open Scope921

/-- Pointwise identity uses only the elementary schema and ∗9·13.
    Predicate names start at 1 so witness 0 cannot capture one. -/
theorem pointwise (i : Nat) (hf : G i.succ = some (.arr .ind .prop))
    (hz : G 0 = some .ind) :
    Trace G .original (every (impliesF (phi i 0) (phi i 0))) := by
  have ready : Ready G (fz i) := ⟨Has.ap (Has.var hf) (Has.var hz), True.intro, True.intro⟩
  have base : Trace G .original (impliesF (fz i) (fz i)) :=
    Trace.pm21 ⟨True.intro, True.intro⟩ ready
  have occ : Occurs 0 (impliesF (fz i) (fz i)) := .inl (.inr rfl)
  exact Trace.generalize hz occ base

theorem pm923 (i : Nat) (hf : G i.succ = some (.arr .ind .prop))
    (hz : G 0 = some .ind) :
    Trace G .original (impliesF (every (phi i 0)) (every (phi i 0))) :=
  Trace.detach (pointwise i hf hz) (traced i i hf hf hz)

theorem pm924 (i : Nat) (hf : G i.succ = some (.arr .ind .prop))
    (hz : G 0 = some .ind) :
    Trace G .original (impliesF (ex (phi i 0)) (ex (phi i 0))) :=
  Trace.detach (pointwise i hf hz) (Scope922.traced_result i i hf hf hz).2

end Identity

namespace Scope925
open Scope921

/-- The generic final fold. The identity premise must concern the
    entire quantified disjunction, not just its right operand. -/
theorem fold_identity (plain : Plain p)
    (idq : Trace G .original (impliesF (every (disj (shift p) r)) (every (disj (shift p) r)))) :
    Trace G .original (impliesF (every (disj (shift p) r)) (disj p (every r))) :=
  Trace.context (.right (.root (.d04 plain))) idq

-- Concrete composite instance of ∗9·23: name 1 is p, name 2 is φ.
-- Reuse the ∗9·21 proof pattern without granting a new identity rule.
abbrev fixedP := F.atom (free 1)
abbrev c (i : Nat) := disj fixedP (phi 1 i)
abbrev cz := disj fixedP (fz 1)
abbrev selfImp (u : F) := impliesF u u
abbrev negAntecedent := F.neg (selfImp (c 0))
abbrev ySlot := impliesF (selfImp cz) (impliesF (c 0) cz)
abbrev xSlot := ex (impliesF (selfImp (c 1)) (impliesF (c 0) cz))
abbrev fourth := every (ex (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))))
abbrev fifth := every (ex (disj negAntecedent (ex (impliesF (c 0) (c 2)))))
abbrev sixth := disj (ex negAntecedent) (every (ex (impliesF (c 0) (c 1))))
abbrev seventh := disj (ex negAntecedent) (disj (ex (.neg (c 0))) (every (c 0)))
abbrev before := disj (ex negAntecedent) (selfImp (every (c 0)))
abbrev mono := impliesF (every (selfImp (c 0))) (selfImp (every (c 0)))

theorem composite_steps :
    AtStep mono before ∧ AtStep before seventh ∧ AtStep seventh sixth ∧
    AtStep sixth fifth ∧ AtStep fifth fourth := by
  have plain : Plain (c 0) := ⟨True.intro, True.intro, True.intro⟩
  have inner : Expands (disj (ex (.neg (c 0))) (every (c 0)))
      (every (ex (impliesF (c 0) (c 1)))) :=
    Expands.d08 (p := c 0) (r := .neg (c 0))
  have outer : Expands sixth fifth :=
    Expands.d08 (p := ex (impliesF (c 0) (c 1))) (r := negAntecedent)
  have first : Expands (disj negAntecedent (ex (impliesF (c 0) (c 2))))
      (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))) :=
    .d06 ⟨plain, plain⟩
  exact ⟨.left (.root .d01), .right (.left (.root .d01)), .right (.root inner),
    .root outer, .binder (.binder (.root first))⟩

-- Share the proof of quantified identity across two different matrices.
-- Each caller supplies the actual substitution equations and five folds.
theorem lift_identity {u z xs ys b l1 l2 l3 l4 : F}
    (hz : G 0 = some .ind) (hc : BodyAt G .ind u) (pc : Plain z)
    (occ : Occurs 0 z) (occX : Occurs 0 (ex xs))
    (ez : instantiateF (free 0) u = z)
    (eb : instantiateF (free 0) b = ex xs)
    (exs : instantiateF (free 0) xs = ex ys)
    (eys : instantiateF (free 0) ys = selfImp (selfImp z))
    (closeZ : generalizeF 0 .ind (selfImp z) = every (selfImp u))
    (closeX : generalizeF 0 .ind (ex xs) = every b)
    (steps : AtStep (impliesF (every (selfImp u)) (selfImp (every u))) l1 ∧
      AtStep l1 l2 ∧ AtStep l2 l3 ∧ AtStep l3 l4 ∧ AtStep l4 (every b)) :
    Trace G .original (selfImp (every u)) := by
  have t : Ready G (impliesF (every (selfImp u)) (selfImp (every u))) :=
    ⟨⟨⟨hc.1,hc.1⟩,hc.1,hc.1⟩, ⟨hc.2,hc.2⟩,hc.2,hc.2⟩
  obtain ⟨d1,d2,d3,d4,d5⟩ := steps
  have i := step_ready d1 t.1 t.2
  have h7 := step_ready d2 i.1 i.2
  have h6 := step_ready d3 h7.1 h7.2
  have h5 := step_ready d4 h6.1 h6.2
  have h4 := step_ready d5 h5.1 h5.2
  have hb : BodyAt G .ind b := h4
  have bx : BodyAt G .ind xs :=
    Eq.mp (congrArg (Ready G) eb) (pm915_open hb (Has.var hz) True.intro)
  have bys : Ready G (ex ys) :=
    Eq.mp (congrArg (Ready G) exs) (pm915_open bx (Has.var hz) True.intro)
  have rc : Ready G z := ez ▸ pm915_open hc (Has.var hz) True.intro
  have idc : Trace G .original (selfImp z) := Trace.pm21 pc rc
  have one : Trace G .original (selfImp (selfImp z)) :=
    Trace.pm21 (u := selfImp z) ⟨pc,pc⟩ ⟨⟨rc.1,rc.1⟩,rc.2,rc.2⟩
  have two : Trace G .original (ex ys) := Trace.detach (u := instantiateF (free 0) ys) (eys.symm ▸ one) (Trace.pm91 hz (u := ys) bys)
  have three : Trace G .original (ex xs) := Trace.detach (u := instantiateF (free 0) xs) (exs.symm ▸ two) (Trace.pm91 hz bx)
  have four : Trace G .original (every b) := closeX ▸ Trace.generalize hz occX three
  have m := Trace.context d1 (Trace.context d2
    (Trace.context d3 (Trace.context d4 (Trace.context d5 four))))
  have point : Trace G .original (every (selfImp u)) :=
    closeZ ▸ Trace.generalize hz (u := selfImp z) (.inl occ) idc
  exact Trace.detach point m

theorem composite_identity (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hz : G 0 = some .ind) : Trace G .original (selfImp (every (c 0))) := by
  have hc : BodyAt G .ind (c 0) :=
    ⟨⟨Has.var hp, Has.ap (Has.var hf) (Has.idx rfl)⟩,
      True.intro, True.intro, Nat.zero_lt_succ 0⟩
  have occ : Occurs 0 cz := .inr (.inr rfl)
  exact lift_identity (z := cz) (xs := xSlot) (ys := ySlot)
    (b := ex (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))))
    hz hc ⟨True.intro,True.intro,True.intro⟩ occ (.inr (.inr occ))
    rfl rfl rfl rfl rfl rfl composite_steps

theorem pm925 (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hz : G 0 = some .ind) :
    Trace G .original (impliesF (every (c 0)) (disj fixedP (every (phi 1 0)))) :=
  fold_identity (p := fixedP) (r := phi 1 0) True.intro (composite_identity hp hf hz)

end Scope925

namespace Scope93
open Scope921

-- ∗9·3, p. 140. Under ∃y, x is still free until line (3).
abbrev atomX := fz 0
abbrev predAt := phi 0
abbrev universal := every (predAt 0)
abbrev lineOne := impliesF (disj atomX atomX) atomX
abbrev matrix := impliesF (disj atomX (predAt 0)) atomX
abbrev lineTwo := ex matrix
abbrev lineThree := every (ex (impliesF (disj (predAt 1) (predAt 0)) (predAt 1)))
abbrev moved := every (disj (ex (.neg (disj (predAt 1) (predAt 0)))) (predAt 0))
abbrev inside := every (impliesF (every (disj (predAt 1) (predAt 0))) (predAt 0))
abbrev lineFour := every (impliesF (disj (predAt 0) universal) (predAt 0))

theorem selective93 :
    instantiateF (free 0) matrix = lineOne ∧ generalizeF 0 .ind lineTwo = lineThree ∧
    abstractF 0 lineOne ≠ matrix := by
  refine ⟨rfl, rfl, ?_⟩
  intro e
  have occ : Occurs 0 matrix := .inr (.inr rfl)
  exact ((close_names 0 0 lineOne).mp (e.symm ▸ occ)).2 rfl

theorem folds :
    AtStep lineFour inside ∧ AtStep inside moved ∧ AtStep moved lineThree := by
  have plain : Plain (predAt 0) := ⟨True.intro, True.intro⟩
  have f4 : Expands (disj (predAt 0) universal) (every (disj (predAt 1) (predAt 0))) :=
    Expands.d04 (p := predAt 0) plain
  have f5 : Expands (disj (ex (.neg (disj (predAt 1) (predAt 0)))) (predAt 0))
      (ex (impliesF (disj (predAt 1) (predAt 0)) (predAt 1))) :=
    Expands.d05 (p := .neg (disj (predAt 1) (predAt 0))) plain
  exact ⟨.binder (.left (.negative (.root f4))), .binder (.left (.root .d01)), .binder (.root f5)⟩

theorem firstFour (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind) :
    Ready G lineFour ∧ Trace G .original lineFour := by
  have h0 : BodyAt G .ind (predAt 0) :=
    ⟨Has.ap (Has.var hp) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have h4 : Ready G lineFour :=
    ⟨⟨⟨h0.1, Has.ap (Has.var hp) (Has.idx rfl)⟩, h0.1⟩,
      ⟨h0.2, True.intro, Nat.zero_lt_succ 1⟩, h0.2⟩
  obtain ⟨a4,a1,a5⟩ := folds
  have i := step_ready a4 h4.1 h4.2
  have m := step_ready a1 i.1 i.2
  have h3 := step_ready a5 m.1 m.2
  have outerBody : BodyAt G .ind (ex (impliesF (disj (predAt 1) (predAt 0)) (predAt 1))) := h3
  have slot : BodyAt G .ind matrix := pm915_open outerBody (Has.var hx) True.intro
  have base : Ready G atomX := pm915_open h0 (Has.var hx) True.intro
  have one : Trace G .original lineOne := Trace.pm12 ⟨True.intro, True.intro⟩ base
  have two : Trace G .original lineTwo := Trace.detach one (Trace.pm91 hx slot)
  have occ : Occurs 0 lineTwo := .inr (.inr rfl)
  have three : Trace G .original lineThree := Trace.generalize hx occ two
  exact ⟨h4, Trace.context a4 (Trace.context a1 (Trace.context a5 three))⟩

abbrev pair := disj universal universal
abbrev expandedPair := every (disj (predAt 0) universal)
abbrev lineFive := impliesF expandedPair universal
abbrev goal93 := impliesF pair universal
abbrev need921 := impliesF lineFour lineFive

/-- The original plain-operand ∗9·03 cannot justify this fold. -/
theorem final_scope :
    (¬ Expands pair expandedPair) ∧ AtStep pair expandedPair ∧
    AtStep goal93 lineFive := by
  have d : AtStep pair expandedPair :=
    AtStep.bothUniv (a := .ind) (b := .ind) (u := predAt 0) (w := predAt 0)
  refine ⟨?_, d, .left (.negative d)⟩
  intro bad
  cases bad <;> rename_i h <;> exact h

/-- ∗9·21 must be instantiated at a non-elementary antecedent.
    The ordinary ∗2·08 input of the earlier template is not plain. -/
theorem plain_boundary :
    ¬ Plain (impliesF (disj atomX universal) atomX) := fun h => h.1.2

theorem ready_instance (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind) :
    Ready G need921 ∧ Ready G goal93 := by
  have u : Ready G universal :=
    ⟨Has.ap (Has.var hp) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have pairOk : Ready G pair := ⟨⟨u.1,u.1⟩,u.2,u.2⟩
  have goal : Ready G goal93 := ⟨⟨pairOk.1,u.1⟩,pairOk.2,u.2⟩
  have five := step_ready final_scope.2.2 goal.1 goal.2
  have four := (firstFour hp hx).1
  exact ⟨⟨⟨four.1,five.1⟩,four.2,five.2⟩,goal⟩

/-- Conditional only. Do not silently admit the missing instance. -/
theorem finish_given_921 (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (mono : Trace G .original need921) : Trace G .original goal93 :=
  Trace.context final_scope.2.2 (Trace.detach (firstFour hp hx).2 mono)

end Scope93

namespace Scope931
open Scope921 Scope93

-- ∗9·31, p. 140. Free x = 0, predicate = 1, free y = 2.
abbrev existsP := ex (predAt 0)
abbrev input931 := impliesF (disj atomX (F.atom (app (free 1) (free 2)))) existsP
abbrev u931 := F.neg (disj atomX (predAt 0))
abbrev first := every (disj u931 existsP)
abbrev middle := disj (every u931) existsP
abbrev second := impliesF (ex (disj atomX (predAt 0))) existsP
abbrev shared := every (ex (disj (shift u931) (predAt 0)))

-- Take the ∗9·11 instance as an explicit obligation.
theorem generalize_input (hy : G 2 = some .ind) (h : Trace G .original input931) :
    Trace G .original first := by
  have occ : Occurs 2 input931 := .inl (.inr (.inr rfl))
  exact Trace.generalize hy occ h

-- ∗9·03 cannot act directly here. Under ∗9·06 the y index
-- moves to 1, leaving 0 for z, exactly as in ∗9·07.
theorem common_expansion :
    AtStep first shared ∧ AtStep second middle ∧ Expands middle shared ∧
    ¬ Expands middle first := by
  have direct : Expands middle shared := Expands.d07 (p := u931) (r := predAt 0)
  have inner : Expands (disj u931 existsP) (ex (disj (shift u931) (predAt 0))) :=
    Expands.d06 (p := predAt 0) (r := u931) ⟨⟨True.intro, True.intro⟩, True.intro, True.intro⟩
  refine ⟨.binder (.root inner), .left (.root .d02), direct, ?_⟩
  intro bad
  have clash := expansion_unique bad direct
  cases clash

-- Folding back is available from the shared expansion.
theorem both_from_shared (h : Trace G .original shared) :
    Trace G .original first ∧ Trace G .original second :=
  ⟨Trace.context common_expansion.1 h,
   Trace.context common_expansion.2.1 (Trace.fold common_expansion.2.2.1 h)⟩

abbrev third := every (impliesF (ex (disj (predAt 1) (predAt 0))) existsP)

-- Generalization must bind x outside y, leaving z local to the consequent.
theorem third_line (hx : G 0 = some .ind) (h : Trace G .original second) :
    Trace G .original third := by
  have occ : Occurs 0 second := .inl (.inl (.inr rfl))
  exact Trace.generalize hx occ h

theorem check_scopes (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind) :
    Ready G first ∧ Ready G second ∧ Ready G shared ∧ Ready G third := by
  have v : BodyAt G .ind (predAt 0) :=
    ⟨Has.ap (Has.var hp) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have x : BodyAt G .ind atomX :=
    ⟨Has.ap (Has.var hp) (Has.var hx), True.intro, True.intro⟩
  have a : Ready G first :=
    ⟨⟨⟨x.1,v.1⟩, Has.ap (Has.var hp) (Has.idx rfl)⟩,
      ⟨x.2,v.2⟩, True.intro, Nat.zero_lt_succ 1⟩
  have b : Ready G second := ⟨⟨⟨x.1,v.1⟩,v.1⟩, ⟨x.2,v.2⟩,v.2⟩
  have c : Ready G third :=
    ⟨⟨⟨Has.ap (Has.var hp) (Has.idx rfl), Has.ap (Has.var hp) (Has.idx rfl)⟩,
      Has.ap (Has.var hp) (Has.idx rfl)⟩,
      ⟨⟨True.intro, Nat.lt_succ_self 1⟩, True.intro, Nat.zero_lt_succ 1⟩,
      True.intro, Nat.zero_lt_succ 1⟩
  exact ⟨a, b, step_ready common_expansion.1 a.1 a.2, c⟩

abbrev atomY := F.atom (app (free 1) (free 2))

theorem start911 (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hy : G 2 = some .ind) :
    Ready G input931 ∧ Trace G .original input931 ∧ Trace G .original first := by
  have fit : Fits911 G 0 2 .ind (predAt 0) atomX atomY :=
    ⟨hx, hy, ⟨True.intro, True.intro⟩,
      ⟨Has.ap (Has.var hp) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩, rfl, rfl⟩
  have t : Trace G .original input931 := .pm911 fit
  exact ⟨fits911_ready fit, t, generalize_input hy t⟩

-- ψy is well typed, yet cannot replace φy in this primitive instance.
theorem wrong_predicate (hq : G 3 = some (.arr .ind .prop)) (hy : G 2 = some .ind) :
    Ready G (.atom (app (free 3) (free 2))) ∧
    ¬ Fits911 G 0 2 .ind (predAt 0) atomX (.atom (app (free 3) (free 2))) := by
  let headName : F → Nat := fun z =>
    F.casesOn (motive := fun _ => Nat) z
      (fun t => T.casesOn (motive := fun _ => Nat) t (fun _ => 0) (fun _ => 0)
        (fun f _ => T.casesOn (motive := fun _ => Nat) f (fun i => i)
          (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)) (fun _ _ => 0))
      (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
  have diff : (3 : Nat) ≠ 1 := fun e => Nat.noConfusion (Nat.succ.inj e)
  exact ⟨⟨Has.ap (Has.var hq) (Has.var hy), True.intro, True.intro⟩,
    fun h => diff (congrArg headName h.rightEq)⟩

theorem wrong_slot : ¬ Fits911 G 0 2 .ind (predAt 0) atomX atomX := by
  intro h
  have bad := h.rightEq
  cases bad

theorem wrong_type (hy : G 2 = some .prop) :
    ¬ Fits911 G 0 2 .ind (predAt 0) atomX atomY := by
  intro h
  have bad := hy.symm.trans h.rightTy
  cases bad

theorem through_three (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hy : G 2 = some .ind) :
    Trace G .original second ∧ Trace G .original third := by
  have t := Trace.unfoldDef common_expansion.1 (check_scopes hp hx).1 (start911 hp hx hy).2.2
  have b := (both_from_shared t).2
  exact ⟨b, third_line hx b⟩

abbrev nested := ex (disj (predAt 0) existsP)
abbrev fourth := impliesF (ex (ex (disj (predAt 1) (predAt 0)))) existsP
abbrev goal931 := impliesF (disj existsP existsP) existsP

theorem last_folds : AtStep goal931 (impliesF nested existsP) ∧
    AtStep (impliesF nested existsP) fourth := by
  have d : Expands (disj (predAt 0) existsP) (ex (disj (predAt 1) (predAt 0))) :=
    Expands.d06 (p := predAt 0) (r := predAt 0) ⟨True.intro, True.intro⟩
  exact ⟨.left (.negative .bothExist), .left (.negative (.binder (.root d)))⟩

theorem finish_from_four (t : Trace G .original fourth) : Trace G .original goal931 :=
  Trace.context last_folds.1 (Trace.context last_folds.2 t)

-- ∗9·31 (3) to (4). Normalizing ∗9·02 before the mixed
-- disjunction exposes two different orders, even with correct lifting.
abbrev negPair (i : Nat) := F.neg (disj (predAt i) (predAt 0))
abbrev fromThree := every (every (ex
  (disj (.neg (disj (predAt 2) (predAt 1))) (predAt 0))))
abbrev fromFour := every (ex (every (disj (negPair 2) (predAt 1))))

theorem compare_orders :
    (∀ {G : Ctx}, Ready G third → Ready G fromThree) ∧
    (∀ {G : Ctx}, Ready G fourth → Ready G fromFour) ∧
    fromThree ≠ fromFour := by
  have a : AtStep third (every (disj (every (negPair 1)) existsP)) :=
    .binder (.left (.root .d02))
  have b : AtStep (every (disj (every (negPair 1)) existsP)) fromThree :=
    .binder (.root (.d07 (p := negPair 1) (r := predAt 0)))
  have c : AtStep fourth (disj (every (.neg (ex (disj (predAt 1) (predAt 0))))) existsP) :=
    .left (.root .d02)
  have d : AtStep (disj (every (.neg (ex (disj (predAt 1) (predAt 0))))) existsP)
      (every (ex (disj (.neg (ex (disj (predAt 2) (predAt 0)))) (predAt 0)))) :=
    .root (.d07 (p := .neg (ex (disj (predAt 1) (predAt 0)))) (r := predAt 0))
  have e : AtStep (every (ex (disj (.neg (ex (disj (predAt 2) (predAt 0)))) (predAt 0))))
      (every (ex (disj (every (negPair 2)) (predAt 0)))) :=
    .binder (.binder (.left (.root .d02)))
  have f : AtStep (every (ex (disj (every (negPair 2)) (predAt 0)))) fromFour :=
    .binder (.binder (.root (.d03 (p := negPair 2) (r := predAt 0) ⟨True.intro, True.intro⟩)))
  refine ⟨?_, ?_, ?_⟩
  · intro G h
    have i := step_ready a h.1 h.2
    exact step_ready b i.1 i.2
  · intro G h
    have i := step_ready c h.1 h.2
    have j := step_ready d i.1 i.2
    have k := step_ready e j.1 j.2
    exact step_ready f k.1 k.2
  · intro bad
    cases bad

theorem typed_orders (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind) :
    Ready G fromThree ∧ Ready G fromFour := by
  have v : Ready G existsP :=
    ⟨Has.ap (Has.var hp) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have g : Ready G goal931 := ⟨⟨⟨v.1,v.1⟩,v.1⟩,⟨v.2,v.2⟩,v.2⟩
  have i := step_ready last_folds.1 g.1 g.2
  exact ⟨compare_orders.1 (check_scopes hp hx).2.2.2,
    compare_orders.2.1 (step_ready last_folds.2 i.1 i.2)⟩

-- External semantics only. A decision about the independent right
-- disjunct suffices. No choice function or global classical instance.
theorem separated {D : Type} (A B : D → Prop) (fallback : D)
    (split : (∃ z, B z) ∨ ¬ (∃ z, B z)) :
    (∀ y, ∃ z, A y ∨ B z) ↔ (∃ z, ∀ y, A y ∨ B z) := by
  constructor
  · intro h
    cases split with
    | inl yes =>
      obtain ⟨z, hz⟩ := yes
      exact ⟨z, fun _ => .inr hz⟩
    | inr no =>
      refine ⟨fallback, fun y => ?_⟩
      obtain ⟨z, hz⟩ := h y
      exact .inl (hz.elim (fun a => a) (fun b => False.elim (no ⟨z,b⟩)))
  · intro h y
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hz y⟩

-- The outer x itself supplies the fallback, including for empty domains
-- where the outer universal is vacuous.
theorem matrix931 {D : Type} (P : D → Prop)
    (split : (∃ z, P z) ∨ ¬ (∃ z, P z)) :
    (∀ x y, ∃ z, ¬ (P x ∨ P y) ∨ P z) ↔
    (∀ x, ∃ z, ∀ y, ¬ (P x ∨ P y) ∨ P z) := by
  have atX := fun x => separated (fun y => ¬ (P x ∨ P y)) P x split
  exact ⟨fun h x => (atX x).mp (h x), fun h x => (atX x).mpr (h x)⟩

theorem dependent_control :
    (∀ y : Bool, ∃ z : Bool, y = z) ∧ ¬ (∃ z : Bool, ∀ y : Bool, y = z) := by
  refine ⟨fun y => ⟨y,rfl⟩, ?_⟩
  rintro ⟨z,h⟩
  have bad := (h false).trans (h true).symm
  cases bad

-- Isolate the proposed outer ∗9·03 fold before touching the inner ∃y.
-- This is a local premise, not a constructor of Trace or AtStep.
abbrev outer03 := disj (every (.neg (ex (disj (predAt 1) (predAt 0))))) existsP

theorem finish_if_outer03 (hp : G 1 = some (.arr .ind .prop)) (hx : G 0 = some .ind)
    (hy : G 2 = some .ind)
    (fold03 : Trace G .original third → Trace G .original outer03) :
    Trace G .original goal931 :=
  finish_from_four (Trace.context (.left (.root .d02))
    (fold03 (through_three hp hx hy).2))

end Scope931

namespace Scope932
open Scope921
abbrev q := Scope925.fixedP
abbrev rhs := disj (phi 1 0) q
abbrev body := impliesF q rhs
abbrev line1 := impliesF q (disj (fz 1) q)
abbrev goal32 := impliesF q (disj (every (phi 1 0)) q)
abbrev goal33 := impliesF q (disj (ex (phi 1 0)) q)

theorem add_instance (hq : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) :
    BodyAt G .ind body ∧ Trace G .original line1 := by
  have rq : Ready G q := ⟨Has.var hq, True.intro⟩
  have rf : BodyAt G .ind (phi 1 0) :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have rx : Ready G (fz 1) := pm915_open rf (Has.var hx) True.intro
  exact ⟨⟨⟨Has.var hq, rf.1, Has.var hq⟩, True.intro, rf.2, True.intro⟩,
    Trace.pm13 ⟨True.intro, True.intro⟩ True.intro rx rq⟩

-- Direct reconstruction via ∗9·04. The printed ∗9·25 detour is
-- separately stated below, so it cannot be inferred from this trace.
theorem universal (hq : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) :
    Trace G .original (every body) ∧ Trace G .original goal32 := by
  have occ : Occurs 0 line1 := .inr (.inl (.inr rfl))
  have t : Trace G .original (every body) :=
    Trace.generalize hx occ (add_instance hq hf hx).2
  have m : Trace G .original (impliesF q (every rhs)) :=
    Trace.fold (.d04 True.intro) t
  exact ⟨t, Trace.context (.right (.root (.d03 True.intro))) m⟩

theorem via925 (idq : Trace G .original (Scope925.selfImp (every body)))
    (t : Trace G .original (every body)) : Trace G .original goal32 := by
  have d := Scope925.fold_identity (p := .neg q) (r := rhs) True.intro idq
  exact Trace.context (.right (.root (.d03 True.intro))) (Trace.detach t d)

-- ∗9·33 says only "Proof as above". Here ∗9·1 acts on the entire
-- implication before ∗9·06 and ∗9·05 move the existential inward.
theorem existential (hq : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) : Trace G .original goal33 := by
  obtain ⟨b,t⟩ := add_instance hq hf hx
  have e : Trace G .original (ex body) := Trace.detach t (Trace.pm91 hx b)
  have m : Trace G .original (impliesF q (ex rhs)) :=
    Trace.fold (.d06 True.intro) e
  exact Trace.context (.right (.root (.d05 True.intro))) m

theorem distinct : goal32 ≠ goal33 := by
  intro bad
  cases bad

namespace Printed
abbrev selfImp := Scope925.selfImp
abbrev c (i : Nat) := impliesF q (disj (phi 1 i) q)
abbrev cz := line1
abbrev negAntecedent := F.neg (selfImp (c 0))
abbrev ySlot := impliesF (selfImp cz) (impliesF (c 0) cz)
abbrev xSlot := ex (impliesF (selfImp (c 1)) (impliesF (c 0) cz))
abbrev fourth := every (ex (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))))
abbrev fifth := every (ex (disj negAntecedent (ex (impliesF (c 0) (c 2)))))
abbrev sixth := disj (ex negAntecedent) (every (ex (impliesF (c 0) (c 1))))
abbrev seventh := disj (ex negAntecedent) (disj (ex (.neg (c 0))) (every (c 0)))
abbrev before := disj (ex negAntecedent) (selfImp (every (c 0)))
abbrev mono := impliesF (every (selfImp (c 0))) (selfImp (every (c 0)))

theorem composite_steps :
    AtStep mono before ∧ AtStep before seventh ∧ AtStep seventh sixth ∧
    AtStep sixth fifth ∧ AtStep fifth fourth := by
  have plain : Plain (c 0) := ⟨True.intro, ⟨True.intro, True.intro⟩, True.intro⟩
  have inner : Expands (disj (ex (.neg (c 0))) (every (c 0)))
      (every (ex (impliesF (c 0) (c 1)))) :=
    Expands.d08 (p := c 0) (r := .neg (c 0))
  have outer : Expands sixth fifth :=
    Expands.d08 (p := ex (impliesF (c 0) (c 1))) (r := negAntecedent)
  have first : Expands (disj negAntecedent (ex (impliesF (c 0) (c 2))))
      (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))) :=
    .d06 ⟨plain, plain⟩
  exact ⟨.left (.root .d01), .right (.left (.root .d01)), .right (.root inner),
    .root outer, .binder (.binder (.root first))⟩


theorem printed32 (hq : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) : Trace G .original goal32 := by
  have occ : Occurs 0 cz := .inr (.inl (.inr rfl))
  have pc : Plain cz := ⟨True.intro, ⟨True.intro, True.intro⟩, True.intro⟩
  have idq := Scope925.lift_identity (xs := xSlot) (ys := ySlot)
    (b := ex (ex (disj (shift negAntecedent) (impliesF (c 0) (c 2)))))
    hx (add_instance hq hf hx).1 pc occ (.inr (.inr occ))
    rfl rfl rfl rfl rfl rfl composite_steps
  have point : Trace G .original (every body) :=
    Trace.generalize hx occ (add_instance hq hf hx).2
  exact via925 idq point

end Printed
end Scope932

namespace Scope934
open Scope921

-- The two monotonicity proofs have different inner scopes. Keep the
-- matrices explicit so compound arguments need no new Trace rule.
abbrev pairU (u v : F) := impliesF (insertOuter u) (shift v)
abbrev pairE (u v : F) := impliesF (shift u) (insertOuter v)
abbrev leftBody (u v : F) := insertOuter (.neg (impliesF u v))
abbrev matrix (u v m : F) := disj (shift (leftBody u v)) (insertOuter m)
abbrev openX934 (b : F) := applyF (under (under (openA (free 0)))) b
abbrev openY934 (b : F) := applyF (under (openA (free 0))) (openX934 b)
abbrev mono (k : Q) (u v : F) :=
  impliesF (every (impliesF u v)) (impliesF (.bind k .ind u) (.bind k .ind v))

-- Two selective openings must restore the identity instance after
-- the outer name has been opened. Check reclosure independently.
structure Slots (b z : F) : Prop where
  plain : Plain z
  restored : instantiateF (free 0) (openY934 b) = impliesF z z
  occurs : Occurs 0 (ex (ex (openX934 b)))
  closed : generalizeF 0 .ind (ex (ex (openX934 b))) = every (ex (ex b))

theorem replay {k : Q} {u v m mid z : F} (hx : G 0 = some .ind)
    (hu : BodyAt G .ind u) (hv : BodyAt G .ind v)
    (plain : Plain (leftBody u v))
    (negStep : AtStep (impliesF (.bind k .ind u) (.bind k .ind v)) mid)
    (mix : Expands mid (every (ex m)))
    (slots : Slots (matrix u v m) z) : Trace G .original (mono k u v) := by
  have t : Ready G (mono k u v) :=
    ⟨⟨⟨hu.1,hv.1⟩,hu.1,hv.1⟩, ⟨hu.2,hv.2⟩,hu.2,hv.2⟩
  have d1 : AtStep (mono k u v)
      (disj (ex (.neg (impliesF u v))) (impliesF (.bind k .ind u) (.bind k .ind v))) :=
    .left (.root .d01)
  have d2 : AtStep (disj (ex (.neg (impliesF u v))) (impliesF (.bind k .ind u) (.bind k .ind v)))
      (disj (ex (.neg (impliesF u v))) mid) := .right negStep
  have d3 : AtStep (disj (ex (.neg (impliesF u v))) mid)
      (disj (ex (.neg (impliesF u v))) (every (ex m))) := .right (.root mix)
  have d4 : AtStep (disj (ex (.neg (impliesF u v))) (every (ex m)))
      (every (ex (disj (leftBody u v) (ex (insertOuter m))))) :=
    .root (.d08 (p := ex m) (r := .neg (impliesF u v)))
  have d5 : AtStep (every (ex (disj (leftBody u v) (ex (insertOuter m)))))
      (every (ex (ex (matrix u v m)))) := .binder (.binder (.root (.d06 plain)))
  have i := step_ready d1 t.1 t.2
  have j := step_ready d2 i.1 i.2
  have l := step_ready d3 j.1 j.2
  have n := step_ready d4 l.1 l.2
  have o := step_ready d5 n.1 n.2
  let b := matrix u v m
  have hb : BodyAt G .ind (ex (ex b)) := o
  have bx : BodyAt G .ind (ex (openX934 b)) := pm915_open hb (Has.var hx) True.intro
  have bys : BodyAt G .ind (openY934 b) := pm915_open bx (Has.var hx) True.intro
  have rz : Ready G (impliesF z z) :=
    Eq.mp (congrArg (Ready G) slots.restored) (pm915_open bys (Has.var hx) True.intro)
  have one : Trace G .original (impliesF z z) := Trace.pm21 slots.plain ⟨rz.1.2,rz.2.2⟩
  have two := Trace.detach (u := instantiateF (free 0) (openY934 b))
    (slots.restored.symm ▸ one) (Trace.pm91 hx bys)
  have three : Trace G .original (ex (ex (openX934 b))) := Trace.detach two (Trace.pm91 hx bx)
  have four : Trace G .original (every (ex (ex b))) :=
    slots.closed ▸ Trace.generalize hx slots.occurs three
  exact Trace.context d1 (Trace.context d2 (Trace.context d3
    (Trace.context d4 (Trace.context d5 four))))

theorem both {u v z : F} (hx : G 0 = some .ind)
    (hu : BodyAt G .ind u) (hv : BodyAt G .ind v)
    (plain : Plain (leftBody u v))
    (su : Slots (matrix u v (pairU u v)) z)
    (se : Slots (matrix u v (pairE u v)) z) :
    Trace G .original (mono univ u v) ∧ Trace G .original (mono exist u v) :=
  ⟨replay hx hu hv plain (.left (.root .d01)) (.d08 (p := v) (r := .neg u)) su,
   replay hx hu hv plain (.left (.root .d02)) (.d07 (p := .neg u) (r := v)) se⟩

abbrev fixed := Scope925.fixedP
abbrev base934 := phi 1 0
abbrev added := disj fixed base934
abbrev instanceAdd := impliesF (fz 1) (disj fixed (fz 1))
abbrev goal (k : Q) := impliesF (.bind k .ind base934) (disj fixed (.bind k .ind base934))

theorem add_routes (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) :
    Trace G .original (goal univ) ∧ Trace G .original (goal exist) := by
  have ha : BodyAt G .ind base934 :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have hb : BodyAt G .ind added := ⟨⟨Has.var hp,ha.1⟩,True.intro,ha.2⟩
  have pl : Plain instanceAdd := ⟨⟨True.intro,True.intro⟩,True.intro,True.intro,True.intro⟩
  have routes := both (z := instanceAdd) hx ha hb pl
    ⟨pl,rfl,.inr (.inr (.inr (.inr rfl))),rfl⟩
    ⟨pl,rfl,.inr (.inl (.inr rfl)),rfl⟩
  have one : Trace G .original instanceAdd :=
    Trace.pm13 True.intro ⟨True.intro,True.intro⟩ ⟨Has.var hp, True.intro⟩
      (pm915_open ha (Has.var hx) True.intro)
  have two : Trace G .original (every (impliesF base934 added)) :=
    Trace.generalize hx (u := instanceAdd) (.inl (.inr rfl)) one
  exact ⟨Trace.context (.right (.root (.d04 True.intro))) (Trace.detach two routes.1),
    Trace.context (.right (.root (.d06 True.intro))) (Trace.detach two routes.2)⟩

theorem order_control : ¬ Expands (disj (every (.neg base934)) (ex added))
    (every (ex (pairU base934 added))) := by
  have good : Expands (disj (every (.neg base934)) (ex added)) (every (ex (pairE base934 added))) :=
    .d07 (p := .neg base934) (r := added)
  intro bad
  have clash := expansion_unique good bad
  cases clash

end Scope934

namespace Scope936
open Scope921 Scope934
abbrev swapped := disj base934 fixed
abbrev onLeft (k : Q) := disj fixed (.bind k .ind base934)
abbrev onRight (k : Q) := disj (.bind k .ind base934) fixed
abbrev forward (k : Q) := impliesF (onLeft k) (onRight k)
abbrev reverseF (k : Q) := impliesF (onRight k) (onLeft k)

-- Folding the antecedent requires passing through the negation in ⊃.
theorem fold_both {l r u v : F} (a : Expands l u) (b : Expands r v)
    (h : Trace G .original (impliesF u v)) : Trace G .original (impliesF l r) :=
  Trace.context (.left (.negative (.root a))) (Trace.context (.right (.root b)) h)

theorem reversals (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hx : G 0 = some .ind) :
    Trace G .original (forward univ) ∧ Trace G .original (reverseF univ) ∧
    Trace G .original (forward exist) ∧ Trace G .original (reverseF exist) := by
  have ha : BodyAt G .ind base934 :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have hl : BodyAt G .ind added := ⟨⟨Has.var hp,ha.1⟩,True.intro,ha.2⟩
  have hr : BodyAt G .ind swapped := ⟨⟨ha.1,Has.var hp⟩,ha.2,True.intro⟩
  have rp : Ready G fixed := ⟨Has.var hp,True.intro⟩
  have rx : Ready G (fz 1) := pm915_open ha (Has.var hx) True.intro
  let l := disj fixed (fz 1)
  let r := disj (fz 1) fixed
  have pl : Plain l := ⟨True.intro,True.intro,True.intro⟩
  have pr : Plain r := ⟨⟨True.intro,True.intro⟩,True.intro⟩
  have ol : Occurs 0 l := .inr (.inr rfl)
  have oright : Occurs 0 r := .inl (.inr rfl)
  have a := both (z := impliesF l r) hx hl hr ⟨pl,pr⟩
    ⟨⟨pl,pr⟩,rfl,.inr (.inr oright),rfl⟩
    ⟨⟨pl,pr⟩,rfl,.inr (.inl ol),rfl⟩
  have b := both (z := impliesF r l) hx hr hl ⟨pr,pl⟩
    ⟨⟨pr,pl⟩,rfl,.inr (.inr ol),rfl⟩
    ⟨⟨pr,pl⟩,rfl,.inr (.inl oright),rfl⟩
  have lr : Trace G .original (impliesF l r) :=
    Trace.pm14 True.intro ⟨True.intro,True.intro⟩ rp rx
  have rl : Trace G .original (impliesF r l) :=
    Trace.pm14 ⟨True.intro,True.intro⟩ True.intro rx rp
  have x : Trace G .original (every (impliesF added swapped)) :=
    Trace.generalize hx (u := impliesF l r) (.inl ol) lr
  have y : Trace G .original (every (impliesF swapped added)) :=
    Trace.generalize hx (u := impliesF r l) (.inl oright) rl
  have lu : Expands (onLeft univ) (every added) := .d04 True.intro
  have ru : Expands (onRight univ) (every swapped) := .d03 True.intro
  have le : Expands (onLeft exist) (ex added) := .d06 True.intro
  have re : Expands (onRight exist) (ex swapped) := .d05 True.intro
  exact ⟨fold_both lu ru (Trace.detach x a.1), fold_both ru lu (Trace.detach y b.1),
    fold_both le re (Trace.detach x a.2), fold_both re le (Trace.detach y b.2)⟩

theorem directions (k : Q) : forward k ≠ reverseF k := by
  intro bad
  cases bad

end Scope936

namespace Scope94
open Scope921 Scope934
-- ∗1·5 swaps the first two disjuncts and preserves the right nesting.
abbrev assocF (a b c : F) := impliesF (disj a (disj b c)) (disj b (disj a c))
abbrev other := F.atom (free 3)
abbrev boundP (k : Q) := F.bind k .ind base934

-- ∗9·4 compresses generalization into the call to ∗9·21.
theorem liftPair {u v z : F} (hx : G 0 = some .ind)
    (hu : BodyAt G .ind u) (hv : BodyAt G .ind v)
    (pl : Plain (leftBody u v)) (one : Trace G .original z)
    (occ : Occurs 0 z) (gen : generalizeF 0 .ind z = every (impliesF u v))
    (su : Slots (matrix u v (pairU u v)) z)
    (se : Slots (matrix u v (pairE u v)) z) :
    Trace G .original (impliesF (every u) (every v)) ∧
    Trace G .original (impliesF (ex u) (ex v)) := by
  have t : Trace G .original (every (impliesF u v)) :=
    gen ▸ Trace.generalize hx occ one
  have routes := both hx hu hv pl su se
  exact ⟨Trace.detach t routes.1, Trace.detach t routes.2⟩


theorem assoc_routes (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hr : G 3 = some .prop) (hx : G 0 = some .ind) :
    Trace G .original (assocF fixed other (boundP univ)) ∧
    Trace G .original (assocF fixed other (boundP exist)) ∧
    Trace G .original (assocF fixed (boundP univ) other) ∧
    Trace G .original (assocF fixed (boundP exist) other) ∧
    Trace G .original (assocF (boundP univ) fixed other) ∧
    Trace G .original (assocF (boundP exist) fixed other) := by
  have ha : BodyAt G .ind base934 :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have hp' : BodyAt G .ind fixed := ⟨Has.var hp,True.intro⟩
  have hr' : BodyAt G .ind other := ⟨Has.var hr,True.intro⟩
  have rp : Ready G fixed := ⟨Has.var hp,True.intro⟩
  have rr : Ready G other := ⟨Has.var hr,True.intro⟩
  have rx : Ready G (fz 1) := pm915_open ha (Has.var hx) True.intro
  have pa : Plain (fz 1) := ⟨True.intro,True.intro⟩
  have ax : Occurs 0 (fz 1) := .inr rfl
  have join : ∀ {a b : F}, BodyAt G .ind a → BodyAt G .ind b → BodyAt G .ind (disj a b) :=
    fun a b => ⟨⟨a.1,b.1⟩,a.2,b.2⟩
  have last : Trace G .original (assocF fixed other (fz 1)) :=
    Trace.pm15 True.intro True.intro pa rp rr rx
  have middle : Trace G .original (assocF fixed (fz 1) other) :=
    Trace.pm15 True.intro pa True.intro rp rx rr
  have first : Trace G .original (assocF (fz 1) fixed other) :=
    Trace.pm15 pa True.intro True.intro rx rp rr
  have pl : Plain (assocF fixed other (fz 1)) :=
    ⟨⟨True.intro,True.intro,pa⟩,True.intro,True.intro,pa⟩
  have pm : Plain (assocF fixed (fz 1) other) :=
    ⟨⟨True.intro,pa,True.intro⟩,pa,True.intro,True.intro⟩
  have pf : Plain (assocF (fz 1) fixed other) := ⟨pm.2,pm.1⟩
  have l := liftPair hx (join hp' (join hr' ha)) (join hr' (join hp' ha))
    pl last (.inl (.inr (.inr ax))) rfl
    ⟨pl,rfl,.inr (.inr (.inr (.inr ax))),rfl⟩
    ⟨pl,rfl,.inr (.inl (.inr (.inr ax))),rfl⟩
  have m := liftPair hx (join hp' (join ha hr')) (join ha (join hp' hr'))
    pm middle (.inl (.inr (.inl ax))) rfl
    ⟨pm,rfl,.inr (.inr (.inl ax)),rfl⟩
    ⟨pm,rfl,.inr (.inl (.inr (.inl ax))),rfl⟩
  have f := liftPair hx (join ha (join hp' hr')) (join hp' (join ha hr'))
    pf first (.inl (.inl ax)) rfl
    ⟨pf,rfl,.inr (.inr (.inr (.inl ax))),rfl⟩
    ⟨pf,rfl,.inr (.inl (.inl ax)),rfl⟩
  have l1 : Trace G .original (impliesF (disj fixed (.bind univ .ind (disj other base934)))
      (disj other (.bind univ .ind (disj fixed base934)))) :=
    Scope936.fold_both (.d04 True.intro) (.d04 True.intro) l.1
  have m1 : Trace G .original (impliesF (disj fixed (.bind univ .ind (disj base934 other)))
      (disj (boundP univ) (disj fixed other))) :=
    Scope936.fold_both (.d04 True.intro) (.d03 ⟨True.intro,True.intro⟩) m.1
  have f1 : Trace G .original (impliesF (disj (boundP univ) (disj fixed other))
      (disj fixed (.bind univ .ind (disj base934 other)))) :=
    Scope936.fold_both (.d03 ⟨True.intro,True.intro⟩) (.d04 True.intro) f.1
  have l2 : Trace G .original (impliesF (disj fixed (.bind exist .ind (disj other base934)))
      (disj other (.bind exist .ind (disj fixed base934)))) :=
    Scope936.fold_both (.d06 True.intro) (.d06 True.intro) l.2
  have m2 : Trace G .original (impliesF (disj fixed (.bind exist .ind (disj base934 other)))
      (disj (boundP exist) (disj fixed other))) :=
    Scope936.fold_both (.d06 True.intro) (.d05 ⟨True.intro,True.intro⟩) m.2
  have f2 : Trace G .original (impliesF (disj (boundP exist) (disj fixed other))
      (disj fixed (.bind exist .ind (disj base934 other)))) :=
    Scope936.fold_both (.d05 ⟨True.intro,True.intro⟩) (.d06 True.intro) f.2
  exact ⟨Trace.context (.left (.negative (.right (.root (.d04 True.intro)))))
      (Trace.context (.right (.right (.root (.d04 True.intro)))) l1),
    Trace.context (.left (.negative (.right (.root (.d06 True.intro)))))
      (Trace.context (.right (.right (.root (.d06 True.intro)))) l2),
    Trace.context (.left (.negative (.right (.root (.d03 True.intro))))) m1,
    Trace.context (.left (.negative (.right (.root (.d05 True.intro))))) m2,
    Trace.context (.right (.right (.root (.d03 True.intro)))) f1,
    Trace.context (.right (.right (.root (.d05 True.intro)))) f2⟩

theorem grouping (k : Q) :
    assocF fixed other (boundP k) ≠ impliesF (disj fixed (disj other (boundP k)))
      (disj (disj other fixed) (boundP k)) := by
  intro bad
  cases bad

end Scope94

namespace Scope95
open Scope921 Scope934 Scope94
abbrev Elem (G : Ctx) (u : F) := Plain u ∧ Ready G u

theorem combine {a b : F} (ha : Elem G a) (hb : Elem G b) : Elem G (disj a b) :=
  ⟨⟨ha.1,hb.1⟩, ⟨ha.2.1,hb.2.1⟩, ha.2.2,hb.2.2⟩

theorem syll05 {a b c : F} (ha : Elem G a) (hb : Elem G b) (hc : Elem G c) :
    Trace G .original (impliesF (impliesF b c) (impliesF (impliesF a b) (impliesF a c))) :=
  Trace.pm16 (u := .neg a) ha.1 hb.1 hc.1 ha.2 hb.2 hc.2

theorem syll06 {a b c : F} (ha : Elem G a) (hb : Elem G b) (hc : Elem G c) :
    Trace G .original (impliesF (impliesF a b) (impliesF (impliesF b c) (impliesF a c))) := by
  have ab : Elem G (impliesF a b) := combine (a := .neg a) ha hb
  have bc : Elem G (impliesF b c) := combine (a := .neg b) hb hc
  have ac : Elem G (impliesF a c) := combine (a := .neg a) ha hc
  exact Trace.detach (syll05 ha hb hc)
    (Trace.pm15 (u := .neg (impliesF b c)) (v := .neg (impliesF a b)) (w := impliesF a c)
      bc.1 ab.1 ac.1 bc.2 ab.2 ac.2)

theorem chain {a b c : F} (ha : Elem G a) (hb : Elem G b) (hc : Elem G c)
    (h : Trace G .original (impliesF b c)) (t : Trace G .original (impliesF a b)) :
    Trace G .original (impliesF a c) :=
  Trace.detach t (Trace.detach h (syll05 ha hb hc))

-- Mirror Solution.lean PM_2_36 and PM_2_38. Sum alone adds a on the left.
theorem right_sum {a b c : F} (ha : Elem G a) (hb : Elem G b) (hc : Elem G c) :
    Trace G .original (impliesF (impliesF b c) (impliesF (disj b a) (disj c a))) := by
  have impE : ∀ {u v : F}, Elem G u → Elem G v → Elem G (impliesF u v) :=
    fun {u v} h j => combine (a := .neg u) h j
  have ab := combine ha hb
  have ac := combine ha hc
  have ca := combine hc ha
  have ba := combine hb ha
  have bc := impE hb hc
  have sum := Trace.pm16 ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
  have h36 := Trace.detach (Trace.pm14 ha.1 hc.1 ha.2 hc.2) (syll05 ab ac ca)
  have t36 := chain bc (impE ab ac) (impE ab ca) h36 sum
  have h38 := Trace.detach (Trace.pm14 hb.1 ha.1 hb.2 ha.2) (syll06 ba ab ca)
  exact chain bc (impE ab ca) (impE ba ca) h38 t36

abbrev prem := impliesF fixed other
abbrev lineOne := impliesF prem (impliesF (disj fixed (fz 1)) (disj other (fz 1)))

theorem not_direct (a b c : F) :
    impliesF (impliesF b c) (impliesF (disj a b) (disj a c)) ≠ lineOne := by
  intro bad
  cases bad

abbrev rhs := disj other base934
abbrev openL := disj fixed (fz 1)
abbrev openR := disj other (fz 1)
/-- ∗9·5 (`univ`) and ∗9·501 (`exist`), 1910 p. 141. ∗9·501 is printed as its own
    heading after ∗9·5 with the proof indication [As above]. -/
abbrev target95 (k : Q) := impliesF prem
  (impliesF (disj fixed (.bind k .ind base934)) (disj other (.bind k .ind base934)))
abbrev firstSlot := impliesF prem (impliesF added openR)
abbrev secondSlot := impliesF prem (impliesF openL rhs)

theorem selective_sum :
    instantiateF (free 0) firstSlot = lineOne ∧
    instantiateF (free 0) secondSlot = lineOne ∧ firstSlot ≠ secondSlot := by
  refine ⟨rfl,rfl,?_⟩
  intro bad
  cases bad

/-- ∗9·5 and ∗9·501, 1910 p. 141: the first conjunct is ∗9·5, the second ∗9·501. -/
theorem sum_routes (hp : G 1 = some .prop) (hf : G 2 = some (.arr .ind .prop))
    (hq : G 3 = some .prop) (hy : G 0 = some .ind) :
    Trace G .original (target95 univ) ∧ Trace G .original (target95 exist) := by
  have atomT : BodyAt G .ind base934 :=
    ⟨Has.ap (Has.var hf) (Has.idx rfl), True.intro, Nat.zero_lt_succ 0⟩
  have h : Elem G (fz 1) :=
    ⟨⟨True.intro,True.intro⟩,pm915_open atomT (Has.var hy) True.intro⟩
  have p0 : Elem G fixed := ⟨True.intro, Has.var hp, True.intro⟩
  have q0 : Elem G other := ⟨True.intro, Has.var hq, True.intro⟩
  have one : Trace G .original lineOne := right_sum h p0 q0
  have l : BodyAt G .ind added := ⟨⟨Has.var hp,atomT.1⟩,True.intro,atomT.2⟩
  have r : BodyAt G .ind rhs := ⟨⟨Has.var hq,atomT.1⟩,True.intro,atomT.2⟩
  have y : BodyAt G .ind (fz 1) :=
    ⟨Has.ap (Has.var hf) (Has.var hy), True.intro, True.intro⟩
  have u : BodyAt G .ind firstSlot :=
    ⟨⟨⟨Has.var hp,Has.var hq⟩,l.1,Has.var hq,y.1⟩,
      ⟨True.intro,True.intro⟩,l.2,True.intro,y.2⟩
  have e : BodyAt G .ind secondSlot :=
    ⟨⟨⟨Has.var hp,Has.var hq⟩,⟨Has.var hp,y.1⟩,r.1⟩,
      ⟨True.intro,True.intro⟩,⟨True.intro,y.2⟩,r.2⟩
  have pl : Plain (.neg prem) := ⟨True.intro,True.intro⟩
  have twoU : Trace G .original (impliesF prem (ex (impliesF added openR))) :=
    Trace.fold (.d06 pl) (Trace.detach one (Trace.pm91 hy u))
  have twoE : Trace G .original (impliesF prem (ex (impliesF openL rhs))) :=
    Trace.fold (.d06 pl) (Trace.detach one (Trace.pm91 hy e))
  have occU : Occurs 0 (impliesF prem (ex (impliesF added openR))) :=
    .inr (.inr (.inr (.inr rfl)))
  have occE : Occurs 0 (impliesF prem (ex (impliesF openL rhs))) :=
    .inr (.inl (.inr (.inr rfl)))
  have threeU : Trace G .original (impliesF prem (every (ex (Scope934.pairU added rhs)))) :=
    Trace.fold (.d04 pl) (Trace.generalize hy occU twoU)
  have threeE : Trace G .original (impliesF prem (every (ex (Scope934.pairE added rhs)))) :=
    Trace.fold (.d04 pl) (Trace.generalize hy occE twoE)
  have fourU : Trace G .original (impliesF prem (disj (ex (.neg added)) (every rhs))) :=
    Trace.context (.right (.root (.d08 (p := rhs) (r := .neg added)))) threeU
  have fourE : Trace G .original (impliesF prem (disj (every (.neg added)) (ex rhs))) :=
    Trace.context (.right (.root (.d07 (p := .neg added) (r := rhs)))) threeE
  have fiveU : Trace G .original (impliesF prem (impliesF (every added) (every rhs))) :=
    Trace.context (.right (.left (.root .d01))) fourU
  have fiveE : Trace G .original (impliesF prem (impliesF (ex added) (ex rhs))) :=
    Trace.context (.right (.left (.root .d02))) fourE
  exact ⟨Trace.context (.right (.left (.negative (.root (.d04 True.intro)))))
      (Trace.context (.right (.right (.root (.d04 True.intro)))) fiveU),
    Trace.context (.right (.left (.negative (.root (.d06 True.intro)))))
      (Trace.context (.right (.right (.root (.d06 True.intro)))) fiveE)⟩

end Scope95

end M2.SectionB

#print axioms M2.SectionB.open_close
#print axioms M2.SectionB.close_ty
#print axioms M2.SectionB.open_ty
#print axioms M2.SectionB.close_scope
#print axioms M2.SectionB.open_scope
#print axioms M2.SectionB.expand_ty
#print axioms M2.SectionB.expand_scope
#print axioms M2.SectionB.expand_names
#print axioms M2.SectionB.close_names
#print axioms M2.SectionB.assertion_ready
#print axioms M2.SectionB.pm913_uniform
#print axioms M2.SectionB.pm913_blocked
#print axioms M2.SectionB.typing_insufficient
#print axioms M2.SectionB.instance_only
#print axioms M2.SectionB.expansion_unique
#print axioms M2.SectionB.independent_example

#print axioms M2.SectionB.extend_term
#print axioms M2.SectionB.extend_typed
#print axioms M2.SectionB.extend_assert
#print axioms M2.SectionB.perm_assert

#print axioms M2.SectionB.simple_unique
#print axioms M2.SectionB.pm914_fixed
#print axioms M2.SectionB.pm914_two
#print axioms M2.SectionB.pm914_hyp

#print axioms M2.SectionB.common_signature
#print axioms M2.SectionB.same_symbols

#print axioms M2.SectionB.pm915_open
#print axioms M2.SectionB.pm915_instance
#print axioms M2.SectionB.pm915_marked
#print axioms M2.SectionB.pm915_constant

#print axioms M2.SectionB.close_open_fresh
#print axioms M2.SectionB.fresh_body_unique
#print axioms M2.SectionB.opening_collision

#print axioms M2.SectionB.empty_term_type
#print axioms M2.SectionB.body_no_argument
#print axioms M2.SectionB.body_with_argument

#print axioms M2.SectionB.open_shift
#print axioms M2.SectionB.pm92_matrix
#print axioms M2.SectionB.pm92_derived
#print axioms M2.SectionB.pm101_primitive
#print axioms M2.SectionB.pm92_ready

#print axioms M2.SectionB.pm92_no_fold
#print axioms M2.SectionB.pm92_quantified
#print axioms M2.SectionB.d08_capture_control

#print axioms M2.SectionB.Scope921.fold06
#print axioms M2.SectionB.Scope921.outer08
#print axioms M2.SectionB.Scope921.inner08
#print axioms M2.SectionB.Scope921.distinct_lines
#print axioms M2.SectionB.Scope921.ready4

#print axioms M2.SectionB.Scope921.selective
#print axioms M2.SectionB.Scope921.first_four

#print axioms M2.SectionB.step_ready
#print axioms M2.SectionB.Scope921.steps
#print axioms M2.SectionB.Scope921.traced
#print axioms M2.SectionB.Scope921.all_ready

#print axioms M2.SectionB.Scope922.order_check
#print axioms M2.SectionB.Scope922.route
#print axioms M2.SectionB.Scope922.traced_result

#print axioms M2.SectionB.Identity.pointwise
#print axioms M2.SectionB.Identity.pm923
#print axioms M2.SectionB.Identity.pm924

#print axioms M2.SectionB.Scope925.fold_identity
#print axioms M2.SectionB.Scope925.composite_steps
#print axioms M2.SectionB.Scope925.composite_identity
#print axioms M2.SectionB.Scope925.pm925

#print axioms M2.SectionB.Scope93.selective93
#print axioms M2.SectionB.Scope93.folds
#print axioms M2.SectionB.Scope93.firstFour

#print axioms M2.SectionB.Scope93.final_scope
#print axioms M2.SectionB.Scope93.plain_boundary
#print axioms M2.SectionB.Scope93.ready_instance
#print axioms M2.SectionB.Scope93.finish_given_921

#print axioms M2.SectionB.Scope931.generalize_input
#print axioms M2.SectionB.Scope931.common_expansion
#print axioms M2.SectionB.Scope931.both_from_shared
#print axioms M2.SectionB.Scope931.third_line
#print axioms M2.SectionB.Scope931.check_scopes
#print axioms M2.SectionB.fits911_ready
#print axioms M2.SectionB.Scope931.start911
#print axioms M2.SectionB.Scope931.wrong_predicate
#print axioms M2.SectionB.Scope931.wrong_slot
#print axioms M2.SectionB.Scope931.wrong_type
#print axioms M2.SectionB.Scope931.through_three
#print axioms M2.SectionB.Scope931.last_folds
#print axioms M2.SectionB.Scope931.finish_from_four
#print axioms M2.SectionB.Scope931.compare_orders
#print axioms M2.SectionB.Scope931.typed_orders
#print axioms M2.SectionB.Scope931.separated
#print axioms M2.SectionB.Scope931.matrix931
#print axioms M2.SectionB.Scope931.dependent_control
#print axioms M2.SectionB.Scope931.finish_if_outer03
#print axioms M2.SectionB.Scope932.add_instance
#print axioms M2.SectionB.Scope932.universal
#print axioms M2.SectionB.Scope932.via925
#print axioms M2.SectionB.Scope932.existential
#print axioms M2.SectionB.Scope932.distinct
#print axioms M2.SectionB.Scope925.lift_identity
#print axioms M2.SectionB.Scope932.Printed.composite_steps
#print axioms M2.SectionB.Scope932.Printed.printed32
#print axioms M2.SectionB.Scope934.replay
#print axioms M2.SectionB.Scope934.both
#print axioms M2.SectionB.Scope934.add_routes
#print axioms M2.SectionB.Scope934.order_control
#print axioms M2.SectionB.Scope936.fold_both
#print axioms M2.SectionB.Scope936.reversals
#print axioms M2.SectionB.Scope936.directions
#print axioms M2.SectionB.Scope94.liftPair
#print axioms M2.SectionB.Scope94.assoc_routes
#print axioms M2.SectionB.Scope94.grouping
#print axioms M2.SectionB.Scope95.combine
#print axioms M2.SectionB.Scope95.syll05
#print axioms M2.SectionB.Scope95.syll06
#print axioms M2.SectionB.Scope95.chain
#print axioms M2.SectionB.Scope95.right_sum
#print axioms M2.SectionB.Scope95.not_direct
#print axioms M2.SectionB.Scope95.selective_sum
#print axioms M2.SectionB.Scope95.sum_routes
