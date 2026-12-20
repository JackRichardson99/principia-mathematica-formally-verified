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

end M2.SectionB

#print axioms M2.SectionB.open_close
#print axioms M2.SectionB.close_ty
#print axioms M2.SectionB.open_ty
#print axioms M2.SectionB.close_scope
#print axioms M2.SectionB.open_scope
