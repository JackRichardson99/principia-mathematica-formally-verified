import Std

/- M2: simple types only. Names are natural-number identifiers. Index zero
   denotes the nearest binder. No PM rule or ramified order is postulated. -/
namespace M2
inductive Ty where
  | ind | prop | arr (a b : Ty)

inductive T where
  | free (x : Nat)
  | bound (i : Nat)
  | app (f a : T)
  | all (a : Ty) (body : T)
open T

theorem congrArg₂ (f : T → T → T) {a b c d : T} (h : a = b) (k : c = d) :
    f a c = f b d := by cases h; cases k; rfl

def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : T → T
  | free x => free x
  | bound i => bound (r i)
  | app f a => app (ren r f) (ren r a)
  | all a t => all a (ren (up r) t)

abbrev liftT := ren Nat.succ

theorem square (t : T) (a b c d : Nat → Nat)
    (h : ∀ i, a (b i) = c (d i)) :
    ren a (ren b t) = ren c (ren d t) := by
  induction t generalizing a b c d with
  | free => rfl
  | bound i => exact congrArg bound (h i)
  | app f x ih jh => exact congrArg₂ app (ih a b c d h) (jh a b c d h)
  | all k t ih =>
    apply congrArg (all k)
    apply ih (up a) (up b) (up c) (up d)
    intro i
    cases i with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (h n)

def sub (x : Nat) (u : T) : T → T
  | free y => if y = x then u else free y
  | bound i => bound i
  | app f a => app (sub x u f) (sub x u a)
  | all a t => all a (sub x (liftT u) t)

theorem ren_sub (x : Nat) (u t : T) (r : Nat → Nat) :
    ren r (sub x u t) = sub x (ren r u) (ren r t) := by
  induction t generalizing r u with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h, ren, sub, ite_eq_left h]
    · rw [sub, ite_eq_right h, ren, sub, ite_eq_right h]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app (ih u r) (jh u r)
  | all a t ih =>
    have e : ren (up r) (liftT u) = liftT (ren r u) :=
      square u (up r) Nat.succ Nat.succ r (fun _ => rfl)
    apply congrArg (all a)
    exact (ih (liftT u) (up r)).trans (congrArg (fun w => sub x w (ren (up r) t)) e)

def FV (x : Nat) : T → Prop
  | free y => y = x
  | bound _ => False
  | app f a => FV x f ∨ FV x a
  | all _ t => FV x t

theorem fv_ren (x : Nat) (r : Nat → Nat) (t : T) :
    FV x (ren r t) ↔ FV x t := by
  induction t generalizing r with
  | free | bound => exact Iff.rfl
  | app f a ih jh => exact or_congr (ih r) (jh r)
  | all a t ih => exact ih (up r)

theorem subst_absent (x : Nat) (u t : T) (h : ¬ FV x t) : sub x u t = t := by
  induction t generalizing u with
  | free y => exact ite_eq_right (show y ≠ x from h)
  | bound => rfl
  | app f a ih jh =>
    exact congrArg₂ app (ih u (fun p => h (.inl p))) (jh u (fun p => h (.inr p)))
  | all a t ih => exact congrArg (all a) (ih (liftT u) h)

theorem subst_identity (x : Nat) (t : T) : sub x (free x) t = t := by
  induction t with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h, h]
    · rw [sub, ite_eq_right h]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all a t ih => exact congrArg (all a) ih

theorem subst_composition (x y : Nat) (u v t : T) (ne : x ≠ y) (fresh : ¬ FV x v) :
    sub y v (sub x u t) = sub x (sub y v u) (sub y v t) := by
  induction t generalizing u v with
  | free z =>
    by_cases hx : z = x
    · subst z
      rw [sub, ite_eq_left rfl, sub, ite_eq_right ne, sub, ite_eq_left rfl]
    by_cases hy : z = y
    · rw [sub, ite_eq_right hx, sub, ite_eq_left hy]
      exact (subst_absent x _ v fresh).symm
    · rw [sub, ite_eq_right hx, sub, ite_eq_right hy, sub, ite_eq_right hx]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app (ih u v fresh) (jh u v fresh)
  | all a t ih =>
    have hf : ¬ FV x (liftT v) := fun p => fresh ((fv_ren x Nat.succ v).mp p)
    have e := ih (liftT u) (liftT v) hf
    rw [← ren_sub y v u Nat.succ] at e
    exact congrArg (all a) e

abbrev Ctx := Nat → Option Ty
def push (a : Ty) (B : Ctx) : Ctx
  | 0 => some a
  | i+1 => B i

inductive Has (G : Ctx) : Ctx → T → Ty → Prop where
  | var {B x a} : G x = some a → Has G B (free x) a
  | idx {B i a} : B i = some a → Has G B (bound i) a
  | ap {B f u a b} : Has G B f (.arr a b) → Has G B u a → Has G B (app f u) b
  | quant {B a t} : Has G (push a B) t .prop → Has G B (all a t) .prop

variable {G B : Ctx} {t u : T} {a b : Ty} {x : Nat}

theorem ren_ty (h : Has G B t a) (r : Nat → Nat) (D : Ctx)
    (e : ∀ i, D (r i) = B i) : Has G D (ren r t) a := by
  induction h generalizing r D with
  | var p => exact .var p
  | idx p => exact .idx ((e _).trans p)
  | ap _ _ ih jh => exact .ap (ih r D e) (jh r D e)
  | quant _ ih =>
    apply Has.quant
    apply ih (up r)
    intro i
    cases i with
    | zero => rfl
    | succ n => exact e n

theorem subst_preserves_typing (h : Has G B t a) (hx : G x = some b)
    (hu : Has G B u b) : Has G B (sub x u t) a := by
  induction h generalizing u with
  | @var _ y c p =>
    by_cases e : y = x
    · subst y
      have eq := Option.some.inj (p.symm.trans hx)
      subst c
      rw [sub, ite_eq_left rfl]
      exact hu
    · rw [sub, ite_eq_right e]
      exact .var p
  | idx p => exact .idx p
  | ap _ _ ih jh => exact .ap (ih hu) (jh hu)
  | quant _ ih => exact .quant (ih (ren_ty hu Nat.succ _ (fun _ => rfl)))

def Scoped (n : Nat) : T → Prop
  | free _ => True
  | bound i => i < n
  | app f a => Scoped n f ∧ Scoped n a
  | all _ s => Scoped (n+1) s

theorem ren_scope (n m : Nat) (r : Nat → Nat) (s : T)
    (hr : ∀ i, i < n → r i < m) (h : Scoped n s) : Scoped m (ren r s) := by
  induction s generalizing n m r with
  | free => trivial
  | bound i => exact hr i h
  | app f a ih jh => exact ⟨ih n m r hr h.1, jh n m r hr h.2⟩
  | all a s ih =>
    apply ih (n+1) (m+1) (up r) _ h
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ k => exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hi))

theorem subst_preserves_scope (n x : Nat) (s v : T) (h : Scoped n s)
    (hv : Scoped n v) : Scoped n (sub x v s) := by
  induction s generalizing n v with
  | free y =>
    rw [sub]
    split
    · exact hv
    · exact h
  | bound => exact h
  | app f a ih jh => exact ⟨ih n v h.1 hv, jh n v h.2 hv⟩
  | all a s ih =>
    exact ih (n+1) (liftT v) h (ren_scope n (n+1) Nat.succ v
      (fun _ hi => Nat.succ_lt_succ hi) hv)

/- Independent named syntax. Resolve the nearest spelling first. -/
inductive N where
  | var (y : Nat)
  | ap (f a : N)
  | quant (y : Nat) (k : Ty) (s : N)

abbrev Env := Nat → T

def extend (e : Env) (y z : Nat) : T :=
  if z = y then bound 0 else liftT (e z)

def resolve (e : Env) : N → T
  | .var y => e y
  | .ap f a => app (resolve e f) (resolve e a)
  | .quant y k s => all k (resolve (extend e y) s)

def env : List Nat → Env
  | [] => free
  | y :: ys => extend (env ys) y

def Uses (y : Nat) : N → Prop
  | .var z => z = y
  | .ap f a => Uses y f ∨ Uses y a
  | .quant _ _ s => Uses y s

def ceilingN (w : Nat → Nat) : N → Nat
  | .var y => w y
  | .ap f a => ceilingN w f + ceilingN w a
  | .quant _ _ s => ceilingN w s

theorem ceiling_ge (w : Nat → Nat) (s : N) (y : Nat) (h : Uses y s) :
    w y ≤ ceilingN w s := by
  induction s with
  | var z => exact Nat.le_of_eq (congrArg w (show z = y from h).symm)
  | ap f a ih jh =>
    cases h with
    | inl p => exact Nat.le_trans (ih p) (Nat.le_add_right _ _)
    | inr p => exact Nat.le_trans (jh p) (Nat.le_add_left _ _)
  | quant _ _ _ ih => exact ih h

theorem resolve_ren (s : N) (e d : Env) (r : Nat → Nat)
    (h : ∀ y, Uses y s → d y = ren r (e y)) :
    resolve d s = ren r (resolve e s) := by
  induction s generalizing e d r with
  | var y => exact h y rfl
  | ap f a ih jh =>
    exact congrArg₂ app (ih e d r (fun y p => h y (.inl p)))
      (jh e d r (fun y p => h y (.inr p)))
  | quant z k s ih =>
    apply congrArg (all k)
    apply ih (extend e z) (extend d z) (up r)
    intro y p
    by_cases eq : y = z
    · rw [extend, extend, ite_eq_left eq, ite_eq_left eq]
      rfl
    · rw [extend, extend, ite_eq_right eq, ite_eq_right eq, h y p]
      exact square (e y) Nat.succ r (up r) Nat.succ (fun _ => rfl)

def freshName (σ : Nat → N) (s : N) :=
  ceilingN (fun y => ceilingN id (σ y)) s + 1

theorem fresh_lift (σ : Nat → N) (s : N) (y : Nat) (h : Uses y s) (d : Env) :
    resolve (extend d (freshName σ s)) (σ y) = liftT (resolve d (σ y)) := by
  apply resolve_ren (σ y) d _ Nat.succ
  intro z p
  have hz : z < freshName σ s := Nat.lt_succ_of_le
    (Nat.le_trans (ceiling_ge id (σ y) z p) (ceiling_ge (fun i => ceilingN id (σ i)) s y h))
  exact ite_eq_right (Nat.ne_of_lt hz)

/-- Simultaneous named replacement. Always alpha-rename, even if optional. -/
def replaceN (σ : Nat → N) : N → N
  | .var y => σ y
  | .ap f a => .ap (replaceN σ f) (replaceN σ a)
  | .quant y k s =>
    let z := freshName σ s
    .quant z k (replaceN (fun i => if i = y then .var z else σ i) s)

theorem replace_correct (s : N) (σ : Nat → N) (e d : Env) (x : Nat) (v : T)
    (h : ∀ y, Uses y s → resolve d (σ y) = sub x v (e y)) :
    resolve d (replaceN σ s) = sub x v (resolve e s) := by
  induction s generalizing σ e d v with
  | var y => exact h y rfl
  | ap f a ih jh =>
    exact congrArg₂ app (ih σ e d v (fun y p => h y (.inl p)))
      (jh σ e d v (fun y p => h y (.inr p)))
  | quant y k s ih =>
    let z := freshName σ s
    apply congrArg (all k)
    apply ih (fun i => if i = y then .var z else σ i) (extend e y) (extend d z) (liftT v)
    intro i p
    by_cases eq : i = y
    · rw [ite_eq_left eq]
      change extend d z z = sub x (liftT v) (extend e y i)
      have hi : extend e y i = bound 0 := ite_eq_left eq
      rw [hi]
      change (if z = z then bound 0 else liftT (d z)) = bound 0
      exact ite_eq_left rfl
    · have hi : extend e y i = liftT (e i) := ite_eq_right eq
      rw [ite_eq_right eq, hi]
      exact (fresh_lift σ s i p d).trans
        ((congrArg liftT (h i p)).trans (ren_sub x v (e i) Nat.succ))

/-- Scan the same nearest-first binder list as env. -/
def shadow (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else shadow x ys

def namedSub (scope : List Nat) (x : Nat) (v s : N) : N :=
  if shadow x scope = true then s else
    replaceN (fun y => if y = x then v else .var y) s

theorem env_lookup (scope : List Nat) (y : Nat) :
    (shadow y scope = true ∧ ∃ i, env scope y = bound i) ∨
    (shadow y scope ≠ true ∧ env scope y = free y) := by
  induction scope with
  | nil => exact .inr ⟨Bool.false_ne_true, rfl⟩
  | cons z zs ih =>
    rw [shadow, env, extend]
    by_cases h : y = z
    · rw [ite_eq_left h, ite_eq_left h]
      exact .inl ⟨rfl, 0, rfl⟩
    rw [ite_eq_right h, ite_eq_right h]
    rcases ih with ⟨p, i, hi⟩ | ⟨p, hi⟩
    · rw [hi]
      exact .inl ⟨p, i+1, rfl⟩
    · rw [hi]
      exact .inr ⟨p, rfl⟩

theorem named_indexed_agreement (scope : List Nat) (x : Nat) (v s : N) :
    resolve (env scope) (namedSub scope x v s) =
      sub x (resolve (env scope) v) (resolve (env scope) s) := by
  rw [namedSub]
  by_cases p : shadow x scope = true
  · rw [ite_eq_left p]
    have go (u : T) (e : Env) (h : ∀ y, sub x u (e y) = e y) :
        resolve e s = sub x u (resolve e s) := by
      induction s generalizing u e with
      | var y => exact (h y).symm
      | ap f a ih jh => exact congrArg₂ app (ih u e h) (jh u e h)
      | quant z k s ih =>
        apply congrArg (all k)
        apply ih (liftT u) (extend e z)
        intro y
        rw [extend]
        split
        · rfl
        · exact (ren_sub x u (e y) Nat.succ).symm.trans (congrArg liftT (h y))
    apply go
    intro y
    rcases env_lookup scope y with ⟨_, i, hi⟩ | ⟨q, hi⟩
    · rw [hi]; rfl
    · have ne : y ≠ x := fun he => q (he.symm ▸ p)
      rw [hi, sub, ite_eq_right ne]
  · rw [ite_eq_right p]
    apply replace_correct
    intro y _
    by_cases h : y = x
    · subst y
      rcases env_lookup scope x with ⟨q, _⟩ | ⟨_, hi⟩
      · exact False.elim (p q)
      · rw [ite_eq_left rfl, hi, sub, ite_eq_left rfl]
    · rw [ite_eq_right h, resolve]
      rcases env_lookup scope y with ⟨_, i, hi⟩ | ⟨_, hi⟩
      · rw [hi]; rfl
      · rw [hi, sub, ite_eq_right h]

/-- Exact free-name accounting, including replacements that mention x. -/
theorem fv_subst (x y : Nat) (u t : T) :
    FV y (sub x u t) ↔ (FV y t ∧ y ≠ x) ∨ (FV x t ∧ FV y u) := by
  induction t generalizing u with
  | free z =>
    by_cases h : z = x
    · subst z
      rw [sub, ite_eq_left rfl]
      constructor
      · exact fun p => .inr ⟨rfl, p⟩
      · rintro (⟨e, ne⟩ | ⟨_, p⟩)
        · exact False.elim (ne (Eq.symm (show x = y from e)))
        · exact p
    · rw [sub, ite_eq_right h]
      constructor
      · exact fun e => .inl ⟨e, fun k => h ((show z = y from e).trans k)⟩
      · rintro (⟨e, _⟩ | ⟨e, _⟩)
        · exact e
        · exact False.elim (h e)
  | bound i =>
    constructor
    · exact fun h => False.elim h
    · exact fun h => h.elim And.left And.left
  | app f a ih jh =>
    refine (or_congr (ih u) (jh u)).trans ?_
    constructor
    · rintro ((⟨p, k⟩ | ⟨p, k⟩) | (⟨p, k⟩ | ⟨p, k⟩))
      · exact .inl ⟨.inl p, k⟩
      · exact .inr ⟨.inl p, k⟩
      · exact .inl ⟨.inr p, k⟩
      · exact .inr ⟨.inr p, k⟩
    · rintro (⟨p, k⟩ | ⟨p, k⟩)
      · exact Or.elim p (fun q => .inl (.inl ⟨q, k⟩)) (fun q => .inr (.inl ⟨q, k⟩))
      · exact Or.elim p (fun q => .inl (.inr ⟨q, k⟩)) (fun q => .inr (.inr ⟨q, k⟩))
  | all a t ih =>
    exact (ih (liftT u)).trans (or_congr Iff.rfl (and_congr Iff.rfl (fv_ren y Nat.succ u)))

/-- Composition up to equality after resolving binders. Freshness concerns
    free occurrences in the enclosing scope, not every written name. -/
theorem named_composition (scope : List Nat) (x y : Nat) (u v t : N)
    (ne : x ≠ y) (fresh : ¬ FV x (resolve (env scope) v)) :
    resolve (env scope) (namedSub scope y v (namedSub scope x u t)) =
    resolve (env scope) (namedSub scope x (namedSub scope y v u)
      (namedSub scope y v t)) := by
  simp only [named_indexed_agreement]
  exact subst_composition x y _ _ _ ne fresh

/-- The partial-relation counterexample in test_composition.py.
    x = 0, P = 1, enclosing a = 2, R = 3. The inner a shadows the outer a.
    Reversing the order also replaces the x introduced by R x. -/
theorem named_composition_counterexample :
    let t := N.quant 2 Ty.ind (.ap (.var 1) (.var 0))
    let u := N.var 2
    let v := N.ap (.var 3) (.var 0)
    resolve (env [2]) (namedSub [2] 1 v (namedSub [2] 0 u t)) ≠
    resolve (env [2]) (namedSub [2] 0 (namedSub [2] 1 v u)
      (namedSub [2] 1 v t)) := by
  dsimp only
  simp only [named_indexed_agreement]
  change T.all Ty.ind (app (app (free 3) (free 0)) (bound 1)) ≠
    T.all Ty.ind (app (app (free 3) (bound 1)) (bound 1))
  intro h
  cases h

/-- Both unequal outputs are propositions in the same contexts. The outer
    individual is at index zero before crossing the inner quantifier. -/
theorem composition_outputs_typed
    (hx : G 0 = some Ty.ind)
    (hr : G 3 = some (.arr .ind (.arr .ind .prop)))
    (ha : B 0 = some Ty.ind) :
    let t := N.quant 2 Ty.ind (.ap (.var 1) (.var 0))
    let u := N.var 2
    let v := N.ap (.var 3) (.var 0)
    Has G B (resolve (env [2]) (namedSub [2] 1 v (namedSub [2] 0 u t))) .prop ∧
    Has G B (resolve (env [2]) (namedSub [2] 0 (namedSub [2] 1 v u)
      (namedSub [2] 1 v t))) .prop := by
  dsimp only
  simp only [named_indexed_agreement]
  have outer : Has G (push Ty.ind B) (bound 1) Ty.ind := Has.idx ha
  have rel : Has G (push Ty.ind B) (free 3) (.arr .ind (.arr .ind .prop)) := Has.var hr
  exact ⟨Has.quant (Has.ap (Has.ap rel (Has.var hx)) outer),
         Has.quant (Has.ap (Has.ap rel outer) outer)⟩

/-- Transport indexed preservation to named substitution in a fixed scope. -/
theorem named_preserves_typing {scope : List Nat} {s v : N}
    (hs : Has G B (resolve (env scope) s) a) (hx : G x = some b)
    (hv : Has G B (resolve (env scope) v) b) :
    Has G B (resolve (env scope) (namedSub scope x v s)) a := by
  rw [named_indexed_agreement]
  exact subst_preserves_typing hs hx hv

/-- Type preservation along both paths does not require the freshness
    hypothesis needed to equate the endpoints. Include the updated argument. -/
theorem composition_paths_typed {scope : List Nat} {s w v : N}
    {y : Nat} {c : Ty}
    (hs : Has G B (resolve (env scope) s) a)
    (hx : G x = some b) (hw : Has G B (resolve (env scope) w) b)
    (hy : G y = some c) (hv : Has G B (resolve (env scope) v) c) :
    Has G B (resolve (env scope) (namedSub scope x w s)) a ∧
    Has G B (resolve (env scope) (namedSub scope y v s)) a ∧
    Has G B (resolve (env scope) (namedSub scope y v w)) b ∧
    Has G B (resolve (env scope) (namedSub scope y v (namedSub scope x w s))) a ∧
    Has G B (resolve (env scope) (namedSub scope x (namedSub scope y v w)
      (namedSub scope y v s))) a := by
  have left := named_preserves_typing hs hx hw
  have right := named_preserves_typing hs hy hv
  have arg := named_preserves_typing hw hy hv
  exact ⟨left, right, arg, named_preserves_typing left hy hv,
    named_preserves_typing right hx arg⟩

/-- The partial-relation example starts well typed, stays well typed at
    each step, and still ends with distinct resolved propositions. -/
theorem composition_path_example
    (hx : G 0 = some Ty.ind) (hp : G 1 = some (.arr .ind .prop))
    (hr : G 3 = some (.arr .ind (.arr .ind .prop)))
    (ha : B 0 = some Ty.ind) :
    let t := N.quant 2 Ty.ind (.ap (.var 1) (.var 0))
    let u := N.var 2
    let v := N.ap (.var 3) (.var 0)
    let e := env [2]
    let l := namedSub [2] 1 v (namedSub [2] 0 u t)
    let r := namedSub [2] 0 (namedSub [2] 1 v u) (namedSub [2] 1 v t)
    Has G B (resolve e t) .prop ∧
    Has G B (resolve e (namedSub [2] 0 u t)) .prop ∧
    Has G B (resolve e (namedSub [2] 1 v t)) .prop ∧
    Has G B (resolve e (namedSub [2] 1 v u)) .ind ∧
    Has G B (resolve e l) .prop ∧ Has G B (resolve e r) .prop ∧
    resolve e l ≠ resolve e r := by
  intro t u v e l r
  have ht : Has G B (resolve (env [2]) t) .prop :=
    Has.quant (Has.ap (Has.var hp) (Has.var hx))
  have hu : Has G B (resolve (env [2]) u) .ind := Has.idx ha
  have hv : Has G B (resolve (env [2]) v) (.arr .ind .prop) :=
    Has.ap (Has.var hr) (Has.var hx)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := composition_paths_typed ht hx hu hp hv
  exact ⟨ht, h₁, h₂, h₃, h₄, h₅, named_composition_counterexample⟩

private theorem lift_free_iff (w : T) (x : Nat) :
    liftT w = free x ↔ w = free x := by
  constructor
  · intro h
    cases w with
    | free => exact h
    | bound | app | all => cases h
  · intro h
    cases h
    rfl

/-- A substitution fixes its input exactly when any occurrence of the
    target forces its replacement to be the same free variable. -/
theorem sub_fixed_iff (x : Nat) (w v : T) :
    sub x w v = v ↔ (FV x v → w = free x) := by
  induction v generalizing w with
  | free z =>
    by_cases e : z = x
    · subst z
      rw [sub, ite_eq_left rfl]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · rw [sub, ite_eq_right e]
      exact ⟨fun _ h => False.elim (e h), fun _ => rfl⟩
  | bound => exact ⟨fun _ h => False.elim h, fun _ => rfl⟩
  | app f a ih jh =>
    constructor
    · intro h occ
      have pair := T.app.inj h
      exact Or.elim occ ((ih w).mp pair.1) ((jh w).mp pair.2)
    · intro h
      exact congrArg₂ app ((ih w).mpr (fun p => h (.inl p)))
        ((jh w).mpr (fun p => h (.inr p)))
  | all k t ih =>
    exact ⟨fun h p => (lift_free_iff w x).mp ((ih (liftT w)).mp (T.all.inj h).2 p),
      fun h => congrArg (all k) ((ih (liftT w)).mpr
        (fun p => (lift_free_iff w x).mpr (h p)))⟩

/-- For distinct targets, the only possible discrepancy is at a free y
    in t, when the inserted v itself contains a free x. -/
theorem composition_iff (x y : Nat) (u v t : T) (ne : x ≠ y) :
    sub y v (sub x u t) = sub x (sub y v u) (sub y v t) ↔
    (FV y t → FV x v → sub y v u = free x) := by
  induction t generalizing u v with
  | free z =>
    by_cases hx : z = x
    · subst z
      rw [sub, ite_eq_left rfl, sub, ite_eq_right ne, sub, ite_eq_left rfl]
      exact ⟨fun _ h => False.elim (ne h), fun _ => rfl⟩
    by_cases hy : z = y
    · subst z
      rw [sub, ite_eq_right hx, sub, ite_eq_left rfl]
      exact ⟨fun h _ => (sub_fixed_iff x _ v).mp h.symm,
        fun h => ((sub_fixed_iff x _ v).mpr (h rfl)).symm⟩
    · rw [sub, ite_eq_right hx, sub, ite_eq_right hy, sub, ite_eq_right hx]
      exact ⟨fun _ h => False.elim (hy h), fun _ => rfl⟩
  | bound => exact ⟨fun _ h => False.elim h, fun _ => rfl⟩
  | app f a ih jh =>
    constructor
    · intro h occ
      have pair := T.app.inj h
      exact Or.elim occ ((ih u v).mp pair.1) ((jh u v).mp pair.2)
    · intro h
      exact congrArg₂ app ((ih u v).mpr (fun p => h (.inl p)))
        ((jh u v).mpr (fun p => h (.inr p)))
  | all k t ih =>
    have step := ih (liftT u) (liftT v)
    rw [← ren_sub y v u Nat.succ] at step
    constructor
    · intro h p q
      exact (lift_free_iff _ x).mp (step.mp (T.all.inj h).2 p ((fv_ren x Nat.succ v).mpr q))
    · intro h
      exact congrArg (all k) (step.mpr (fun p q =>
        (lift_free_iff _ x).mpr (h p ((fv_ren x Nat.succ v).mp q))))

/-- Exact composition criterion for names, with equality and occurrence
    interpreted after resolving all binders in the same enclosing scope. -/
theorem named_composition_iff (scope : List Nat) (x y : Nat) (u v t : N)
    (ne : x ≠ y) :
    resolve (env scope) (namedSub scope y v (namedSub scope x u t)) =
      resolve (env scope) (namedSub scope x (namedSub scope y v u)
        (namedSub scope y v t)) ↔
    (FV y (resolve (env scope) t) → FV x (resolve (env scope) v) →
      resolve (env scope) (namedSub scope y v u) = free x) := by
  simp only [named_indexed_agreement]
  exact composition_iff x y _ _ _ ne

private theorem undo_ren (t : T) (r s : Nat → Nat) (h : ∀ i, r (s i) = i) :
    ren r (ren s t) = t := by
  induction t generalizing r s with
  | free => rfl
  | bound i => exact congrArg bound (h i)
  | app f a ih jh => exact congrArg₂ app (ih r s h) (jh r s h)
  | all k t ih =>
    apply congrArg (all k)
    apply ih (up r) (up s)
    intro i
    cases i with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (h n)

/-- Two values give the same substitution exactly when a free occurrence
    of the target would force the values to coincide. -/
theorem sub_values_iff (x : Nat) (u v t : T) :
    sub x u t = sub x v t ↔ (FV x t → u = v) := by
  induction t generalizing u v with
  | free z =>
    by_cases e : z = x
    · subst z
      rw [sub, sub, ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · rw [sub, sub, ite_eq_right e, ite_eq_right e]
      exact ⟨fun _ h => False.elim (e h), fun _ => rfl⟩
  | bound => exact ⟨fun _ h => False.elim h, fun _ => rfl⟩
  | app f a ih jh =>
    constructor
    · intro h occ
      have pair := T.app.inj h
      exact Or.elim occ ((ih u v).mp pair.1) ((jh u v).mp pair.2)
    · intro h
      exact congrArg₂ app ((ih u v).mpr (fun p => h (.inl p)))
        ((jh u v).mpr (fun p => h (.inr p)))
  | all k t ih =>
    constructor
    · intro h p
      have e := (ih (liftT u) (liftT v)).mp (T.all.inj h).2 p
      have undo (a : T) : ren Nat.pred (liftT a) = a :=
        undo_ren a Nat.pred Nat.succ (fun _ => rfl)
      exact (undo u).symm.trans ((congrArg (ren Nat.pred) e).trans (undo v))
    · intro h
      exact congrArg (all k) ((ih (liftT u) (liftT v)).mpr
        (fun p => congrArg liftT (h p)))

theorem sub_twice (x : Nat) (u v t : T) :
    sub x v (sub x u t) = sub x (sub x v u) t := by
  induction t generalizing u v with
  | free z =>
    by_cases e : z = x
    · subst z
      rw [sub, ite_eq_left rfl, sub, ite_eq_left rfl]
    · rw [sub, ite_eq_right e, sub, ite_eq_right e, sub, ite_eq_right e]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app (ih u v) (jh u v)
  | all k t ih =>
    have e := ih (liftT u) (liftT v)
    rw [← ren_sub x v u Nat.succ] at e
    exact congrArg (all k) e

/-- The repeated-target counterpart of composition_iff. -/
theorem repeated_target_iff (x : Nat) (u v t : T) :
    sub x v (sub x u t) = sub x (sub x v u) (sub x v t) ↔
    (FV x t → sub x v u = sub x (sub x v u) v) := by
  rw [sub_twice x u v t, sub_twice x v (sub x v u) t]
  exact sub_values_iff x _ _ t

theorem named_repeated_target_iff (scope : List Nat) (x : Nat) (u v t : N) :
    resolve (env scope) (namedSub scope x v (namedSub scope x u t)) =
      resolve (env scope) (namedSub scope x (namedSub scope x v u)
        (namedSub scope x v t)) ↔
    (FV x (resolve (env scope) t) →
      resolve (env scope) (namedSub scope x v u) =
      resolve (env scope) (namedSub scope x (namedSub scope x v u) v)) := by
  simp only [named_indexed_agreement]
  exact repeated_target_iff x _ _ _

/-- Two partial applications of the same binary relation have the
    predicate type expected by P. Repeating P as target still allows
    different results, even under a well-typed shadowing quantifier.
    Names: x = 0, P = 1, a = 2, R = 3. -/
theorem repeated_predicate_typed
    (hx : G 0 = some Ty.ind) (hp : G 1 = some (.arr .ind .prop))
    (hr : G 3 = some (.arr .ind (.arr .ind .prop)))
    (ha : B 0 = some Ty.ind) :
    let t := N.quant 2 Ty.ind (.ap (.var 1) (.var 2))
    let u := N.ap (.var 3) (.var 2)
    let v := N.ap (.var 3) (.var 0)
    let e := env [2]
    let l := namedSub [2] 1 v (namedSub [2] 1 u t)
    let r := namedSub [2] 1 (namedSub [2] 1 v u) (namedSub [2] 1 v t)
    Has G B (resolve e t) .prop ∧
    Has G B (resolve e u) (.arr .ind .prop) ∧
    Has G B (resolve e v) (.arr .ind .prop) ∧
    Has G B (resolve e l) .prop ∧ Has G B (resolve e r) .prop ∧
    resolve e l ≠ resolve e r := by
  intro t u v e l r
  have localA : Has G (push Ty.ind B) (bound 0) Ty.ind := Has.idx rfl
  have outerA : Has G B (bound 0) Ty.ind := Has.idx ha
  have ht : Has G B (resolve (env [2]) t) .prop :=
    Has.quant (Has.ap (Has.var hp) localA)
  have hu : Has G B (resolve (env [2]) u) (.arr .ind .prop) :=
    Has.ap (Has.var hr) outerA
  have hv : Has G B (resolve (env [2]) v) (.arr .ind .prop) :=
    Has.ap (Has.var hr) (Has.var hx)
  obtain ⟨_, _, _, hl, hr'⟩ := composition_paths_typed ht hp hu hp hv
  refine ⟨ht, hu, hv, hl, hr', ?_⟩
  change resolve (env [2]) (namedSub [2] 1 v (namedSub [2] 1 u t)) ≠
    resolve (env [2]) (namedSub [2] 1 (namedSub [2] 1 v u) (namedSub [2] 1 v t))
  simp only [named_indexed_agreement]
  change T.all Ty.ind (app (app (free 3) (bound 1)) (bound 0)) ≠
    T.all Ty.ind (app (app (free 3) (free 0)) (bound 0))
  intro bad
  cases bad

/-- An enclosing list of names suffices for index bounds. No typing
    assumptions are needed, even if the list repeats a name. -/
theorem resolve_scoped (scope : List Nat) (t : N) :
    Scoped scope.length (resolve (env scope) t) := by
  induction t generalizing scope with
  | var z =>
    change Scoped scope.length (env scope z)
    induction scope with
    | nil => exact True.intro
    | cons y ys ih =>
      rw [env, extend]
      by_cases h : z = y
      · rw [ite_eq_left h]
        exact Nat.zero_lt_succ _
      · rw [ite_eq_right h]
        exact ren_scope ys.length (ys.length + 1) Nat.succ (env ys z)
          (fun _ hi => Nat.succ_lt_succ hi) ih
  | ap f a ih jh => exact ⟨ih scope, jh scope⟩
  | quant y k t ih => exact ih (y :: scope)

/-- A binder for the target shields its whole body. The named syntax may
    change by alpha conversion, hence we compare resolved terms. -/
theorem shadowed_quant (scope : List Nat) (x : Nat) (k : Ty) (v body : N) :
    resolve (env scope) (namedSub scope x v (.quant x k body)) =
      resolve (env scope) (.quant x k body) := by
  rw [named_indexed_agreement]
  change all k (sub x (liftT (resolve (env scope) v))
    (resolve (env (x :: scope)) body)) = all k (resolve (env (x :: scope)) body)
  apply congrArg (all k)
  have noFree : ¬ FV x (resolve (env (x :: scope)) body) := by
    -- In the extended scope the name x resolves to index zero. Agreement
    -- says replacing x by that index fixes the body, ruling out free x.
    have same := named_indexed_agreement (x :: scope) x (.var x) body
    have shield : shadow x (x :: scope) = true := by rw [shadow, ite_eq_left rfl]
    have zero : resolve (env (x :: scope)) (.var x) = bound 0 := by
      rw [resolve, env, extend, ite_eq_left rfl]
    rw [namedSub, ite_eq_left shield, zero] at same
    intro occ
    have bad := (sub_fixed_iff x (bound 0) _).mp same.symm occ
    cases bad
  exact subst_absent x _ _ noFree

/-- Even two arbitrary replacements leave the bound predicate untouched.
    Only the outer individual's type is used, with no free predicate entry. -/
theorem shadowed_predicate_paths (u v : N) (ha : B 0 = some Ty.ind) :
    let t := N.quant 1 (.arr .ind .prop) (.ap (.var 1) (.var 2))
    let l := namedSub [2] 1 v (namedSub [2] 1 u t)
    let r := namedSub [2] 1 (namedSub [2] 1 v u) (namedSub [2] 1 v t)
    let result := all (.arr .ind .prop) (app (bound 0) (bound 1))
    resolve (env [2]) l = result ∧ resolve (env [2]) r = result ∧
      Scoped 1 result ∧ Has G B result .prop := by
  intro t l r result
  have fixed (w : N) : resolve (env [2]) (namedSub [2] 1 w t) = result :=
    shadowed_quant [2] 1 (.arr .ind .prop) w (.ap (.var 1) (.var 2))
  have twice (w z : N) :
      resolve (env [2]) (namedSub [2] 1 z (namedSub [2] 1 w t)) = result := by
    rw [named_indexed_agreement, fixed w]
    rfl
  have fn : Has G (push (.arr .ind .prop) B) (bound 0) (.arr .ind .prop) := Has.idx rfl
  have arg : Has G (push (.arr .ind .prop) B) (bound 1) .ind := Has.idx ha
  exact ⟨twice u v, twice v (namedSub [2] 1 v u), resolve_scoped [2] t, Has.quant (Has.ap fn arg)⟩

/-- Nearest binder first. A free declaration is used only after the
    entire lexical scope has been searched. -/
abbrev Lexical := List (Nat × Ty)

def lookupName (g : Ctx) (x : Nat) : Lexical → Option Ty
  | [] => g x
  | (y,k) :: rest => if x = y then some k else lookupName g x rest

def boundTypes : Lexical → Ctx
  | [] => fun _ => none
  | (_,k) :: rest => push k (boundTypes rest)

def binderNames (l : Lexical) := l.map Prod.fst

/-- Validate the entire free signature before inspecting a term. The
    lexical stack itself permits repeated names. -/
def readFree (ds : Lexical) : Option Ctx :=
  if (binderNames ds).Nodup then some (fun x => lookupName (fun _ => none) x ds)
  else none

theorem free_decl_reject (ds : Lexical) :
    readFree ds = none ↔ ¬ (binderNames ds).Nodup := by
  unfold readFree
  split
  · rename_i ok
    exact ⟨(fun h => by cases h), fun bad => False.elim (bad ok)⟩
  · rename_i bad
    exact ⟨fun _ => bad, fun _ => rfl⟩

private theorem name_of_entry {ds : Lexical} {x : Nat} {a : Ty}
    (h : (x,a) ∈ ds) : x ∈ binderNames ds := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem free_decl_lookup {ds : Lexical} {g : Ctx} {x : Nat} {a : Ty}
    (ok : readFree ds = some g) : g x = some a ↔ (x,a) ∈ ds := by
  unfold readFree at ok
  split at ok
  · rename_i unique
    cases ok
    change lookupName (fun _ => none) x ds = some a ↔ (x,a) ∈ ds
    induction ds with
    | nil => exact ⟨(fun h => by cases h), fun h => by cases h⟩
    | cons head rest ih =>
      obtain ⟨y,b⟩ := head
      change List.Pairwise (· ≠ ·) (y :: binderNames rest) at unique
      cases unique with
      | cons fresh tail =>
        change (if x = y then some b else lookupName (fun _ => none) x rest) = some a ↔ _
        split
        · rename_i e
          subst y
          constructor
          · intro h
            cases h
            exact .head _
          · intro h
            cases h with
            | head => rfl
            | tail _ hm => exact False.elim (fresh x (name_of_entry hm) rfl)
        · rename_i ne
          constructor
          · intro h
            exact .tail _ ((ih tail).mp h)
          · intro h
            cases h with
            | head => exact False.elim (ne rfl)
            | tail _ hm => exact (ih tail).mpr hm
  · cases ok

theorem free_decl_examples :
    readFree [(0,.ind),(1,.prop),(0,.ind)] = none ∧
    readFree [(0,.ind),(0,.prop)] = none ∧
    lookupName (fun _ => none) 0 [(0,.ind),(0,.prop)] = some .ind :=
  ⟨rfl, rfl, rfl⟩

/-- Direct named typing. None of the constructors refers to indices. -/
inductive NamedHas (g : Ctx) : Lexical → N → Ty → Prop where
  | var {l x a} : lookupName g x l = some a → NamedHas g l (.var x) a
  | ap {l f s a b} : NamedHas g l f (.arr a b) → NamedHas g l s a →
      NamedHas g l (.ap f s) b
  | quant {l x k s} : NamedHas g ((x,k) :: l) s .prop →
      NamedHas g l (.quant x k s) .prop

theorem lookup_resolution (g : Ctx) (l : Lexical) (x : Nat) (k : Ty) :
    lookupName g x l = some k ↔
      Has g (boundTypes l) (env (binderNames l) x) k := by
  induction l with
  | nil =>
    change g x = some k ↔ Has g (boundTypes []) (free x) k
    constructor
    · exact fun h => Has.var h
    · intro h
      cases h with
      | var eqn => exact eqn
  | cons pair rest ih =>
    obtain ⟨y, a⟩ := pair
    change (if x = y then some a else lookupName g x rest) = some k ↔
      Has g (push a (boundTypes rest)) (extend (env (binderNames rest)) y x) k
    rw [extend]
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e]
      constructor
      · exact fun h => Has.idx h
      · intro h
        cases h with
        | idx eqn => exact eqn
    · rw [ite_eq_right e, ite_eq_right e]
      constructor
      · intro h
        exact ren_ty (ih.mp h) Nat.succ (push a (boundTypes rest)) (fun _ => rfl)
      · intro h
        apply ih.mpr
        rcases env_lookup (binderNames rest) x with ⟨_, i, hi⟩ | ⟨_, hi⟩
        · rw [hi] at h ⊢
          change Has g _ (bound (i+1)) k at h
          cases h with
          | idx eqn => exact Has.idx eqn
        · rw [hi] at h ⊢
          change Has g _ (free x) k at h
          cases h with
          | var eqn => exact Has.var eqn

/-- Resolution both preserves and reflects the simple typing judgement. -/
theorem resolve_typing (g : Ctx) (l : Lexical) (s : N) (k : Ty) :
    NamedHas g l s k ↔ Has g (boundTypes l) (resolve (env (binderNames l)) s) k := by
  induction s generalizing l k with
  | var x =>
    constructor
    · intro h
      cases h with
      | var eqn => exact (lookup_resolution g l x k).mp eqn
    · exact fun h => NamedHas.var ((lookup_resolution g l x k).mpr h)
  | ap f s ih jh =>
    rw [resolve]
    constructor
    · intro h
      cases h with
      | ap hf hs => exact Has.ap ((ih l _).mp hf) ((jh l _).mp hs)
    · intro h
      cases h with
      | ap hf hs => exact NamedHas.ap ((ih l _).mpr hf) ((jh l _).mpr hs)
  | quant x a body ih =>
    rw [resolve]
    constructor
    · intro h
      cases h with
      | quant hb => exact Has.quant ((ih ((x,a) :: l) .prop).mp hb)
    · intro h
      cases h with
      | quant hb => exact NamedHas.quant ((ih ((x,a) :: l) .prop).mpr hb)

theorem named_sub_typed {l : Lexical} {s v : N}
    (hs : NamedHas G l s a) (hx : G x = some b) (hv : NamedHas G l v b) :
    NamedHas G l (namedSub (binderNames l) x v s) a :=
  (resolve_typing G l _ a).mpr
    (named_preserves_typing ((resolve_typing G l s a).mp hs) hx
      ((resolve_typing G l v b).mp hv))

/-- The substitution target is checked in the accepted free declarations
    even if a binder of another type shadows it in the term. -/
theorem free_decl_sub {ds l : Lexical} {s v : N}
    (ok : readFree ds = some G) (hs : NamedHas G l s a)
    (entry : (x,b) ∈ ds) (hv : NamedHas G l v b) :
    NamedHas G l (namedSub (binderNames l) x v s) a :=
  named_sub_typed hs ((free_decl_lookup ok).mpr entry) hv

#print axioms free_decl_sub

/-- Match test_nearest_binder_controls_replacement_type. The nearest z
    has type individual. Reversing the two entries makes z a predicate.
    The quantifier inside t must not capture the replacement. -/
theorem nearest_binder_example (hx : G 0 = some Ty.ind)
    (hp : G 1 = some (.arr .ind .prop)) :
    let predTy := Ty.arr .ind .prop
    let l : Lexical := [(2, Ty.ind), (2, predTy)]
    let rev : Lexical := [(2, predTy), (2, Ty.ind)]
    let t := N.quant 2 predTy (.ap (.var 1) (.var 0))
    let result := namedSub (binderNames l) 0 (.var 2) t
    NamedHas G l result .prop ∧
    resolve (env (binderNames l)) result = all predTy (app (free 1) (bound 1)) ∧
    ¬ NamedHas G rev (.var 2) .ind := by
  intro predTy l rev t result
  have ht : NamedHas G l t .prop :=
    NamedHas.quant (NamedHas.ap (NamedHas.var hp) (NamedHas.var hx))
  have hv : NamedHas G l (.var 2) .ind := NamedHas.var rfl
  refine ⟨named_sub_typed ht hx hv, ?_, ?_⟩
  · exact named_indexed_agreement (binderNames l) 0 (.var 2) t
  · intro bad
    cases bad with
    | var h =>
      have impossible : Ty.arr Ty.ind Ty.prop = Ty.ind := Option.some.inj h
      cases impossible

-- Direct membership proofs keep the result independent of propext.
private theorem entry_cons {α : Type} {a b : α} {l : List α} :
    a ∈ b :: l ↔ a = b ∨ a ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact .inl rfl
    | tail _ t => exact .inr t
  · rintro (e | t)
    · cases e
      exact .head _
    · exact .tail _ t

private theorem perm_entry {α : Type} {ds es : List α} {a : α}
    (p : ds.Perm es) : a ∈ ds ↔ a ∈ es := by
  induction p with
  | nil => exact Iff.rfl
  | cons _ _ ih =>
    exact entry_cons.trans ((or_congr Iff.rfl ih).trans entry_cons.symm)
  | swap x y l =>
    have exchange (u v : α) : a ∈ u :: v :: l → a ∈ v :: u :: l := by
      intro h
      rcases entry_cons.mp h with e | t
      · exact .tail _ (entry_cons.mpr (.inl e))
      · rcases entry_cons.mp t with e | r
        · exact entry_cons.mpr (.inl e)
        · exact .tail _ (.tail _ r)
    exact ⟨exchange _ _, exchange _ _⟩
  | trans _ _ ih jh => exact ih.trans jh

private theorem perm_unique {xs ys : List Nat} (p : xs.Perm ys) :
    xs.Nodup → ys.Nodup := by
  induction p with
  | nil => exact id
  | cons x p ih =>
    intro ok
    cases ok with
    | cons fresh rest =>
      exact List.Pairwise.cons (fun y hy => fresh y ((perm_entry p).mpr hy)) (ih rest)
  | swap x y l =>
    intro ok
    cases ok with
    | cons fy rest =>
      cases rest with
      | cons fx tail =>
        constructor
        · intro z hz
          rcases entry_cons.mp hz with e | h
          · subst z
            exact fun eq => fy x (.head _) eq.symm
          · exact fx z h
        · exact List.Pairwise.cons (fun z h => fy z (.tail _ h)) tail
  | trans _ _ ih jh => exact fun ok => jh (ih ok)

private theorem perm_names {ds es : Lexical} (p : ds.Perm es) :
    (binderNames ds).Perm (binderNames es) ∧ (binderNames es).Perm (binderNames ds) := by
  induction p with
  | nil => exact ⟨.nil, .nil⟩
  | cons z _ ih => exact ⟨.cons z.1 ih.1, .cons z.1 ih.2⟩
  | swap u v l => exact ⟨.swap u.1 v.1 (binderNames l), .swap v.1 u.1 (binderNames l)⟩
  | trans _ _ ih jh => exact ⟨.trans ih.1 jh.1, .trans jh.2 ih.2⟩

/-- Reordering cannot hide a duplicate or invalidate an accepted input. -/
theorem perm_reject {ds es : Lexical} (p : ds.Perm es) :
    readFree ds = none ↔ readFree es = none := by
  obtain ⟨q, back⟩ := perm_names p
  refine (free_decl_reject ds).trans (Iff.trans ?_ (free_decl_reject es).symm)
  exact ⟨fun bad ok => bad (perm_unique back ok), fun bad ok => bad (perm_unique q ok)⟩

/-- Only the free declarations may move. The binder stack is fixed. -/
theorem perm_lookup {ds es : Lexical} {g h : Ctx}
    (p : ds.Perm es) (dg : readFree ds = some g) (eh : readFree es = some h)
    (l : Lexical) (x : Nat) (k : Ty) :
    lookupName g x l = some k ↔ lookupName h x l = some k := by
  induction l with
  | nil => exact (free_decl_lookup dg).trans ((perm_entry p).trans (free_decl_lookup eh).symm)
  | cons head rest ih =>
    obtain ⟨y,b⟩ := head
    change (if x = y then some b else lookupName g x rest) = some k ↔
      (if x = y then some b else lookupName h x rest) = some k
    split
    · exact Iff.rfl
    · exact ih

theorem perm_named {ds es l : Lexical} {g h : Ctx} {s : N}
    (p : ds.Perm es) (dg : readFree ds = some g) (eh : readFree es = some h)
    (hs : NamedHas g l s a) : NamedHas h l s a := by
  induction hs with
  | var hv => exact .var ((perm_lookup p dg eh _ _ _).mp hv)
  | ap _ _ hf ht => exact .ap hf ht
  | quant _ ih => exact .quant ih

/-- Check inputs in one signature and type the output in another. -/
theorem perm_sub {ds es l : Lexical} {g h : Ctx} {s v : N}
    (p : ds.Perm es) (dg : readFree ds = some g) (eh : readFree es = some h)
    (hs : NamedHas g l s a) (entry : (x,b) ∈ ds) (hv : NamedHas g l v b) :
    NamedHas h l (namedSub (binderNames l) x v s) a :=
  perm_named p dg eh (free_decl_sub dg hs entry hv)

theorem perm_sub_exists {ds es l : Lexical} {g : Ctx} {s v : N}
    (p : ds.Perm es) (dg : readFree ds = some g)
    (hs : NamedHas g l s a) (entry : (x,b) ∈ ds) (hv : NamedHas g l v b) :
    ∃ h, readFree es = some h ∧ NamedHas h l (namedSub (binderNames l) x v s) a := by
  cases eh : readFree es with
  | none =>
    have impossible := (perm_reject p).mpr eh
    rw [dg] at impossible
    cases impossible
  | some h => exact ⟨h, rfl, perm_sub p dg eh hs entry hv⟩

end M2

#print axioms M2.nearest_binder_example

#print axioms M2.lookup_resolution
#print axioms M2.resolve_typing
#print axioms M2.named_sub_typed

#print axioms M2.resolve_scoped
#print axioms M2.shadowed_quant
#print axioms M2.shadowed_predicate_paths

#print axioms M2.repeated_predicate_typed

#print axioms M2.sub_values_iff
#print axioms M2.sub_twice
#print axioms M2.repeated_target_iff
#print axioms M2.named_repeated_target_iff

#print axioms M2.named_composition_iff

#print axioms M2.sub_fixed_iff
#print axioms M2.composition_iff

#print axioms M2.named_preserves_typing
#print axioms M2.composition_paths_typed
#print axioms M2.composition_path_example

#print axioms M2.composition_outputs_typed

#print axioms M2.named_composition
#print axioms M2.named_composition_counterexample

#print axioms M2.subst_identity
#print axioms M2.subst_absent
#print axioms M2.subst_composition
#print axioms M2.subst_preserves_typing
#print axioms M2.subst_preserves_scope
#print axioms M2.named_indexed_agreement
#print axioms M2.fv_subst
#print axioms M2.ren_sub
#print axioms M2.square
#print axioms M2.env_lookup
#print axioms M2.fresh_lift
#print axioms M2.replace_correct
#print axioms M2.namedSub
#print axioms M2.resolve_ren
#print axioms M2.ceiling_ge
#print axioms M2.fv_ren

#print axioms M2.free_decl_reject
#print axioms M2.free_decl_lookup
#print axioms M2.free_decl_examples

#print axioms M2.perm_lookup
#print axioms M2.perm_named
#print axioms M2.perm_sub

#print axioms M2.perm_reject
#print axioms M2.perm_sub_exists

/- The two-binder probe from test_two_binders.py.
   Before the crossings, y, R and implication have indices 0, 1 and 2.
   Implication is a parameter of the syntax experiment. -/
namespace M2.TwoBinder
open T

def matrix (f : T) : T :=
  .all .ind (.all .ind (app (app (bound 4) (app f (bound 1))) (app f (bound 0))))

def resultAt (i : Nat) := matrix (app (bound 3) (bound i))

theorem exact_tree :
    sub 0 (app (bound 1) (bound 0)) (matrix (free 0)) = resultAt 2 := rfl

def outer : Ctx :=
  push .ind (push (.arr .ind (.arr .ind .prop))
    (push (.arr .prop (.arr .prop .prop)) (fun _ => none)))

theorem typed (i : Nat) (hi : push .ind (push .ind outer) i = some .ind) :
    Has (fun _ => none) outer (resultAt i) .prop := by
  let B := push .ind (push .ind outer)
  let G : Ctx := fun _ => none
  have rel : Has G B (bound 3) (.arr .ind (.arr .ind .prop)) := .idx rfl
  have fn : Has G B (app (bound 3) (bound i)) (.arr .ind .prop) := .ap rel (.idx hi)
  have impl : Has G B (bound 4) (.arr .prop (.arr .prop .prop)) := .idx rfl
  exact .quant (.quant (.ap (.ap impl (.ap fn (.idx rfl))) (.ap fn (.idx rfl))))

theorem all_three :
    Has (fun _ => none) outer (resultAt 2) .prop ∧
    Has (fun _ => none) outer (resultAt 1) .prop ∧
    Has (fun _ => none) outer (resultAt 0) .prop :=
  ⟨typed 2 rfl, typed 1 rfl, typed 0 rfl⟩

-- Semantic readings of the three trees, with implication interpreted as →.
variable {α : Type} (R : α → α → Prop)
def intended (y : α) := ∀ u v, R y u → R y v
def first := ∀ u v, R u u → R u v
def second := ∀ u v, R v u → R v v

theorem both_iff : (first R ∧ second R) ↔ ∀ y, intended R y := by
  constructor
  · intro h y u v hyu
    exact h.1 y v (h.2 u y hyu)
  · intro h
    exact ⟨fun u v => h u u v, fun u v => h v u v⟩

-- A single off-diagonal edge makes the first capture vacuously true.
-- A single diagonal edge makes the second true.
theorem separate :
    (∃ S : Bool → Bool → Prop, first S ∧ ¬ intended S true) ∧
    (∃ S : Bool → Bool → Prop, second S ∧ ¬ intended S true) := by
  constructor
  · refine ⟨fun a b => a = true ∧ b = false, ?_, ?_⟩
    · intro u v h
      have bad : true = false := h.1.symm.trans h.2
      cases bad
    · intro h
      have bad : true = false := (h false true ⟨rfl, rfl⟩).2
      cases bad
  · refine ⟨fun a b => a = true ∧ b = true, ?_, ?_⟩
    · intro u v h
      exact ⟨h.1, h.1⟩
    · intro h
      have bad : false = true := (h true false ⟨rfl, rfl⟩).2
      cases bad
end M2.TwoBinder

#print axioms M2.TwoBinder.exact_tree
#print axioms M2.TwoBinder.typed
#print axioms M2.TwoBinder.all_three
#print axioms M2.TwoBinder.both_iff
#print axioms M2.TwoBinder.separate

/- Evaluate just the fragment needed for the two-binder experiment.
   Only individual quantification and the applications below are supported.
   The laws below concern the displayed trees, not arbitrary typed terms. -/
namespace M2.TwoBinder
open T

inductive Val (α : Type) where
  | obj (x : α)
  | rel (r : α → α → Prop)
  | pred (p : α → Prop)
  | truth (p : Prop)
  | arrow
  | premise (p : Prop)
  | invalid

variable {α : Type}

-- Explicit eliminators keep the semantic checks independent of propext.
noncomputable def onObj (f : α → Val α) (x : Val α) : Val α :=
  Val.rec (motive := fun _ => Val α) f (fun _ => .invalid) (fun _ => .invalid)
    (fun _ => .invalid) .invalid (fun _ => .invalid) .invalid x

noncomputable def onTruth (f : Prop → Val α) (x : Val α) : Val α :=
  Val.rec (motive := fun _ => Val α) (fun _ => .invalid) (fun _ => .invalid)
    (fun _ => .invalid) f .invalid (fun _ => .invalid) .invalid x

noncomputable def applyVal (f x : Val α) : Val α :=
  Val.rec (motive := fun _ => Val α)
    (fun _ => .invalid)
    (fun r => onObj (fun a => .pred (r a)) x)
    (fun p => onObj (fun a => .truth (p a)) x)
    (fun _ => .invalid)
    (onTruth (fun p => .premise p) x)
    (fun p => onTruth (fun q => .truth (p → q)) x)
    .invalid f

def accepts (x : Val α) : Prop :=
  Val.rec (motive := fun _ => Prop) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun p => p) False (fun _ => False) False x

def consVal (x : α) (ρ : Nat → Val α) : Nat → Val α
  | 0 => .obj x
  | n+1 => ρ n

-- Use the primitive recursor so a change of environment below a binder
-- does not require a well-founded recursion proof.
noncomputable def evaluate (σ ρ : Nat → Val α) (t : T) : Val α :=
  T.rec (motive := fun _ => (Nat → Val α) → Val α)
    (fun x _ => σ x)
    (fun i env => env i)
    (fun _ _ f a env => applyVal (f env) (a env))
    (fun ty _ body env => Ty.rec (motive := fun _ => Val α)
      (.truth (∀ x : α, accepts (body (consVal x env))))
      .invalid (fun _ _ _ _ => .invalid) ty)
    t ρ

def initial (R : α → α → Prop) (y : α) : Nat → Val α
  | 0 => .obj y
  | .succ 0 => .rel R
  | .succ (.succ 0) => .arrow
  | .succ (.succ (.succ _)) => .invalid

def reads (R : α → α → Prop) (y : α) (t : T) :=
  accepts (evaluate (fun _ => .invalid) (initial R y) t)

def substituted := sub 0 (app (bound 1) (bound 0)) (matrix (free 0))

theorem semantic_sub (R : α → α → Prop) (y : α) :
    reads R y substituted ↔
    accepts (evaluate (fun i => if i = 0 then .pred (R y) else .invalid)
      (initial R y) (matrix (free 0))) := Iff.rfl

theorem readings (R : α → α → Prop) (y : α) :
    (reads R y substituted ↔ intended R y) ∧
    (reads R y (resultAt 1) ↔ first R) ∧
    (reads R y (resultAt 0) ↔ second R) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem evaluated_iff (R : α → α → Prop) (y : α) :
    (reads R y (resultAt 1) ∧ reads R y (resultAt 0)) ↔
    ∀ z, reads R z substituted := both_iff R

-- Transposing the two arguments of R need not preserve the reading.
theorem argument_order :
    ∃ R : Bool → Bool → Prop, reads R true substituted ∧
      ¬ reads (fun a b => R b a) true substituted := by
  refine ⟨fun a _ => a = true, ?_, ?_⟩
  · change ∀ _ _ : Bool, true = true → true = true
    exact fun _ _ h => h
  · change ¬ (∀ u v : Bool, u = true → v = true)
    intro h
    have bad : false = true := h true false rfl
    cases bad

end M2.TwoBinder

#print axioms M2.TwoBinder.semantic_sub
#print axioms M2.TwoBinder.readings
#print axioms M2.TwoBinder.evaluated_iff
#print axioms M2.TwoBinder.argument_order

#print axioms M2.TwoBinder.evaluate
#print axioms M2.TwoBinder.initial
#print axioms M2.TwoBinder.applyVal
#print axioms M2.TwoBinder.accepts

namespace M2.TwoBinder
variable {α : Type}

/-- A truth or a partially applied implication may vary by logical
    equivalence. This avoids equating propositions by extensionality. -/
inductive Agree : Val α → Val α → Prop where
  | same (v) : Agree v v
  | prop {p q : Prop} : (p ↔ q) → Agree (.truth p) (.truth q)
  | hyp {p q : Prop} : (p ↔ q) → Agree (.premise p) (.premise q)

theorem Agree.chain {a b c : Val α} (ab : Agree a b) (bc : Agree b c) :
    Agree a c := by
  cases ab with
  | same => exact bc
  | prop h =>
    cases bc with
    | same => exact .prop h
    | prop k => exact .prop (h.trans k)
  | hyp h =>
    cases bc with
    | same => exact .hyp h
    | hyp k => exact .hyp (h.trans k)

theorem Agree.read {a b : Val α} (h : Agree a b) : accepts a ↔ accepts b := by
  cases h with
  | same => exact Iff.rfl
  | prop e => exact e
  | hyp => exact Iff.rfl

theorem Agree.apply {f g x y : Val α} (hf : Agree f g) (hx : Agree x y) :
    Agree (applyVal f x) (applyVal g y) := by
  cases hf with
  | same f =>
    cases hx with
    | same => exact .same _
    | hyp => cases f <;> exact .same _
    | prop h =>
      cases f with
      | arrow => exact .hyp h
      | premise => exact .prop ⟨fun k a => h.mp (k a), fun k a => h.mpr (k a)⟩
      | _ => exact .same _
  | prop => exact .same _
  | hyp h =>
    cases hx with
    | same x =>
      cases x with
      | truth => exact .prop ⟨fun k a => k (h.mpr a), fun k a => k (h.mp a)⟩
      | _ => exact .same _
    | hyp => exact .same _
    | prop k => exact .prop ⟨fun l a => k.mp (l (h.mpr a)), fun l a => k.mpr (l (h.mp a))⟩

theorem eval_ren (σ ρ δ : Nat → Val α) (r : Nat → Nat) (t : T)
    (h : ∀ i, δ (r i) = ρ i) :
    Agree (evaluate σ δ (ren r t)) (evaluate σ ρ t) := by
  induction t generalizing ρ δ r with
  | free => exact .same _
  | bound i =>
    change Agree (δ (r i)) (ρ i)
    rw [h i]
    exact .same _
  | app _ _ ih jh => exact .apply (ih ρ δ r h) (jh ρ δ r h)
  | all a t ih =>
    cases a with
    | ind =>
      apply Agree.prop
      apply forall_congr'
      intro z
      apply Agree.read
      apply ih (consVal z ρ) (consVal z δ) (up r)
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i
    | _ => exact .same _

theorem eval_sub (σ ρ : Nat → Val α) (x : Nat) (u t : T) (v : Val α)
    (hv : Agree (evaluate σ ρ u) v) :
    Agree (evaluate σ ρ (sub x u t))
      (evaluate (fun i => if i = x then v else σ i) ρ t) := by
  induction t generalizing u ρ with
  | free i =>
    change Agree (evaluate σ ρ (if i = x then u else T.free i)) (if i = x then v else σ i)
    by_cases e : i = x
    · rw [if_pos e, if_pos e]
      exact hv
    · rw [if_neg e, if_neg e]
      exact .same _
  | bound => exact .same _
  | app _ _ ih jh => exact .apply (ih ρ u hv) (jh ρ u hv)
  | all a t ih =>
    cases a with
    | ind =>
      apply Agree.prop
      apply forall_congr'
      intro z
      exact (ih (consVal z ρ) (liftT u)
        ((eval_ren σ ρ (consVal z ρ) Nat.succ u (fun _ => rfl)).chain hv)).read
    | _ => exact .same _

theorem substitution_law (σ ρ : Nat → Val α) (x : Nat) (u t : T) :
    accepts (evaluate σ ρ (sub x u t)) ↔
    accepts (evaluate (fun i => if i = x then evaluate σ ρ u else σ i) ρ t) :=
  (eval_sub σ ρ x u t _ (.same _)).read

end M2.TwoBinder
#print axioms M2.TwoBinder.Agree.apply
#print axioms M2.TwoBinder.eval_ren
#print axioms M2.TwoBinder.eval_sub
#print axioms M2.TwoBinder.substitution_law

namespace M2.TwoBinder
variable {α : Type}

/-- Only free names occurring in the term constrain the two assignments. -/
theorem coincidence (σ τ ρ : Nat → Val α) (t : T)
    (h : ∀ i, FV i t → Agree (σ i) (τ i)) :
    Agree (evaluate σ ρ t) (evaluate τ ρ t) := by
  induction t generalizing ρ with
  | free i => exact h i rfl
  | bound => exact .same _
  | app _ _ ih jh =>
    exact .apply (ih ρ (fun i hi => h i (Or.inl hi)))
      (jh ρ (fun i hi => h i (Or.inr hi)))
  | all a t ih =>
    cases a with
    | ind =>
      apply Agree.prop
      apply forall_congr'
      intro z
      exact (ih (consVal z ρ) h).read
    | _ => exact .same _

/-- The alternative value need not be denoted by a term. -/
theorem unused_value (σ ρ : Nat → Val α) (x : Nat) (v : Val α)
    (t : T) (absent : ¬ FV x t) :
    Agree (evaluate σ ρ t) (evaluate (fun i => if i = x then v else σ i) ρ t) := by
  apply coincidence
  intro i hi
  have ne : i ≠ x := fun e => absent (e ▸ hi)
  rw [if_neg ne]
  exact .same _

theorem Agree.reverse {m n : Val α} (h : Agree m n) : Agree n m := by
  cases h with
  | same => exact .same _
  | prop w => exact .prop w.symm
  | hyp w => exact .hyp w.symm

/-- The free variable itself witnesses necessity. The reverse direction
    uses the same semantic value for both substitutions. -/
theorem replacements_iff (σ ρ : Nat → Val α) (x : Nat) (u v : T) :
    (∀ t, Agree (evaluate σ ρ (sub x u t)) (evaluate σ ρ (sub x v t))) ↔
    Agree (evaluate σ ρ u) (evaluate σ ρ v) := by
  constructor
  · intro h
    have k := h (.free x)
    rw [sub, sub, if_pos rfl, if_pos rfl] at k
    exact k
  · intro h t
    have left := eval_sub σ ρ x u t _ h
    have right := eval_sub σ ρ x v t _ (.same _)
    exact left.chain right.reverse

/-- Simultaneous typing and evaluation guarantee for the supported evaluator. -/
theorem typed_substitution {G B : Ctx} {t u : T} {x : Nat} {a b : Ty}
    (ht : Has G B t a) (hx : G x = some b) (hu : Has G B u b)
    (σ ρ : Nat → Val α) :
    Has G B (sub x u t) a ∧
    Agree (evaluate σ ρ (sub x u t))
      (evaluate (fun i => if i = x then evaluate σ ρ u else σ i) ρ t) :=
  ⟨subst_preserves_typing ht hx hu, eval_sub σ ρ x u t _ (.same _)⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.coincidence
#print axioms M2.TwoBinder.unused_value
#print axioms M2.TwoBinder.replacements_iff
#print axioms M2.TwoBinder.typed_substitution

namespace M2.TwoBinder
variable {α : Type}

/-- At a fixed environment, the variable itself tests necessity unless
    an enclosing declaration shadows it. Quantify over all named terms. -/
theorem named_replacements_iff (σ ρ : Nat → Val α) (scope : List Nat) (x : Nat) (u v : N) :
    (∀ t, Agree (evaluate σ ρ (resolve (env scope) (namedSub scope x u t)))
                (evaluate σ ρ (resolve (env scope) (namedSub scope x v t)))) ↔
    (shadow x scope = true ∨
      Agree (evaluate σ ρ (resolve (env scope) u)) (evaluate σ ρ (resolve (env scope) v))) := by
  constructor
  · intro h
    rcases env_lookup scope x with hidden | visible
    · exact Or.inl hidden.1
    · have k := h (.var x)
      rw [named_indexed_agreement, named_indexed_agreement, resolve, visible.2,
        sub, sub, if_pos rfl, if_pos rfl] at k
      exact Or.inr k
  · intro h t
    cases h with
    | inl hidden =>
      simp only [namedSub, if_pos hidden]
      exact .same _
    | inr equivalent =>
      rw [named_indexed_agreement, named_indexed_agreement]
      exact (replacements_iff σ ρ x _ _).mpr equivalent _

/-- Typing is checked independently, including when the target is shadowed. -/
theorem named_typed_eval {G : Ctx} {l : Lexical} {s v : N} {x : Nat} {a b : Ty}
    (hs : NamedHas G l s a) (hx : G x = some b) (hv : NamedHas G l v b)
    (σ ρ : Nat → Val α) :
    NamedHas G l (namedSub (binderNames l) x v s) a ∧
    Agree (evaluate σ ρ (resolve (env (binderNames l)) (namedSub (binderNames l) x v s)))
      (evaluate (fun i => if i = x then evaluate σ ρ (resolve (env (binderNames l)) v)
                  else σ i) ρ (resolve (env (binderNames l)) s)) := by
  refine ⟨named_sub_typed hs hx hv, ?_⟩
  rw [named_indexed_agreement]
  exact eval_sub σ ρ x _ _ _ (.same _)

end M2.TwoBinder
#print axioms M2.TwoBinder.named_replacements_iff
#print axioms M2.TwoBinder.named_typed_eval

namespace M2.TwoBinder
open T
variable {α : Type}

/-- Quantifier restriction only. Free predicates and relations are allowed. -/
def Individuals : T → Prop
  | free _ | bound _ => True
  | app f u => Individuals f ∧ Individuals u
  | all a t => a = .ind ∧ Individuals t

/-- The six value forms implemented by the evaluator. -/
inductive Realizes : Ty → Val α → Prop where
  | obj (x : α) : Realizes .ind (.obj x)
  | rel (r : α → α → Prop) : Realizes (.arr .ind (.arr .ind .prop)) (.rel r)
  | pred (p : α → Prop) : Realizes (.arr .ind .prop) (.pred p)
  | truth (p : Prop) : Realizes .prop (.truth p)
  | arrow : Realizes (.arr .prop (.arr .prop .prop)) .arrow
  | premise (p : Prop) : Realizes (.arr .prop .prop) (.premise p)

def Models (G : Ctx) (σ : Nat → Val α) :=
  ∀ i a, G i = some a → Realizes a (σ i)

theorem Realizes.apply {a b : Ty} {f u : Val α}
    (hf : Realizes (.arr a b) f) (hu : Realizes a u) :
    Realizes b (applyVal f u) := by
  cases hf with
  | rel r => cases hu with | obj x => exact .pred (r x)
  | pred p => cases hu with | obj x => exact .truth (p x)
  | arrow => cases hu with | truth p => exact .premise p
  | premise p => cases hu with | truth q => exact .truth (p → q)

theorem Realizes.valid {a : Ty} {v : Val α} (h : Realizes a v) : v ≠ .invalid := by
  intro eq
  subst v
  cases h

theorem Models.cons {B : Ctx} {ρ : Nat → Val α} (h : Models B ρ) (x : α) :
    Models (push .ind B) (consVal x ρ) := by
  intro i a e
  cases i with
  | zero =>
    change some Ty.ind = some a at e
    cases e
    exact .obj x
  | succ n => exact h n a e

/-- Check every application and each quantified instance. Checking only the
root misses an invalid body because accepts maps invalid to False. -/
def Safe (σ ρ : Nat → Val α) (t : T) : Prop :=
  T.rec (motive := fun _ => (Nat → Val α) → Prop)
    (fun x _ => σ x ≠ .invalid)
    (fun i env => env i ≠ .invalid)
    (fun f u sf su env => evaluate σ env (app f u) ≠ .invalid ∧ sf env ∧ su env)
    (fun a _ body env => a = .ind ∧ ∀ x : α, body (consVal x env))
    t ρ

theorem eval_safe {G B : Ctx} {t : T} {a : Ty} {σ ρ : Nat → Val α}
    (ht : Has G B t a) (h : Individuals t) (g : Models G σ) (b : Models B ρ) :
    Realizes a (evaluate σ ρ t) ∧ Safe σ ρ t := by
  induction ht generalizing ρ with
  | var e =>
    have v := g _ _ e
    exact ⟨v, by intro eq; rw [eq] at v; cases v⟩
  | idx e =>
    have v := b _ _ e
    exact ⟨v, by intro eq; rw [eq] at v; cases v⟩
  | ap _ _ ih jh =>
    obtain ⟨vf, sf⟩ := ih h.1 b
    obtain ⟨vu, su⟩ := jh h.2 b
    exact ⟨vf.apply vu, (vf.apply vu).valid, sf, su⟩
  | @quant B a t _ ih =>
    have e : a = .ind := h.1
    subst a
    exact ⟨.truth (∀ x : α, accepts (evaluate σ (consVal x ρ) t)),
      rfl, fun x => (ih h.2 (b.cons x)).2⟩

def predFirst := all (.arr .ind .prop) (all .ind (app (bound 1) (bound 0)))
def objFirst := all .ind (all (.arr .ind .prop) (app (bound 0) (bound 1)))

theorem predicate_boundary (σ ρ : Nat → Val α) :
    Has (fun _ => none) (fun _ => none) predFirst .prop ∧
    Has (fun _ => none) (fun _ => none) objFirst .prop ∧
    evaluate σ ρ predFirst = .invalid ∧
    evaluate σ ρ objFirst = .truth (∀ _ : α, False) ∧
    (¬ Safe σ ρ predFirst) ∧ (α → ¬ Safe σ ρ objFirst) := by
  have ne : Ty.arr .ind .prop ≠ .ind := by intro e; cases e
  exact ⟨.quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl))),
    .quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl))),
    rfl, rfl, fun h => ne h.1, fun x h => ne (h.2 x).1⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.Realizes.apply
#print axioms M2.TwoBinder.Realizes.valid
#print axioms M2.TwoBinder.Models.cons
#print axioms M2.TwoBinder.eval_safe
#print axioms M2.TwoBinder.predicate_boundary

namespace M2.TwoBinder
variable {α : Type} {σ ρ : Nat → Val α} {G B : Ctx} {t u : T} {a b : Ty}

/-- An inhabitant lets the test descend even through vacuous quantifiers. -/
theorem Safe.individuals (w : α) (h : Safe σ ρ t) : Individuals t := by
  induction t generalizing ρ with
  | free | bound => exact True.intro
  | app f u ih jh => exact ⟨ih h.2.1, jh h.2.2⟩
  | all a t ih => exact ⟨h.1, ih (h.2 w)⟩

theorem individuals_ren (r : Nat → Nat) (t : T) :
    Individuals (ren r t) ↔ Individuals t := by
  induction t generalizing r with
  | free | bound => exact Iff.rfl
  | app f u ih jh => exact and_congr (ih r) (jh r)
  | all a t ih => exact and_congr Iff.rfl (ih (up r))

theorem individuals_sub (x : Nat) (u t : T) :
    Individuals (sub x u t) ↔ Individuals t ∧ (FV x t → Individuals u) := by
  induction t generalizing u with
  | free y =>
    by_cases e : y = x
    · rw [sub, ite_eq_left e]
      exact ⟨fun h => ⟨True.intro, fun _ => h⟩, fun h => h.2 e⟩
    · rw [sub, ite_eq_right e]
      exact ⟨fun h => ⟨h, fun k => False.elim (e k)⟩, And.left⟩
  | bound => exact ⟨fun h => ⟨h, fun k => False.elim k⟩, And.left⟩
  | app f v ih jh =>
    refine (and_congr (ih u) (jh u)).trans ?_
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, fun k => Or.elim k h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1.1, fun k => h.2 (.inl k)⟩, ⟨h.1.2, fun k => h.2 (.inr k)⟩⟩⟩
  | all a t ih =>
    refine (and_congr Iff.rfl (ih (liftT u))).trans ?_
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun k => (individuals_ren Nat.succ u).mp (h.2.2 k)⟩,
      fun h => ⟨h.1.1, h.1.2, fun k => (individuals_ren Nat.succ u).mpr (h.2 k)⟩⟩

theorem safe_sub_iff (w : α) {x : Nat} (ht : Has G B t a) (hx : G x = some b)
    (hu : Has G B u b) (g : Models G σ) (d : Models B ρ) :
    Safe σ ρ (sub x u t) ↔ Safe σ ρ t ∧ (FV x t → Safe σ ρ u) := by
  constructor
  · intro h
    obtain ⟨p, q⟩ := (individuals_sub x u t).mp (h.individuals w)
    exact ⟨(eval_safe ht p g d).2, fun k => (eval_safe hu (q k) g d).2⟩
  · intro h
    exact (eval_safe (subst_preserves_typing ht hx hu)
      ((individuals_sub x u t).mpr ⟨h.1.individuals w, fun k => (h.2 k).individuals w⟩) g d).2

end M2.TwoBinder
#print axioms M2.TwoBinder.Safe.individuals
#print axioms M2.TwoBinder.individuals_ren
#print axioms M2.TwoBinder.individuals_sub
#print axioms M2.TwoBinder.safe_sub_iff

namespace M2.TwoBinder
open T

/-- Over Empty the free occurrence is below an uninstantiated binder.
The substituted tree passes the dynamic check even though its inserted
closed predicate quantifier fails in isolation. -/
theorem empty_counterexample :
    let G := push .prop (fun _ => none)
    let B : Ctx := fun _ => none
    let σ : Nat → Val Empty := fun _ => .truth True
    let ρ : Nat → Val Empty := fun _ => .invalid
    let t := all .ind (free 0)
    Models G σ ∧ Models B ρ ∧ G 0 = some .prop ∧
    Has G B t .prop ∧ Has G B predFirst .prop ∧ FV 0 t ∧
    Safe σ ρ (sub 0 predFirst t) ∧ ¬ Safe σ ρ predFirst := by
  refine ⟨?_, ?_, rfl, .quant (.var rfl),
    .quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl))), rfl,
    ⟨rfl, fun x => nomatch x⟩, (predicate_boundary _ _).2.2.2.2.1⟩
  · intro i a h
    cases i with
    | zero =>
      change some Ty.prop = some a at h
      cases h
      exact .truth True
    | succ n => cases h
  · intro i a h
    cases h

end M2.TwoBinder
#print axioms M2.TwoBinder.empty_counterexample

namespace M2.TwoBinder
open T
variable {α : Type} {σ ρ : Nat → Val α} {G B : Ctx} {t u : T} {a b : Ty}

/-- Below the first binder a witness can be reused at every depth. -/
def Supported (D : Type) : T → Prop
  | free _ | bound _ => True
  | app f v => Supported D f ∧ Supported D v
  | all k body => k = .ind ∧ (D → Individuals body)

def Reached (D : Type) (x : Nat) : T → Prop
  | free y => y = x
  | bound _ => False
  | app f v => Reached D x f ∨ Reached D x v
  | all _ body => Nonempty D ∧ FV x body

theorem Safe.supported (h : Safe σ ρ t) : Supported α t := by
  induction t with
  | free | bound => exact True.intro
  | app f v ih jh => exact ⟨ih h.2.1, jh h.2.2⟩
  | all k body _ => exact ⟨h.1, fun w => Safe.individuals w (h.2 w)⟩

theorem supported_iff (ht : Has G B t a) (g : Models G σ) (d : Models B ρ) :
    Supported α t ↔ Realizes a (evaluate σ ρ t) ∧ Safe σ ρ t := by
  induction ht generalizing ρ with
  | var e => exact ⟨fun _ => ⟨g _ _ e, (g _ _ e).valid⟩, fun _ => True.intro⟩
  | idx e => exact ⟨fun _ => ⟨d _ _ e, (d _ _ e).valid⟩, fun _ => True.intro⟩
  | ap _ _ ih jh =>
    constructor
    · intro h
      obtain ⟨vf, sf⟩ := (ih d).mp h.1
      obtain ⟨vu, su⟩ := (jh d).mp h.2
      exact ⟨vf.apply vu, (vf.apply vu).valid, sf, su⟩
    · intro h
      exact ⟨by exact Safe.supported h.2.2.1, by exact Safe.supported h.2.2.2⟩
  | @quant B k body hb _ =>
    constructor
    · intro h
      have e : k = .ind := h.1
      subst k
      exact ⟨.truth (∀ x : α, accepts (evaluate σ (consVal x ρ) body)),
        rfl, fun x => (eval_safe hb (h.2 x) g (d.cons x)).2⟩
    · exact fun h => Safe.supported h.2

theorem supported_sub (x : Nat) (u t : T) (D : Type) :
    Supported D (sub x u t) ↔ Supported D t ∧ (Reached D x t → Supported D u) := by
  have equiv (w : D) (v : T) : Supported D v ↔ Individuals v := by
    induction v with
    | free | bound => exact Iff.rfl
    | app f v ih jh => exact and_congr ih jh
    | all k body _ => exact ⟨fun h => ⟨h.1, h.2 w⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  induction t with
  | free y =>
    by_cases e : y = x
    · rw [sub, ite_eq_left e]
      exact ⟨fun h => ⟨True.intro, fun _ => h⟩, fun h => h.2 e⟩
    · rw [sub, ite_eq_right e]
      exact ⟨fun h => ⟨h, fun k => False.elim (e k)⟩, And.left⟩
  | bound => exact ⟨fun h => ⟨h, fun k => False.elim k⟩, And.left⟩
  | app f v ih jh =>
    refine (and_congr ih jh).trans ?_
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, fun k => Or.elim k h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1.1, fun k => h.2 (.inl k)⟩, ⟨h.1.2, fun k => h.2 (.inr k)⟩⟩⟩
  | all k body _ =>
    constructor
    · intro h
      have q := fun w : D => (individuals_sub x (liftT u) body).mp (h.2 w)
      refine ⟨⟨h.1, fun w => (q w).1⟩, ?_⟩
      rintro ⟨⟨w⟩, occ⟩
      exact (equiv w u).mpr ((individuals_ren Nat.succ u).mp ((q w).2 occ))
    · intro h
      exact ⟨h.1.1, fun w =>
        (individuals_sub x (liftT u) body).mpr ⟨h.1.2 w, fun occ =>
          (individuals_ren Nat.succ u).mpr ((equiv w u).mp (h.2 ⟨⟨w⟩, occ⟩))⟩⟩

theorem safe_sub_reached {x : Nat} (ht : Has G B t a) (hx : G x = some b)
    (hu : Has G B u b) (g : Models G σ) (d : Models B ρ) :
    Safe σ ρ (sub x u t) ↔ Safe σ ρ t ∧ (Reached α x t → Safe σ ρ u) := by
  have build {v : T} {c : Ty} (hv : Has G B v c) (p : Supported α v) :
      Safe σ ρ v := ((supported_iff hv g d).mp p).2
  constructor
  · intro h
    obtain ⟨p, q⟩ := (supported_sub x u t α).mp (Safe.supported h)
    exact ⟨build ht p, fun k => build hu (q k)⟩
  · intro h
    exact build (subst_preserves_typing ht hx hu) ((supported_sub x u t α).mpr
      ⟨Safe.supported h.1, fun k => Safe.supported (h.2 k)⟩)

end M2.TwoBinder
#print axioms M2.TwoBinder.Safe.supported
#print axioms M2.TwoBinder.supported_iff
#print axioms M2.TwoBinder.supported_sub
#print axioms M2.TwoBinder.safe_sub_reached

namespace M2.TwoBinder
variable {α : Type}

/-- A reference to x must escape both the local binders and the ambient scope. -/
def Exposed (x : Nat) (scope : List Nat) : N → Prop
  | .var y => y = x ∧ shadow y scope ≠ true
  | .ap f u => Exposed x scope f ∨ Exposed x scope u
  | .quant y _ t => Exposed x (y :: scope) t

/-- Traversing a quantified body needs one individual. The same witness
can be reused below all further binders. -/
def NamedReached (D : Type) (x : Nat) (scope : List Nat) : N → Prop
  | .var y => y = x ∧ shadow y scope ≠ true
  | .ap f u => NamedReached D x scope f ∨ NamedReached D x scope u
  | .quant y _ t => Nonempty D ∧ Exposed x (y :: scope) t

theorem exposed_iff (x : Nat) (scope : List Nat) (t : N) :
    Exposed x scope t ↔ FV x (resolve (env scope) t) := by
  induction t generalizing scope with
  | var y =>
    rcases env_lookup scope y with ⟨h, i, e⟩ | ⟨h, e⟩
    · rw [resolve, e]
      exact ⟨fun p => p.2 h, fun k => False.elim k⟩
    · rw [resolve, e]
      exact ⟨And.left, fun k => ⟨k, h⟩⟩
  | ap f u ih jh => exact or_congr (ih scope) (jh scope)
  | quant y k t ih => exact ih (y :: scope)

theorem named_reached_iff (D : Type) (x : Nat) (scope : List Nat) (t : N) :
    NamedReached D x scope t ↔ Reached D x (resolve (env scope) t) := by
  induction t generalizing scope with
  | var y =>
    rcases env_lookup scope y with ⟨h, i, e⟩ | ⟨h, e⟩
    · rw [resolve, e]
      exact ⟨fun p => p.2 h, fun k => False.elim k⟩
    · rw [resolve, e]
      exact ⟨And.left, fun k => ⟨k, h⟩⟩
  | ap f u ih jh => exact or_congr (ih scope) (jh scope)
  | quant y k t _ => exact and_congr Iff.rfl (exposed_iff x (y :: scope) t)

theorem named_supported_sub (D : Type) (scope : List Nat) (x : Nat) (v t : N) :
    Supported D (resolve (env scope) (namedSub scope x v t)) ↔
      Supported D (resolve (env scope) t) ∧
        (NamedReached D x scope t → Supported D (resolve (env scope) v)) := by
  rw [named_indexed_agreement]
  exact (supported_sub x _ _ D).trans
    (and_congr Iff.rfl (imp_congr (named_reached_iff D x scope t).symm Iff.rfl))

theorem named_safe_sub {G : Ctx} {l : Lexical} {x : Nat} {v t : N} {a b : Ty}
    {σ ρ : Nat → Val α} (ht : NamedHas G l t a) (hx : G x = some b)
    (hv : NamedHas G l v b) (g : Models G σ) (d : Models (boundTypes l) ρ) :
    Safe σ ρ (resolve (env (binderNames l)) (namedSub (binderNames l) x v t)) ↔
      Safe σ ρ (resolve (env (binderNames l)) t) ∧
        (NamedReached α x (binderNames l) t → Safe σ ρ (resolve (env (binderNames l)) v)) := by
  rw [named_indexed_agreement]
  exact (safe_sub_reached ((resolve_typing _ _ _ _).mp ht) hx
    ((resolve_typing _ _ _ _).mp hv) g d).trans
      (and_congr Iff.rfl (imp_congr (named_reached_iff α x (binderNames l) t).symm Iff.rfl))

/-- A bound occurrence in one branch must not hide a free sibling. -/
theorem named_boundary :
    let t := N.quant 1 .ind (.quant 2 .ind (.var 0))
    let s := N.quant 0 .ind (.var 0)
    NamedReached Unit 0 [] t ∧ ¬ NamedReached Empty 0 [] t ∧
    (¬ NamedReached Unit 0 [0] t) ∧ (¬ NamedReached Unit 0 [] s) ∧
    NamedReached Empty 0 [] (.ap s (.var 0)) := by
  exact ⟨⟨⟨()⟩, rfl, Bool.false_ne_true⟩,
    fun h => h.1.elim (fun x => nomatch x),
    fun h => h.2.2 rfl, fun h => h.2.2 rfl, .inr ⟨rfl, Bool.false_ne_true⟩⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.exposed_iff
#print axioms M2.TwoBinder.named_reached_iff
#print axioms M2.TwoBinder.named_supported_sub
#print axioms M2.TwoBinder.named_safe_sub
#print axioms M2.TwoBinder.named_boundary

namespace M2.TwoBinder
variable {α : Type}

/-- A closed, well-typed probe for a proposition slot. Its outer quantifier
is outside the evaluator's domain even when there are no individuals. -/
def probe : N := .quant 0 (.arr .ind .prop)
  (.quant 1 .ind (.ap (.var 0) (.var 1)))

theorem probe_spec (G : Ctx) (l : Lexical) (σ ρ : Nat → Val α) :
    NamedHas G l probe .prop ∧
    ¬ Safe σ ρ (resolve (env (binderNames l)) probe) := by
  refine ⟨.quant (.quant (.ap (a := .ind) (.var rfl) (.var rfl))), ?_⟩
  intro h
  have e : Ty.arr .ind .prop = .ind := h.1
  cases e

/-- One concrete substitution tests whether every well-typed proposition
replacement is safe. No assumption that the original term is safe. -/
theorem probe_complete {G : Ctx} {l : Lexical} {x : Nat} {t : N} {a : Ty}
    {σ ρ : Nat → Val α} (ht : NamedHas G l t a) (hx : G x = some .prop)
    (g : Models G σ) (d : Models (boundTypes l) ρ) :
    let scope := binderNames l
    let ok := fun v => Safe σ ρ (resolve (env scope) (namedSub scope x v t))
    (ok probe ↔ Safe σ ρ (resolve (env scope) t) ∧ ¬ NamedReached α x scope t) ∧
    (ok probe ↔ ∀ v, NamedHas G l v .prop → ok v) := by
  obtain ⟨typedProbe, bad⟩ := probe_spec G l σ ρ
  have test := named_safe_sub ht hx typedProbe g d
  constructor
  · constructor
    · intro h
      obtain ⟨safe, k⟩ := test.mp h
      exact ⟨safe, fun occ => bad (k occ)⟩
    · intro h
      exact test.mpr ⟨h.1, fun occ => False.elim (h.2 occ)⟩
  · constructor
    · intro h v hv
      obtain ⟨safe, k⟩ := test.mp h
      exact (named_safe_sub ht hx hv g d).mpr
        ⟨safe, fun occ => False.elim (bad (k occ))⟩
    · exact fun h => h probe typedProbe

end M2.TwoBinder
#print axioms M2.TwoBinder.probe_spec
#print axioms M2.TwoBinder.probe_complete

namespace M2.TwoBinder
variable {α : Type} {G : Ctx} {l : Lexical} {t : N} {a : Ty}
  {σ ρ : Nat → Val α}

abbrev ImpTy := Ty.arr .prop (.arr .prop .prop)
abbrev UnaryTy := Ty.arr .prop .prop

def VisibleImp (G : Ctx) (l : Lexical) :=
  ∃ i, lookupName G i l = some ImpTy

/-- Track the source of the only partial application that can carry
an unsupported argument. The implication operator itself must be visible. -/
inductive Profile (G : Ctx) (l : Lexical) (ok : Prop) : Ty → Prop where
  | obj : ok → Profile G l ok .ind
  | pred : ok → Profile G l ok (.arr .ind .prop)
  | rel : ok → Profile G l ok (.arr .ind (.arr .ind .prop))
  | truth : Profile G l ok .prop
  | arrow : ok → VisibleImp G l → Profile G l ok ImpTy
  | premise : (ok ∨ VisibleImp G l) → Profile G l ok UnaryTy

theorem profile (ht : NamedHas G l t a) (g : Models G σ) (d : Models (boundTypes l) ρ) :
    Profile G l (Supported α (resolve (env (binderNames l)) t)) a := by
  induction ht with
  | @var l i a e =>
    have h := (lookup_resolution G l i a).mp e
    have pair : Supported α (resolve (env (binderNames l)) (.var i)) ∧
        ∃ v : Val α, Realizes a v := by
      rw [resolve]
      rcases env_lookup (binderNames l) i with ⟨_, j, eq⟩ | ⟨_, eq⟩
      · rw [eq] at h ⊢
        cases h with
        | idx p => exact ⟨True.intro, _, d j a p⟩
      · rw [eq] at h ⊢
        cases h with
        | var p => exact ⟨True.intro, _, g i a p⟩
    obtain ⟨ok, v, hv⟩ := pair
    cases hv with
    | obj => exact .obj ok
    | rel => exact .rel ok
    | pred => exact .pred ok
    | truth => exact .truth
    | arrow => exact .arrow ok ⟨i, e⟩
    | premise => exact .premise (.inl ok)
  | quant => exact .truth
  | ap _ _ ih jh =>
    cases ih d with
    | pred => exact .truth
    | rel hf =>
      cases jh d with
      | obj hu => exact .pred ⟨hf, hu⟩
    | arrow _ found => exact .premise (.inr found)
    | premise => exact .truth

/-- A proposition always admits an unsafe term. A unary connective
does so exactly when the scope can supply binary implication. -/
def Risk (G : Ctx) (l : Lexical) (a : Ty) :=
  a = .prop ∨ (a = UnaryTy ∧ VisibleImp G l)

theorem supported_or_risk (ht : NamedHas G l t a) (g : Models G σ)
    (d : Models (boundTypes l) ρ) :
    Supported α (resolve (env (binderNames l)) t) ∨ Risk G l a := by
  cases profile ht g d with
  | obj h | rel h | pred h | arrow h _ => exact .inl h
  | truth => exact .inr (.inl rfl)
  | premise h => exact h.elim Or.inl (fun e => .inr (.inr ⟨rfl, e⟩))

theorem unsafe_iff (g : Models G σ) (d : Models (boundTypes l) ρ) (a : Ty) :
    (∃ v, NamedHas G l v a ∧ ¬ Safe σ ρ (resolve (env (binderNames l)) v)) ↔
      Risk G l a := by
  constructor
  · rintro ⟨v, hv, bad⟩
    rcases supported_or_risk hv g d with ok | risk
    · exact False.elim (bad (((supported_iff ((resolve_typing _ _ _ _).mp hv) g d).mp ok).2))
    · exact risk
  · intro risk
    obtain ⟨hp, bad⟩ := probe_spec G l σ ρ
    rcases risk with e | ⟨e, i, hi⟩
    · subst a
      exact ⟨probe, hp, bad⟩
    · subst a
      exact ⟨.ap (.var i) probe, .ap (.var hi) hp, fun h => bad h.2.2⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.profile
#print axioms M2.TwoBinder.supported_or_risk
#print axioms M2.TwoBinder.unsafe_iff

namespace M2.TwoBinder
variable {α : Type} {G : Ctx} {l : Lexical} {t : N} {a b : Ty}
  {σ ρ : Nat → Val α} {x : Nat}

/-- Quantify over all replacements without assuming that their type
has a named inhabitant. A shadowing binder can hide its only name. -/
theorem all_safe (ht : NamedHas G l t a) (hx : G x = some b)
    (g : Models G σ) (d : Models (boundTypes l) ρ) :
    let scope := binderNames l
    (∀ v, NamedHas G l v b →
      Safe σ ρ (resolve (env scope) (namedSub scope x v t))) ↔
    ((∃ v, NamedHas G l v b) → Safe σ ρ (resolve (env scope) t)) ∧
      (NamedReached α x scope t → ¬ Risk G l b) := by
  constructor
  · intro h
    constructor
    · rintro ⟨v, hv⟩
      exact ((named_safe_sub ht hx hv g d).mp (h v hv)).1
    · intro occ risk
      obtain ⟨v, hv, bad⟩ := (unsafe_iff g d b).mpr risk
      exact bad (((named_safe_sub ht hx hv g d).mp (h v hv)).2 occ)
  · intro h v hv
    refine (named_safe_sub ht hx hv g d).mpr ⟨h.1 ⟨v, hv⟩, ?_⟩
    intro occ
    rcases supported_or_risk hv g d with ok | risk
    · exact ((supported_iff ((resolve_typing _ _ _ _).mp hv) g d).mp ok).2
    · exact False.elim (h.2 occ risk)

/-- The same name at unary type hides the only binary operator.
A different binder leaves the original operator accessible. -/
theorem risk_boundary :
    let G := push ImpTy (fun _ => none)
    Risk G [] UnaryTy ∧ ¬ Risk G [(0, UnaryTy)] UnaryTy ∧
    Risk G [(1, UnaryTy)] UnaryTy ∧ ¬ Risk G [] ImpTy := by
  refine ⟨.inr ⟨rfl, 0, rfl⟩, ?_, .inr ⟨rfl, 0, rfl⟩, ?_⟩
  · rintro (e | ⟨_, i, h⟩)
    · cases e
    · cases i with
      | zero =>
        change some UnaryTy = some ImpTy at h
        cases h
      | succ n =>
        change (none : Option Ty) = some ImpTy at h
        cases h
  · rintro (e | ⟨e, _⟩) <;> cases e

end M2.TwoBinder
#print axioms M2.TwoBinder.all_safe
#print axioms M2.TwoBinder.risk_boundary

namespace M2.TwoBinder
open T
variable {α : Type} {G B : Ctx} {t : T} {a : Ty} {σ ρ : Nat → Val α}

/-- Report the first unsupported binder in left-to-right traversal order. -/
inductive Issue where
  | binder (k : Ty)
  | fn (atFn : Issue)
  | arg (atArg : Issue)
  | body (inside : Issue)

def inspectQ (inhabitedDomain : Bool) : T → Option Issue
  | free _ | bound _ => none
  | app f u =>
    match inspectQ inhabitedDomain f with
    | some e => some (.fn e)
    | none => (inspectQ inhabitedDomain u).map Issue.arg
  | all .ind s =>
    if inhabitedDomain then (inspectQ true s).map Issue.body else none
  | all .prop _ => some (.binder .prop)
  | all (.arr a b) _ => some (.binder (.arr a b))

theorem inspect_app (b : Bool) (f u : T) :
    inspectQ b (app f u) = none ↔ inspectQ b f = none ∧ inspectQ b u = none := by
  rw [inspectQ]
  cases inspectQ b f <;> cases inspectQ b u <;>
    constructor <;> intro h <;> first | exact ⟨rfl, rfl⟩ | rfl | (cases h <;> contradiction) | contradiction

theorem inspect_all (t : T) : inspectQ true t = none ↔ Individuals t := by
  induction t with
  | free | bound => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | app f u ih jh => exact (inspect_app true f u).trans (and_congr ih jh)
  | all k s ih =>
    cases k with
    | ind =>
      constructor
      · intro h
        refine ⟨rfl, ih.mp ?_⟩
        change (inspectQ true s).map Issue.body = none at h
        cases e : inspectQ true s with
        | none => rfl
        | some v => rw [e] at h; cases h
      · intro h
        change (inspectQ true s).map Issue.body = none
        rw [ih.mpr h.2]
        rfl
    | prop | arr =>
      constructor
      · intro h; cases h
      · intro h; cases h.1

theorem inspect_supported (b : Bool) (domain : b = true ↔ Nonempty α) (t : T) :
    inspectQ b t = none ↔ Supported α t := by
  induction t with
  | free | bound => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | app f u ih jh => exact (inspect_app b f u).trans (and_congr ih jh)
  | all k s _ =>
    cases b with
    | true =>
      obtain ⟨w⟩ := domain.mp rfl
      exact (inspect_all (all k s)).trans
        ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 w⟩⟩
    | false =>
      cases k with
      | ind => exact ⟨fun _ => ⟨rfl, fun w =>
          False.elim (Bool.false_ne_true (domain.mpr ⟨w⟩))⟩, fun _ => rfl⟩
      | prop | arr =>
        constructor
        · intro h; cases h
        · intro h; cases h.1

/-- The flag cannot be chosen independently of the domain. The old
evaluator is called only after the quantifier check succeeds. -/
noncomputable def checkedEval (σ ρ : Nat → Val α) (b : Bool)
    (_domain : b = true ↔ Nonempty α) (t : T) : Except Issue (Val α) :=
  match inspectQ b t with
  | none => .ok (evaluate σ ρ t)
  | some e => .error e

theorem checked_exact (b : Bool) (domain : b = true ↔ Nonempty α)
    (ht : Has G B t a) (g : Models G σ) (d : Models B ρ) :
    checkedEval σ ρ b domain t = .ok (evaluate σ ρ t) ↔ Safe σ ρ t := by
  have check := inspect_supported b domain t
  constructor
  · intro h
    apply fun p => ((supported_iff ht g d).mp (check.mp p)).2
    unfold checkedEval at h
    cases eq : inspectQ b t with
    | none => rfl
    | some e => rw [eq] at h; cases h
  · intro h
    unfold checkedEval
    rw [check.mpr (Safe.supported h)]

theorem inspect_cases :
    inspectQ true objFirst = some (.body (.binder (.arr .ind .prop))) ∧
    inspectQ false objFirst = none ∧
    inspectQ false predFirst = some (.binder (.arr .ind .prop)) ∧
    inspectQ true (app (free 0) predFirst) = some (.arg (.binder (.arr .ind .prop))) ∧
    inspectQ true (app predFirst objFirst) = some (.fn (.binder (.arr .ind .prop))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.inspect_app
#print axioms M2.TwoBinder.inspect_all
#print axioms M2.TwoBinder.inspect_supported
#print axioms M2.TwoBinder.checked_exact
#print axioms M2.TwoBinder.inspect_cases

namespace M2.TwoBinder
open T
variable {α : Type}

/-- Check a proposed location independently of the traversal order. -/
inductive AtBinder (b : Bool) : T → Issue → Prop where
  | here {k t} : k ≠ Ty.ind → AtBinder b (all k t) (.binder k)
  | fn {f u e} : AtBinder b f e → AtBinder b (app f u) (.fn e)
  | arg {f u e} : AtBinder b u e → AtBinder b (app f u) (.arg e)
  | body {s e} : b = true → AtBinder b s e → AtBinder b (all .ind s) (.body e)

theorem inspect_location (b : Bool) (t : T) (e : Issue)
    (h : inspectQ b t = some e) : AtBinder b t e := by
  induction t generalizing e with
  | free | bound => cases h
  | app f u ih jh =>
    rw [inspectQ] at h
    cases hf : inspectQ b f with
    | some i =>
      rw [hf] at h
      cases h
      exact .fn (ih i hf)
    | none =>
      rw [hf] at h
      change (inspectQ b u).map Issue.arg = some e at h
      cases hu : inspectQ b u with
      | none => rw [hu] at h; cases h
      | some i =>
        rw [hu] at h
        cases h
        exact .arg (jh i hu)
  | all k s ih =>
    cases k with
    | prop | arr =>
      cases h
      exact .here (by intro eq; cases eq)
    | ind =>
      cases b with
      | false => cases h
      | true =>
        change (inspectQ true s).map Issue.body = some e at h
        cases hs : inspectQ true s with
        | none => rw [hs] at h; cases h
        | some i =>
          rw [hs] at h
          cases h
          exact .body rfl (ih i hs)

theorem inspect_named_sub (b : Bool) (domain : b = true ↔ Nonempty α)
    (scope : List Nat) (x : Nat) (v t : N) :
    let ok := fun n => inspectQ b (resolve (env scope) n) = none
    ok (namedSub scope x v t) ↔ ok t ∧ (NamedReached α x scope t → ok v) := by
  exact (inspect_supported b domain _).trans
    ((named_supported_sub α scope x v t).trans
      (and_congr (inspect_supported b domain _).symm
        (imp_congr Iff.rfl (inspect_supported b domain _).symm)))

/-- Genuine falsity remains a successful value. -/
theorem checked_false (ρ : Nat → Val Unit) :
    let dom : true = true ↔ Nonempty Unit := ⟨fun _ => ⟨()⟩, fun _ => rfl⟩
    let σ : Nat → Val Unit := fun _ => .truth False
    checkedEval σ ρ true dom (free 0) = .ok (.truth False) ∧
    checkedEval σ ρ true dom objFirst = .error (.body (.binder (.arr .ind .prop))) :=
  ⟨rfl, rfl⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.inspect_location
#print axioms M2.TwoBinder.inspect_named_sub
#print axioms M2.TwoBinder.checked_false

namespace M2.TwoBinder
open T
variable {b : Bool} {t : T} {e : Issue}

/-- A reachable failure anywhere prevents a clean result, even when
another binder has priority in the diagnostic. No typing premise. -/
theorem AtBinder.reject (h : AtBinder b t e) : inspectQ b t ≠ none := by
  induction h with
  | @here k s ne =>
    cases k with
    | ind => exact False.elim (ne rfl)
    | prop | arr => intro eq; cases eq
  | fn _ ih => exact fun eq => ih ((inspect_app _ _ _).mp eq).1
  | arg _ ih => exact fun eq => ih ((inspect_app _ _ _).mp eq).2
  | @body s i hb _ ih =>
    subst b
    intro eq
    exact ih ((inspect_all s).mpr ((inspect_all (all .ind s)).mp eq).2)

theorem inspect_complete (b : Bool) (t : T) :
    inspectQ b t ≠ none ↔ ∃ i, AtBinder b t i := by
  constructor
  · intro bad
    cases eq : inspectQ b t with
    | none => exact False.elim (bad eq)
    | some i => exact ⟨i, inspect_location b t i eq⟩
  · rintro ⟨i, h⟩
    exact h.reject

/-- A first diagnostic must have no reachable failure to its left at
every application where its path enters the argument. -/
inductive FirstAt (b : Bool) : T → Issue → Prop where
  | here {k s} : k ≠ Ty.ind → FirstAt b (all k s) (.binder k)
  | fn {f u i} : FirstAt b f i → FirstAt b (app f u) (.fn i)
  | arg {f u i} : (∀ j, ¬ AtBinder b f j) → FirstAt b u i → FirstAt b (app f u) (.arg i)
  | body {s i} : b = true → FirstAt b s i → FirstAt b (all .ind s) (.body i)

theorem inspect_first (b : Bool) (t : T) (e : Issue) :
    inspectQ b t = some e ↔ FirstAt b t e := by
  constructor
  · intro h
    induction t generalizing e with
    | free | bound => cases h
    | app f u ih jh =>
      rw [inspectQ] at h
      cases hf : inspectQ b f with
      | some i =>
        rw [hf] at h
        cases h
        exact .fn (ih i hf)
      | none =>
        rw [hf] at h
        change (inspectQ b u).map Issue.arg = some e at h
        cases hu : inspectQ b u with
        | none => rw [hu] at h; cases h
        | some i =>
          rw [hu] at h
          cases h
          exact .arg (fun _ bad => bad.reject hf) (jh i hu)
    | all k s ih =>
      cases k with
      | prop | arr =>
        cases h
        exact .here (by intro eq; cases eq)
      | ind =>
        cases b with
        | false => cases h
        | true =>
          change (inspectQ true s).map Issue.body = some e at h
          cases hs : inspectQ true s with
          | none => rw [hs] at h; cases h
          | some i =>
            rw [hs] at h
            cases h
            exact .body rfl (ih i hs)
  · intro h
    induction h with
    | @here k s ne =>
      cases k with
      | ind => exact False.elim (ne rfl)
      | prop | arr => rfl
    | fn _ ih => rw [inspectQ, ih]
    | @arg f u i clearFn _ ih =>
      cases hf : inspectQ b f with
      | none =>
        rw [inspectQ, hf]
        change (inspectQ b u).map Issue.arg = some (.arg i)
        rw [ih]
        rfl
      | some j => exact False.elim (clearFn j (inspect_location b f j hf))
    | @body s i hb _ ih =>
      subst b
      change (inspectQ true s).map Issue.body = some (.body i)
      rw [ih]
      rfl

theorem FirstAt.unique {i j : Issue} (hi : FirstAt b t i) (hj : FirstAt b t j) : i = j :=
  Option.some.inj (((inspect_first b t i).mpr hi).symm.trans ((inspect_first b t j).mpr hj))

/-- The same two branches reverse diagnostic priority when the
individual domain becomes empty. The argument remains a real failure. -/
theorem priority_boundary :
    let t := app objFirst predFirst
    let k := Issue.binder (.arr .ind .prop)
    AtBinder true t (.arg k) ∧ FirstAt true t (.fn (.body k)) ∧
      FirstAt false t (.arg k) ∧ ¬ FirstAt true t (.arg k) := by
  refine ⟨.arg (.here (by intro eq; cases eq)), (inspect_first _ _ _).mp rfl,
    (inspect_first _ _ _).mp rfl, ?_⟩
  intro h
  have eq := (inspect_first _ _ _).mpr h
  cases eq

end M2.TwoBinder
#print axioms M2.TwoBinder.AtBinder.reject
#print axioms M2.TwoBinder.inspect_complete
#print axioms M2.TwoBinder.inspect_first
#print axioms M2.TwoBinder.FirstAt.unique
#print axioms M2.TwoBinder.priority_boundary

namespace M2.TwoBinder
open T

/-- The two failures also coexist in a well-typed implication. -/
def diagnosticPair := app (app (free 0) objFirst) predFirst

theorem typed_priority :
    let G := push ImpTy (fun _ => none)
    let k := Issue.binder (.arr .ind .prop)
    Has G (fun _ => none) diagnosticPair .prop ∧
    (∀ D : Type, Models G (fun _ => (Val.arrow : Val D))) ∧
    checkedEval (fun _ => .arrow) (fun _ => (Val.invalid : Val Unit))
      true ⟨fun _ => ⟨()⟩, fun _ => rfl⟩ diagnosticPair = .error (.fn (.arg (.body k))) ∧
    checkedEval (fun _ => .arrow) (fun _ => (Val.invalid : Val Empty))
      false ⟨fun h => False.elim (Bool.false_ne_true h),
        fun h => h.elim (fun x => nomatch x)⟩ diagnosticPair = .error (.arg k) := by
  refine ⟨.ap (a := .prop) (.ap (a := .prop) (.var rfl)
    (.quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl)))))
    (.quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl)))), ?_, rfl, rfl⟩
  intro D i a eq
  cases i with
  | zero =>
    change some ImpTy = some a at eq
    cases eq
    exact .arrow
  | succ n => cases eq

/-- Renaming bound indices preserves the exact error, including its path. -/
theorem inspect_ren (b : Bool) (r : Nat → Nat) (t : T) :
    inspectQ b (ren r t) = inspectQ b t := by
  induction t generalizing r b with
  | free | bound => rfl
  | app f u ih jh =>
    rw [ren, inspectQ, inspectQ, ih b r, jh b r]
  | all k s ih =>
    cases k with
    | prop | arr => rfl
    | ind =>
      cases b with
      | false => rfl
      | true =>
        change (inspectQ true (ren (up r) s)).map Issue.body =
          (inspectQ true s).map Issue.body
        rw [ih true (up r)]

/-- A clean replacement cannot remove, move or preempt an existing error. -/
theorem inspect_sub_clean (b : Bool) (x : Nat) (u t : T)
    (clean : inspectQ b u = none) : inspectQ b (sub x u t) = inspectQ b t := by
  induction t generalizing u b with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h]
      exact clean
    · rw [sub, ite_eq_right h]
  | bound => rfl
  | app f v ih jh =>
    rw [sub, inspectQ, inspectQ, ih b u clean, jh b u clean]
  | all k s ih =>
    cases k with
    | prop | arr => rfl
    | ind =>
      cases b with
      | false => rfl
      | true =>
        change (inspectQ true (sub x (liftT u) s)).map Issue.body =
          (inspectQ true s).map Issue.body
        rw [ih true (liftT u) ((inspect_ren true Nat.succ u).trans clean)]

theorem inspect_named_clean (b : Bool) (scope : List Nat) (x : Nat) (v s : N)
    (clean : inspectQ b (resolve (env scope) v) = none) :
    inspectQ b (resolve (env scope) (namedSub scope x v s)) =
      inspectQ b (resolve (env scope) s) := by
  rw [named_indexed_agreement]
  exact inspect_sub_clean b x _ _ clean

end M2.TwoBinder
#print axioms M2.TwoBinder.typed_priority
#print axioms M2.TwoBinder.inspect_ren
#print axioms M2.TwoBinder.inspect_sub_clean
#print axioms M2.TwoBinder.inspect_named_clean

namespace M2.TwoBinder
open T

/-- A target is visited before any unsupported binder. At an application
the argument gets a turn only if the original function passes inspection. -/
def Early (b : Bool) (x : Nat) : T → Prop
  | free y => y = x
  | bound _ => False
  | app f u => Early b x f ∨ (inspectQ b f = none ∧ Early b x u)
  | all k s => k = .ind ∧ b = true ∧ Early b x s

private def chooseIssue (f u : Option Issue) : Option Issue :=
  match f with
  | some i => some (.fn i)
  | none => u.map Issue.arg

private theorem choose_eq (f u g v : Option Issue) :
    chooseIssue f u = chooseIssue g v ↔ f = g ∧ (g = none → u = v) := by
  cases f with
  | none =>
    cases g with
    | none =>
      constructor
      · intro h
        refine ⟨rfl, fun _ => ?_⟩
        cases u <;> cases v <;> cases h <;> rfl
      · intro h
        rw [h.2 rfl]
    | some i =>
      constructor
      · intro h; cases u <;> cases h
      · intro h; cases h.1
  | some i =>
    cases g with
    | none =>
      constructor
      · intro h; cases v <;> cases h
      · intro h; cases h.1
    | some j =>
      constructor
      · intro h; cases h; exact ⟨rfl, fun e => by cases e⟩
      · intro h; cases h.1; rfl

/-- If the replacement fails, the exact path survives iff no occurrence
of x precedes the old failure (or the end of a clean traversal). -/
theorem inspect_sub_bad (b : Bool) (x : Nat) (u t : T)
    (bad : inspectQ b u ≠ none) :
    inspectQ b (sub x u t) = inspectQ b t ↔ ¬ Early b x t := by
  induction t generalizing b u with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h]
      exact ⟨fun eq => False.elim (bad eq), fun ne => False.elim (ne h)⟩
    · rw [sub, ite_eq_right h]
      exact ⟨fun _ => h, fun _ => rfl⟩
  | bound => exact ⟨fun _ h => h, fun _ => rfl⟩
  | app f v ih jh =>
    change chooseIssue (inspectQ b (sub x u f)) (inspectQ b (sub x u v)) =
      chooseIssue (inspectQ b f) (inspectQ b v) ↔ _
    refine (choose_eq _ _ _ _).trans ?_
    constructor
    · intro h occ
      cases occ with
      | inl l => exact (ih b u bad).mp h.1 l
      | inr r => exact (jh b u bad).mp (h.2 r.1) r.2
    · intro h
      exact ⟨(ih b u bad).mpr (fun l => h (.inl l)),
        fun e => (jh b u bad).mpr (fun r => h (.inr ⟨e, r⟩))⟩
  | all k s ih =>
    cases k with
    | prop | arr => exact ⟨fun _ h => (by cases h.1), fun _ => rfl⟩
    | ind =>
      cases b with
      | false => exact ⟨fun _ h => Bool.false_ne_true h.2.1, fun _ => rfl⟩
      | true =>
        have lifted : inspectQ true (liftT u) ≠ none :=
          fun e => bad ((inspect_ren true Nat.succ u).symm.trans e)
        have inj (a c : Option Issue) : a.map Issue.body = c.map Issue.body ↔ a = c := by
          constructor
          · intro h; cases a <;> cases c <;> cases h <;> rfl
          · intro h; cases h; rfl
        refine (inj (inspectQ true (sub x (liftT u) s)) (inspectQ true s)).trans ?_
        exact (ih true (liftT u) lifted).trans
          ⟨fun h e => h e.2.2, fun h e => h ⟨rfl, rfl, e⟩⟩

theorem inspect_sub_exact (b : Bool) (x : Nat) (u t : T) :
    inspectQ b (sub x u t) = inspectQ b t ↔ inspectQ b u = none ∨ ¬ Early b x t := by
  cases eq : inspectQ b u with
  | none => exact ⟨fun _ => .inl rfl, fun _ => inspect_sub_clean b x u t eq⟩
  | some i =>
    have bad : inspectQ b u ≠ none := by rw [eq]; intro h; cases h
    exact (inspect_sub_bad b x u t bad).trans
      ⟨Or.inr, fun h => h.elim (fun e => by cases e) id⟩

theorem inspect_named_exact (b : Bool) (scope : List Nat) (x : Nat) (v s : N) :
    inspectQ b (resolve (env scope) (namedSub scope x v s)) =
      inspectQ b (resolve (env scope) s) ↔
    inspectQ b (resolve (env scope) v) = none ∨ ¬ Early b x (resolve (env scope) s) := by
  rw [named_indexed_agreement]
  exact inspect_sub_exact b x _ _

end M2.TwoBinder
#print axioms M2.TwoBinder.inspect_sub_bad
#print axioms M2.TwoBinder.inspect_sub_exact
#print axioms M2.TwoBinder.inspect_named_exact

namespace M2.TwoBinder
open T

/-- A typed implication fails both before and after substitution.
Changing which side holds the target changes whether the path moves. -/
theorem preemption_cases :
    let G := push ImpTy (push .prop (fun _ => none))
    let B : Ctx := fun _ => none
    let left := app (app (free 0) (free 1)) predFirst
    let right := app (app (free 0) predFirst) (free 1)
    let err := Issue.binder (.arr .ind .prop)
    Has G B left .prop ∧ Has G B right .prop ∧ Has G B predFirst .prop ∧
    inspectQ true left = some (.arg err) ∧
    inspectQ true (sub 1 predFirst left) = some (.fn (.arg err)) ∧
    inspectQ true right = some (.fn (.arg err)) ∧
    inspectQ true (sub 1 predFirst right) = inspectQ true right ∧
    FV 1 right ∧ ¬ Early true 1 right := by
  have hp : Has (push ImpTy (push .prop (fun _ => none))) (fun _ => none)
      predFirst .prop := .quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl)))
  refine ⟨.ap (a := .prop) (.ap (a := .prop) (.var rfl) (.var rfl)) hp,
    .ap (a := .prop) (.ap (a := .prop) (.var rfl) hp) (.var rfl),
    hp, rfl, rfl, rfl, rfl, .inr rfl, ?_⟩
  rintro ((h | ⟨_, h⟩) | ⟨h, _⟩)
  · cases h
  · cases h.1
  · cases h

end M2.TwoBinder
#print axioms M2.TwoBinder.preemption_cases

namespace M2.TwoBinder
open T

/-- A scan stops at the first unsupported binder or the first target.
The latter stores how to prefix the replacement's path. -/
inductive Plan where
  | clear
  | blocked (e : Issue)
  | target (wrap : Issue → Issue)

def Plan.run (e : Issue) : Plan → Option Issue
  | .clear => none
  | .blocked i => some i
  | .target w => some (w e)

def Plan.enter (step : Issue → Issue) : Plan → Plan
  | .clear => .clear
  | .blocked i => .blocked (step i)
  | .target w => .target (fun e => step (w e))

def planApp (f u : Plan) : Plan :=
  match f with
  | .clear => u.enter Issue.arg
  | .blocked i => .blocked (.fn i)
  | .target w => .target (fun e => .fn (w e))

def plan (b : Bool) (x : Nat) : T → Plan
  | free y => if y = x then .target id else .clear
  | bound _ => .clear
  | app f v => planApp (plan b x f) (plan b x v)
  | all .ind s => if b then (plan true x s).enter Issue.body else .clear
  | all .prop _ => .blocked (.binder .prop)
  | all (.arr a c) _ => .blocked (.binder (.arr a c))

theorem plan_app (e : Issue) (f u : Plan) :
    (planApp f u).run e = chooseIssue (f.run e) (u.run e) := by
  cases f <;> cases u <;> rfl

theorem plan_bad (b : Bool) (x : Nat) (u t : T) (e : Issue)
    (bad : inspectQ b u = some e) :
    inspectQ b (sub x u t) = (plan b x t).run e := by
  induction t generalizing b u with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h, plan, ite_eq_left h]
      exact bad
    · rw [sub, ite_eq_right h, plan, ite_eq_right h]
      rfl
  | bound => rfl
  | app f v ih jh =>
    change chooseIssue (inspectQ b (sub x u f)) (inspectQ b (sub x u v)) =
      (planApp (plan b x f) (plan b x v)).run e
    rw [ih b u bad, jh b u bad, plan_app]
  | all k s ih =>
    cases k with
    | prop | arr => rfl
    | ind =>
      cases b with
      | false => rfl
      | true =>
        change (inspectQ true (sub x (liftT u) s)).map Issue.body =
          ((plan true x s).enter Issue.body).run e
        rw [ih true (liftT u) ((inspect_ren true Nat.succ u).trans bad)]
        cases plan true x s <;> rfl

/-- The two summaries depend only on the source. No replacement syntax
is needed once its diagnostic is known. -/
def predict (b : Bool) (x : Nat) (t : T) : Option Issue → Option Issue
  | none => inspectQ b t
  | some e => (plan b x t).run e

theorem predict_exact (b : Bool) (x : Nat) (u t : T) :
    inspectQ b (sub x u t) = predict b x t (inspectQ b u) := by
  cases h : inspectQ b u with
  | none => exact inspect_sub_clean b x u t h
  | some e => exact plan_bad b x u t e h

theorem predict_named (b : Bool) (scope : List Nat) (x : Nat) (v t : N) :
    inspectQ b (resolve (env scope) (namedSub scope x v t)) =
      predict b x (resolve (env scope) t) (inspectQ b (resolve (env scope) v)) := by
  rw [named_indexed_agreement]
  exact predict_exact b x _ _

theorem predict_cases :
    let t := app (all .ind (app (free 0) (free 1))) predFirst
    let e := Issue.binder .prop
    let old := Issue.arg (.binder (.arr .ind .prop))
    predict true 1 t (some e) = some (.fn (.body (.arg e))) ∧
    predict false 1 t (some e) = some old ∧
    predict true 1 t none = some old ∧
    predict true 1 (app predFirst (free 1)) (some e) =
      some (.fn (.binder (.arr .ind .prop))) :=
  ⟨rfl, rfl, rfl, rfl⟩

end M2.TwoBinder
#print axioms M2.TwoBinder.Plan
#print axioms M2.TwoBinder.Plan.run
#print axioms M2.TwoBinder.Plan.enter
#print axioms M2.TwoBinder.planApp
#print axioms M2.TwoBinder.plan
#print axioms M2.TwoBinder.plan_app
#print axioms M2.TwoBinder.plan_bad
#print axioms M2.TwoBinder.predict_exact
#print axioms M2.TwoBinder.predict_named
#print axioms M2.TwoBinder.predict_cases

namespace M2.TwoBinder
open T

/-- Equal output paths force equal replacement diagnostics unless
the source diagnostic itself survived. No decidable equality on issues. -/
theorem diagnostic_collision (b : Bool) (x : Nat) (u v t : T)
    (eq : inspectQ b (sub x u t) = inspectQ b (sub x v t)) :
    inspectQ b u = inspectQ b v ∨ inspectQ b (sub x u t) = inspectQ b t := by
  induction t generalizing b u v with
  | free y =>
    by_cases h : y = x
    · rw [sub, ite_eq_left h, sub, ite_eq_left h] at eq
      exact .inl eq
    · right
      rw [sub, ite_eq_right h]
  | bound => exact .inr rfl
  | app f a ih jh =>
    change chooseIssue (inspectQ b (sub x u f)) (inspectQ b (sub x u a)) =
      chooseIssue (inspectQ b (sub x v f)) (inspectQ b (sub x v a)) at eq
    obtain ⟨ef, ea⟩ := (choose_eq _ _ _ _).mp eq
    rcases ih b u v ef with same | old
    · exact .inl same
    cases hf : inspectQ b f with
    | some e =>
      right
      change chooseIssue (inspectQ b (sub x u f)) (inspectQ b (sub x u a)) =
        chooseIssue (inspectQ b f) (inspectQ b a)
      rw [old, hf]
      rfl
    | none =>
      rcases jh b u v (ea (ef.symm.trans (old.trans hf))) with same | prior
      · exact .inl same
      · right
        change chooseIssue (inspectQ b (sub x u f)) (inspectQ b (sub x u a)) =
          chooseIssue (inspectQ b f) (inspectQ b a)
        rw [old, prior]
  | all k s ih =>
    cases k with
    | prop | arr => exact .inr rfl
    | ind =>
      cases b with
      | false => exact .inr rfl
      | true =>
        have inj (p q : Option Issue) (h : p.map Issue.body = q.map Issue.body) : p = q := by
          cases p <;> cases q <;> cases h <;> rfl
        have inner := inj (inspectQ true (sub x (liftT u) s))
          (inspectQ true (sub x (liftT v) s)) eq
        rcases ih true (liftT u) (liftT v) inner with same | old
        · exact .inl ((inspect_ren true Nat.succ u).symm.trans
            (same.trans (inspect_ren true Nat.succ v)))
        · exact .inr (congrArg (Option.map Issue.body) old)

theorem diagnostic_eq_iff (b : Bool) (x : Nat) (u v t : T) :
    inspectQ b (sub x u t) = inspectQ b (sub x v t) ↔
      inspectQ b u = inspectQ b v ∨ ¬ Early b x t := by
  constructor
  · intro h
    rcases diagnostic_collision b x u v t h with same | old
    · exact .inl same
    rcases (inspect_sub_exact b x u t).mp old with hu | no
    · rcases (inspect_sub_exact b x v t).mp (h.symm.trans old) with hv | no
      · exact .inl (hu.trans hv.symm)
      · exact .inr no
    · exact .inr no
  · rintro (same | no)
    · rw [predict_exact, predict_exact, same]
    · exact ((inspect_sub_exact b x u t).mpr (.inr no)).trans
        ((inspect_sub_exact b x v t).mpr (.inr no)).symm

theorem diagnostic_named_eq_iff (b : Bool) (scope : List Nat) (x : Nat) (u v t : N) :
    let read := resolve (env scope)
    inspectQ b (read (namedSub scope x u t)) = inspectQ b (read (namedSub scope x v t)) ↔
      inspectQ b (read u) = inspectQ b (read v) ∨ ¬ Early b x (read t) := by
  dsimp only
  rw [named_indexed_agreement, named_indexed_agreement]
  exact diagnostic_eq_iff b x _ _ _

end M2.TwoBinder
#print axioms M2.TwoBinder.diagnostic_collision
#print axioms M2.TwoBinder.diagnostic_eq_iff
#print axioms M2.TwoBinder.diagnostic_named_eq_iff

namespace M2.TwoBinder
open T

/-- Simultaneous replacement of free variables. Inserted trees are
not traversed again. Lift every image when entering a quantifier. -/
def many (σ : Env) : T → T
  | free i => σ i
  | bound i => bound i
  | app f u => app (many σ f) (many σ u)
  | all k s => all k (many (fun i => liftT (σ i)) s)

theorem many_typed {G H B : Ctx} {t : T} {a : Ty} (ht : Has G B t a)
    (σ : Env) (ok : ∀ i k, G i = some k → Has H B (σ i) k) :
    Has H B (many σ t) a := by
  induction ht generalizing σ with
  | var h => exact ok _ _ h
  | idx h => exact .idx h
  | ap _ _ ih jh => exact .ap (ih σ ok) (jh σ ok)
  | quant _ ih =>
    exact .quant (ih (fun i => liftT (σ i))
      (fun i k h => ren_ty (ok i k h) Nat.succ _ (fun _ => rfl)))

theorem many_ren (t : T) (r : Nat → Nat) (σ τ : Env)
    (h : ∀ i, ren r (σ i) = τ i) :
    ren r (many σ t) = many τ (ren r t) := by
  induction t generalizing r σ τ with
  | free i => exact h i
  | bound => rfl
  | app f u ih jh => exact M2.congrArg₂ app (ih r σ τ h) (jh r σ τ h)
  | all k s ih =>
    apply congrArg (all k)
    apply ih (up r) (fun i => liftT (σ i)) (fun i => liftT (τ i))
    intro i
    exact (square (σ i) (up r) Nat.succ Nat.succ r (fun _ => rfl)).trans
      (congrArg liftT (h i))

/-- The existing named freshening algorithm realizes the indexed operation. -/
theorem many_resolve (s : N) (σ : Nat → N) (e d τ : Env)
    (h : ∀ y, Uses y s → resolve d (σ y) = many τ (e y)) :
    resolve d (replaceN σ s) = many τ (resolve e s) := by
  induction s generalizing σ e d τ with
  | var y => exact h y rfl
  | ap f a ih jh =>
    exact M2.congrArg₂ app (ih σ e d τ (fun y p => h y (.inl p)))
      (jh σ e d τ (fun y p => h y (.inr p)))
  | quant y k s ih =>
    let z := freshName σ s
    apply congrArg (all k)
    apply ih (fun i => if i = y then .var z else σ i) (extend e y) (extend d z)
      (fun i => liftT (τ i))
    intro i p
    by_cases eq : i = y
    · rw [ite_eq_left eq]
      change extend d z z = many _ (extend e y i)
      have hi : extend e y i = bound 0 := ite_eq_left eq
      rw [hi]
      exact ite_eq_left rfl
    · have hi : extend e y i = liftT (e i) := ite_eq_right eq
      rw [ite_eq_right eq, hi]
      exact (fresh_lift σ s i p d).trans ((congrArg liftT (h i p)).trans
        (many_ren (e i) Nat.succ τ (fun j => liftT (τ j)) (fun _ => rfl)))

def scanMany (b : Bool) (issues : Nat → Option Issue) : T → Option Issue
  | free i => issues i
  | bound _ => none
  | app f u => chooseIssue (scanMany b issues f) (scanMany b issues u)
  | all .ind s => if b then (scanMany true issues s).map Issue.body else none
  | all .prop _ => some (.binder .prop)
  | all (.arr a c) _ => some (.binder (.arr a c))

theorem scan_many_exact (b : Bool) (issues : Nat → Option Issue) (σ : Env) (t : T)
    (h : ∀ i, inspectQ b (σ i) = issues i) :
    inspectQ b (many σ t) = scanMany b issues t := by
  induction t generalizing b σ with
  | free i => exact h i
  | bound => rfl
  | app f u ih jh =>
    change chooseIssue (inspectQ b (many σ f)) (inspectQ b (many σ u)) =
      chooseIssue (scanMany b issues f) (scanMany b issues u)
    rw [ih b σ h, jh b σ h]
  | all k s ih =>
    cases k with
    | prop | arr => rfl
    | ind =>
      cases b with
      | false => rfl
      | true =>
        exact congrArg (Option.map Issue.body)
          (ih true (fun i => liftT (σ i))
            (fun i => (inspect_ren true Nat.succ (σ i)).trans (h i)))

theorem scan_many_named (b : Bool) (σ : Nat → N) (d : Env) (s : N) :
    inspectQ b (resolve d (replaceN σ s)) =
      scanMany b (fun i => inspectQ b (resolve d (σ i))) (resolve free s) := by
  rw [many_resolve s σ free d (fun i => resolve d (σ i)) (fun _ _ => rfl)]
  exact scan_many_exact b _ _ _ (fun _ => rfl)

end M2.TwoBinder
#print axioms M2.TwoBinder.many_typed
#print axioms M2.TwoBinder.many_ren
#print axioms M2.TwoBinder.many_resolve
#print axioms M2.TwoBinder.scan_many_exact
#print axioms M2.TwoBinder.scan_many_named

namespace M2.TwoBinder
open T
variable {α : Type}

/-- All images are evaluated in the original environment. -/
theorem many_eval (σ ρ δ : Nat → Val α) (τ : Env) (t : T)
    (h : ∀ i, Agree (evaluate σ ρ (τ i)) (δ i)) :
    Agree (evaluate σ ρ (many τ t)) (evaluate δ ρ t) := by
  induction t generalizing ρ τ with
  | free i => exact h i
  | bound => exact .same _
  | app _ _ ih jh => exact .apply (ih ρ τ h) (jh ρ τ h)
  | all k s ih =>
    cases k with
    | ind =>
      apply Agree.prop
      apply forall_congr'
      intro z
      exact (ih (consVal z ρ) (fun i => liftT (τ i))
        (fun i => (eval_ren σ ρ (consVal z ρ) Nat.succ (τ i) (fun _ => rfl)).chain (h i))).read
    | prop | arr => exact .same _

theorem many_named_eval (σ ρ : Nat → Val α) (d : Env) (τ : Nat → N) (s : N) :
    Agree (evaluate σ ρ (resolve d (replaceN τ s)))
      (evaluate (fun i => evaluate σ ρ (resolve d (τ i))) ρ (resolve free s)) := by
  rw [many_resolve s τ free d (fun i => resolve d (τ i)) (fun _ _ => rfl)]
  exact many_eval σ ρ _ _ _ (fun _ => .same _)

/-- Under a binder, inserting name 1 for 0 must not trigger the
replacement for 1. Both outputs type-check, but only one passes inspection. -/
theorem many_order :
    let G : Ctx := fun _ => some .prop
    let B : Ctx := fun _ => none
    let t := all .ind (free 0)
    let τ : Env := fun i => if i = 0 then free 1 else predFirst
    let seqResult := sub 1 predFirst (sub 0 (free 1) t)
    Has G B t .prop ∧ (∀ i, Has G B (τ i) .prop) ∧
    Has G B (many τ t) .prop ∧ Has G B seqResult .prop ∧
    many τ t = all .ind (free 1) ∧ inspectQ true (many τ t) = none ∧
    inspectQ true seqResult = some (.body (.binder (.arr .ind .prop))) ∧
    inspectQ false seqResult = none := by
  refine ⟨.quant (.var rfl), ?_, .quant (.var rfl),
    .quant (.quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl)))),
    rfl, rfl, rfl, rfl⟩
  intro i
  change Has (fun _ => some Ty.prop) (fun _ => none) (if i = 0 then free 1 else predFirst) .prop
  by_cases h : i = 0
  · rw [ite_eq_left h]
    exact .var rfl
  · rw [ite_eq_right h]
    exact .quant (.quant (.ap (a := .ind) (.idx rfl) (.idx rfl)))

theorem many_lift_test :
    many (fun _ => bound 0) (all .ind (all .ind (app (free 2) (bound 0)))) =
      all .ind (all .ind (app (bound 2) (bound 0))) := rfl

end M2.TwoBinder
#print axioms M2.TwoBinder.many_eval
#print axioms M2.TwoBinder.many_named_eval
#print axioms M2.TwoBinder.many_order
#print axioms M2.TwoBinder.many_lift_test
