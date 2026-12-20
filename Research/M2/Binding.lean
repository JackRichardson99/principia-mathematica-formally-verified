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
  | free y => by_cases h : y = x <;> simp [sub, ren, h]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app (ih u r) (jh u r)
  | all a t ih =>
    have e : ren (up r) (liftT u) = liftT (ren r u) :=
      square u (up r) Nat.succ Nat.succ r (fun _ => rfl)
    simp only [sub, ren, ih, e]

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
  | free y => exact if_neg (show y ≠ x from h)
  | bound => rfl
  | app f a ih jh =>
    exact congrArg₂ app (ih u (fun p => h (.inl p))) (jh u (fun p => h (.inr p)))
  | all a t ih => exact congrArg (all a) (ih (liftT u) h)

theorem subst_identity (x : Nat) (t : T) : sub x (free x) t = t := by
  induction t with
  | free y => by_cases h : y = x <;> simp [sub, h]
  | bound => rfl
  | app f a ih jh => exact congrArg₂ app ih jh
  | all a t ih => exact congrArg (all a) ih

theorem subst_composition (x y : Nat) (u v t : T) (ne : x ≠ y) (fresh : ¬ FV x v) :
    sub y v (sub x u t) = sub x (sub y v u) (sub y v t) := by
  induction t generalizing u v with
  | free z =>
    by_cases hx : z = x
    · subst z
      simp [sub, ne]
    by_cases hy : z = y
    · simp only [sub, if_neg hx, if_pos hy]
      exact (subst_absent x _ v fresh).symm
    · simp [sub, hx, hy]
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
  | @var y c p =>
    by_cases e : y = x
    · subst y
      have eq := Option.some.inj (p.symm.trans hx)
      subst c
      simpa only [sub, if_pos rfl] using hu
    · rw [sub, if_neg e]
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

end M2

#print axioms M2.subst_identity
#print axioms M2.subst_absent
#print axioms M2.subst_composition
#print axioms M2.subst_preserves_typing
#print axioms M2.subst_preserves_scope
