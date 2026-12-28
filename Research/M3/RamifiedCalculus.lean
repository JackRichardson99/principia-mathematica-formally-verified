import Research.M3.RamifiedTypes
import Research.M2.Star12Boundary
/-
CC-020 to CC-024 · A small calculus with types and orders, kept apart from M2.
Experimental, AI-drafted, pending review by Codex. Nothing in M2 depends on it.

Types are those of `RamifiedTypes` (#121). A predicate type is a list of
argument types and a level. Church's names; not a transcription of PM.

* `RHas`, `RTyped`  : typing. A term is a variable or a function with some
                      arguments; there are no abstraction terms.
* `ordF`            : the order of a matrix. A free variable counts with its
                      order, a bound variable with its order plus one.
* `RTrace G Ax`     : ∗1·2 to ∗1·6, instantiation and existence at *names*,
                      ∗10·12, ∗10·01 (one direction) and generalization, with a set Ax
                      of further axioms. `RTrace G None'` has no comprehension.
* `Comp G`          : **restricted comprehension**. For an argument type a, a
                      level n with a of lower order, and a typed matrix p with
                      ordF p ≤ n:   (∃f)(x)(p ≡ f x),  f of level n.
* `red`             : the shape of ∗12·1 at a function *variable*. It is a
                      statement only; it is never assumed.

The rule on orders is Church's comprehension condition (JSL 41, 1976) as
recalled for CL-021: the bound variables of p have order below n, the free ones
at most n. The paper was not opened again for this file.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Syntax -/

inductive RF where
  | atom (t : T)
  | neg (p : RF)
  | disj (p r : RF)
  | bind (q : Q) (a : RTy) (p : RF)

namespace RF
abbrev imp (p r : RF) : RF := .disj (.neg p) r
abbrev conj (p r : RF) : RF := .neg (.disj (.neg p) (.neg r))
abbrev iff (p r : RF) : RF := conj (imp p r) (imp r p)
abbrev all (a : RTy) (p : RF) : RF := .bind univ a p
abbrev ex (a : RTy) (p : RF) : RF := .bind exist a p
end RF

abbrev RCtx := Nat → Option RTy
def rpush (a : RTy) (B : RCtx) : RCtx
  | 0 => some a
  | i+1 => B i
def rnil : RCtx := fun _ => none

/-- A typed term is a variable, or a function with arguments of exactly the
    declared ramified types. Filling a place does not lower the level. -/
inductive RHas (G : RCtx) : RCtx → T → RTy → Prop
  | var {B y a} : G y = some a → RHas G B (free y) a
  | idx {B i a} : B i = some a → RHas G B (bound i) a
  | ap {B f u a r n} : RHas G B f (.pred (.cons a r) n) → RHas G B u a → RHas G B (app f u) (.pred r n)

def RTyped (G : RCtx) : RCtx → RF → Prop
  | B, .atom t => ∃ n, RHas G B t (.pred .nil n)
  | B, .neg p => RTyped G B p
  | B, .disj p r => RTyped G B p ∧ RTyped G B r
  | B, .bind _ a p => WF a ∧ RTyped G (rpush a B) p

/-- Every declared type is well formed (the vicious-circle condition). -/
def WFC (G : RCtx) : Prop := ∀ i a, G i = some a → WF a

def look (G : RCtx) (i : Nat) : Nat := match G i with | some a => order a | none => 0
/-- The highest order of a variable of the term. -/
def ordT (G B : RCtx) : T → Nat
  | .free y => look G y
  | .bound i => look B i
  | .app f u => max (ordT G B f) (ordT G B u)
  | .all _ _ => 0
/-- The order of a matrix. -/
def ordF (G : RCtx) : RCtx → RF → Nat
  | B, .atom t => ordT G B t
  | B, .neg p => ordF G B p
  | B, .disj p r => max (ordF G B p) (ordF G B r)
  | B, .bind _ a p => max (order a + 1) (ordF G (rpush a B) p)

def rapply (s : Action) : RF → RF
  | .atom t => .atom (act s t)
  | .neg p => .neg (rapply s p)
  | .disj p r => .disj (rapply s p) (rapply s r)
  | .bind q a p => .bind q a (rapply (under s) p)
abbrev rshift := rapply weak
abbrev rat (y : Nat) (u : RF) : RF := rapply (openA (free y)) u
abbrev rgen (y : Nat) (a : RTy) (u : RF) : RF := .bind univ a (rapply (closeA y) u)

/-! ## 2. Erasure into M2 -/

def eraseF : RF → F
  | .atom t => .atom t
  | .neg p => .neg (eraseF p)
  | .disj p r => .disj (eraseF p) (eraseF r)
  | .bind q a p => .bind q (erase a) (eraseF p)
def eraseC (G : RCtx) : Ctx := fun i => (G i).map erase

theorem eraseC_push (a : RTy) (B : RCtx) : eraseC (rpush a B) = push (erase a) (eraseC B) :=
  funext fun i => by cases i <;> rfl

theorem erase_has {G B : RCtx} {t : T} {a : RTy} (h : RHas G B t a) : Has (eraseC G) (eraseC B) t (erase a) := by
  induction h with
  | var e => exact .var (by simp [eraseC, e])
  | idx e => exact .idx (by simp [eraseC, e])
  | ap _ _ ih jh => exact .ap ih jh

/-- Erasure preserves typing. -/
theorem erase_typed {G : RCtx} {p : RF} : ∀ {B : RCtx}, RTyped G B p → Typed (eraseC G) (eraseC B) (eraseF p) := by
  induction p with
  | atom t => rintro B ⟨n, h⟩; exact erase_has h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind q a p ih => intro B h; have := ih h.2; rw [eraseC_push] at this; exact this

/-- Erasure commutes with every substitution. -/
theorem erase_apply (p : RF) : ∀ s : Action, eraseF (rapply s p) = applyF s (eraseF p) := by
  induction p with
  | atom => exact fun _ => rfl
  | neg _ ih => exact fun s => congrArg F.neg (ih s)
  | disj _ _ ih jh => intro s; show F.disj _ _ = F.disj _ _; rw [ih s, jh s]
  | bind q a _ ih => exact fun s => congrArg (F.bind q (erase a)) (ih (under s))

/-! ## 3. Orders and substitution (CC-022) -/

/-- In a well-formed context the highest order in a term is the order of its
    own type: the arguments of a function are of lower order than the function. -/
theorem ordT_eq {G B : RCtx} (hG : WFC G) (hB : WFC B) {t : T} {a : RTy} (h : RHas G B t a) :
    ordT G B t = order a ∧ WF a := by
  induction h with
  | @var y a e => exact ⟨by simp [ordT, look, e], hG y a e⟩
  | @idx i a e => exact ⟨by simp [ordT, look, e], hB i a e⟩
  | @ap f u a r n _ _ ih jh =>
    have ⟨e, w⟩ := ih
    have ⟨e', _⟩ := jh
    have lt := argument_below a r n w
    refine ⟨?_, ⟨w.1.2, Nat.lt_of_le_of_lt ?_ w.2⟩⟩
    · show max _ _ = n
      rw [e, e']; show max n (order a) = n; omega
    · show maxOrder r ≤ max (order a) (maxOrder r); omega

theorem wfc_push {B : RCtx} {a : RTy} (h : WFC B) (w : WF a) : WFC (rpush a B) := fun i b e => by
  cases i with
  | zero => cases e; exact w
  | succ j => exact h j b e
theorem wfc_nil : WFC rnil := fun _ _ e => by cases e

/-- A substitution that respects ramified types. -/
structure RMaps (s : Action) (G B D : RCtx) : Prop where
  names : ∀ y a, G y = some a → RHas G D (s.name y) a
  indices : ∀ i a, B i = some a → RHas G D (s.idx i) a

theorem rhas_ren {G B D : RCtx} {t : T} {a : RTy} (h : RHas G B t a) (r : Nat → Nat)
    (hr : ∀ i b, B i = some b → D (r i) = some b) : RHas G D (ren r t) a := by
  induction h generalizing D with
  | var e => exact .var e
  | idx e => exact .idx (hr _ _ e)
  | ap _ _ ih jh => exact .ap (ih hr) (jh hr)

theorem rmaps_under {s : Action} {G B D : RCtx} (h : RMaps s G B D) (a : RTy) :
    RMaps (under s) G (rpush a B) (rpush a D) where
  names y b e := rhas_ren (h.names y b e) Nat.succ fun _ _ k => k
  indices i b e := by
    cases i with
    | zero => exact .idx e
    | succ j => exact rhas_ren (h.indices j b e) Nat.succ fun _ _ k => k

theorem rhas_act {s : Action} {G B D : RCtx} (h : RMaps s G B D) {t : T} {a : RTy} (ht : RHas G B t a) :
    RHas G D (act s t) a := by
  induction ht with
  | var e => exact h.names _ _ e
  | idx e => exact h.indices _ _ e
  | ap _ _ ih jh => exact .ap ih jh

/-- **Order-preserving substitution.** A substitution that respects ramified
    types preserves typing and leaves the order of the matrix *equal*. -/
theorem order_preserved {G : RCtx} (hG : WFC G) {p : RF} : ∀ {s : Action} {B D : RCtx}, WFC B → WFC D →
    RMaps s G B D → RTyped G B p → RTyped G D (rapply s p) ∧ ordF G D (rapply s p) = ordF G B p := by
  induction p with
  | atom t =>
    rintro s B D hB hD h ⟨n, ht⟩
    have k := rhas_act h ht
    exact ⟨⟨n, k⟩, ((ordT_eq hG hD k).1).trans (ordT_eq hG hB ht).1.symm⟩
  | neg _ ih => exact fun hB hD h ht => ih hB hD h ht
  | disj p r ih jh =>
    intro s B D hB hD h ht
    have a := ih hB hD h ht.1; have b := jh hB hD h ht.2
    exact ⟨⟨a.1, b.1⟩, by show max _ _ = max _ _; rw [a.2, b.2]⟩
  | bind q a p ih =>
    intro s B D hB hD h ht
    have k := ih (wfc_push hB ht.1) (wfc_push hD ht.1) (rmaps_under h a) ht.2
    exact ⟨⟨ht.1, k.1⟩, by show max _ _ = max _ _; rw [k.2]⟩

/-- No function takes itself as argument. -/
theorem no_self_application {G B : RCtx} (hG : WFC G) (hB : WFC B) (t : T) (a : RTy) :
    ¬ RHas G B (app t t) a := fun h => by
  cases h with
  | @ap _ _ b r n h1 h2 =>
    have ⟨e, w⟩ := ordT_eq hG hB h1
    have e' := (ordT_eq hG hB h2).1
    have lt := argument_below b r n w
    rw [e] at e'
    have : n = order b := e'
    omega

/-- There is no compound term of the type of individuals, so the question of
    CC-005 cannot arise in this language. -/
theorem no_compound_individual {G B : RCtx} {t : T} (h : RHas G B t .ind) :
    (∃ y, t = free y) ∨ ∃ i, t = bound i := by
  cases h with
  | var => exact .inl ⟨_, rfl⟩
  | idx => exact .inr ⟨_, rfl⟩

/-! ## 4. The calculus and the schemata -/

inductive RTrace (G : RCtx) (Ax : RF → Prop) : RF → Prop
  | taut {p} : RTyped G rnil p → RTrace G Ax (.imp (.disj p p) p)
  | add {p q} : RTyped G rnil p → RTyped G rnil q → RTrace G Ax (.imp q (.disj p q))
  | perm {p q} : RTyped G rnil p → RTyped G rnil q → RTrace G Ax (.imp (.disj p q) (.disj q p))
  | assoc {p q r} : RTyped G rnil p → RTyped G rnil q → RTyped G rnil r →
      RTrace G Ax (.imp (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum {p q r} : RTyped G rnil p → RTyped G rnil q → RTyped G rnil r →
      RTrace G Ax (.imp (.imp q r) (.imp (.disj p q) (.disj p r)))
  | mp {p q} : RTrace G Ax p → RTrace G Ax (.imp p q) → RTrace G Ax q
  /-- ∗10·1 at a name: principle A. -/
  | inst {y a u} : G y = some a → RTyped G (rpush a rnil) u → RTrace G Ax (.imp (.all a u) (rat y u))
  /-- ∗9·1 at a name: principle A. -/
  | exI {y a u} : G y = some a → RTyped G (rpush a rnil) u → RTrace G Ax (.imp (rat y u) (.ex a u))
  | dist {a p u} : WF a → RTyped G rnil p → RTyped G (rpush a rnil) u →
      RTrace G Ax (.imp (.all a (.disj (rshift p) u)) (.disj p (.all a u)))
  | exDef {a u} : WF a → RTyped G (rpush a rnil) u → RTrace G Ax (.imp (.ex a u) (.neg (.all a (.neg u))))
  | gen {y a u} : G y = some a → RTrace G Ax u → RTrace G Ax (rgen y a u)
  | ax {u} : Ax u → RTrace G Ax u

def None' : RF → Prop := fun _ => False
def Or' (A B : RF → Prop) : RF → Prop := fun u => A u ∨ B u

abbrev one (a : RTy) (n : Nat) : RTy := .pred (.cons a .nil) n

/-- (∃f)(x)(p ≡ f x). The matrix p is lifted past f, so f is not free in p. -/
abbrev comp (a : RTy) (n : Nat) (p : RF) : RF :=
  .ex (one a n) (.all a (.iff (rapply (under weak) p) (.atom (app (bound 1) (bound 0)))))

/-- The admissibility conditions of the schema. -/
structure Admissible (G : RCtx) (a : RTy) (n : Nat) (p : RF) : Prop where
  /-- the witness type is well formed: its argument has lower order -/
  wf : WF (one a n)
  /-- p is typed, with x as its only loose variable; parameters are names of G -/
  ty : RTyped G (rpush a rnil) p
  /-- free variables have order ≤ n, bound variables order < n -/
  ord : ordF G (rpush a rnil) p ≤ n

/-- **Restricted comprehension** (principle B). -/
inductive Comp (G : RCtx) : RF → Prop
  | mk {a n p} : Admissible G a n p → Comp G (comp a n p)

/-- Principle C: the same, with a predicative witness. -/
inductive PredComp (G : RCtx) : RF → Prop
  | mk {a p} : Admissible G a (order a + 1) p → PredComp G (comp a (order a + 1) p)

/-- Principle D: the bound variables of p may have any order. -/
inductive ImpredComp (G : RCtx) : RF → Prop
  | mk {a n p} : WF (one a n) → RTyped G (rpush a rnil) p → ImpredComp G (comp a n p)

/-- Principle E at a function variable y: (∃f)(x)(y x ≡ f x), with f predicative.
    The shape of ∗12·1. -/
abbrev red (a : RTy) (y : Nat) : RF :=
  .ex (one a (order a + 1)) (.all a (.iff (.atom (app (free y) (bound 0))) (.atom (app (bound 1) (bound 0)))))
inductive Red (G : RCtx) : RF → Prop
  | mk {a y n} : G y = some (one a n) → Red G (red a y)

theorem predComp_sub {G : RCtx} {u : RF} (h : PredComp G u) : Comp G u := by cases h with | mk h => exact .mk h
theorem comp_sub {G : RCtx} {u : RF} (h : Comp G u) : ImpredComp G u := by cases h with | mk h => exact .mk h.wf h.ty

theorem RTrace.mono {G : RCtx} {A B : RF → Prop} (h : ∀ u, A u → B u) {u : RF} (d : RTrace G A u) : RTrace G B u := by
  induction d with
  | taut h => exact .taut h
  | add h k => exact .add h k
  | perm h k => exact .perm h k
  | assoc h k l => exact .assoc h k l
  | sum h k l => exact .sum h k l
  | mp _ _ ih jh => exact .mp ih jh
  | inst e k => exact .inst e k
  | exI e k => exact .exI e k
  | dist w k l => exact .dist w k l
  | exDef w k => exact .exDef w k
  | gen e _ ih => exact .gen e ih
  | ax a => exact .ax (h _ a)

/-! ## 5. Semantics over chosen function domains (CC-023) -/

variable {α : Type}

/-- For each ramified type, the part of the simple domain its variables see. -/
abbrev RPart (α : Type) := (a : RTy) → Dom α (erase a) → Prop

def sat (S : RPart α) (σ : Nat → TV α) : RF → (Nat → TV α) → Prop
  | .atom t, ρ => taccepts (tev σ t ρ)
  | .neg p, ρ => ¬ sat S σ p ρ
  | .disj p r, ρ => sat S σ p ρ ∨ sat S σ r ρ
  | .bind .univ a p, ρ => ∀ v : Dom α (erase a), S a v → sat S σ p (tcons (some ⟨erase a, v⟩) ρ)
  | .bind .exist a p, ρ => ∃ v : Dom α (erase a), S a v ∧ sat S σ p (tcons (some ⟨erase a, v⟩) ρ)

def RMod (S : RPart α) (G : RCtx) (σ : Nat → TV α) : Prop :=
  ∀ i a, G i = some a → ∃ v : Dom α (erase a), S a v ∧ σ i = some ⟨erase a, v⟩

/-- True under every assignment that gives each name a value in its domain. -/
def Holds (S : RPart α) (G : RCtx) (u : RF) : Prop := ∀ σ : Nat → TV α, RMod S G σ → ∀ ρ, sat S σ u ρ

variable {S : RPart α}

theorem sat_apply (u : RF) : ∀ {s : Action} {σ' ρ' σ ρ : Nat → TV α},
    TRep s σ' ρ' σ ρ → (sat S σ' (rapply s u) ρ' ↔ sat S σ u ρ) := by
  induction u with
  | atom t =>
    intro s σ' ρ' σ ρ h
    show taccepts (tev σ' (act s t) ρ') ↔ taccepts (tev σ t ρ)
    rw [act_eq t h]
  | neg p ih => intro s σ' ρ' σ ρ h; exact not_congr (ih h)
  | disj p r ih jh => intro s σ' ρ' σ ρ h; exact or_congr (ih h) (jh h)
  | bind q a p ih =>
    intro s σ' ρ' σ ρ h
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih (h.under _))
    | exist => exact exists_congr fun v => and_congr .rfl (ih (h.under _))

theorem sat_open (σ ρ : Nat → TV α) (y : Nat) (u : RF) : sat S σ (rat y u) ρ ↔ sat S σ u (tcons (σ y) ρ) :=
  sat_apply u ⟨fun _ => rfl, fun i => by cases i <;> rfl⟩
theorem sat_shift (σ ρ : Nat → TV α) (v : TV α) (u : RF) : sat S σ (rshift u) (tcons v ρ) ↔ sat S σ u ρ :=
  sat_apply u ⟨fun _ => rfl, fun _ => rfl⟩
/-- The value of f does not matter to a matrix lifted past f. -/
theorem sat_lift (σ ρ : Nat → TV α) (f x : TV α) (u : RF) :
    sat S σ (rapply (under weak) u) (tcons x (tcons f ρ)) ↔ sat S σ u (tcons x ρ) :=
  sat_apply u (TRep.under ⟨fun _ => rfl, fun _ => rfl⟩ x)

theorem rmod_update {G : RCtx} {σ : Nat → TV α} {y : Nat} {a : RTy} {v : Dom α (erase a)} (hv : S a v)
    (m : RMod S G σ) (hy : G y = some a) : RMod S G (tupdate σ y (some ⟨erase a, v⟩)) := by
  intro i b e
  by_cases hi : i = y
  · subst hi; rw [hy] at e; cases e; exact ⟨v, hv, by simp [tupdate]⟩
  · obtain ⟨w, hw, h⟩ := m i b e; exact ⟨w, hw, by simp [tupdate, hi, h]⟩

/-- **Soundness**, for any choice of domains in which the added axioms hold.
    The domains need not be full, closed or nonempty. -/
theorem r_sound {G : RCtx} {Ax : RF → Prop} (hAx : ∀ u, Ax u → Holds S G u) {u : RF} (d : RTrace G Ax u) :
    Holds S G u := by
  induction d with
  | taut _ => exact fun σ _ ρ => (Classical.em _).symm.imp_right fun h => h.elim id id
  | add _ _ => exact fun σ _ ρ => (Classical.em _).symm.imp_right .inr
  | perm _ _ => exact fun σ _ ρ => (Classical.em _).symm.imp_right Or.symm
  | assoc _ _ _ =>
    exact fun σ _ ρ => (Classical.em _).symm.imp_right fun h =>
      h.elim (fun a => .inr (.inl a)) fun h => h.elim .inl fun c => .inr (.inr c)
  | sum _ _ _ =>
    exact fun σ _ ρ => (Classical.em _).symm.imp_right fun h => (Classical.em _).symm.imp_right fun k =>
      k.elim .inl fun b => h.elim (fun n => absurd b n) .inr
  | mp _ _ ih jh => exact fun σ m ρ => (jh σ m ρ).resolve_left fun n => n (ih σ m ρ)
  | @inst y a u e _ =>
    intro σ m ρ
    refine (Classical.em _).symm.imp_right fun h => (sat_open σ ρ y u).mpr ?_
    obtain ⟨v, s, hv⟩ := m y a e
    rw [hv]; exact h v s
  | @exI y a u e _ =>
    intro σ m ρ
    refine (Classical.em _).symm.imp_right fun h => ?_
    obtain ⟨v, s, hv⟩ := m y a e
    exact ⟨v, s, hv ▸ (sat_open σ ρ y u).mp h⟩
  | @dist a p u _ _ _ =>
    intro σ m ρ
    refine (Classical.em _).symm.imp_right fun h => ?_
    exact (Classical.em (sat S σ p ρ)).imp_right fun n v s =>
      (h v s).resolve_left fun k => n ((sat_shift σ ρ _ p).mp k)
  | exDef _ _ => exact fun σ _ ρ => (Classical.em _).symm.imp_right fun ⟨v, s, h⟩ k => k v s h
  | @gen y a u e _ ih =>
    exact fun σ m ρ v s => (sat_apply u (close_rep σ ρ y _)).mpr (ih _ (rmod_update s m e) ρ)
  | ax h => exact hAx _ h

theorem holds_none {G : RCtx} : ∀ u, None' u → Holds S G u := fun _ h => h.elim

theorem tapp_same {a b : Ty} (f : Dom α (.arr a b)) (x : Dom α a) :
    tapp (some ⟨.arr a b, f⟩) (some ⟨a, x⟩) = some ⟨b, (f : Dom α a → Dom α b) x⟩ := by simp [tapp]

theorem iff_sat (σ ρ : Nat → TV α) (p r : RF) : sat S σ (.iff p r) ρ ↔ (sat S σ p ρ ↔ sat S σ r ρ) := by
  show ¬ (¬ (¬ sat S σ p ρ ∨ sat S σ r ρ) ∨ ¬ (¬ sat S σ r ρ ∨ sat S σ p ρ)) ↔ _
  by_cases a : sat S σ p ρ <;> by_cases b : sat S σ r ρ <;> simp [a, b]

theorem val_app {a : RTy} (f : Dom α (erase a) → Prop) (x : Dom α (erase a)) :
    taccepts (tapp (some ⟨.arr (erase a) .prop, f⟩) (some ⟨erase a, x⟩)) ↔ f x :=
  iff_of_eq (congrArg taccepts (tapp_same (a := erase a) (b := .prop) f x))

/-- What comprehension says in a model: the class of p is in the domain of its
    witness type. **Closure under definable functions** is this for every
    admissible p. -/
theorem comp_sat {a : RTy} {n : Nat} {p : RF} (σ ρ : Nat → TV α) :
    sat S σ (comp a n p) ρ ↔ ∃ f : Dom α (erase a) → Prop, S (one a n) f ∧
      ∀ x, S a x → (sat S σ p (tcons (some ⟨erase a, x⟩) ρ) ↔ f x) := by
  refine exists_congr fun f => and_congr .rfl (forall_congr' fun x => imp_congr .rfl ?_)
  refine (iff_sat σ _ _ _).trans (iff_congr (sat_lift σ ρ _ _ p) ?_)
  exact val_app f x

theorem red_sat {G : RCtx} {a : RTy} {y n : Nat} {σ : Nat → TV α} (m : RMod S G σ) (hy : G y = some (one a n))
    (ρ : Nat → TV α) : sat S σ (red a y) ρ ↔ ∃ φ : Dom α (erase a) → Prop, S (one a n) φ ∧
      σ y = some ⟨erase (one a n), φ⟩ ∧ ∃ f : Dom α (erase a) → Prop, S (one a (order a + 1)) f ∧ ∀ x, S a x → (φ x ↔ f x) := by
  obtain ⟨φ, hφ, e⟩ := m y _ hy
  have key : sat S σ (red a y) ρ ↔ ∃ f : Dom α (erase a) → Prop, S (one a (order a + 1)) f ∧
      ∀ x, S a x → ((φ : Dom α (erase a) → Prop) x ↔ f x) := by
    refine exists_congr fun f => and_congr .rfl (forall_congr' fun x => imp_congr .rfl ?_)
    refine (iff_sat σ _ _ _).trans (iff_congr ?_ ?_)
    · show taccepts (tapp (σ y) (some ⟨erase a, x⟩)) ↔ _
      rw [e]; exact val_app φ x
    · exact val_app f x
  refine key.trans ⟨fun h => ⟨φ, hφ, e, h⟩, ?_⟩
  rintro ⟨φ', _, e', h⟩
  rw [e] at e'
  have : φ = φ' := eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  exact this ▸ h

/-! ### 5a. Full function spaces -/

/-- Every variable sees the whole simple domain. -/
def Full : RPart α := fun _ _ => True

/-- Over full domains a formula and its erasure say the same. -/
theorem full_erase (p : RF) : ∀ σ ρ : Nat → TV α, sat Full σ p ρ ↔ tF σ (eraseF p) ρ := by
  induction p with
  | atom => exact fun _ _ => .rfl
  | neg _ ih => exact fun σ ρ => not_congr (ih σ ρ)
  | disj _ _ ih jh => exact fun σ ρ => or_congr (ih σ ρ) (jh σ ρ)
  | bind q a p ih =>
    intro σ ρ
    cases q with
    | univ => exact forall_congr' fun v => ⟨fun h => (ih σ _).mp (h trivial), fun h _ => (ih σ _).mpr h⟩
    | exist => exact exists_congr fun v => ⟨fun h => (ih σ _).mp h.2, fun h => ⟨trivial, (ih σ _).mpr h⟩⟩

/-- **Full domains validate every comprehension, impredicative or not.** -/
theorem full_impred {G : RCtx} : ∀ u, ImpredComp G u → Holds (Full (α := α)) G u := by
  rintro _ ⟨_, _⟩ σ _ ρ
  exact (comp_sat σ ρ).mpr ⟨fun x => sat Full σ _ (tcons (some ⟨_, x⟩) ρ), trivial, fun _ _ => .rfl⟩

/-- **Full domains validate reducibility as well**: they do not see orders. A
    truth in them says nothing about what restricted comprehension proves. -/
theorem full_red {G : RCtx} : ∀ u, Red G u → Holds (Full (α := α)) G u := by
  rintro _ ⟨hy⟩ σ m ρ
  obtain ⟨φ, h, e⟩ := m _ _ hy
  exact (red_sat m hy ρ).mpr ⟨φ, h, e, φ, trivial, fun _ _ => .rfl⟩

/-- More generally reducibility holds wherever the domain of a one-place
    function does not depend on its level. -/
theorem level_blind_red {G : RCtx} (blind : ∀ a n m f, S (one a n) f → S (one a m) f) :
    ∀ u, Red G u → Holds S G u := by
  rintro _ ⟨hy⟩ σ m ρ
  obtain ⟨φ, h, e⟩ := m _ _ hy
  exact (red_sat m hy ρ).mpr ⟨φ, h, e, φ, blind _ _ _ _ h, fun _ _ => .rfl⟩

/-- The calculus with every schema of this file is consistent. -/
theorem all_consistent (G : RCtx) (p : RF) : ¬ RTrace G (Or' (ImpredComp G) (Red G)) (.neg (.imp p p)) := fun d => by
  have ⟨σ, m⟩ : ∃ σ : Nat → TV Bool, RMod Full G σ := by
    refine ⟨fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none, fun i a h => ?_⟩
    exact ⟨dom_default true _, trivial, by simp [h]⟩
  exact r_sound (S := Full) (fun u h => h.elim (full_impred u) (full_red u)) d σ m (fun _ => none) (Classical.em _).symm

/-! ### 5b. Order-sensitive domains: comprehension without reducibility

Two individuals. A function of level at most 1 must be constant in every
argument; at level 2 and above every function is allowed. A matrix whose order
is at most 1 cannot tell the two individuals apart, so the domains are closed
under restricted comprehension. -/

def Cst : (k : Ty) → Dom Bool k → Prop
  | .ind, _ => True
  | .prop, _ => True
  | .arr a b, f => (∀ x y, (f : Dom Bool a → Dom Bool b) x = (f : Dom Bool a → Dom Bool b) y) ∧
      ∀ x, Cst b ((f : Dom Bool a → Dom Bool b) x)

def K : RPart Bool
  | .ind, _ => True
  | .pred as n, v => n ≤ 1 → Cst (eraseA as) v

/-- Values that a matrix of order at most 1 cannot distinguish. -/
def Rel : (a : RTy) → Dom Bool (erase a) → Dom Bool (erase a) → Prop
  | .ind, _, _ => True
  | .pred as _, v, w => v = w ∧ Cst (eraseA as) v

theorem order_zero {a : RTy} (w : WF a) (h : order a = 0) : a = .ind := by
  cases a with
  | ind => rfl
  | pred as n =>
    have : n = 0 := h
    subst this
    exact absurd w.2 (Nat.not_lt_zero _)

theorem rel_term {G B : RCtx} {σ ρ ρ' : Nat → TV Bool} (m : RMod K G σ)
    (r : ∀ i a, B i = some a → order a ≤ 1 → ∃ v w, ρ i = some ⟨erase a, v⟩ ∧ ρ' i = some ⟨erase a, w⟩ ∧ Rel a v w)
    {t : T} {a : RTy} (h : RHas G B t a) (o : ordT G B t ≤ 1) :
    ∃ v w, tev σ t ρ = some ⟨erase a, v⟩ ∧ tev σ t ρ' = some ⟨erase a, w⟩ ∧ Rel a v w := by
  induction h with
  | @var y a e =>
    obtain ⟨v, s, hv⟩ := m y a e
    refine ⟨v, v, hv, hv, ?_⟩
    cases a with
    | ind => trivial
    | pred as n => exact ⟨rfl, s (by simpa [ordT, look, e, order] using o)⟩
  | @idx i a e => exact r i a e (by simpa [ordT, look, e] using o)
  | @ap f u a s n hf hu ih jh =>
    have of : ordT G B f ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) o
    have ou : ordT G B u ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) o
    obtain ⟨v, w, h1, h2, e, c⟩ := ih of
    obtain ⟨x, y, k1, k2, _⟩ := jh ou
    subst e
    refine ⟨(v : Dom Bool (erase a) → Dom Bool (eraseA s)) x, (v : Dom Bool (erase a) → Dom Bool (eraseA s)) y, ?_, ?_, c.1 x y, c.2 x⟩
    · show tapp (tev σ f ρ) (tev σ u ρ) = _
      rw [h1, k1]; exact tapp_same (a := erase a) (b := eraseA s) v x
    · show tapp (tev σ f ρ') (tev σ u ρ') = _
      rw [h2, k2]; exact tapp_same (a := erase a) (b := eraseA s) v y

theorem rel_form {G : RCtx} {σ : Nat → TV Bool} (m : RMod K G σ) (p : RF) :
    ∀ {B : RCtx} {ρ ρ' : Nat → TV Bool}, WFC B →
      (∀ i a, B i = some a → order a ≤ 1 → ∃ v w, ρ i = some ⟨erase a, v⟩ ∧ ρ' i = some ⟨erase a, w⟩ ∧ Rel a v w) →
      RTyped G B p → ordF G B p ≤ 1 → (sat K σ p ρ ↔ sat K σ p ρ') := by
  induction p with
  | atom t =>
    rintro B ρ ρ' hB r ⟨n, h⟩ o
    obtain ⟨v, w, h1, h2, e, _⟩ := rel_term m r h o
    show taccepts (tev σ t ρ) ↔ taccepts (tev σ t ρ')
    rw [h1, h2, e]
  | neg _ ih => exact fun hB r h o => not_congr (ih hB r h o)
  | disj _ _ ih jh =>
    exact fun hB r h o => or_congr (ih hB r h.1 (Nat.le_trans (Nat.le_max_left _ _) o))
      (jh hB r h.2 (Nat.le_trans (Nat.le_max_right _ _) o))
  | bind q a p ih =>
    intro B ρ ρ' hB r h o
    have o1 : order a + 1 ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) o
    have o2 := Nat.le_trans (Nat.le_max_right _ _) o
    have e : a = .ind := order_zero h.1 (by omega)
    subst e
    have step : ∀ v : Dom Bool .ind, (sat K σ p (tcons (some ⟨.ind, v⟩) ρ) ↔ sat K σ p (tcons (some ⟨.ind, v⟩) ρ')) :=
      fun v => ih (wfc_push hB h.1) (fun i b e k => by
        cases i with
        | zero => cases e; exact ⟨v, v, rfl, rfl, trivial⟩
        | succ j => exact r j b e k) h.2 o2
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (step v)
    | exist => exact exists_congr fun v => and_congr .rfl (step v)

/-- **K satisfies restricted comprehension**, at every argument type and level. -/
theorem K_comp {G : RCtx} : ∀ u, Comp G u → Holds K G u := by
  intro u hu σ m ρ
  cases hu with | @mk a n p h =>
  refine (comp_sat σ ρ).mpr ⟨fun x => sat K σ p (tcons (some ⟨_, x⟩) ρ), fun hn => ⟨fun x y => ?_, fun _ => trivial⟩,
    fun _ _ => .rfl⟩
  have lt := argument_below a .nil n h.wf
  have e : a = .ind := order_zero h.wf.1.1 (by omega)
  subst e
  refine propext (rel_form m p (wfc_push (a := .ind) wfc_nil trivial) (fun i b e _ => ?_) h.ty (Nat.le_trans h.ord hn))
  cases i with
  | zero => cases e; exact ⟨x, y, rfl, rfl, trivial⟩
  | succ j => cases e

/-- 1 is a function of individuals of level 2; every other name an individual. -/
def G2 : RCtx := fun i => if i = 1 then some (one .ind 2) else some .ind
theorem G2_wf : WFC G2 := by
  intro i a h
  by_cases e : i = 1
  · subst e; cases h; exact ⟨⟨trivial, trivial⟩, by decide⟩
  · simp [G2, e] at h; subst h; trivial

/-- The name 1 denotes "is `true`", which is not constant. -/
def σ2 : Nat → TV Bool := fun i =>
  if i = 1 then some ⟨.arr .ind .prop, (fun b => b = true : Dom Bool (.arr .ind .prop))⟩ else some ⟨.ind, (true : Dom Bool .ind)⟩
theorem σ2_K : RMod K G2 σ2 := by
  intro i a h
  by_cases e : i = 1
  · subst e; cases h
    exact ⟨fun b => b = true, fun k => absurd k (by decide), rfl⟩
  · simp [G2, e] at h; subst h; exact ⟨true, trivial, by simp [σ2, e]; rfl⟩

/-- **Restricted comprehension does not give reducibility.** The instance of
    ∗12·1 at a function variable of level 2 fails in K. -/
theorem comp_not_red : ¬ RTrace G2 (Comp G2) (red .ind 1) := fun d => by
  have h := r_sound (K_comp) d σ2 σ2_K (fun _ => none)
  obtain ⟨φ, _, e, f, hf, k⟩ := (red_sat σ2_K (show G2 1 = some (one .ind 2) from rfl) _).mp h
  have eφ : φ = fun b => b = true := (eq_of_heq (Sigma.mk.inj (Option.some.inj e)).2).symm
  subst eφ
  have c : f true = f false := (hf (Nat.le_refl 1)).1 true false
  have a : f true := (k true trivial).mp rfl
  rw [c] at a
  cases (k false trivial).mpr a

/-! ### 5c. The two principles are independent -/

/-- The functions of one individual are only the constantly true one; every
    other domain is full. -/
def topS : RPart Bool
  | .pred (.cons .ind .nil) _, v => ∀ b : Bool, (v : Bool → Prop) b
  | _, _ => True

/-- 1 : function of individuals of level 1. -/
def G1 : RCtx := fun i => if i = 1 then some (one .ind 1) else some .ind
def σ1 : Nat → TV Bool := fun i =>
  if i = 1 then some ⟨.arr .ind .prop, (fun _ => True : Dom Bool (.arr .ind .prop))⟩ else some ⟨.ind, (true : Dom Bool .ind)⟩
theorem G1_wf : WFC G1 := by
  intro i a h
  by_cases e : i = 1
  · subst e; cases h; exact ⟨⟨trivial, trivial⟩, by decide⟩
  · simp [G1, e] at h; subst h; trivial
theorem σ1_top : RMod topS G1 σ1 := by
  intro i a h
  by_cases e : i = 1
  · subst e; cases h; exact ⟨fun _ => True, fun _ => trivial, rfl⟩
  · simp [G1, e] at h; subst h; exact ⟨true, trivial, by simp [σ1, e]; rfl⟩

/-- ∼Px, with P the name 1. -/
abbrev notP : RF := .neg (.atom (app (free 1) (bound 0)))
theorem notP_admissible : Admissible G1 .ind 1 notP :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨1, .ap (.var rfl) (.idx rfl)⟩, by decide⟩

theorem topS_red {y n : Nat} (hy : G1 y = some (one .ind n)) : Holds topS G1 (red .ind y) := fun σ m ρ => by
  obtain ⟨φ, h, e⟩ := m y _ hy
  exact (red_sat m hy ρ).mpr ⟨φ, h, e, φ, h, fun _ _ => .rfl⟩

/-- **Principle A does not give principle C**: names can be instantiated, but
    the predicative class of ∼Px has no witness. Reducibility at every function
    variable of individuals does not help. -/
theorem red_not_comp : ¬ RTrace G1 (fun u => ∃ y n, G1 y = some (one .ind n) ∧ u = red .ind y) (comp .ind 1 notP) :=
  fun d => by
  have h := r_sound (S := topS) (by rintro _ ⟨y, n, hy, rfl⟩; exact topS_red hy) d σ1 σ1_top (fun _ => none)
  obtain ⟨f, hf, k⟩ := (comp_sat σ1 _).mp h
  have a : f true := hf true
  exact (k true trivial).mpr a trivial
theorem base_not_comp : ¬ RTrace G1 None' (comp .ind 1 notP) := fun d =>
  red_not_comp (d.mono fun _ h => h.elim)
/-- With the schema it is one step. -/
theorem comp_notP : RTrace G1 (PredComp G1) (comp .ind 1 notP) := .ax (.mk notP_admissible)

/-! ### 5d. An expression of a higher order: Leibniz identity

x = c in the sense of ∗13·01 without "predicative": every function of level 2
true of c is true of x. It has order 3. -/

abbrev leib (c : Nat) : RF :=
  .all (one .ind 2) (.imp (.atom (app (bound 0) (free c))) (.atom (app (bound 0) (bound 1))))
theorem leib_order : ordF G1 (rpush .ind rnil) (leib 3) = 3 := by decide
theorem leib_typed : RTyped G1 (rpush .ind rnil) (leib 3) :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨2, .ap (.idx rfl) (.var rfl)⟩, ⟨2, .ap (.idx rfl) (.idx rfl)⟩⟩

/-- Represented at its own order: a theorem of restricted comprehension. -/
theorem leib_at_three : RTrace G1 (Comp G1) (comp .ind 3 (leib 3)) :=
  .ax (.mk ⟨⟨⟨trivial, trivial⟩, by decide⟩, leib_typed, by decide⟩)
/-- The schema rejects every lower level. -/
theorem leib_not_admissible {n : Nat} (h : n < 3) : ¬ Admissible G1 .ind n (leib 3) := fun a => by
  have := a.ord; rw [leib_order] at this; omega

theorem σ1_K : RMod K G1 σ1 := by
  intro i a h
  by_cases e : i = 1
  · subst e; cases h; exact ⟨fun _ => True, fun _ => ⟨fun _ _ => rfl, fun _ => trivial⟩, rfl⟩
  · simp [G1, e] at h; subst h; exact ⟨true, trivial, by simp [σ1, e]; rfl⟩

/-- **Representing is not reducing.** No function of level 1 can be proved
    coextensive with it. So restricted comprehension does not give principle D
    either: this instance has no free function variable at all. -/
theorem leib_not_reduced : ¬ RTrace G1 (Comp G1) (comp .ind 1 (leib 3)) := fun d => by
  have h := r_sound (K_comp) d σ1 σ1_K (fun _ => none)
  obtain ⟨f, hf, k⟩ := (comp_sat σ1 _).mp h
  have c : f true = f false := (hf (Nat.le_refl 1)).1 true false
  have a : f true := (k true trivial).mp fun v _ => (Classical.em _).symm
  rw [c] at a
  have b := (k false trivial).mpr a (fun b => b = true : Bool → Prop) (fun k => absurd k (by decide))
  rcases b with b | b
  · exact b (show true = true from rfl)
  · cases (show false = true from b)

/-- The impredicative schema has it as an axiom. -/
theorem leib_impred : ImpredComp G1 (comp .ind 1 (leib 3)) := .mk ⟨⟨trivial, trivial⟩, by decide⟩ leib_typed

/-- **One simple type, two orders** (CC-022): Px and x = c are matrices of one
    individual, their witnesses erase to the same simple type, and their orders
    are 1 and 3. -/
theorem same_simple_type_two_orders :
    ordF G1 (rpush .ind rnil) (.atom (app (free 1) (bound 0))) = 1 ∧ ordF G1 (rpush .ind rnil) (leib 3) = 3 ∧
      erase (one .ind 1) = erase (one .ind 3) ∧ one .ind 1 ≠ one .ind 3 :=
  ⟨by decide, leib_order, rfl, fun h => absurd (RTy.pred.inj h).2 (by decide)⟩

/-- PM's examples of second-order functions of an individual (p. 171, (3)), with φ
    a predicative variable: (φ).φ!x, (∃φ).φ!x, φ!x .⊃_φ. φ!a. The measure gives
    order 2 for each, as PM says. -/
theorem pm_page_171 :
    ordF G1 (rpush .ind rnil) (.all (one .ind 1) (.atom (app (bound 0) (bound 1)))) = 2 ∧
    ordF G1 (rpush .ind rnil) (.ex (one .ind 1) (.atom (app (bound 0) (bound 1)))) = 2 ∧
    ordF G1 (rpush .ind rnil) (.all (one .ind 1) (.imp (.atom (app (bound 0) (bound 1))) (.atom (app (bound 0) (free 3))))) = 2 := by
  decide

/-- In any model, comprehension at every order together with reducibility at
    every level gives a predicative representative of every matrix. Together the
    two principles have the strength of principle D at typed matrices. -/
theorem comp_red_semantic {σ : Nat → TV α} (ρ : Nat → TV α) {a : RTy} {n : Nat} {p : RF}
    (c : sat S σ (comp a n p) ρ)
    (r : ∀ φ : Dom α (erase a) → Prop, S (one a n) φ → ∃ f : Dom α (erase a) → Prop,
      S (one a (order a + 1)) f ∧ ∀ x, S a x → (φ x ↔ f x)) : sat S σ (comp a (order a + 1) p) ρ := by
  obtain ⟨g, hg, k⟩ := (comp_sat σ ρ).mp c
  obtain ⟨f, hf, l⟩ := r g hg
  exact (comp_sat σ ρ).mpr ⟨f, hf, fun x s => (k x s).trans (l x s)⟩

/-! ## 6. Controls on the schema's conditions (CC-021) -/

/-- **Freshness of the witness.** Without the lift past f, the matrix ∼(f x)
    would be compared with f x itself, and the instance is false in every model
    with an individual. -/
theorem capture_false (σ ρ : Nat → TV α) (x : α) (hx : S .ind x) (n : Nat) :
    ¬ sat S σ (.ex (one .ind n) (.all .ind (.iff (.neg (.atom (app (bound 1) (bound 0)))) (.atom (app (bound 1) (bound 0)))))) ρ := by
  rintro ⟨f, _, h⟩
  have k := (iff_sat σ _ _ _).mp (h x hx)
  exact (Classical.em (sat S σ (.atom (app (bound 1) (bound 0))) (tcons (some ⟨.ind, x⟩) (tcons (some ⟨erase (one .ind n), f⟩) ρ)))).elim
    (fun a => k.mpr a a) (fun a => a (k.mp a))

/-- A free function variable of level 2 cannot be a parameter at level 1. -/
theorem parameter_order : ¬ Admissible G2 .ind 1 (.atom (app (free 1) (bound 0))) := fun h => by
  have := h.ord; revert this; decide
/-- At level 2 it can, and the witness is then not predicative. -/
theorem parameter_order_ok : Admissible G2 .ind 2 (.atom (app (free 1) (bound 0))) ∧ ¬ Predicative (one .ind 2) :=
  ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨2, .ap (.var rfl) (.idx rfl)⟩, by decide⟩,
    fun h => absurd h.2 (by decide)⟩
/-- An argument of the witness's own level is rejected by well-formedness. -/
theorem argument_order (p : RF) (G : RCtx) : ¬ Admissible G (one .ind 1) 1 p := fun h =>
  Nat.lt_irrefl 1 (argument_below (one .ind 1) .nil 1 h.wf)

/-- The erasure of the instance at ∼Px is the shadow of `Star12Boundary`. -/
theorem erase_comp : eraseF (comp .ind 1 notP) = Star12.shadow (.neg (Star12.Pn 1)) := rfl

/-! ## 7. The statements of ∗12·1 and ∗12·11 (CC-024)

Statements only. Each is parametrized by the level n of the function variable φ;
PM leaves it ambiguous. Neither is an axiom of any calculus here. -/

abbrev two (a b : RTy) (n : Nat) : RTy := .pred (.cons a (.cons b .nil)) n
/-- ∗12·1: (∃f) : φx .≡ₓ. f!x, for φ the name y and arguments of type a. -/
abbrev pm121 (a : RTy) (y : Nat) : RF := red a y
/-- ∗12·11: (∃f) : φ(x, y) .≡ₓ,ᵧ. f!(x, y). -/
abbrev pm1211 (a b : RTy) (y : Nat) : RF :=
  .ex (two a b (max (order a) (order b) + 1)) (.all a (.all b (.iff
    (.atom (app (app (free y) (bound 1)) (bound 0))) (.atom (app (app (bound 2) (bound 1)) (bound 0))))))

theorem pred_one {a : RTy} (h : Predicative a) : Predicative (one a (order a + 1)) :=
  ⟨⟨h, trivial⟩, by show order a + 1 = max (order a) 0 + 1; omega⟩
theorem pred_two {a b : RTy} (h : Predicative a) (k : Predicative b) :
    Predicative (two a b (max (order a) (order b) + 1)) :=
  ⟨⟨h, k, trivial⟩, by show _ = max (order a) (max (order b) 0) + 1; omega⟩

/-- Both statements are well typed at a function variable of any level, and the
    bound f is predicative when the arguments are. -/
theorem pm121_typed {G : RCtx} {a : RTy} {y n : Nat} (ha : WF a) (hy : G y = some (one a n)) :
    RTyped G rnil (pm121 a y) := by
  refine ⟨⟨⟨ha, trivial⟩, by show max (order a) 0 < order a + 1; omega⟩, ha, ?_⟩
  have l : RTyped G (rpush a (rpush (one a (order a + 1)) rnil)) (.atom (app (free y) (bound 0))) := ⟨n, .ap (.var hy) (.idx rfl)⟩
  have r : RTyped G (rpush a (rpush (one a (order a + 1)) rnil)) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨⟨l, r⟩, r, l⟩
theorem pm1211_typed {G : RCtx} {a b : RTy} {y n : Nat} (ha : WF a) (hb : WF b) (hy : G y = some (two a b n)) :
    RTyped G rnil (pm1211 a b y) := by
  refine ⟨⟨⟨ha, hb, trivial⟩, by show max (order a) (max (order b) 0) < _; omega⟩, ha, hb, ?_⟩
  let B := rpush b (rpush a (rpush (two a b (max (order a) (order b) + 1)) rnil))
  have l : RTyped G B (.atom (app (app (free y) (bound 1)) (bound 0))) := ⟨n, .ap (.ap (.var hy) (.idx rfl)) (.idx rfl)⟩
  have r : RTyped G B (.atom (app (app (bound 2) (bound 1)) (bound 0))) := ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  exact ⟨⟨l, r⟩, r, l⟩

/-- Where φ is itself predicative, ∗12·1 is a triviality: φ is its own witness.
    Its content begins at the first level that is not predicative. -/
theorem pm121_trivial_at_predicative (hy : G1 1 = some (one .ind 1)) : Admissible G1 .ind 1 (.atom (app (free 1) (bound 0))) :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, ⟨1, .ap (.var hy) (.idx rfl)⟩, by decide⟩
theorem pm121_level_one : RTrace G1 (PredComp G1) (pm121 .ind 1) := .ax (.mk (pm121_trivial_at_predicative rfl))

theorem r_id {G : RCtx} {Ax : RF → Prop} {p : RF} (h : RTyped G rnil p) : RTrace G Ax (.imp p p) :=
  .mp (.add h h) (.mp (.taut h) (.sum (p := .neg p) (q := .disj p p) (r := p) h ⟨h, h⟩ h))
theorem r_refl {G : RCtx} {Ax : RF → Prop} {p : RF} (h : RTyped G rnil p) : RTrace G Ax (.iff p p) :=
  have i : RTyped G rnil (.neg (.imp p p)) := ⟨h, h⟩
  .mp (r_id h) (.mp (.taut i) (.perm (p := .neg (.disj (.neg (.imp p p)) (.neg (.imp p p)))) ⟨i, i⟩ i))

/-- In fact ∗12·1 at a predicative variable needs principle A only: φ itself is
    the witness. No comprehension and no reducibility. -/
theorem pm121_level_one_base : RTrace G1 None' (pm121 .ind 1) := by
  have h : RTyped G1 rnil (.atom (app (free 1) (free 2))) := ⟨1, .ap (.var rfl) (.var rfl)⟩
  have g : RTrace G1 None' (.all .ind (.iff (.atom (app (free 1) (bound 0))) (.atom (app (free 1) (bound 0))))) :=
    .gen (y := 2) (a := .ind) rfl (r_refl h)
  have t : RTyped G1 (rpush (one .ind 1) rnil)
      (.all .ind (.iff (.atom (app (free 1) (bound 0))) (.atom (app (bound 1) (bound 0))))) :=
    ⟨trivial, ⟨⟨1, .ap (.var rfl) (.idx rfl)⟩, ⟨1, .ap (.idx rfl) (.idx rfl)⟩⟩,
      ⟨1, .ap (.idx rfl) (.idx rfl)⟩, ⟨1, .ap (.var rfl) (.idx rfl)⟩⟩
  exact .mp g (.exI (y := 1) rfl t)
/-- At level 2 it is not derivable from restricted comprehension. -/
theorem pm121_level_two : ¬ RTrace G2 (Comp G2) (pm121 .ind 1) := comp_not_red

end M3

#print axioms M3.eraseC_push
#print axioms M3.erase_has
#print axioms M3.erase_typed
#print axioms M3.erase_apply
#print axioms M3.ordT_eq
#print axioms M3.wfc_push
#print axioms M3.wfc_nil
#print axioms M3.rhas_ren
#print axioms M3.rmaps_under
#print axioms M3.rhas_act
#print axioms M3.order_preserved
#print axioms M3.no_self_application
#print axioms M3.no_compound_individual
#print axioms M3.predComp_sub
#print axioms M3.comp_sub
#print axioms M3.RTrace.mono
#print axioms M3.sat_apply
#print axioms M3.sat_open
#print axioms M3.sat_shift
#print axioms M3.sat_lift
#print axioms M3.rmod_update
#print axioms M3.r_sound
#print axioms M3.holds_none
#print axioms M3.tapp_same
#print axioms M3.iff_sat
#print axioms M3.val_app
#print axioms M3.comp_sat
#print axioms M3.red_sat
#print axioms M3.full_erase
#print axioms M3.full_impred
#print axioms M3.full_red
#print axioms M3.level_blind_red
#print axioms M3.all_consistent
#print axioms M3.order_zero
#print axioms M3.rel_term
#print axioms M3.rel_form
#print axioms M3.K_comp
#print axioms M3.G2_wf
#print axioms M3.σ2_K
#print axioms M3.comp_not_red
#print axioms M3.G1_wf
#print axioms M3.σ1_top
#print axioms M3.notP_admissible
#print axioms M3.topS_red
#print axioms M3.red_not_comp
#print axioms M3.base_not_comp
#print axioms M3.comp_notP
#print axioms M3.leib_order
#print axioms M3.leib_typed
#print axioms M3.leib_at_three
#print axioms M3.leib_not_admissible
#print axioms M3.σ1_K
#print axioms M3.leib_not_reduced
#print axioms M3.leib_impred
#print axioms M3.same_simple_type_two_orders
#print axioms M3.pm_page_171
#print axioms M3.comp_red_semantic
#print axioms M3.capture_false
#print axioms M3.parameter_order
#print axioms M3.parameter_order_ok
#print axioms M3.argument_order
#print axioms M3.erase_comp
#print axioms M3.pred_one
#print axioms M3.pred_two
#print axioms M3.pm121_typed
#print axioms M3.pm1211_typed
#print axioms M3.pm121_trivial_at_predicative
#print axioms M3.pm121_level_one
#print axioms M3.r_id
#print axioms M3.r_refl
#print axioms M3.pm121_level_one_base
#print axioms M3.pm121_level_two
