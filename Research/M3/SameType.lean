import Research.M3.OrderRaising
/-
CC-060 · ∗10·121 and exact orders.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

∗10·121: "If φx is significant, then if a is of the same type as x, φa is
significant, and vice versa." With exact types the converse fails where x stands
in function position (`star10_121_converse_fails`). Is this an artefact of exact
matching?

* `same_type`            In simple types the converse is a theorem for every
                         formula and every position of x. PM's inference is
                         right about types without orders.
* `same_type_exact`, `same_type_cumulative`
                         So with orders, exact or cumulative, the two types can
                         differ in orders only.
* `cumulative_fails_too` The same example fails under cumulative typing, and
                         there it fails more widely: the arguments of the two
                         functions may also differ (`cumulative_fails_wider`),
                         which exact typing excludes for that expression
                         (`exact_same_arguments`).
The failure comes from putting orders in types, not from exactness.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Simple types -/

/-- The loose variable i occurs. -/
def occ : Nat → T → Prop
  | _, .free _ => False
  | i, .bound j => i = j
  | i, .app f u => occ i f ∨ occ i u
  | i, .all _ t => occ (i+1) t
def occF : Nat → F → Prop
  | i, .atom t => occ i t
  | i, .neg p => occF i p
  | i, .disj p r => occF i p ∨ occF i r
  | i, .bind _ _ p => occF (i+1) p

/-- c and c' are what is left of A and A' after the same number of arguments. -/
inductive Suf (A A' : Ty) : Ty → Ty → Prop
  | refl : Suf A A' A A'
  | step {a b a' b'} : Suf A A' (.arr a b) (.arr a' b') → Suf A A' b b'

def tsize : Ty → Nat
  | .arr a b => tsize a + tsize b + 1
  | _ => 0
theorem suf_size {A A' c c' : Ty} (h : Suf A A' c c') : tsize c ≤ tsize A := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [tsize] at ih; omega
theorem suf_eq {A c c' : Ty} (h : Suf A A c c') : c = c' := by
  have : ∀ {A' c c'}, Suf A A' c c' → A = A' → c = c' := fun h => by
    induction h with
    | refl => exact id
    | step _ ih => exact fun e => (Ty.arr.inj (ih e)).2
  exact this h rfl
theorem suf_split {a b a' b' e e' : Ty} (h : Suf (.arr a b) (.arr a' b') e e') : (e = .arr a b ∧ e' = .arr a' b') ∨ Suf b b' e e' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step _ ih =>
    rcases ih with ⟨h, k⟩ | h
    · cases h; cases k; exact .inr .refl
    · exact .inr (.step h)
theorem suf_linear {A A' c c' e e' : Ty} (h : Suf A A' c c') (k : Suf A A' e e') : Suf c c' e e' ∨ Suf e e' c c' := by
  induction h with
  | refl => exact .inl k
  | step _ ih =>
    rcases ih with h | h
    · rcases suf_split h with ⟨h1, h2⟩ | h
      · subst h1; subst h2; exact .inr (.step .refl)
      · exact .inl h
    · exact .inr (.step h)

variable {G : Ctx}

/-- A term typed in two contexts that differ only at i has one type in both,
    unless it is i applied to arguments. -/
theorem two_types {t : T} : ∀ {B B' : Ctx} {i : Nat} {c c' A A' : Ty}, (∀ j, j ≠ i → B j = B' j) → B i = some A → B' i = some A' →
    Has G B t c → Has G B' t c' → c = c' ∨ Suf A A' c c' := by
  induction t with
  | free y => intro B B' i c c' A A' _ _ _ h k; cases h with | var h => cases k with | var k => exact .inl (Option.some.inj (h.symm.trans k))
  | bound j =>
    intro B B' i c c' A A' s e e' h k
    cases h with | idx h => cases k with | idx k =>
      by_cases d : j = i
      · subst d; cases e.symm.trans h; cases e'.symm.trans k; exact .inr .refl
      · rw [s j d] at h; exact .inl (Option.some.inj (h.symm.trans k))
  | app f u ih _ =>
    intro B B' i c c' A A' s e e' h k
    cases h with | ap h _ => cases k with | ap k _ =>
      rcases ih s e e' h k with h | h
      · exact .inl (Ty.arr.inj h).2
      · exact .inr (.step h)
  | all b t _ => intro B B' i c c' A A' _ _ _ h k; cases h; cases k; exact .inl rfl

/-- If it has the same type in both, and i occurs, the contexts agree at i. -/
theorem same_at_index {t : T} : ∀ {B B' : Ctx} {i : Nat} {c A A' : Ty}, (∀ j, j ≠ i → B j = B' j) → B i = some A → B' i = some A' →
    Has G B t c → Has G B' t c → occ i t → A = A' := by
  induction t with
  | free => exact fun _ _ _ _ _ o => o.elim
  | bound j =>
    intro B B' i c A A' _ e e' h k o
    cases (show i = j from o)
    cases h with | idx h => cases k with | idx k => rw [e] at h; rw [e'] at k; cases h; cases k; rfl
  | app f u ih jh =>
    intro B B' i c A A' s e e' h k o
    cases h with | ap h1 h2 => cases k with | ap k1 k2 =>
      rename_i a a'
      have q : a = a' := by
        rcases two_types s e e' h1 k1 with h | h
        · exact (Ty.arr.inj h).1
        rcases two_types s e e' h2 k2 with k | k
        · exact k
        rcases suf_linear h k with l | l
        · rcases suf_split l with ⟨l, _⟩ | l
          · have := congrArg tsize l; simp only [tsize] at this; omega
          · exact suf_eq l
        · have := suf_size l; simp only [tsize] at this; omega
      subst q
      exact o.elim (ih s e e' h1 k1) (jh s e e' h2 k2)
  | all b t ih =>
    intro B B' i c A A' s e e' h k o
    cases h with | quant h => cases k with | quant k =>
      exact ih (B := push b B) (B' := push b B') (i := i+1) (fun j d => by cases j with | zero => rfl | succ j => exact s j (by omega)) e e' h k o
theorem same_at_indexF {p : F} : ∀ {B B' : Ctx} {i : Nat} {A A' : Ty}, (∀ j, j ≠ i → B j = B' j) → B i = some A → B' i = some A' →
    Typed G B p → Typed G B' p → occF i p → A = A' := by
  induction p with
  | atom t => exact fun s e e' h k o => same_at_index s e e' h k o
  | neg _ ih => exact fun s e e' h k o => ih s e e' h k o
  | disj _ _ ih jh => exact fun s e e' h k o => o.elim (ih s e e' h.1 k.1) (jh s e e' h.2 k.2)
  | bind q b p ih =>
    intro B B' i A A' s e e' h k o
    exact ih (B := push b B) (B' := push b B') (i := i+1) (fun j d => by cases j with | zero => rfl | succ j => exact s j (by omega)) e e' h k o

/-- An action that puts names or loose variables for loose variables. -/
def Refs (G B : Ctx) (s : Action) (D : Ctx) : Prop := (∀ y, s.name y = free y) ∧
  ∀ i, (∃ y, s.idx i = free y ∧ D i = G y) ∨ ∃ j, s.idx i = bound j ∧ D i = B j
theorem refs_under {B D : Ctx} {s : Action} (h : Refs G B s D) (a : Ty) : Refs G (push a B) (under s) (push a D) := by
  refine ⟨fun y => by show liftT (s.name y) = _; rw [h.1 y]; rfl, fun i => ?_⟩
  cases i with
  | zero => exact .inr ⟨0, rfl, rfl⟩
  | succ i =>
    rcases h.2 i with ⟨y, e, d⟩ | ⟨j, e, d⟩
    · exact .inl ⟨y, by show liftT (s.idx i) = _; rw [e]; rfl, d⟩
    · exact .inr ⟨j+1, by show liftT (s.idx i) = _; rw [e]; rfl, d⟩
theorem refs_open (y : Nat) (B : Ctx) : Refs G B (openA (free y)) (fun | 0 => G y | i+1 => B i) :=
  ⟨fun _ => rfl, fun i => by cases i with | zero => exact .inl ⟨y, rfl, rfl⟩ | succ i => exact .inr ⟨i, rfl, rfl⟩⟩
/-- Significance of an instance gives significance of the matrix. -/
theorem unopen {t : T} : ∀ {s : Action} {B D : Ctx} {c : Ty}, Refs G B s D → Has G B (act s t) c → Has G D t c := by
  induction t with
  | free y => intro s B D c r h; rw [show act s (free y) = free y from r.1 y] at h; cases h with | var h => exact .var h
  | bound i =>
    intro s B D c r h
    rcases r.2 i with ⟨y, e, d⟩ | ⟨j, e, d⟩
    · rw [show act s (bound i) = _ from e] at h; cases h with | var h => exact .idx (d.trans h)
    · rw [show act s (bound i) = _ from e] at h; cases h with | idx h => exact .idx (d.trans h)
  | app f u ih jh => intro s B D c r h; cases h with | ap h k => exact .ap (ih r h) (jh r k)
  | all a t ih => intro s B D c r h; cases h with | quant h => exact .quant (ih (refs_under r a) h)
theorem unopenF {p : F} : ∀ {s : Action} {B D : Ctx}, Refs G B s D → Typed G B (applyF s p) → Typed G D p := by
  induction p with
  | atom t => exact fun r h => unopen r h
  | neg _ ih => exact fun r h => ih r h
  | disj _ _ ih jh => exact fun r h => ⟨ih r h.1, jh r h.2⟩
  | bind q a p ih => exact fun r h => ih (refs_under r a) h

/-- **∗10·121 in simple types, both ways and in every position.** -/
theorem same_type {x y : Nat} {a b : Ty} {u : F} (hx : G x = some a) (hy : G y = some b) (o : occF 0 u)
    (h : Typed G none' (instantiateF (free x) u)) (k : Typed G none' (instantiateF (free y) u)) : a = b :=
  same_at_indexF (i := 0) (fun j d => by cases j with | zero => exact absurd rfl d | succ j => rfl) hx hy (unopenF (refs_open x _) h) (unopenF (refs_open y _) k) o

/-! ## 2. Types with orders -/

/-- Significance under cumulative argument matching. -/
def CTyped (G : RCtx) : RCtx → RF → Prop
  | B, .atom t => ∃ n, CHas G B t (.pred .nil n)
  | B, .neg p => CTyped G B p
  | B, .disj p r => CTyped G B p ∧ CTyped G B r
  | B, .bind _ a p => WF a ∧ CTyped G (rpush a B) p
theorem exact_ctyped {G : RCtx} {p : RF} : ∀ {B : RCtx}, RTyped G B p → CTyped G B p := by
  induction p with
  | atom => exact fun ⟨n, h⟩ => ⟨n, exact_cumulative h⟩
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
theorem ctyped_erase {G : RCtx} {p : RF} : ∀ {B : RCtx}, CTyped G B p → Typed (eraseC G) (eraseC B) (eraseF p) := by
  induction p with
  | atom => exact fun ⟨_, h⟩ => cumulative_erase h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind q a p ih => intro B h; have := ih h.2; rw [eraseC_push] at this; exact this

/-- **With cumulative orders the two types agree but for orders.** -/
theorem same_type_cumulative {G : RCtx} {x y : Nat} {a b : RTy} {u : RF} (hx : G x = some a) (hy : G y = some b) (o : occF 0 (eraseF u))
    (h : CTyped G rnil (rat x u)) (k : CTyped G rnil (rat y u)) : erase a = erase b := by
  have h := ctyped_erase h; have k := ctyped_erase k
  rw [erase_apply] at h k
  exact same_type (G := eraseC G) (by simp [eraseC, hx]) (by simp [eraseC, hy]) o h k
/-- The same with exact orders. -/
theorem same_type_exact {G : RCtx} {x y : Nat} {a b : RTy} {u : RF} (hx : G x = some a) (hy : G y = some b) (o : occF 0 (eraseF u))
    (h : Ok G (rat x u)) (k : Ok G (rat y u)) : erase a = erase b := same_type_cumulative hx hy o (exact_ctyped h) (exact_ctyped k)

/-- φ̂c: exactly typed instances agree in everything but the order of φ itself. -/
theorem exact_same_arguments {G : RCtx} {x y c : Nat} (h : Ok G (.atom (app (free x) (free c)))) (k : Ok G (.atom (app (free y) (free c)))) :
    ∃ a n m, G c = some a ∧ G x = some (one a n) ∧ G y = some (one a m) := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, k⟩ := k
  cases h with | ap h1 h2 => cases h1 with | var h1 => cases h2 with | var h2 =>
    cases k with | ap k1 k2 => cases k1 with | var k1 => cases k2 with | var k2 =>
      cases h2.symm.trans k2
      exact ⟨_, n, m, h2, h1, k1⟩

/-- c is a function of individuals of order 1; the others take functions of
    individuals of order 1, 2 and 3. -/
def Gs : RCtx := fun | 0 => some (one .ind 1) | 1 => some (one (one .ind 1) 4) | 2 => some (one (one .ind 2) 4) | 3 => some (one (one .ind 1) 5) | _ => none
theorem gs_wf : WFC Gs := fun i a e => by
  match i, e with
  | 0, e => cases e; exact ⟨⟨trivial, trivial⟩, by decide⟩
  | 1, e => cases e; exact ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, by decide⟩
  | 2, e => cases e; exact ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, by decide⟩
  | 3, e => cases e; exact ⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, by decide⟩
/-- The converse of ∗10·121 fails under cumulative typing where it fails under
    exact typing. -/
theorem cumulative_fails_too : CTyped Gs rnil (rat 1 (.atom (app (bound 0) (free 0)))) ∧ CTyped Gs rnil (rat 3 (.atom (app (bound 0) (free 0)))) ∧ Gs 1 ≠ Gs 3 :=
  ⟨⟨4, .ap (.var rfl) (.var rfl) (.refl _)⟩, ⟨5, .ap (.var rfl) (.var rfl) (.refl _)⟩, fun e => by cases e⟩
/-- And it fails in a way it does not under exact typing: neither type is directly
    lower than the other, nor are both directly lower than a third. -/
theorem cumulative_fails_wider : CTyped Gs rnil (rat 1 (.atom (app (bound 0) (free 0)))) ∧ CTyped Gs rnil (rat 2 (.atom (app (bound 0) (free 0)))) ∧
    (¬ ∃ a b c, Gs 1 = some a ∧ Gs 2 = some b ∧ Below a c ∧ Below b c) ∧ ¬ Ok Gs (rat 2 (.atom (app (bound 0) (free 0)))) := by
  refine ⟨⟨4, .ap (.var rfl) (.var rfl) (.refl _)⟩, ⟨4, .ap (.var rfl) (.var rfl) (.lower (by decide))⟩, ?_, ?_⟩
  · rintro ⟨a, b, c, h, k, l, m⟩
    cases h; cases k; cases l <;> cases m
  · rintro ⟨n, h⟩
    cases h with | ap h1 h2 => cases h1 with | var h1 => cases h2 with | var h2 => cases h1; cases h2

end M3

#print axioms M3.suf_size
#print axioms M3.suf_eq
#print axioms M3.suf_split
#print axioms M3.suf_linear
#print axioms M3.two_types
#print axioms M3.same_at_index
#print axioms M3.same_at_indexF
#print axioms M3.refs_under
#print axioms M3.refs_open
#print axioms M3.unopen
#print axioms M3.unopenF
#print axioms M3.same_type
#print axioms M3.exact_ctyped
#print axioms M3.ctyped_erase
#print axioms M3.same_type_cumulative
#print axioms M3.same_type_exact
#print axioms M3.exact_same_arguments
#print axioms M3.gs_wf
#print axioms M3.cumulative_fails_too
#print axioms M3.cumulative_fails_wider
