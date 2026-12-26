import Research.M3.RestrictedVariables
/-
CC-067, CC-072 · The calculus with the types of apparent variables as a parameter.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`QTrace Q G Ax` has the rules of `RTrace`, for formulas whose apparent variables
have types satisfying `Q`. The restriction of PM p. 173 becomes a choice of Q:

* Q = `WF`          : M3 (`qtrace_wf`).
* Q = `Predicative` : the fragment `HTrace` (`qtrace_predicative`), hereditary.
* Q = `TopPred`     : the function itself predicative, its arguments free.

Below that, the derived rules of `DerivationKit` over again, for every Q: they use
no property of Q. `Structures` proves that all these logics agree where they can
be compared.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Typing and rules -/

def QTyped (Q : RTy → Prop) (G : RCtx) : RCtx → RF → Prop
  | B, .atom t => ∃ n, RHas G B t (.pred .nil n)
  | B, .neg p => QTyped Q G B p
  | B, .disj p r => QTyped Q G B p ∧ QTyped Q G B r
  | B, .bind _ a p => Q a ∧ QTyped Q G (rpush a B) p
abbrev QOk (Q : RTy → Prop) (G : RCtx) (p : RF) : Prop := QTyped Q G rnil p

inductive QTrace (Q : RTy → Prop) (G : RCtx) (Ax : RF → Prop) : RF → Prop
  | taut {p} : QOk Q G p → QTrace Q G Ax (.imp (.disj p p) p)
  | add {p q} : QOk Q G p → QOk Q G q → QTrace Q G Ax (.imp q (.disj p q))
  | perm {p q} : QOk Q G p → QOk Q G q → QTrace Q G Ax (.imp (.disj p q) (.disj q p))
  | assoc {p q r} : QOk Q G p → QOk Q G q → QOk Q G r → QTrace Q G Ax (.imp (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum {p q r} : QOk Q G p → QOk Q G q → QOk Q G r → QTrace Q G Ax (.imp (.imp q r) (.imp (.disj p q) (.disj p r)))
  | mp {p q} : QTrace Q G Ax p → QTrace Q G Ax (.imp p q) → QTrace Q G Ax q
  | inst {y a u} : G y = some a → QTyped Q G (rpush a rnil) u → Q a → QTrace Q G Ax (.imp (.all a u) (rat y u))
  | exI {y a u} : G y = some a → QTyped Q G (rpush a rnil) u → Q a → QTrace Q G Ax (.imp (rat y u) (.ex a u))
  | dist {a p u} : Q a → QOk Q G p → QTyped Q G (rpush a rnil) u → QTrace Q G Ax (.imp (.all a (.disj (rshift p) u)) (.disj p (.all a u)))
  | exDef {a u} : Q a → QTyped Q G (rpush a rnil) u → QTrace Q G Ax (.imp (.ex a u) (.neg (.all a (.neg u))))
  | gen {y a u} : G y = some a → Q a → QTrace Q G Ax u → QTrace Q G Ax (rgen y a u)
  | ax {u} : Ax u → QTrace Q G Ax u

/-- The function is of the least order over its arguments; these need only be
    well formed. -/
def TopPred : RTy → Prop
  | .ind => True
  | .pred as n => WFA as ∧ n = maxOrder as + 1

section Compare
variable {G : RCtx} {Ax : RF → Prop}

theorem qtyped_mono {P Q : RTy → Prop} (h : ∀ a, P a → Q a) {p : RF} : ∀ {B : RCtx}, QTyped P G B p → QTyped Q G B p := by
  induction p with
  | atom => exact fun k => k
  | neg _ ih => exact fun k => ih k
  | disj _ _ ih jh => exact fun k => ⟨ih k.1, jh k.2⟩
  | bind _ _ _ ih => exact fun k => ⟨h _ k.1, ih k.2⟩
theorem qtyped_wf {p : RF} : ∀ {B : RCtx}, QTyped WF G B p ↔ RTyped G B p := by
  induction p with
  | atom => exact .rfl
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact and_congr ih jh
  | bind _ _ _ ih => exact and_congr .rfl ih
theorem qtyped_predicative {p : RF} : ∀ {B : RCtx}, QTyped Predicative G B p ↔ RTyped G B p ∧ PBound p := by
  induction p with
  | atom => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact ⟨fun h => ⟨⟨(ih.mp h.1).1, (jh.mp h.2).1⟩, (ih.mp h.1).2, (jh.mp h.2).2⟩, fun h => ⟨ih.mpr ⟨h.1.1, h.2.1⟩, jh.mpr ⟨h.1.2, h.2.2⟩⟩⟩
  | bind _ a _ ih => exact ⟨fun h => ⟨⟨predicative_wf a h.1, (ih.mp h.2).1⟩, h.1, (ih.mp h.2).2⟩, fun h => ⟨h.2.1, ih.mpr ⟨h.1.2, h.2.2⟩⟩⟩

/-- Fewer types for apparent variables: a part of the calculus. -/
theorem QTrace.mono {P Q : RTy → Prop} (h : ∀ a, P a → Q a) {Bx : RF → Prop} (k : ∀ u, Ax u → QTrace Q G Bx u) {u : RF} (d : QTrace P G Ax u) : QTrace Q G Bx u := by
  have t := fun {p B} => qtyped_mono (G := G) h (p := p) (B := B)
  induction d with
  | taut a => exact .taut (t a)
  | add a b => exact .add (t a) (t b)
  | perm a b => exact .perm (t a) (t b)
  | assoc a b c => exact .assoc (t a) (t b) (t c)
  | sum a b c => exact .sum (t a) (t b) (t c)
  | mp _ _ ih jh => exact .mp ih jh
  | inst a b c => exact .inst a (t b) (h _ c)
  | exI a b c => exact .exI a (t b) (h _ c)
  | dist a b c => exact .dist (h _ a) (t b) (t c)
  | exDef a b => exact .exDef (h _ a) (t b)
  | gen a b _ ih => exact .gen a (h _ b) ih
  | ax a => exact k _ a

/-- Q = `WF` is M3 itself. -/
theorem qtrace_wf (hG : WFC G) {u : RF} : QTrace WF G Ax u ↔ RTrace G Ax u := by
  have t := fun {p B} => qtyped_wf (G := G) (p := p) (B := B)
  constructor <;> intro d
  · induction d with
    | taut a => exact .taut (t.mp a)
    | add a b => exact .add (t.mp a) (t.mp b)
    | perm a b => exact .perm (t.mp a) (t.mp b)
    | assoc a b c => exact .assoc (t.mp a) (t.mp b) (t.mp c)
    | sum a b c => exact .sum (t.mp a) (t.mp b) (t.mp c)
    | mp _ _ ih jh => exact .mp ih jh
    | inst a b _ => exact .inst a (t.mp b)
    | exI a b _ => exact .exI a (t.mp b)
    | dist a b c => exact .dist a (t.mp b) (t.mp c)
    | exDef a b => exact .exDef a (t.mp b)
    | gen a _ _ ih => exact .gen a ih
    | ax a => exact .ax a
  · induction d with
    | taut a => exact .taut (t.mpr a)
    | add a b => exact .add (t.mpr a) (t.mpr b)
    | perm a b => exact .perm (t.mpr a) (t.mpr b)
    | assoc a b c => exact .assoc (t.mpr a) (t.mpr b) (t.mpr c)
    | sum a b c => exact .sum (t.mpr a) (t.mpr b) (t.mpr c)
    | mp _ _ ih jh => exact .mp ih jh
    | inst a b => exact .inst a (t.mpr b) (hG _ _ a)
    | exI a b => exact .exI a (t.mpr b) (hG _ _ a)
    | dist a b c => exact .dist a (t.mpr b) (t.mpr c)
    | exDef a b => exact .exDef a (t.mpr b)
    | gen a _ ih => exact .gen a (hG _ _ a) ih
    | ax a => exact .ax a
/-- Q = `Predicative` is the fragment of CC-049. -/
theorem qtrace_predicative {u : RF} : QTrace Predicative G Ax u ↔ HTrace G Ax u := by
  have t := fun {p B} => qtyped_predicative (G := G) (p := p) (B := B)
  constructor <;> intro d
  · induction d with
    | taut a => exact .taut (t.mp a).1 (t.mp a).2
    | add a b => exact .add (t.mp a).1 (t.mp b).1 (t.mp a).2 (t.mp b).2
    | perm a b => exact .perm (t.mp a).1 (t.mp b).1 (t.mp a).2 (t.mp b).2
    | assoc a b c => exact .assoc (t.mp a).1 (t.mp b).1 (t.mp c).1 (t.mp a).2 (t.mp b).2 (t.mp c).2
    | sum a b c => exact .sum (t.mp a).1 (t.mp b).1 (t.mp c).1 (t.mp a).2 (t.mp b).2 (t.mp c).2
    | mp _ _ ih jh => exact .mp ih jh
    | inst a b c => exact .inst a (t.mp b).1 c (t.mp b).2
    | exI a b c => exact .exI a (t.mp b).1 c (t.mp b).2
    | dist a b c => exact .dist (predicative_wf _ a) (t.mp b).1 (t.mp c).1 a (t.mp b).2 (t.mp c).2
    | exDef a b => exact .exDef (predicative_wf _ a) (t.mp b).1 a (t.mp b).2
    | gen a b _ ih => exact .gen a b ih
    | ax a => exact .ax a
  · induction d with
    | taut a b => exact .taut (t.mpr ⟨a, b⟩)
    | add a b c d => exact .add (t.mpr ⟨a, c⟩) (t.mpr ⟨b, d⟩)
    | perm a b c d => exact .perm (t.mpr ⟨a, c⟩) (t.mpr ⟨b, d⟩)
    | assoc a b c d e f => exact .assoc (t.mpr ⟨a, d⟩) (t.mpr ⟨b, e⟩) (t.mpr ⟨c, f⟩)
    | sum a b c d e f => exact .sum (t.mpr ⟨a, d⟩) (t.mpr ⟨b, e⟩) (t.mpr ⟨c, f⟩)
    | mp _ _ ih jh => exact .mp ih jh
    | inst a b c d => exact .inst a (t.mpr ⟨b, d⟩) c
    | exI a b c d => exact .exI a (t.mpr ⟨b, d⟩) c
    | dist _ b c d e f => exact .dist d (t.mpr ⟨b, e⟩) (t.mpr ⟨c, f⟩)
    | exDef _ b c d => exact .exDef c (t.mpr ⟨b, d⟩)
    | gen a b _ ih => exact .gen a b ih
    | ax a => exact .ax a

/-- Hereditary implies top-level implies well formed, and neither converse holds. -/
theorem predicative_top {a : RTy} (h : Predicative a) : TopPred a := by
  cases a with | ind => trivial | pred as n => exact ⟨predicativeA_wf as h.1, h.2⟩
theorem top_wf {a : RTy} (h : TopPred a) : WF a := by
  cases a with | ind => trivial | pred as n => exact ⟨h.1, by have : n = maxOrder as + 1 := h.2; omega⟩
theorem top_not_hereditary : TopPred (one (one .ind 2) 3) ∧ ¬ Predicative (one (one .ind 2) 3) :=
  ⟨⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial⟩, rfl⟩, fun h => first_exclusion.2.1 h.1.1⟩
end Compare

/-! ## 2. Substitution -/

variable {Q : RTy → Prop} {G : RCtx} {Ax : RF → Prop}

theorem qtyped_apply {p : RF} : ∀ {s : Action} {B D : RCtx}, RMaps s G B D → QTyped Q G B p → QTyped Q G D (rapply s p) := by
  induction p with
  | atom t => rintro s B D h ⟨n, k⟩; exact ⟨n, rhas_act h k⟩
  | neg _ ih => exact fun h k => ih h k
  | disj _ _ ih jh => exact fun h k => ⟨ih h k.1, jh h k.2⟩
  | bind q a p ih => exact fun h k => ⟨k.1, ih (rmaps_under h a) k.2⟩
theorem qrat_ok {y : Nat} {a : RTy} {u : RF} (hy : G y = some a) (hu : QTyped Q G (rpush a rnil) u) : QOk Q G (rat y u) :=
  qtyped_apply (open_maps hy) hu

namespace BT


/-! ## 3. Propositional rules -/

section Propositional
variable {p q r s H : RF}

theorem syl (a : QTrace Q G Ax (.imp p q)) (b : QTrace Q G Ax (.imp q r))
    (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) (hr : QOk Q G r := by ok) : QTrace Q G Ax (.imp p r) :=
  .mp a (.mp b (.sum (p := .neg p) hp hq hr))
theorem ident (hp : QOk Q G p := by ok) : QTrace Q G Ax (.imp p p) :=
  syl (q := .disj p p) (.add hp hp) (.taut hp)
theorem lem (hp : QOk Q G p := by ok) : QTrace Q G Ax (.disj p (.neg p)) := .mp ident (.perm (p := .neg p) hp hp)
theorem dni (hp : QOk Q G p := by ok) : QTrace Q G Ax (.imp p (.neg (.neg p))) := lem (p := .neg p) hp
theorem right (a : QTrace Q G Ax (.imp p q)) (hr : QOk Q G r := by ok) (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) :
    QTrace Q G Ax (.imp (.disj r p) (.disj r q)) := .mp a (.sum hr hp hq)
theorem left (a : QTrace Q G Ax (.imp p q)) (hr : QOk Q G r := by ok) (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) :
    QTrace Q G Ax (.imp (.disj p r) (.disj q r)) :=
  syl (q := .disj r p) (.perm hp hr) (syl (q := .disj r q) (right a) (.perm hr hq))
theorem orMap {p' q' : RF} (a : QTrace Q G Ax (.imp p p')) (b : QTrace Q G Ax (.imp q q')) (hp : QOk Q G p := by ok)
    (hq : QOk Q G q := by ok) (hp' : QOk Q G p' := by ok) (hq' : QOk Q G q' := by ok) :
    QTrace Q G Ax (.imp (.disj p q) (.disj p' q')) := syl (q := .disj p' q) (left a) (right b)
theorem inl (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) : QTrace Q G Ax (.imp p (.disj p q)) :=
  syl (q := .disj q p) (.add hq hp) (.perm hq hp)
theorem inr (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) : QTrace Q G Ax (.imp q (.disj p q)) := .add hp hq
theorem orElim (a : QTrace Q G Ax (.imp p r)) (b : QTrace Q G Ax (.imp q r)) (hp : QOk Q G p := by ok)
    (hq : QOk Q G q := by ok) (hr : QOk Q G r := by ok) : QTrace Q G Ax (.imp (.disj p q) r) :=
  syl (q := .disj r r) (orMap a b) (.taut hr)
/-- (p ∨ q) ∨ r ⊃ p ∨ (q ∨ r). -/
theorem assocR (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) (hr : QOk Q G r := by ok) :
    QTrace Q G Ax (.imp (.disj (.disj p q) r) (.disj p (.disj q r))) :=
  orElim (right (inl hq hr)) (syl (q := .disj q r) (inr hq hr) (inr hp (And.intro hq hr)))
theorem assocL (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) (hr : QOk Q G r := by ok) :
    QTrace Q G Ax (.imp (.disj p (.disj q r)) (.disj (.disj p q) r)) :=
  orElim (syl (q := .disj p q) (inl hp hq) (inl (And.intro hp hq) hr)) (left (inr hp hq))
/-- Detachment under a side formula H. -/
theorem mpH (a : QTrace Q G Ax (.disj H p)) (b : QTrace Q G Ax (.disj H (.imp p q))) (hH : QOk Q G H := by ok)
    (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) : QTrace Q G Ax (.disj H q) := by
  have c : QTrace Q G Ax (.imp (.imp p q) (.imp (.disj H p) (.disj H q))) := .sum hH hp hq
  have d : QTrace Q G Ax (.imp (.imp p q) (.disj H q)) :=
    .mp a (.mp c (.assoc (p := .neg (.imp p q)) (q := .neg (.disj H p)) (And.intro hp hq) (And.intro hH hp) (And.intro hH hq)))
  exact .mp b (orElim (inl hH hq) d)
theorem nor (hp : QOk Q G p := by ok) (hq : QOk Q G q := by ok) :
    QTrace Q G Ax (.imp (.neg p) (.imp (.neg q) (.neg (.disj p q)))) :=
  .mp (.mp (lem (p := .disj p q)) assocR) (orMap dni (left dni))
end Propositional

/-! ## 4. Truth-table completeness -/

theorem sub_ok {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) : ∀ p : PF, QOk Q G (p.sub s)
  | .v k => h k
  | .n p => sub_ok h p
  | .d p q => ⟨sub_ok h p, sub_ok h q⟩

theorem sgn_ok {b : Bool} {p : RF} (h : QOk Q G p) : QOk Q G (sgn b p) := by cases b <;> exact h

theorem kalmar {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) {H : RF} (hH : QOk Q G H) (b : Nat → Bool) :
    ∀ p : PF, (∀ k, k < p.bound → QTrace Q G Ax (.disj H (sgn (b k) (s k)))) →
      QTrace Q G Ax (.disj H (sgn (p.val b) (p.sub s)))
  | .v k, l => l k (Nat.lt_succ_self k)
  | .n p, l => by
    have a := kalmar h hH b p l
    have hp := sub_ok h p
    show QTrace Q G Ax (.disj H (sgn (!(p.val b)) (.neg (p.sub s))))
    cases e : p.val b <;> rw [e] at a
    · exact a
    · exact .mp a (right dni)
  | .d p q, l => by
    have a := kalmar h hH b p fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _))
    have c := kalmar h hH b q fun k hk => l k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))
    have hp := sub_ok h p; have hq := sub_ok h q
    show QTrace Q G Ax (.disj H (sgn (p.val b || q.val b) (.disj (p.sub s) (q.sub s))))
    cases e : p.val b <;> rw [e] at a
    · cases e' : q.val b <;> rw [e'] at c
      · have n : QTrace Q G Ax (.disj H (.imp (.neg (p.sub s)) (.imp (.neg (q.sub s)) (.neg (.disj (p.sub s) (q.sub s)))))) :=
          .mp nor (inr hH)
        exact mpH (p := .neg (q.sub s)) c (mpH (p := .neg (p.sub s)) a n)
      · exact .mp c (right (inr hp hq))
    · exact .mp a (right (inl hp hq))

theorem deny_ok {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) {z : RF} (hz : QOk Q G z) (b : Nat → Bool) : ∀ k, QOk Q G (deny s b z k)
  | 0 => hz
  | k+1 => ⟨deny_ok h hz b k, sgn_ok (h k)⟩
theorem deny_has {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) {z : RF} (hz : QOk Q G z) (b : Nat → Bool) :
    ∀ n k, k < n → QTrace Q G Ax (.disj (deny s b z n) (sgn (b k) (s k)))
  | n+1, k, hk => by
    have hd := deny_ok h hz b n; have hs : QOk Q G (sgn (b n) (s n)) := sgn_ok (h n)
    have hk' : QOk Q G (sgn (b k) (s k)) := sgn_ok (h k)
    by_cases e : k = n
    · subst e
      exact .mp (ident hs) (left (r := sgn (b k) (s k)) (inr (p := deny s b z k) (q := .neg (sgn (b k) (s k))) hd hs))
    · exact .mp (deny_has h hz b n k (by omega)) (left (inl (q := .neg (sgn (b n) (s n))) hd hs))
theorem undeny {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) {z u : RF} (hz : QOk Q G z) (hu : QOk Q G u) :
    ∀ n, (∀ b, QTrace Q G Ax (.disj (deny s b z n) u)) → ∀ b, QTrace Q G Ax (.disj (deny s b z 0) u)
  | 0, l => l
  | n+1, l => by
    refine undeny h hz hu n fun b => ?_
    have hd := deny_ok h hz b n; have hs := h n
    have get : ∀ x : Bool, QTrace Q G Ax (.disj (.disj (deny s b z n) (.neg (sgn x (s n)))) u) := fun x => by
      have := l fun k => if k = n then x else b k
      have e : deny s (fun k => if k = n then x else b k) z n = deny s b z n :=
        deny_congr n fun k hk => by simp; omega
      show QTrace Q G Ax _
      simpa [deny, e] using this
    have t := get true; have f := get false
    have t' : QTrace Q G Ax (.disj (deny s b z n) (.imp (s n) u)) := .mp t (assocR hd hs hu)
    have f' : QTrace Q G Ax (.disj (deny s b z n) (.imp (.neg (s n)) u)) := .mp f (assocR hd hs hu)
    -- (s ⊃ u) ⊃ ((∼s ⊃ u) ⊃ u)
    have nn : QTrace Q G Ax (.imp (.neg (.neg (s n))) (s n)) :=
      .mp (.mp (lem hs) (right (dni (p := .neg (s n)) hs))) (.perm (q := .neg (.neg (.neg (s n)))) hs hs)
    have k1 : QTrace Q G Ax (.imp (.imp (.neg (s n)) u) (.disj u (s n))) := syl (q := .disj (s n) u) (left nn) (.perm hs hu)
    have k2 : QTrace Q G Ax (.imp (.imp (s n) u) (.imp (.disj u (s n)) (.disj u u))) := .sum hu hs hu
    have k3 : QTrace Q G Ax (.imp (.imp (.disj u (s n)) (.disj u u)) (.imp (.imp (.neg (s n)) u) (.disj u u))) := by
      have a : QTrace Q G Ax (.imp (.imp (.disj u (s n)) (.disj u u))
          (.imp (.disj (.neg (.imp (.neg (s n)) u)) (.disj u (s n))) (.disj (.neg (.imp (.neg (s n)) u)) (.disj u u)))) :=
        .sum (p := .neg (.imp (.neg (s n)) u)) (And.intro hs hu) (And.intro hu hs) (And.intro hu hu)
      refine .mp k1 (.mp a (.assoc (p := .neg (.imp (.disj u (s n)) (.disj u u))) (q := .neg (.imp (.imp (.neg (s n)) u) (.disj u (s n)))) ?_ ?_ ?_)) <;> ok
    have k4 : QTrace Q G Ax (.imp (.imp (.imp (.neg (s n)) u) (.disj u u)) (.imp (.imp (.neg (s n)) u) u)) :=
      right (r := .neg (.imp (.neg (s n)) u)) (.taut hu)
    exact mpH f' (.mp t' (right (syl (syl k2 k3) k4)))

/-- **Every tautology in typed formulas is derivable**, with no axioms added. -/
theorem taut {s : Nat → RF} (h : ∀ k, QOk Q G (s k)) (p : PF) (t : ∀ b, p.val b = true) : QTrace Q G Ax (p.sub s) := by
  have hz : QOk Q G (.neg (.imp (s 0) (s 0))) := ⟨h 0, h 0⟩
  have hp := sub_ok h p
  have a := undeny (Ax := Ax) h hz hp p.bound (fun b => by
    have k := kalmar (Ax := Ax) h (deny_ok h hz b p.bound) b p (deny_has h hz b p.bound)
    rw [t b] at k; exact k) (fun _ => true)
  exact .mp (ident (h 0)) (show QTrace Q G Ax (.imp (.imp (s 0) (s 0)) (p.sub s)) from a)

theorem pick_ok {z : RF} (hz : QOk Q G z) : ∀ {l : List RF}, (∀ p ∈ l, QOk Q G p) → ∀ k, QOk Q G (pick z l k)
  | [], _, _ => hz
  | _ :: _, h, 0 => h _ (.head _)
  | _ :: _, h, k+1 => pick_ok hz (fun p hp => h p (.tail _ hp)) k

/-- The scheme `p` at the listed formulas. -/
theorem tautL (l : List RF) (p : PF) (h : ∀ q ∈ l, QOk Q G q) {z : RF} (hz : QOk Q G z) (t : ∀ b, p.val b = true) :
    QTrace Q G Ax (p.sub (pick z l)) := taut (pick_ok hz h) p t

theorem imp_trans {p q r : RF} (a : QTrace Q G Ax (.imp p q)) (b : QTrace Q G Ax (.imp q r))
    (hp : QOk Q G p) (hq : QOk Q G q) (hr : QOk Q G r) : QTrace Q G Ax (.imp p r) := syl a b
theorem iff_left {p q : RF} (hp : QOk Q G p) (hq : QOk Q G q) : QTrace Q G Ax (.imp (.iff p q) (.imp p q)) :=
  tautL [p, q] (.i (.e (.v 0) (.v 1)) (.i (.v 0) (.v 1))) (by oks) hp (by table)
theorem iff_right {p q : RF} (hp : QOk Q G p) (hq : QOk Q G q) : QTrace Q G Ax (.imp (.iff p q) (.imp q p)) :=
  tautL [p, q] (.i (.e (.v 0) (.v 1)) (.i (.v 1) (.v 0))) (by oks) hp (by table)
theorem iff_mk {p q : RF} (hp : QOk Q G p) (hq : QOk Q G q) (a : QTrace Q G Ax (.imp p q)) (b : QTrace Q G Ax (.imp q p)) :
    QTrace Q G Ax (.iff p q) :=
  .mp b (.mp a (tautL [p, q] (.i (.i (.v 0) (.v 1)) (.i (.i (.v 1) (.v 0)) (.e (.v 0) (.v 1)))) (by oks) hp (by table)))
theorem iff_refl {p : RF} (hp : QOk Q G p) : QTrace Q G Ax (.iff p p) := iff_mk hp hp (ident hp) (ident hp)

/-! ## 5. Quantifier rules -/

theorem gen_imp {y : Nat} {a : RTy} {C u : RF} (hy : G y = some a) (wa : Q a) (hC : QOk Q G C)
    (hu : QTyped Q G (rpush a rnil) u) (fC : ¬ mentions y C) (fu : ¬ mentions y u)
    (d : QTrace Q G Ax (.imp C (rat y u))) : QTrace Q G Ax (.imp C (.all a u)) := by
  have g := QTrace.gen hy wa d
  have e : rgen y a (.imp C (rat y u)) = .all a (.disj (rshift (.neg C)) u) := by
    show RF.bind univ a (.disj (.neg (rapply (closeA y) C)) (rapply (closeA y) (rat y u))) = _
    rw [close_absent fC, close_open fu]; rfl
  rw [e] at g
  exact .mp g (.dist (p := .neg C) wa hC hu)

theorem gen_all {y : Nat} {a : RTy} {u : RF} (hy : G y = some a) (wa : Q a) (fu : ¬ mentions y u)
    (d : QTrace Q G Ax (rat y u)) : QTrace Q G Ax (.all a u) := by
  have g := QTrace.gen hy wa d
  have e : rgen y a (rat y u) = .all a u := by
    show RF.bind univ a (rapply (closeA y) (rat y u)) = _
    rw [close_open fu]
  rwa [e] at g

theorem ex_elim {y : Nat} {a : RTy} {C u : RF} (hy : G y = some a) (wa : Q a) (hC : QOk Q G C)
    (hu : QTyped Q G (rpush a rnil) u) (fC : ¬ mentions y C) (fu : ¬ mentions y u)
    (d : QTrace Q G Ax (.imp (rat y u) C)) : QTrace Q G Ax (.imp (.ex a u) C) := by
  have hi := qrat_ok hy hu
  have c : QTrace Q G Ax (.imp (.neg C) (rat y (.neg u))) :=
    .mp d (tautL [rat y u, C] (.i (.i (.v 0) (.v 1)) (.i (.n (.v 1)) (.n (.v 0)))) (by oks) hC (by table))
  have g := gen_imp (C := .neg C) (u := .neg u) hy wa hC hu fC fu c
  have hE : QOk Q G (.ex a u) := ⟨wa, hu⟩
  have hA : QOk Q G (.all a (.neg u)) := ⟨wa, hu⟩
  exact .mp (.exDef wa hu) (.mp g (tautL [.ex a u, .all a (.neg u), C]
    (.i (.i (.n (.v 2)) (.v 1)) (.i (.i (.v 0) (.n (.v 1))) (.i (.v 0) (.v 2)))) (by oks) hC (by table)))


end BT
end M3

#print axioms M3.qtyped_mono
#print axioms M3.qtyped_wf
#print axioms M3.qtyped_predicative
#print axioms M3.QTrace.mono
#print axioms M3.qtrace_wf
#print axioms M3.qtrace_predicative
#print axioms M3.predicative_top
#print axioms M3.top_wf
#print axioms M3.top_not_hereditary
#print axioms M3.qtyped_apply
#print axioms M3.qrat_ok
#print axioms M3.BT.syl
#print axioms M3.BT.ident
#print axioms M3.BT.lem
#print axioms M3.BT.dni
#print axioms M3.BT.right
#print axioms M3.BT.left
#print axioms M3.BT.orMap
#print axioms M3.BT.inl
#print axioms M3.BT.inr
#print axioms M3.BT.orElim
#print axioms M3.BT.assocR
#print axioms M3.BT.assocL
#print axioms M3.BT.mpH
#print axioms M3.BT.nor
#print axioms M3.BT.sub_ok
#print axioms M3.BT.sgn_ok
#print axioms M3.BT.kalmar
#print axioms M3.BT.deny_ok
#print axioms M3.BT.deny_has
#print axioms M3.BT.undeny
#print axioms M3.BT.taut
#print axioms M3.BT.pick_ok
#print axioms M3.BT.tautL
#print axioms M3.BT.imp_trans
#print axioms M3.BT.iff_left
#print axioms M3.BT.iff_right
#print axioms M3.BT.iff_mk
#print axioms M3.BT.iff_refl
#print axioms M3.BT.gen_imp
#print axioms M3.BT.gen_all
#print axioms M3.BT.ex_elim
