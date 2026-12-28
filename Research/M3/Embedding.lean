import Research.M3.ScopeKit
import Research.M2.Generalized911
/-
CC-032 · From M2 to M3.
Experimental, AI-drafted, pending review by Codex.

Fragment. Types: individuals, propositions, and functions of any number of
individuals (`Flat`). Matrices: no quantifier inside a term, every bound variable
of a flat type. `up` gives each flat type its predicative ramified type, of order 1.

* translation, typing, renaming, substitution : `up_erase`, `lift_typed`, `lift_apply`
* meaning                                     : `lift_meaning`
* derivations                                 : `embed`

`FTrace` and `FGTrace` are the parts of `Trace` and `GTrace` whose asserted
formulas stay in the fragment; both are contained in the M2 calculi. `embed`
turns their derivations into derivations of `RTrace` with no axioms: neither
comprehension nor reducibility.

Not claimed: that every M2 theorem in the fragment has a derivation inside the
fragment, or that M3 is conservative over M2. See `vacuous_*` for a difference.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec M2.SectionB.GenX M2.SectionB.XScope M2.SectionB.G911X
open T F Q

/-! ## 1. Types -/

/-- Propositions and functions of individuals. -/
def Fn : Ty → Prop
  | .ind => False
  | .prop => True
  | .arr a k => a = .ind ∧ Fn k
def Flat (k : Ty) : Prop := k = .ind ∨ Fn k

def places : Ty → Args
  | .arr _ k => .cons .ind (places k)
  | _ => .nil
def up : Ty → RTy
  | .ind => .ind
  | k => .pred (places k) 1

theorem up_fn {k : Ty} (h : Fn k) : up k = .pred (places k) 1 := by cases k <;> first | rfl | exact h.elim
theorem places_erase : ∀ {k : Ty}, Fn k → eraseA (places k) = k
  | .prop, _ => rfl
  | .arr a k, h => by show Ty.arr .ind (eraseA (places k)) = _; rw [places_erase h.2, h.1]
/-- The translation is a section of erasure. -/
theorem up_erase {k : Ty} (h : Flat k) : erase (up k) = k := by
  rcases h with e | h
  · subst e; rfl
  · rw [up_fn h]; exact places_erase h
theorem places_wf : ∀ k, WFA (places k) ∧ maxOrder (places k) = 0
  | .ind => ⟨trivial, rfl⟩
  | .prop => ⟨trivial, rfl⟩
  | .arr _ k => ⟨⟨trivial, (places_wf k).1⟩, by show max 0 (maxOrder (places k)) = 0; rw [(places_wf k).2]; rfl⟩
theorem up_wf (k : Ty) : WF (up k) := by
  have h : ∀ k, WF (.pred (places k) 1) := fun k => ⟨(places_wf k).1, by rw [(places_wf k).2]; exact Nat.zero_lt_one⟩
  cases k with
  | ind => trivial
  | prop => exact h .prop
  | arr a b => exact h (.arr a b)
/-- Every type of the image is predicative. -/
theorem up_predicative (k : Ty) : Predicative (up k) := by
  have p : ∀ k, PredicativeA (places k) := by
    intro k
    induction k with
    | ind => trivial
    | prop => trivial
    | arr _ _ _ ih => exact ⟨trivial, ih⟩
  have h : ∀ k, Predicative (.pred (places k) 1) := fun k => ⟨p k, by rw [(places_wf k).2]⟩
  cases k with
  | ind => trivial
  | prop => exact h .prop
  | arr a b => exact h (.arr a b)

/-! ## 2. Matrices -/

def lift : F → RF
  | .atom t => .atom t
  | .neg p => .neg (lift p)
  | .disj p r => .disj (lift p) (lift r)
  | .bind q k p => .bind q (up k) (lift p)
def Frag : F → Prop
  | .atom t => PlainTerm t
  | .neg p => Frag p
  | .disj p r => Frag p ∧ Frag r
  | .bind _ k p => Flat k ∧ Frag p
def upC (G : Ctx) : RCtx := fun i => (G i).map up
def FlatC (B : Ctx) : Prop := ∀ i k, B i = some k → Flat k

theorem upC_push (k : Ty) (B : Ctx) : upC (push k B) = rpush (up k) (upC B) := funext fun i => by cases i <;> rfl
theorem upC_empty : upC emptyB = rnil := rfl
theorem upC_some {G : Ctx} {i : Nat} {k : Ty} (e : G i = some k) : upC G i = some (up k) := by simp [upC, e]
theorem flat_push {B : Ctx} {k : Ty} (h : FlatC B) (f : Flat k) : FlatC (push k B) := fun i b e => by
  cases i with
  | zero => cases e; exact f
  | succ j => exact h j b e
theorem flat_empty : FlatC emptyB := fun _ _ e => by cases e
theorem upC_wf (G : Ctx) : WFC (upC G) := fun i a e => by
  cases c : G i with
  | none => simp [upC, c] at e
  | some k => simp only [upC, c, Option.map_some, Option.some.injEq] at e; exact e ▸ up_wf k

variable {G B : Ctx}

theorem lift_has (hG : FlatC G) (hB : FlatC B) {t : T} {k : Ty} (h : Has G B t k) (p : PlainTerm t) :
    RHas (upC G) (upC B) t (up k) ∧ Flat k := by
  induction h with
  | var e => exact ⟨.var (upC_some e), hG _ _ e⟩
  | idx e => exact ⟨.idx (upC_some e), hB _ _ e⟩
  | @ap B f u a b _ _ ih jh =>
    have ⟨h1, f1⟩ := ih hB p.1
    have ⟨h2, _⟩ := jh hB p.2
    rcases f1 with e | f1
    · cases e
    · obtain ⟨e, fb⟩ := f1
      subst e
      exact ⟨up_fn fb ▸ .ap (a := .ind) h1 h2, .inr fb⟩
  | quant _ => exact p.elim
/-- **Typing is preserved**, with orders assigned. -/
theorem lift_typed (hG : FlatC G) {p : F} : ∀ {B : Ctx}, FlatC B → Frag p → Typed G B p → RTyped (upC G) (upC B) (lift p) := by
  induction p with
  | atom t => exact fun hB f h => ⟨1, (lift_has hG hB h f).1⟩
  | neg _ ih => exact fun hB f h => ih hB f h
  | disj _ _ ih jh => exact fun hB f h => ⟨ih hB f.1 h.1, jh hB f.2 h.2⟩
  | bind q k p ih =>
    intro B hB f h
    have := ih (flat_push hB f.1) f.2 h
    rw [upC_push] at this; exact ⟨up_wf k, this⟩
theorem lift_erase {p : F} (f : Frag p) : eraseF (lift p) = p := by
  induction p with
  | atom => rfl
  | neg _ ih => exact congrArg F.neg (ih f)
  | disj _ _ ih jh => show F.disj _ _ = _; rw [ih f.1, jh f.2]
  | bind q k _ ih => show F.bind _ _ _ = _; rw [up_erase f.1, ih f.2]
theorem context_erase (hG : FlatC G) : eraseC (upC G) = G := funext fun i => by
  cases e : G i with
  | none => simp [eraseC, upC, e]
  | some k => simp [eraseC, upC, e, up_erase (hG i k e)]
/-- The translation loses nothing: it is injective on the fragment. -/
theorem lift_injective {p r : F} (f : Frag p) (g : Frag r) (e : lift p = lift r) : p = r := by
  rw [← lift_erase f, ← lift_erase g, e]
/-- **Renaming, substitution and closing** commute with the translation. -/
theorem lift_apply (p : F) : ∀ s : Action, lift (applyF s p) = rapply s (lift p) := by
  induction p with
  | atom => exact fun _ => rfl
  | neg _ ih => exact fun s => congrArg RF.neg (ih s)
  | disj _ _ ih jh => intro s; show RF.disj _ _ = RF.disj _ _; rw [ih s, jh s]
  | bind q k _ ih => exact fun s => congrArg (RF.bind q (up k)) (ih (under s))
/-- **Meaning.** With full domains the translation has the truth conditions that
    M2 gives the original, quantifiers included. -/
theorem lift_meaning {α : Type} {p : F} (f : Frag p) (σ ρ : Nat → TV α) : sat Full σ (lift p) ρ ↔ tF σ p ρ := by
  rw [full_erase, lift_erase f]

/-! ## 3. Definitions of M2 as provable equivalences of M3 -/

/-- Names of every flat type beyond every bound. -/
def FlatRich (G : Ctx) : Prop := ∀ k, Flat k → Sup (upC G) (up k)
variable {Ax : RF → Prop}

/-- Actions that send names and variables to names and variables. -/
theorem plain_bare {t : T} : ∀ {s : Action}, Bare s → PlainTerm t → PlainTerm (act s t) := by
  induction t with
  | free z => intro s h _; show PlainTerm (s.name z); rw [h.names z]; trivial
  | bound i => intro s h _; obtain ⟨j, e⟩ := h.indices i; show PlainTerm (s.idx i); rw [e]; trivial
  | app f u ih jh => exact fun h p => ⟨ih h p.1, jh h p.2⟩
  | all => exact fun _ p => p.elim
theorem frag_bare {p : F} : ∀ {s : Action}, Bare s → Frag p → Frag (applyF s p) := by
  induction p with
  | atom t => exact fun h f => plain_bare h f
  | neg _ ih => exact fun h f => ih h f
  | disj _ _ ih jh => exact fun h f => ⟨ih h f.1, jh h f.2⟩
  | bind q k _ ih => exact fun h f => ⟨f.1, ih (bare_under h) f.2⟩

/-- A formula of the fragment, typed in B. -/
structure In (G B : Ctx) (p : F) : Prop where
  frag : Frag p
  ty : Typed G B p
theorem In.lift (hG : FlatC G) (hB : FlatC B) {p : F} (h : In G B p) : RTyped (upC G) (upC B) (lift p) := lift_typed hG hB h.frag h.ty
theorem In.shift {p : F} {k : Ty} (h : In G B p) : In G (push k B) (shift p) :=
  ⟨frag_bare bare_weak h.frag, apply_ty (weak_maps _ _ _) h.ty⟩
theorem In.inner {p : F} {q : Q} {k : Ty} (h : In G B (.bind q k p)) : In G (push k B) p := ⟨h.frag.2, h.ty⟩

section Steps
variable (hG : FlatC G) (hs : FlatRich G)
include hG hs

theorem push_left {q : Q} {k : Ty} {p r : F} (hB : FlatC B) (h : In G B (.bind q k p)) (g : In G B r) :
    Eqv (upC G) Ax (upC B) (lift (.disj (.bind q k p) r)) (lift (.bind q k (.disj p (shift r)))) := by
  have a := h.inner.lift hG (flat_push hB h.frag.1); rw [upC_push] at a
  show Eqv _ _ _ _ (.bind q (up k) (.disj (lift p) (lift (applyF weak r))))
  rw [lift_apply]; exact eqv_left (up_wf k) (hs k h.frag.1) a (g.lift hG hB) q
theorem push_right {q : Q} {k : Ty} {p r : F} (hB : FlatC B) (h : In G B (.bind q k p)) (g : In G B r) :
    Eqv (upC G) Ax (upC B) (lift (.disj r (.bind q k p))) (lift (.bind q k (.disj (shift r) p))) := by
  have a := h.inner.lift hG (flat_push hB h.frag.1); rw [upC_push] at a
  show Eqv _ _ _ _ (.bind q (up k) (.disj (lift (applyF weak r)) (lift p)))
  rw [lift_apply]; exact eqv_right (up_wf k) (hs k h.frag.1) a (g.lift hG hB) q
theorem under_bind {q : Q} {k : Ty} {p r : F} (hB : FlatC B) (f : Flat k) (h : In G (push k B) p) (g : In G (push k B) r)
    (e : Eqv (upC G) Ax (upC (push k B)) (lift p) (lift r)) : Eqv (upC G) Ax (upC B) (lift (.bind q k p)) (lift (.bind q k r)) := by
  have a := h.lift hG (flat_push hB f); have b := g.lift hG (flat_push hB f)
  rw [upC_push] at a b e
  exact eqv_bind (up_wf k) (hs k f) a b q e

/-- **∗9·01 to ∗9·08** are provable equivalences of M3, at any depth of binders. -/
theorem expands_eqv {u w : F} (e : Expands u w) (hB : FlatC B) (hu : In G B u) (hw : In G B w) :
    Eqv (upC G) Ax (upC B) (lift u) (lift w) := by
  have t : ∀ {q : Q} {k : Ty} {p : F}, In G B (.bind q k p) → RTyped (upC G) (rpush (up k) (upC B)) (lift p) := fun h => by
    have a := h.inner.lift hG (flat_push hB h.frag.1); rwa [upC_push] at a
  cases e with
  | d01 => exact eqv_neg_all (up_wf _) (hs _ hu.frag.1) (t (q := .univ) ⟨hu.frag, hu.ty⟩)
  | d02 => exact eqv_neg_ex (up_wf _) (hs _ hu.frag.1) (t (q := .exist) ⟨hu.frag, hu.ty⟩)
  | d03 _ => exact push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | d04 _ => exact push_right hG hs hB ⟨hu.frag.2, hu.ty.2⟩ ⟨hu.frag.1, hu.ty.1⟩
  | d05 _ => exact push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | d06 _ => exact push_right hG hs hB ⟨hu.frag.2, hu.ty.2⟩ ⟨hu.frag.1, hu.ty.1⟩
  | @d07 a b p r =>
    have h1 : In G B (.bind .univ a p) := ⟨hu.frag.1, hu.ty.1⟩
    have h2 : In G B (.bind .exist b r) := ⟨hu.frag.2, hu.ty.2⟩
    have m : In G B (.bind .univ a (.disj p (shift (.bind .exist b r)))) := ⟨⟨h1.frag.1, h1.frag.2, (h2.shift (k := a)).frag⟩, h1.ty, (h2.shift (k := a)).ty⟩
    exact eqv_trans (hu.lift hG hB) (m.lift hG hB) (hw.lift hG hB) (push_left hG hs hB h1 h2)
      (under_bind hG hs hB h1.frag.1 m.inner hw.inner (push_right hG hs (flat_push hB h1.frag.1) (h2.shift (k := a)) h1.inner))
  | @d08 a b p r =>
    have h1 : In G B (.bind .univ a p) := ⟨hu.frag.2, hu.ty.2⟩
    have h2 : In G B (.bind .exist b r) := ⟨hu.frag.1, hu.ty.1⟩
    have m : In G B (.bind .univ a (.disj (shift (.bind .exist b r)) p)) := ⟨⟨h1.frag.1, (h2.shift (k := a)).frag, h1.frag.2⟩, (h2.shift (k := a)).ty, h1.ty⟩
    exact eqv_trans (hu.lift hG hB) (m.lift hG hB) (hw.lift hG hB) (push_right hG hs hB h1 h2)
      (under_bind hG hs hB h1.frag.1 m.inner hw.inner (push_left hG hs (flat_push hB h1.frag.1) (h2.shift (k := a)) h1.inner))

theorem step_eqv {u w : F} (e : AtStep u w) : ∀ {B : Ctx}, FlatC B → In G B u → In G B w →
    Eqv (upC G) Ax (upC B) (lift u) (lift w) := by
  induction e with
  | root e => exact fun hB hu hw => expands_eqv hG hs e hB hu hw
  | bothUniv => exact fun hB hu _ => push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | bothExist => exact fun hB hu _ => push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | negative _ ih => exact fun hB hu hw => eqv_neg (hu.lift hG hB) (hw.lift hG hB) (ih hB ⟨hu.frag, hu.ty⟩ ⟨hw.frag, hw.ty⟩)
  | left _ ih =>
    intro B hB hu hw
    have hu := hu; have a : In G B _ := ⟨hu.frag.1, hu.ty.1⟩; have b : In G B _ := ⟨hw.frag.1, hw.ty.1⟩; have c : In G B _ := ⟨hu.frag.2, hu.ty.2⟩
    exact eqv_disj (a.lift hG hB) (b.lift hG hB) (c.lift hG hB) (c.lift hG hB) (ih hB a b) (eqv_refl (c.lift hG hB))
  | right _ ih =>
    intro B hB hu hw
    have a : In G B _ := ⟨hu.frag.2, hu.ty.2⟩; have b : In G B _ := ⟨hw.frag.2, hw.ty.2⟩; have c : In G B _ := ⟨hu.frag.1, hu.ty.1⟩
    exact eqv_disj (c.lift hG hB) (c.lift hG hB) (a.lift hG hB) (b.lift hG hB) (eqv_refl (c.lift hG hB)) (ih hB a b)
  | binder _ ih => exact fun hB hu hw => under_bind hG hs hB hu.frag.1 hu.inner hw.inner (ih (flat_push hB hu.frag.1) hu.inner hw.inner)

theorem xstep_eqv {u w : F} (e : XAtStep u w) : ∀ {B : Ctx}, FlatC B → In G B u → In G B w →
    Eqv (upC G) Ax (upC B) (lift u) (lift w) := by
  induction e with
  | base e => exact step_eqv hG hs e
  | ext03 => exact fun hB hu _ => push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | ext04 => exact fun hB hu _ => push_right hG hs hB ⟨hu.frag.2, hu.ty.2⟩ ⟨hu.frag.1, hu.ty.1⟩
  | ext05 => exact fun hB hu _ => push_left hG hs hB ⟨hu.frag.1, hu.ty.1⟩ ⟨hu.frag.2, hu.ty.2⟩
  | ext06 => exact fun hB hu _ => push_right hG hs hB ⟨hu.frag.2, hu.ty.2⟩ ⟨hu.frag.1, hu.ty.1⟩
  | negative _ ih => exact fun hB hu hw => eqv_neg (hu.lift hG hB) (hw.lift hG hB) (ih hB ⟨hu.frag, hu.ty⟩ ⟨hw.frag, hw.ty⟩)
  | left _ ih =>
    intro B hB hu hw
    have a : In G B _ := ⟨hu.frag.1, hu.ty.1⟩; have b : In G B _ := ⟨hw.frag.1, hw.ty.1⟩; have c : In G B _ := ⟨hu.frag.2, hu.ty.2⟩
    exact eqv_disj (a.lift hG hB) (b.lift hG hB) (c.lift hG hB) (c.lift hG hB) (ih hB a b) (eqv_refl (c.lift hG hB))
  | right _ ih =>
    intro B hB hu hw
    have a : In G B _ := ⟨hu.frag.2, hu.ty.2⟩; have b : In G B _ := ⟨hw.frag.2, hw.ty.2⟩; have c : In G B _ := ⟨hu.frag.1, hu.ty.1⟩
    exact eqv_disj (c.lift hG hB) (c.lift hG hB) (a.lift hG hB) (b.lift hG hB) (eqv_refl (c.lift hG hB)) (ih hB a b)
  | binder _ ih => exact fun hB hu hw => under_bind hG hs hB hu.frag.1 hu.inner hw.inner (ih (flat_push hB hu.frag.1) hu.inner hw.inner)
end Steps

/-! ## 4. Derivations -/

/-- The part of `Trace G .original` inside the fragment. -/
inductive FTrace (G : Ctx) : F → Prop
  | pm911 {i j : Nat} {k : Ty} {u l r : F} : Flat k → Fits911 G i j k u l r → FTrace G (impliesF (.disj l r) (.bind .exist k u))
  | pm16 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      FTrace G (impliesF (impliesF v w) (impliesF (.disj u v) (.disj u w)))
  | pm15 {u v w : F} : Plain u → Plain v → Plain w → Ready G u → Ready G v → Ready G w →
      FTrace G (impliesF (.disj u (.disj v w)) (.disj v (.disj u w)))
  | pm14 {u v : F} : Plain u → Plain v → Ready G u → Ready G v → FTrace G (impliesF (.disj u v) (.disj v u))
  | pm13 {u v : F} : Plain u → Plain v → Ready G u → Ready G v → FTrace G (impliesF v (.disj u v))
  | pm12 {u : F} : Plain u → Ready G u → FTrace G (impliesF (.disj u u) u)
  | pm21 {u : F} : Plain u → Ready G u → FTrace G (.disj (.neg u) u)
  | pm91 {u : F} {y : Nat} {k : Ty} : G y = some k → Frag u → BodyAt G k u → FTrace G (impliesF (instantiateF (.free y) u) (.bind .exist k u))
  | detach {u w : F} : FTrace G u → FTrace G (impliesF u w) → FTrace G w
  | fold {u w : F} : Expands u w → In G emptyB u → FTrace G w → FTrace G u
  | foldLeft {u w z : F} : Expands u w → In G emptyB (.disj u z) → FTrace G (.disj w z) → FTrace G (.disj u z)
  | context {u w : F} : AtStep u w → In G emptyB u → FTrace G w → FTrace G u
  | unfoldDef {u w : F} : AtStep u w → Ready G u → In G emptyB w → FTrace G u → FTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → FTrace G u → FTrace G (generalizeF y k u)
theorem FTrace.toTrace {u : F} (d : FTrace G u) : Trace G .original u := by
  induction d with
  | pm911 _ h => exact .pm911 h
  | pm16 a b c d e f => exact .pm16 a b c d e f
  | pm15 a b c d e f => exact .pm15 a b c d e f
  | pm14 a b c d => exact .pm14 a b c d
  | pm13 a b c d => exact .pm13 a b c d
  | pm12 a b => exact .pm12 a b
  | pm21 a b => exact .pm21 a b
  | pm91 a _ b => exact .pm91 a b
  | detach _ _ ih jh => exact .detach ih jh
  | fold e _ _ ih => exact .fold e ih
  | foldLeft e _ _ ih => exact .foldLeft e ih
  | context e _ _ ih => exact .context e ih
  | unfoldDef e r _ _ ih => exact .unfoldDef e r ih
  | generalize a b _ ih => exact .generalize a b ih

/-- The part of `GTrace` inside the fragment. It contains that of `XTrace`. -/
inductive FGTrace (G : Ctx) : F → Prop
  | base {u : F} : FTrace G u → FGTrace G u
  | context {u w : F} : XAtStep u w → In G emptyB u → FGTrace G w → FGTrace G u
  | detach {u w : F} : FGTrace G u → FGTrace G (impliesF u w) → FGTrace G w
  | generalize {u : F} {y : Nat} {k : Ty} : G y = some k → Occurs y u → FGTrace G u → FGTrace G (generalizeF y k u)
  | g911 {W : F} {a b : Nat} : Frag W → BodyAt G .ind W → Good (.bind .exist .ind W) → G a = some .ind → G b = some .ind → a ≠ b →
      ¬ Occurs a W → ¬ Occurs b W → FGTrace G (impliesF (.disj (instantiateF (.free a) W) (instantiateF (.free b) W)) (.bind .exist .ind W))
theorem FGTrace.toGTrace {u : F} (d : FGTrace G u) : GTrace G u := by
  induction d with
  | base d => exact .base d.toTrace
  | context e _ _ ih => exact .context e ih
  | detach _ _ ih jh => exact .detach ih jh
  | generalize a b _ ih => exact .generalize a b ih
  | g911 _ a b c d e f g => exact .g911 a b c d e f g

theorem plain_frag {p : F} (h : Plain p) : Frag p := by
  induction p with
  | atom => exact h
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim
theorem name_frag {p : F} : ∀ {s : Action}, (∀ z, ∃ y, s.name z = .free y ∨ s.name z = .bound y) →
    (∀ i, ∃ y, s.idx i = .free y ∨ s.idx i = .bound y) → Frag p → Frag (applyF s p) := by
  have up1 : ∀ {t : T}, (∃ y, t = .free y ∨ t = .bound y) → ∃ y, liftT t = .free y ∨ liftT t = .bound y := by
    rintro t ⟨y, e | e⟩ <;> subst e
    · exact ⟨y, .inl rfl⟩
    · exact ⟨y+1, .inr rfl⟩
  have pt : ∀ {t : T}, (∃ y, t = .free y ∨ t = .bound y) → PlainTerm t := by rintro t ⟨y, e | e⟩ <;> subst e <;> trivial
  induction p with
  | atom t =>
    intro s h k f
    show PlainTerm (act s t)
    induction t with
    | free z => exact pt (h z)
    | bound i => exact pt (k i)
    | app f' u ih jh => exact ⟨ih f.1, jh f.2⟩
    | all => exact f.elim
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact fun h k f => ⟨ih h k f.1, jh h k f.2⟩
  | bind q b _ ih =>
    exact fun h k f => ⟨f.1, ih (fun z => up1 (h z)) (fun i => by cases i with | zero => exact ⟨0, .inr rfl⟩ | succ j => exact up1 (k j)) f.2⟩

section Embed
variable (hG : FlatC G) (hs : FlatRich G)
include hG

theorem lift_closed {p : F} (f : Frag p) (r : Ready G p) : Ok (upC G) (lift p) := lift_typed hG flat_empty f r.1
theorem lift_body {p : F} {k : Ty} (fk : Flat k) (f : Frag p) (r : BodyAt G k p) : RTyped (upC G) (rpush (up k) rnil) (lift p) := by
  have := lift_typed hG (flat_push flat_empty fk) f r.1
  rwa [upC_push] at this

theorem two_instances {k : Ty} {u : F} {i j : Nat} (fu : Frag u) (hi : G i = some k) (hj : G j = some k) (b : BodyAt G k u) :
    RTrace (upC G) Ax (lift (impliesF (.disj (instantiateF (.free i) u) (instantiateF (.free j) u)) (.bind .exist k u))) := by
  have t := lift_body hG (hG _ _ hi) fu b
  simp only [lift, lift_apply]
  exact orElim (.exI (upC_some hi) t) (.exI (upC_some hj) t) (rat_ok (upC_some hi) t) (rat_ok (upC_some hj) t) ⟨up_wf k, t⟩

theorem frag_of {u : F} (d : FTrace G u) : Frag u := by
  have inst : ∀ {u : F} {y : Nat}, Frag u → Frag (instantiateF (.free y) u) := fun f =>
    name_frag (fun z => ⟨z, .inl rfl⟩) (fun i => by cases i with | zero => exact ⟨_, .inl rfl⟩ | succ j => exact ⟨j, .inr rfl⟩) f
  induction d with
  | pm911 fk h =>
    have := plain_frag h.elementary
    exact ⟨⟨h.leftEq ▸ inst this, h.rightEq ▸ inst this⟩, fk, this⟩
  | pm16 a b c => have a := plain_frag a; have b := plain_frag b; have c := plain_frag c; exact ⟨⟨b, c⟩, ⟨a, b⟩, a, c⟩
  | pm15 a b c => have a := plain_frag a; have b := plain_frag b; have c := plain_frag c; exact ⟨⟨a, b, c⟩, b, a, c⟩
  | pm14 a b => have a := plain_frag a; have b := plain_frag b; exact ⟨⟨a, b⟩, b, a⟩
  | pm13 a b => have a := plain_frag a; have b := plain_frag b; exact ⟨b, a, b⟩
  | pm12 a => have a := plain_frag a; exact ⟨⟨a, a⟩, a⟩
  | pm21 a => have a := plain_frag a; exact ⟨a, a⟩
  | pm91 e f _ => exact ⟨inst f, hG _ _ e, f⟩
  | detach _ _ _ jh => exact jh.2
  | fold _ h => exact h.frag
  | foldLeft _ h => exact h.frag
  | context _ h => exact h.frag
  | unfoldDef _ _ h => exact h.frag
  | generalize e _ _ ih =>
    refine ⟨hG _ _ e, name_frag (fun z => ?_) (fun i => ⟨i+1, .inr rfl⟩) ih⟩
    simp only [closeA]; split
    · exact ⟨0, .inr rfl⟩
    · exact ⟨z, .inl rfl⟩

include hs
/-- **Derivations of `Trace` in the fragment become derivations of `RTrace`**, for
    any added axioms, so with none. -/
theorem embed_base {u : F} (d : FTrace G u) : RTrace (upC G) Ax (lift u) ∧ In G emptyB u := by
  have ok : ∀ {p : F}, Plain p → Ready G p → Ok (upC G) (lift p) := fun p r => lift_closed hG (plain_frag p) r
  have key : ∀ {u : F}, FTrace G u → Ok (upC G) (lift u) → In G emptyB u := fun d o =>
    ⟨frag_of hG d, by have := erase_typed o; rwa [lift_erase (frag_of hG d), context_erase hG, show eraseC rnil = emptyB from rfl] at this⟩
  have wf := upC_wf G
  suffices h : RTrace (upC G) Ax (lift u) ∧ RTrace (upC G) None' (lift u) from
    ⟨h.1, key d (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) h.2)⟩
  suffices ∀ Ax, RTrace (upC G) Ax (lift u) from ⟨this _, this _⟩
  induction d with
  | pm911 fk h =>
    intro Ax; rw [h.leftEq, h.rightEq]; exact two_instances hG (plain_frag h.elementary) h.leftTy h.rightTy h.body
  | pm16 a b c d e f => exact fun _ => .sum (ok a d) (ok b e) (ok c f)
  | pm15 a b c d e f => exact fun _ => .assoc (ok a d) (ok b e) (ok c f)
  | pm14 a b c d => exact fun _ => .perm (ok a c) (ok b d)
  | pm13 a b c d => exact fun _ => .add (ok a c) (ok b d)
  | pm12 a b => exact fun _ => .taut (ok a b)
  | pm21 a b => exact fun _ => ident (ok a b)
  | pm91 e f b =>
    intro Ax; simp only [lift, lift_apply]; exact .exI (upC_some e) (lift_body hG (hG _ _ e) f b)
  | detach _ _ ih jh => exact fun Ax => .mp (ih Ax) (jh Ax)
  | fold e h d ih =>
    have o := key d (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (ih None'))
    exact fun Ax => eqv_closed (h.lift hG flat_empty) (o.lift hG flat_empty) (step_eqv hG hs (.root e) flat_empty h o) (ih Ax)
  | foldLeft e h d ih =>
    have o := key d (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (ih None'))
    exact fun Ax => eqv_closed (h.lift hG flat_empty) (o.lift hG flat_empty) (step_eqv hG hs (.left (.root e)) flat_empty h o) (ih Ax)
  | context e h d ih =>
    have o := key d (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (ih None'))
    exact fun Ax => eqv_closed (h.lift hG flat_empty) (o.lift hG flat_empty) (step_eqv hG hs e flat_empty h o) (ih Ax)
  | unfoldDef e r h d ih =>
    have o := key d (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (ih None'))
    exact fun Ax => eqv_closed (h.lift hG flat_empty) (o.lift hG flat_empty)
      (eqv_symm (o.lift hG flat_empty) (h.lift hG flat_empty) (step_eqv hG hs e flat_empty o h)) (ih Ax)
  | generalize e _ _ ih => intro Ax; simp only [lift, lift_apply]; exact .gen (upC_some e) (ih Ax)

/-- **The same for `GTrace`**, whose rules include those of `XTrace`. -/
theorem embed {u : F} (d : FGTrace G u) : RTrace (upC G) Ax (lift u) := by
  have wf := upC_wf G
  suffices (∀ Ax, RTrace (upC G) Ax (lift u)) ∧ In G emptyB u from this.1 Ax
  induction d with
  | base d => exact ⟨fun _ => (embed_base hG hs d).1, (embed_base (Ax := None') hG hs d).2⟩
  | context e h _ ih =>
    exact ⟨fun Ax => eqv_closed (h.lift hG flat_empty) (ih.2.lift hG flat_empty) (xstep_eqv hG hs e flat_empty h ih.2) (ih.1 Ax), h⟩
  | detach _ _ ih jh => exact ⟨fun Ax => .mp (ih.1 Ax) (jh.1 Ax), jh.2.frag.2, jh.2.ty.2⟩
  | @generalize u y k e _ _ ih =>
    have r : ∀ Ax, RTrace (upC G) Ax (lift (generalizeF y k u)) := fun Ax => by
      simp only [lift, lift_apply]; exact .gen (upC_some e) (ih.1 Ax)
    have f : Frag (generalizeF y k u) := by
      refine ⟨hG _ _ e, name_frag (fun z => ?_) (fun i => ⟨i+1, .inr rfl⟩) ih.2.frag⟩
      simp only [closeA]; split
      · exact ⟨0, .inr rfl⟩
      · exact ⟨z, .inl rfl⟩
    refine ⟨r, f, ?_⟩
    have t := erase_typed (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (r None'))
    rwa [lift_erase f, context_erase hG, show eraseC rnil = emptyB from rfl] at t
  | @g911 W a b f h _ ha hb =>
    have r : ∀ Ax, RTrace (upC G) Ax (lift (impliesF (.disj (instantiateF (.free a) W) (instantiateF (.free b) W)) (.bind .exist .ind W))) :=
      fun _ => two_instances hG f ha hb h
    have inst : ∀ y, Frag (instantiateF (.free y) W) := fun y =>
      name_frag (fun z => ⟨z, .inl rfl⟩) (fun i => by cases i with | zero => exact ⟨_, .inl rfl⟩ | succ j => exact ⟨j, .inr rfl⟩) f
    have g : Frag (impliesF (.disj (instantiateF (.free a) W) (instantiateF (.free b) W)) (.bind .exist .ind W)) := ⟨⟨inst a, inst b⟩, .inl rfl, f⟩
    refine ⟨r, g, ?_⟩
    have t := erase_typed (trace_ok (Ax := None') wf (fun _ h => (h : False).elim) (r None'))
    rwa [lift_erase g, context_erase hG, show eraseC rnil = emptyB from rfl] at t
end Embed

/-! ## 5. The hypotheses can hold; the limits -/

open Classical in
/-- A flat context with every flat type beyond every bound. -/
noncomputable def GF : Ctx := fun y => some (if h : ∃ k, Flat k ∧ GR y = some (up k) then h.choose else .ind)
theorem GF_ok : FlatC GF ∧ FlatRich GF := by
  constructor
  · intro y k e
    simp only [GF, Option.some.injEq] at e
    split at e
    · rename_i h; exact e ▸ h.choose_spec.1
    · exact .inl e.symm
  · intro k fk N
    obtain ⟨y, hy, e⟩ := GR_ok.2 (up k) (up_wf k) N
    refine ⟨y, hy, ?_⟩
    have h : ∃ k, Flat k ∧ GR y = some (up k) := ⟨k, fk, e⟩
    show (GF y).map up = _
    simp only [GF]
    rw [dite_eq_left h, Option.map_some, ← h.choose_spec.2]; exact e

/-- A type outside the fragment: a function of functions has a ramified type, but
    a function *into individuals* has none at all. -/
theorem no_ramified_type (a : Ty) : ∀ r : RTy, erase r ≠ .arr a .ind
  | .ind => fun h => by cases h
  | .pred as _ => eraseA_ne_arr_ind as a

/-- M3 has vacuous quantification: (x).p follows from p. `GTrace.generalize`
    demands that the name occur, so the converse translation of rules fails. -/
theorem vacuous_generalization {R : RCtx} {a : RTy} {p : RF} {y : Nat} (hy : R y = some a) (f : ¬ mentions y p) (d : RTrace R Ax p) :
    RTrace R Ax (.all a (rshift p)) := by
  have := RTrace.gen hy d
  rwa [show rgen y a p = .all a (rshift p) from congrArg _ (close_absent f)] at this

end M3

#print axioms M3.up_fn
#print axioms M3.places_erase
#print axioms M3.up_erase
#print axioms M3.places_wf
#print axioms M3.up_wf
#print axioms M3.up_predicative
#print axioms M3.upC_push
#print axioms M3.upC_empty
#print axioms M3.upC_some
#print axioms M3.flat_push
#print axioms M3.flat_empty
#print axioms M3.upC_wf
#print axioms M3.lift_has
#print axioms M3.lift_typed
#print axioms M3.lift_erase
#print axioms M3.context_erase
#print axioms M3.lift_injective
#print axioms M3.lift_apply
#print axioms M3.lift_meaning
#print axioms M3.plain_bare
#print axioms M3.frag_bare
#print axioms M3.In.lift
#print axioms M3.In.shift
#print axioms M3.In.inner
#print axioms M3.push_left
#print axioms M3.push_right
#print axioms M3.under_bind
#print axioms M3.expands_eqv
#print axioms M3.step_eqv
#print axioms M3.xstep_eqv
#print axioms M3.FTrace.toTrace
#print axioms M3.FGTrace.toGTrace
#print axioms M3.plain_frag
#print axioms M3.name_frag
#print axioms M3.lift_closed
#print axioms M3.lift_body
#print axioms M3.two_instances
#print axioms M3.frag_of
#print axioms M3.embed_base
#print axioms M3.embed
#print axioms M3.GF_ok
#print axioms M3.no_ramified_type
#print axioms M3.vacuous_generalization
