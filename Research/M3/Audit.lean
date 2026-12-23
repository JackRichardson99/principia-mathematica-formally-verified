import Research.M3.OrderRaising
import Research.M3.ScopeKit
/-
CC-028, CC-029, CC-043 · Audit of the ramified calculus: conventions, controls
and boundary cases. Experimental, AI-drafted, pending review by Codex.

§1 compares the convention of orders with Church's, as given by B. Linsky,
"Was the axiom of reducibility a principle of logic?", *Russell* n.s. 10 (1990)
125–140, p. 126 n. 2: a type (β₁, …, βₘ)/n has *level* n ≥ 1 and *order* N + n, N the
greatest order of the βs; comprehension allows bound variables of order less
than the order of f and free variables of order not greater. Church's own paper
(JSL 41, 1976) was not accessible, so this is a check against a secondary source.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}

/-! ## 1. Church's levels and the number stored in `RTy`

The second component of `RTy.pred` is Church's *order*, although this
development has called it the level. -/

def churchLevel : RTy → Nat
  | .ind => 0
  | .pred as n => n - maxOrder as
/-- Well-formedness is Church's condition that the level is at least 1. -/
theorem church_wf (as : Args) (n : Nat) : WF (.pred as n) ↔ WFA as ∧ 1 ≤ churchLevel (.pred as n) := by
  show _ ∧ maxOrder as < n ↔ _ ∧ 1 ≤ n - maxOrder as
  constructor <;> exact fun h => ⟨h.1, by have := h.2; omega⟩
/-- order = N + level. -/
theorem church_order {as : Args} {n : Nat} (h : WF (.pred as n)) : order (.pred as n) = maxOrder as + churchLevel (.pred as n) := by
  have := h.2; show n = maxOrder as + (n - maxOrder as); omega
theorem church_bijection (as : Args) (k : Nat) : churchLevel (.pred as (maxOrder as + k)) = k := by
  show maxOrder as + k - maxOrder as = k; omega
/-- The witness of ∗12·1 has Church level 1. -/
theorem witness_level (wa : WF a) : churchLevel (one a (order a + 1)) = 1 ∧ WF (one a (order a + 1)) := by
  refine ⟨?_, pred_wf wa⟩
  show order a + 1 - max (order a) 0 = 1; omega
/-- `Predicative` asks for level 1 hereditarily, Church's level 1 only at the top. -/
theorem predicative_is_hereditary : churchLevel (one (one .ind 2) 3) = 1 ∧ ¬ Predicative (one (one .ind 2) 3) :=
  ⟨by decide, fun h => absurd h.1.1.2 (by decide)⟩

/-- Church's bounds, read off a matrix: bound variables of order < n, others ≤ n. -/
def Within (G : RCtx) (n : Nat) : RCtx → RF → Prop
  | B, .atom t => ordT G B t ≤ n
  | B, .neg p => Within G n B p
  | B, .disj p r => Within G n B p ∧ Within G n B r
  | B, .bind _ a p => order a < n ∧ Within G n (rpush a B) p
theorem church_bounds {n : Nat} (p : RF) : ∀ B, ordF G B p ≤ n ↔ Within G n B p := by
  induction p with
  | atom => exact fun _ => .rfl
  | neg _ ih => exact ih
  | disj _ _ ih jh => intro B; show max _ _ ≤ n ↔ _; rw [Nat.max_le, ih B, jh B]; rfl
  | bind q b p ih => intro B; show max (order b + 1) _ ≤ n ↔ _; rw [Nat.max_le, ih]; rfl

/-! ## 2. Controls on typing and comprehension -/

/-- **Improper order assignment**: no function of order n takes an argument of
    order n or more. -/
theorem improper_order {n : Nat} (h : n ≤ order a) : ¬ WF (one a n) := fun w => by
  have := argument_below a .nil n w; omega
/-- **Order lowering**: a name of order m does not have type of order n < m. -/
theorem no_downgrade {B : RCtx} {z n m : Nat} (hz : G z = some (one a m)) (h : n < m) : ¬ RHas G B (free z) (one a n) := fun k =>
  Nat.ne_of_lt h (no_reclassification k (.var hz))
/-- **Accidental cumulativity**: exact typing rejects the lower argument as well. -/
theorem no_cumulativity : ∀ b, ¬ RHas Gc rnil (app (free 2) (free 0)) b := cumulative_is_wider.2
/-- **Invalid comprehension**: a matrix that binds a variable of order n or more
    is not admissible at n. -/
theorem invalid_comprehension {b : RTy} {n : Nat} {q : Q} {p : RF} (h : n ≤ order b) : ¬ Admissible G a n (.bind q b p) := fun k => by
  have := ((church_bounds _ _).mp k.ord).1; omega
/-- … nor one with a free function of order above n. -/
theorem invalid_parameter {f n m : Nat} (hf : G f = some (one a m)) (h : n < m) : ¬ Admissible G a n (.atom (app (free f) (bound 0))) := fun k => by
  have := k.ord
  have e : max (look G f) (order a) ≤ n := this
  rw [look_some hf] at e; have : max m (order a) ≤ n := e; omega

/-- **Every axiom and rule keeps formulas typed**, for all four theories. -/
theorem theorems_typed (hG : WFC G) {u b : Bool} {w : RF} (d : RTrace G (Theory G u b) w) : Ok G w :=
  trace_ok hG (fun _ => theory_ok hG) d

/-! ## 3. Empty types -/

/-- Existence is claimed only where the context has a name. With no name of type
    a, (x).φx ⊃ (∃x).φx is not a theorem, as D(a) may be empty. -/
theorem no_existence_without_name (h : ∀ i, G i ≠ some a) {p : RF} : ¬ RTrace G None' (.imp (.all a p) (.ex a p)) := fun d => by
  let S : RPart Bool := fun b _ => b ≠ a
  obtain ⟨σ, m⟩ := full_model (G := G) true
  have m' : RMod S G σ := fun i b e => by obtain ⟨v, _, k⟩ := m i b e; exact ⟨v, fun c => h i (c ▸ e), k⟩
  rcases r_sound (S := S) (fun u h => (h : False).elim) d σ m' (fun _ => none) with k | k
  · exact k fun v hv => absurd rfl hv
  · obtain ⟨_, hv, _⟩ := k; exact hv rfl
/-- With names it is. -/
theorem existence_with_name {y : Nat} (hG : WFC G) (hy : G y = some a) {p : RF} (hp : RTyped G (rpush a rnil) p) :
    RTrace G Ax (.imp (.all a p) (.ex a p)) :=
  imp_trans (.inst hy hp) (.exI hy hp) ⟨hG _ _ hy, hp⟩ (rat_ok hy hp) ⟨hG _ _ hy, hp⟩
/-- `exDef` is one direction of ∗10·01; the other is derivable. -/
theorem exDef_converse (wa : WF a) (sa : Sup G a) {p : RF} (hp : RTyped G (rpush a rnil) p) :
    RTrace G Ax (.imp (.neg (.all a (.neg p))) (.ex a p)) := by
  have o1 : Ok G (.ex a p) := ⟨wa, hp⟩
  have o2 : Ok G (.all a (.neg p)) := ⟨wa, hp⟩
  exact .mp (neg_ex wa sa hp) (tautL [.ex a p, .all a (.neg p)] (.i (.e (.n (.v 0)) (.v 1)) (.i (.n (.v 1)) (.v 0))) (by oks) o1 (by table))

/-! ## 4. Exactly where reducibility says something, for individuals -/

/-- At a predicative function ∗12·1 is an instance of comprehension. -/
theorem reducibility_at_predicative {y : Nat} (hG : WFC G) (hy : G y = some (one a (order a + 1))) : RTrace G (ThA G) (pm121 a y) :=
  represent_up hG hy (Nat.le_refl _)
/-- **For functions of individuals ∗12·1 at source order n is a theorem of A just
    when n = 1.** The question for arguments of higher order is open. -/
theorem reducibility_boundary {y n : Nat} (hG : WFC G) (hy : G y = some (one .ind n)) : RTrace G (ThA G) (pm121 .ind y) ↔ n = 1 := by
  have lt := argument_below .ind .nil n (hG _ _ hy)
  constructor
  · intro d
    refine Classical.byContradiction fun ne => A_not_unary hy ?_ d
    have : 0 < n := lt
    omega
  · intro e; subst e; exact reducibility_at_predicative (a := .ind) hG hy
theorem binary_boundary {y n : Nat} (hG : WFC G) (hy : G y = some (two .ind .ind n)) :
    (RTrace G (ThA G) (pm1211 .ind .ind y) ↔ n = 1) ∧ (RTrace G (ThB G) (pm1211 .ind .ind y) ↔ n = 1) := by
  have lt : max (order .ind) (max (order .ind) 0) < n := (hG _ _ hy).2
  have at1 : n = 1 → RTrace G (ThA G) (pm1211 .ind .ind y) := fun e => by subst e; exact represent_up2 hG hy (Nat.le_refl 1)
  have big : n ≠ 1 → 2 ≤ n := fun h => by have : max 0 (max 0 0) < n := lt; omega
  exact ⟨⟨fun d => Classical.byContradiction fun h => A_not_binary hy (big h) d, at1⟩,
    ⟨fun d => Classical.byContradiction fun h => B_not_binary hG hy (big h) d, fun e => A_to_B (at1 e)⟩⟩

/-! ## 5. The four theories together -/

/-- A ⊊ B, A ⊊ C, B ⊊ C = D, with a witness over one context. -/
theorem four_theories : ∃ G : RCtx, WFC G ∧ Rich G ∧
    (∃ w, RTrace G (ThB G) w ∧ ¬ RTrace G (ThA G) w) ∧
    (∃ w, RTrace G (ThC G) w ∧ ¬ RTrace G (ThB G) w) ∧
    (∀ w, RTrace G (ThB G) w → RTrace G (ThC G) w) ∧
    (∀ w, RTrace G (ThC G) w ↔ RTrace G (ThD G) w) ∧
    ∀ u b p, ¬ RTrace G (Theory G u b) (.neg (.imp p p)) := by
  refine ⟨GR, GR_ok.1, GR_ok.2, ?_, ?_, fun w d => D_to_C GR_ok.1 GR_ok.2 (B_to_D d), fun w => C_iff_D GR_ok.1 GR_ok.2, fun u b p => theories_consistent u b p⟩
  · obtain ⟨y, _, hy⟩ := GR_ok.2 (one .ind 2) ⟨⟨trivial, trivial⟩, by decide⟩ 0
    exact ⟨_, .ax (.inr (.inl ⟨rfl, .mk hy⟩)), A_not_unary hy (Nat.le_refl 2)⟩
  · obtain ⟨y, _, hy⟩ := GR_ok.2 (two .ind .ind 2) ⟨⟨trivial, trivial, trivial⟩, by decide⟩ 0
    exact ⟨_, .ax (.inr (.inr ⟨rfl, .mk hy⟩)), B_not_binary GR_ok.1 hy (Nat.le_refl 2)⟩

end M3

#print axioms M3.church_wf
#print axioms M3.church_order
#print axioms M3.church_bijection
#print axioms M3.witness_level
#print axioms M3.predicative_is_hereditary
#print axioms M3.church_bounds
#print axioms M3.improper_order
#print axioms M3.no_downgrade
#print axioms M3.no_cumulativity
#print axioms M3.invalid_comprehension
#print axioms M3.invalid_parameter
#print axioms M3.theorems_typed
#print axioms M3.no_existence_without_name
#print axioms M3.existence_with_name
#print axioms M3.exDef_converse
#print axioms M3.reducibility_at_predicative
#print axioms M3.reducibility_boundary
#print axioms M3.binary_boundary
#print axioms M3.four_theories
