import Research.M3.Frames
/-
CC-069, CC-074 · Strict and order reading at three arguments.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

The model makes every relation of one or two individuals available and only those
relations of three that finitely many binary ones decide. A coding of triples
gives R!(x, y, z, w), a matrix of binary relations, with (∃w).R!(x̂, ŷ, ẑ, w) not
decided by finitely many binary ones.

`general_separate`, `expressions_separate` : the separation asked for in CC-069.
`E_D_not_ternary` : ∗12·1 and ∗12·11 for expressions give no more than two arguments.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. A relation of three that binary relations do not decide -/

/-- Numbers, finite lists of properties, relations of the two, and triples. -/
inductive Tri where
  | pt (n : Nat)
  | fn (u : List (Nat → Prop))
  | rl (E : Nat → List (Nat → Prop) → Prop)
  | cd (x y z : Tri)
namespace Tri
/-- E holds of n and u. -/
def Tr : Tri → Tri → Tri → Prop
  | pt n, fn u, rl E => E n u
  | _, _, _ => False
/-- `Tr`, and w codes the triple. -/
def Rq (x y z w : Tri) : Prop := Tr x y z ∧ w = cd x y z
/-- The projections of a code, as binary relations. -/
def p1 (x w : Tri) : Prop := ∃ y z, w = cd x y z
def p2 (y w : Tri) : Prop := ∃ x z, w = cd x y z
def p3 (z w : Tri) : Prop := ∃ x y, w = cd x y z
def good (w _ : Tri) : Prop := ∃ x y z, w = cd x y z ∧ Tr x y z
/-- With its code beside it, a ternary relation is a matrix of binary ones. -/
theorem Rq_iff (x y z w : Tri) : Rq x y z w ↔ (p1 x w ∧ p2 y w) ∧ (p3 z w ∧ good w w) := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨⟨⟨_, _, rfl⟩, _, _, rfl⟩, ⟨_, _, rfl⟩, _, _, _, rfl, t⟩
  · rintro ⟨⟨⟨_, _, e1⟩, _, _, e2⟩, ⟨_, _, e3⟩, _, _, _, e4, t⟩
    subst e1; cases e2; cases e3; cases e4; exact ⟨t, rfl⟩
end Tri
open Tri

/-- Triples of objects; the tests are any binary relations. -/
def Pairs : Frame Tri := Tuples Tri (Fin 3) fun _ => True
theorem pairs_test (B : Tri → Tri → Prop) {e e' : Pairs.P → Tri} (he : Pairs.Co e) (he' : Pairs.Co e') : Pairs.Sm fun s => B (e s) (e' s) :=
  tuples_test B trivial (fun _ => trivial) (fun _ => trivial) he he'
/-- One and two arguments: every relation is smooth. -/
theorem pairs_low : ∀ as, lenA as ≤ 2 → ∀ v, smooth Pairs as fun _ => v
  | .nil, _, _ => Pairs.all _
  | .cons (.pred _ _) _, _, _ => trivial
  | .cons .ind .nil, _, v => fun e he => pairs_test (fun a _ => (v : Tri → Prop) a) he he
  | .cons .ind (.cons (.pred _ _) _), _, _ => fun _ _ => trivial
  | .cons .ind (.cons .ind .nil), _, v => fun e he e' he' => pairs_test (v : Tri → Tri → Prop) he he'
  | .cons _ (.cons _ (.cons _ _)), h, _ => by simp only [lenA] at h; omega
/-- `Tr` is not smooth: no finite list of binary relations decides it. -/
theorem pairs_Tr : ¬ Pairs.Sm fun s => Tr (s 0) (s 1) (s 2) := by
  rintro ⟨L, _, h⟩
  -- what the tests see of n beside u
  let tests : List (Nat → Prop) → List (Nat → Prop) := fun u =>
    L.map (fun B n => B (pt n) (pt n)) ++ (L.map (fun B n => B (pt n) (fn u)) ++ (L.map (fun B n => B (fn u) (pt n)) ++ u))
  let i := fun u => (same_tests (tests u)).choose
  let j := fun u => (same_tests (tests u)).choose_spec.choose
  have ne : ∀ u, i u ≠ j u := fun u => (same_tests (tests u)).choose_spec.choose_spec.1
  have eq : ∀ u, ∀ A ∈ tests u, (A (i u) ↔ A (j u)) := fun u => (same_tests (tests u)).choose_spec.choose_spec.2
  let E : Nat → List (Nat → Prop) → Prop := fun n u => n = i u
  -- what they see of n beside E
  let u : List (Nat → Prop) := L.map (fun B n => B (pt n) (rl E)) ++ L.map (fun B n => B (rl E) (pt n))
  have eq := eq u
  have t1 : ∀ B ∈ L, (B (pt (i u)) (pt (i u)) ↔ B (pt (j u)) (pt (j u))) := fun B m => eq _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, m, rfl⟩))
  have t2 : ∀ B ∈ L, (B (pt (i u)) (fn u) ↔ B (pt (j u)) (fn u)) := fun B m => eq _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, m, rfl⟩)))
  have t3 : ∀ B ∈ L, (B (fn u) (pt (i u)) ↔ B (fn u) (pt (j u))) := fun B m => eq _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, m, rfl⟩))))
  have tu : ∀ A ∈ u, (A (i u) ↔ A (j u)) := fun A m => eq _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)))
  have t4 : ∀ B ∈ L, (B (pt (i u)) (rl E) ↔ B (pt (j u)) (rl E)) := fun B m => tu _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, m, rfl⟩))
  have t5 : ∀ B ∈ L, (B (rl E) (pt (i u)) ↔ B (rl E) (pt (j u))) := fun B m => tu _ (List.mem_append_right _ (List.mem_map.mpr ⟨B, m, rfl⟩))
  let pnt : Nat → Fin 3 → Tri := fun n c => match c with | 0 => pt n | 1 => fn u | 2 => rl E
  have k : i u = i u ↔ j u = i u := h (pnt (i u)) (pnt (j u)) fun B m a b => by
    match a, b with
    | 0, 0 => exact t1 B m
    | 0, 1 => exact t2 B m
    | 1, 0 => exact t3 B m
    | 0, 2 => exact t4 B m
    | 2, 0 => exact t5 B m
    | 1, 1 => exact .rfl
    | 1, 2 => exact .rfl
    | 2, 1 => exact .rfl
    | 2, 2 => exact .rfl
  exact ne u (k.mp rfl).symm

/-! ## 2. The separations -/

/-- (∃w).R!(x̂, ŷ, ẑ, w): of the predicative order, not a matrix. -/
abbrev dom3 (z : Nat) : RF := .ex .ind (.atom (app (app (app (app (free z) (bound 3)) (bound 2)) (bound 1)) (bound 0)))
theorem dom3_order {z : Nat} (hz : G z = some (.pred (inds 4) 1)) : HComp G (compN (inds 3) 1 (dom3 z)) := by
  refine .mk (as := inds 3) ⟨⟨(predicativeA_wf _ (predicative_inds 3).1), by decide⟩, ⟨trivial, 1, .ap (.ap (.ap (.ap (.var hz) (.idx rfl)) (.idx rfl)) (.idx rfl)) (.idx rfl)⟩, ?_⟩ (predicative_inds 3).1 ⟨trivial, trivial⟩
  show max (0 + 1) (max (max (max (max (look G z) _) _) _) _) ≤ 1
  simp [ordT, look, hz, rpush, order, pushN, inds]

/-- **CC-069, unrestricted form.** Strict comprehension at every order, all types
    of apparent variable, and reducibility for *all* expressions of one and two
    arguments, do not give comprehension in the order reading at three. -/
theorem general_separate {z : Nat} (hG : WFC G) (hz : G z = some (.pred (inds 4) 1)) :
    ¬ RTrace G (fun u => MatComp G u ∨ ∃ k ≤ 2, SRed G k u) (compN (inds 3) 1 (dom3 z)) := fun d => by
  have hR : FM Pairs (fun _ n => n ≤ 1) (.pred (inds 4) 1) Rq := fun _ e1 h1 e2 h2 e3 h3 e4 h4 => by
    refine Pairs.iff (Pairs.conj (Pairs.conj (pairs_test p1 h1 h4) (pairs_test p2 h2 h4)) (Pairs.conj (pairs_test p3 h3 h4) (pairs_test good h4 h4))) fun s => ?_
    exact (Rq_iff _ _ _ _).symm
  obtain ⟨σ, m, e⟩ := fm_assign (d := pt 0) (S := FM Pairs fun _ n => n ≤ 1) (fm_default Pairs _ (pt 0)) hz hR
  obtain ⟨f, hf, c⟩ := (compN_sat (as := inds 3) σ _).mp (r_sound (S := FM Pairs fun _ n => n ≤ 1) (fun u h => h.elim (fm_mat hG u) fun ⟨_, l, h⟩ => fm_sred (fun as e v => pairs_low as (e ▸ l) v) u h) d σ m fun _ => none)
  refine pairs_Tr (Pairs.iff (hf (Nat.le_refl _) (fun s => s 0) (.inr ⟨_, rfl⟩) (fun s => s 1) (.inr ⟨_, rfl⟩) (fun s => s 2) (.inr ⟨_, rfl⟩)) fun s => ?_)
  refine (c (s 0) trivial (s 1) trivial (s 2) trivial).symm.trans ?_
  have step : ∀ w, taccepts (tapp (tapp (tapp (tapp (σ z) (some ⟨.ind, s 0⟩)) (some ⟨.ind, s 1⟩)) (some ⟨.ind, s 2⟩)) (some ⟨.ind, w⟩)) ↔ Rq (s 0) (s 1) (s 2) w := fun w => by
    rw [e, show tapp (some ⟨erase (.pred (inds 4) 1), Rq⟩) (some ⟨.ind, s 0⟩) = some ⟨eraseA (inds 3), Rq (s 0)⟩ from tapp_same (a := .ind) (b := eraseA (inds 3)) Rq _,
      show tapp (some ⟨eraseA (inds 3), Rq (s 0)⟩) (some ⟨.ind, s 1⟩) = some ⟨eraseA (inds 2), Rq (s 0) (s 1)⟩ from tapp_same (a := .ind) (b := eraseA (inds 2)) (Rq (s 0)) _,
      show tapp (some ⟨eraseA (inds 2), Rq (s 0) (s 1)⟩) (some ⟨.ind, s 2⟩) = some ⟨eraseA (inds 1), Rq (s 0) (s 1) (s 2)⟩ from tapp_same (a := .ind) (b := eraseA (inds 1)) (Rq (s 0) (s 1)) _,
      show tapp (some ⟨eraseA (inds 1), Rq (s 0) (s 1) (s 2)⟩) (some ⟨.ind, w⟩) = some ⟨.prop, Rq (s 0) (s 1) (s 2) w⟩ from tapp_same (a := .ind) (b := .prop) (Rq (s 0) (s 1) (s 2)) w]
    exact .rfl
  show (∃ w : Tri, True ∧ taccepts _) ↔ _
  exact ⟨fun ⟨w, _, h⟩ => ((step w).mp h).1, fun h => ⟨_, trivial, (step _).mpr ⟨h, rfl⟩⟩⟩

/-- **CC-069, answer in the historical calculus.** With reducibility for expressions
    of one and two arguments only, the strict and the order reading are not
    equivalent: they part at three arguments. -/
theorem expressions_separate {z : Nat} (hG : WFC G) (hz : G z = some (.pred (inds 4) 1)) :
    HTrace G (Hist G .order .expressions [1, 2]) (compN (inds 3) 1 (dom3 z)) ∧ ¬ HTrace G (Hist G .strict .expressions [1, 2]) (compN (inds 3) 1 (dom3 z)) := by
  refine ⟨.ax (.inl (dom3_order hz)), fun d => general_separate hG hz (d.toR ?_)⟩
  rintro u (h | ⟨k, m, h⟩)
  · exact .ax (.inl (hmat_mat h))
  · refine .ax (.inr ⟨k, ?_, ered_general h⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega

/-- **∗12·1 and ∗12·11 for expressions do not give reducibility at three
    individuals.** The function has order 2 or more. -/
theorem E_D_not_ternary {y n : Nat} (hG : WFC G) (hy : G y = some (.pred (inds 3) n)) (hn : 2 ≤ n) :
    ¬ RTrace G (fun u => MatComp G u ∨ ∃ k ≤ 2, SRed G k u) (redN (inds 3) y) := fun d => by
  obtain ⟨σ, m, e⟩ := fm_assign (d := pt 0) (S := FM Pairs fun _ n => n ≤ 1) (fm_default Pairs _ (pt 0)) hy (v := Tr) fun h => by omega
  obtain ⟨f, hf, c⟩ := (redN_sat (as := inds 3) e _).mp (r_sound (S := FM Pairs fun _ n => n ≤ 1) (fun u h => h.elim (fm_mat hG u) fun ⟨_, l, h⟩ => fm_sred (fun as e v => pairs_low as (e ▸ l) v) u h) d σ m fun _ => none)
  refine pairs_Tr (Pairs.iff (hf (Nat.le_refl _) (fun s => s 0) (.inr ⟨_, rfl⟩) (fun s => s 1) (.inr ⟨_, rfl⟩) (fun s => s 2) (.inr ⟨_, rfl⟩)) fun s => ?_)
  exact (c (s 0) trivial (s 1) trivial (s 2) trivial).symm

end M3

#print axioms M3.Tri.Rq_iff
#print axioms M3.pairs_test
#print axioms M3.pairs_low
#print axioms M3.pairs_Tr
#print axioms M3.dom3_order
#print axioms M3.general_separate
#print axioms M3.expressions_separate
#print axioms M3.E_D_not_ternary
