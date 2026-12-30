import Research.M3.Frames
/-
CC-069, CC-073 · With ∗12·1 alone the two readings part at two arguments.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Without reducibility they part at one argument (`letters_separate`), with ∗12·1 and
∗12·11 for expressions at three (`expressions_separate`). Here is the case between:
strict comprehension with ∗12·1 for all expressions does not give the comprehension
of the order reading at two arguments (`one_separate`).

The model: numbers and codes of pairs. Every property is available, and those
relations of two that finitely many properties and finitely many *functions*
(x = f(y), y = f(x)) decide. The order of the numbers is not one of them; the
domain of a matrix with a coding of pairs beside it is.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

inductive Tw where
  | pt (n : Nat)
  | cd (a b : Tw)
namespace Tw
def Lt : Tw → Tw → Prop
  | pt m, pt n => m < n
  | _, _ => False
def l : Tw → Tw | cd a _ => a | pt n => pt n
def r : Tw → Tw | cd _ b => b | pt n => pt n
/-- x < y, and w codes the pair. -/
def Q3 (x y w : Tw) : Prop := Lt x y ∧ w = cd x y
end Tw
open Tw

/-- s and t have the same properties in L and the same functions in F. -/
def Like (L : List (Tw → Prop)) (F : List (Tw → Tw)) (s t : Bool → Tw) : Prop :=
  (∀ A ∈ L, ∀ i, (A (s i) ↔ A (t i))) ∧ ∀ f ∈ F, ∀ i j, (s i = f (s j) ↔ t i = f (t j))
/-- Pairs, and what finitely many properties and functions decide. -/
def Graphs : Frame Tw where
  P := Bool → Tw
  Co e := (∃ c, e = fun _ => c) ∨ ∃ i, e = fun s => s i
  Sm A := ∃ L F, ∀ s t, Like L F s t → (A s ↔ A t)
  const c := .inl ⟨c, rfl⟩
  neg _ := fun ⟨L, F, h⟩ => ⟨L, F, fun s t k => not_congr (h s t k)⟩
  disj _ _ := fun ⟨L, F, h⟩ ⟨L', F', h'⟩ => ⟨L ++ L', F ++ F', fun s t k => or_congr
    (h s t ⟨fun A m => k.1 A (List.mem_append_left _ m), fun f m => k.2 f (List.mem_append_left _ m)⟩)
    (h' s t ⟨fun A m => k.1 A (List.mem_append_right _ m), fun f m => k.2 f (List.mem_append_right _ m)⟩)⟩
  triv := ⟨[], [], fun _ _ _ => .rfl⟩

theorem graphs_prop (A : Tw → Prop) {e : (Bool → Tw) → Tw} (he : Graphs.Co e) : Graphs.Sm fun s => A (e s) := by
  rcases he with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact Graphs.all _
  · exact ⟨[A], [], fun s t k => k.1 A (.head _) i⟩
theorem graphs_eq (f : Tw → Tw) {e e' : (Bool → Tw) → Tw} (he : Graphs.Co e) (he' : Graphs.Co e') : Graphs.Sm fun s => e s = f (e' s) := by
  rcases he with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact graphs_prop (fun x => c = f x) he'
  rcases he' with ⟨c, rfl⟩ | ⟨j, rfl⟩
  · exact graphs_prop (fun x => x = f c) (.inr ⟨i, rfl⟩)
  · exact ⟨[], [f], fun s t k => k.2 f (.head _) i j⟩
theorem graphs_unary : ∀ as, lenA as = 1 → ∀ v, smooth Graphs as fun _ => v
  | .cons .ind .nil, _, v => fun _ he => graphs_prop (v : Tw → Prop) he
  | .cons (.pred _ _) _, _, _ => trivial

theorem Q3_iff (x y w : Tw) : Q3 x y w ↔ (x = l w ∧ y = r w) ∧ (Lt (l w) (r w) ∧ ∃ a b, w = cd a b) := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨⟨rfl, rfl⟩, h, _, _, rfl⟩
  · rintro ⟨⟨h1, h2⟩, h, a, b, rfl⟩; subst h1; subst h2; exact ⟨h, rfl⟩

/-- An infinite set on which the tests of L are constant, in increasing order. -/
theorem infinite_same : ∀ (L : List (Nat → Prop)), ∃ g : Nat → Nat, (∀ m n, m < n → g m < g n) ∧ ∀ A ∈ L, ∀ m n, (A (g m) ↔ A (g n)) := by
  intro L; induction L with
  | nil => exact ⟨id, fun _ _ => id, fun _ h => by cases h⟩
  | cons A L ih =>
    obtain ⟨g, inc, c⟩ := ih
    -- one of A, ∼A holds infinitely often along g
    obtain ⟨B, inf, hB⟩ : ∃ B : Nat → Prop, (∀ N, ∃ x ≥ N, B x) ∧ ∀ x y, B x → B y → (A (g x) ↔ A (g y)) := by
      by_cases k : ∀ N, ∃ x ≥ N, A (g x)
      · exact ⟨fun x => A (g x), k, fun _ _ a b => ⟨fun _ => b, fun _ => a⟩⟩
      · obtain ⟨N, k⟩ := Classical.not_forall.mp k
        exact ⟨fun x => ¬ A (g x), fun M => ⟨max M N, by omega, fun a => k ⟨_, by omega, a⟩⟩, fun _ _ a b => ⟨fun h => absurd h a, fun h => absurd h b⟩⟩
    let next : Nat → Nat := fun N => (inf N).choose
    have nx : ∀ N, N ≤ next N ∧ B (next N) := fun N => (inf N).choose_spec
    let h : Nat → Nat := fun n => Nat.rec (next 0) (fun _ m => next (m+1)) n
    have hs : ∀ n, h n < h (n+1) := fun n => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (nx _).1
    have hm : ∀ n, B (h n) := fun n => by cases n with | zero => exact (nx _).2 | succ n => exact (nx _).2
    have hi : ∀ m n, m < n → h m < h n := fun m n l => by
      induction n with
      | zero => omega
      | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | l; exact Nat.lt_trans (ih l) (hs n); subst l; exact hs _
    refine ⟨fun n => g (h n), fun m n l => inc _ _ (hi m n l), fun C m x y => ?_⟩
    cases m with
    | head => exact hB _ _ (hm x) (hm y)
    | tail _ m => exact c C m _ _
theorem below_all (l : List Nat) : ∃ N, ∀ x ∈ l, x < N := by
  induction l with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a l ih => obtain ⟨N, h⟩ := ih; exact ⟨max N (a+1), fun x m => by cases m with | head => omega | tail _ m => have := h x m; omega⟩
theorem misses_index (l : List Nat) : ∃ y ≤ l.length, y ∉ l := by
  have : ∀ (n : Nat) (l : List Nat), (∀ y < n, y ∈ l) → n ≤ l.length := by
    intro n; induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro l h
      have a := ih (l.erase n) fun y k => (List.mem_erase_of_ne (by omega)).mpr (h y (by omega))
      have b := List.length_erase_of_mem (h n (by omega))
      have c : 0 < l.length := List.length_pos_of_mem (h n (by omega))
      omega
  refine Classical.byContradiction fun k => ?_
  have := this (l.length + 1) l fun y h => Classical.byContradiction fun m => k ⟨y, by omega, m⟩
  omega

/-- The order of the numbers is not decided in this way. -/
theorem graphs_Lt : ¬ Graphs.Sm fun s => Lt (s true) (s false) := by
  rintro ⟨L, F, h⟩
  obtain ⟨g, inc, same⟩ := infinite_same ((L.map fun A n => A (pt n)) ++ F.map fun f n => pt n = f (pt n))
  have inj : ∀ {m n}, g m = g n → m = n := fun {m n} e => by
    rcases Nat.lt_trichotomy m n with l | l | l
    · have := inc _ _ l; omega
    · exact l
    · have := inc _ _ l; omega
  let num : Tw → Nat := fun | pt n => n | cd _ _ => 0
  have num' : ∀ {t n}, pt n = t → n = num t := fun {t n} e => by subst e; rfl
  -- y beyond the values of F at the first points
  obtain ⟨N, hN⟩ := below_all ((List.range (F.length+1)).flatMap fun m => F.map fun f => num (f (pt (g m))))
  have large : ∀ n, n ≤ g n := fun n => by induction n with | zero => exact Nat.zero_le _ | succ n ih => have := inc n (n+1) (Nat.lt_succ_self _); omega
  let y := g (max N (F.length+1))
  open Classical in
  let idx : Nat → Nat := fun v => if h : ∃ m, g m = v then h.choose else 0
  obtain ⟨m, lm, nm⟩ := misses_index (F.map fun f => idx (num (f (pt y))))
  simp only [List.length_map] at lm
  let x := g m
  have xy : x < y := inc _ _ (by omega)
  have no1 : ∀ f ∈ F, pt y ≠ f (pt x) := fun f hf e => by
    have := hN _ (List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨f, hf, rfl⟩⟩)
    have a : y = num (f (pt (g m))) := num' e
    have b : N ≤ y := Nat.le_trans (Nat.le_max_left _ _) (large _)
    omega
  have no2 : ∀ f ∈ F, pt x ≠ f (pt y) := fun f hf e => by
    refine nm (List.mem_map.mpr ⟨f, hf, ?_⟩)
    have a : g m = num (f (pt y)) := num' e
    have ex : ∃ k, g k = num (f (pt y)) := ⟨m, a⟩
    show (dite _ _ _ : Nat) = m
    rw [dite_eq_left ex]
    exact inj (ex.choose_spec.trans a.symm)
  have like : Like L F (fun b => if b then pt x else pt y) fun b => if b then pt y else pt x := by
    refine ⟨fun A hA i => ?_, fun f hf i j => ?_⟩
    · have := same _ (List.mem_append_left _ (List.mem_map.mpr ⟨A, hA, rfl⟩)) m (max N (F.length+1))
      cases i <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact this.symm
      · exact this
    · have := same _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)) m (max N (F.length+1))
      cases i <;> cases j <;> simp only [Bool.false_eq_true, ite_true, ite_false]
      · exact this.symm
      · exact ⟨fun e => absurd e (no1 f hf), fun e => absurd e (no2 f hf)⟩
      · exact ⟨fun e => absurd e (no2 f hf), fun e => absurd e (no1 f hf)⟩
      · exact this
  have : y < x := (h _ _ like).mp xy
  omega

/-- (∃w).R!(x̂, ŷ, w): of the predicative order, not a matrix. -/
abbrev dom2 (z : Nat) : RF := .ex .ind (.atom (app (app (app (free z) (bound 2)) (bound 1)) (bound 0)))
theorem dom2_order {z : Nat} (hz : G z = some (.pred (inds 3) 1)) : HComp G (compN (inds 2) 1 (dom2 z)) := by
  refine .mk (as := inds 2) ⟨⟨(predicativeA_wf _ (predicative_inds 2).1), by decide⟩, ⟨trivial, 1, .ap (.ap (.ap (.var hz) (.idx rfl)) (.idx rfl)) (.idx rfl)⟩, ?_⟩ (predicative_inds 2).1 ⟨trivial, trivial⟩
  show max (0 + 1) (max (max (max (look G z) _) _) _) ≤ 1
  simp [ordT, look, hz, rpush, order, pushN, inds]

/-- **CC-069, with ∗12·1 only.** Strict comprehension of every order and
    reducibility for all expressions of one argument do not give comprehension in
    the order reading at two. -/
theorem one_separate {z : Nat} (hG : WFC G) (hz : G z = some (.pred (inds 3) 1)) :
    ¬ RTrace G (Or' (MatComp G) (SRed G 1)) (compN (inds 2) 1 (dom2 z)) := fun d => by
  have hR : FM Graphs (fun _ n => n ≤ 1) (.pred (inds 3) 1) Q3 := fun _ e1 h1 e2 h2 e3 h3 => by
    refine Graphs.iff (Graphs.conj (Graphs.conj (graphs_eq l h1 h3) (graphs_eq r h2 h3)) (graphs_prop (fun w => Lt (l w) (r w) ∧ ∃ a b, w = cd a b) h3)) fun s => ?_
    exact (Q3_iff _ _ _).symm
  obtain ⟨σ, m, e⟩ := fm_assign (d := pt 0) (S := FM Graphs fun _ n => n ≤ 1) (fm_default Graphs _ (pt 0)) hz hR
  obtain ⟨f, hf, c⟩ := (compN_sat (as := inds 2) σ _).mp (r_sound (S := FM Graphs fun _ n => n ≤ 1) (fun u h => h.elim (fm_mat hG u) (fm_sred graphs_unary u)) d σ m fun _ => none)
  refine graphs_Lt (Graphs.iff (hf (Nat.le_refl _) (fun s => s true) (.inr ⟨_, rfl⟩) (fun s => s false) (.inr ⟨_, rfl⟩)) fun s => ?_)
  refine (c (s true) trivial (s false) trivial).symm.trans ?_
  have step : ∀ w, taccepts (tapp (tapp (tapp (σ z) (some ⟨.ind, s true⟩)) (some ⟨.ind, s false⟩)) (some ⟨.ind, w⟩)) ↔ Q3 (s true) (s false) w := fun w => by
    rw [e, show tapp (some ⟨erase (.pred (inds 3) 1), Q3⟩) (some ⟨.ind, s true⟩) = some ⟨eraseA (inds 2), Q3 (s true)⟩ from tapp_same (a := .ind) (b := eraseA (inds 2)) Q3 _,
      show tapp (some ⟨eraseA (inds 2), Q3 (s true)⟩) (some ⟨.ind, s false⟩) = some ⟨eraseA (inds 1), Q3 (s true) (s false)⟩ from tapp_same (a := .ind) (b := eraseA (inds 1)) (Q3 (s true)) _,
      show tapp (some ⟨eraseA (inds 1), Q3 (s true) (s false)⟩) (some ⟨.ind, w⟩) = some ⟨.prop, Q3 (s true) (s false) w⟩ from tapp_same (a := .ind) (b := .prop) (Q3 (s true) (s false)) w]
    exact .rfl
  show (∃ w : Tw, True ∧ taccepts _) ↔ _
  exact ⟨fun ⟨w, _, h⟩ => ((step w).mp h).1, fun h => ⟨_, trivial, (step _).mpr ⟨h, rfl⟩⟩⟩

/-- The same in the historical calculus, with ∗12·1 for expressions. -/
theorem B_readings_separate {z : Nat} (hG : WFC G) (hz : G z = some (.pred (inds 3) 1)) :
    HTrace G (Hist G .order .expressions [1]) (compN (inds 2) 1 (dom2 z)) ∧ ¬ HTrace G (Hist G .strict .expressions [1]) (compN (inds 2) 1 (dom2 z)) := by
  refine ⟨.ax (.inl (dom2_order hz)), fun d => one_separate hG hz (d.toR ?_)⟩
  rintro u (h | ⟨k, m, h⟩)
  · exact .ax (.inl (hmat_mat h))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m; exact .ax (.inr (ered_general h))

end M3

#print axioms M3.graphs_prop
#print axioms M3.graphs_eq
#print axioms M3.graphs_unary
#print axioms M3.Q3_iff
#print axioms M3.infinite_same
#print axioms M3.below_all
#print axioms M3.misses_index
#print axioms M3.graphs_Lt
#print axioms M3.dom2_order
#print axioms M3.one_separate
#print axioms M3.B_readings_separate
