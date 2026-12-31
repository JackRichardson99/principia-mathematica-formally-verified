import Research.M3.Ternary
import Research.M3.TwoArguments
import Research.M3.HistoricalStar13
/-
CC-073, CC-074, CC-075, CC-076 · The theories A0, A, B, C, D of the historical
calculus, for each reading, and what is known between them.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

  A0 no axiom · A comprehension · B with ∗12·1 · C with ∗12·11 · D with both.

`hist_upto`        both forms of reducibility, and both readings, are contained in
                   comprehension with reducibility at the same arities in M3. So
                   the arity theorem of CC-054 passes over unchanged
                   (`arity_survives`); it did not depend on apparent variables.
`higher_types_survive`  so does CC-053, for functions of functions of any type.
`expression_chain` A0 < A < B < C = D, and D has no ternary reducibility.
`letter_chain`     A0 < A < B, C; B and C incomparable; D above both.
`tilt_independent` comprehension at j arguments does not follow from ∗12·1 for
                   expressions at other arities: it is not redundant there.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Transfer from M3 -/

/-- Reducibility for expressions follows, in M3, from that for function letters of
    the same arity and comprehension at all orders. -/
theorem sred_upto (hG : WFC G) (rich : Rich G) {k i : Nat} (l : i ≤ k) {u : RF} (h : SRed G i u) : RTrace G (UpTo G k) u := by
  cases h with
  | @mk as p e w t =>
    let n := max (maxOrder as + 1) (ordF G (pushN as rnil) p)
    have wn : WF (.pred as n) := ⟨w, by show _ < max _ _; omega⟩
    obtain ⟨f, f1, hf⟩ := rich _ wn (top p)
    obtain ⟨g, g1, hg⟩ := rich (.pred as (maxOrder as + 1)) ⟨w, Nat.lt_succ_self _⟩ (f+1)
    exact reduceN hG t hf hg f1 g1 (supA_of rich w) (.ax (.inl (.mk ⟨wn, t, Nat.le_max_right _ _⟩))) (.ax (.inr ⟨i, l, .mk e hf⟩))
theorem hist_upto (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {u : RF} (d : HTrace G (Hist G c r ks) u) : RTrace G (UpTo G k) u := by
  refine d.toR ?_
  rintro w (h | ⟨i, m, h⟩)
  · cases c with
    | off => exact h.elim
    | strict => exact .ax (.inl (hcomp_sub (hmat_order h)))
    | order => exact .ax (.inl (hcomp_sub h))
  · cases r with
    | letters => exact .ax (.inr ⟨i, l i m, hred_sub h⟩)
    | expressions => exact sred_upto hG rich (l i m) (ered_general h)

/-- **CC-074.** Reducibility at arities up to k, for letters or expressions and with
    either reading of comprehension, does not give it at k+1 individuals. -/
theorem arity_survives (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {y n : Nat}
    (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) : ¬ HTrace G (Hist G c r ks) (redN (inds (k+1)) y) := fun d =>
  arity_strict k hG hy hn (hist_upto hG rich l d)
/-- **CC-075.** Without reducibility, functions with arguments of any types that
    reach individuals (functions of functions, …) are not reduced. -/
theorem higher_types_survive {c : CompMode} {r : RedMode} {as : Args} {y n : Nat} (hy : G y = some (.pred as n)) (hr : ReachA as) (hn : maxOrder as + 1 < n) :
    ¬ HTrace G (Hist G c r []) (redN as y) := fun d =>
  A_not_redN hy hr hn <| d.toR fun w h => by
    rcases h with h | ⟨_, m, _⟩
    · cases c with
      | off => exact h.elim
      | strict => exact .ax (hcomp_sub (hmat_order h))
      | order => exact .ax (hcomp_sub h)
    · cases m
/-- An instance that is well formed: a function of order 3 of predicative functions
    of individuals. PM p. 172 has these as "second-order functions" of φ!ẑ. -/
theorem functions_of_functions {c : CompMode} {r : RedMode} {y : Nat} (hy : G y = some (one (one .ind 1) 3)) :
    PBound (redN (.cons (one .ind 1) .nil) y) ∧ ¬ HTrace G (Hist G c r []) (redN (.cons (one .ind 1) .nil) y) :=
  ⟨hred_pbound (G := G) (k := 1) (.mk rfl ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩ hy), higher_types_survive hy (.inl (.inl trivial)) (by decide)⟩

/-! ## 2. Comprehension is not redundant at other arities -/

/-- f holds of b, b, …, b. -/
def diag (b : Bool) : (as : Args) → Dom Bool (eraseA as) → Prop
  | .nil, p => p
  | .cons .ind r, f => diag b r ((f : Bool → Dom Bool (eraseA r)) b)
  | .cons (.pred _ _) _, _ => False
/-- Relations of j individuals are only those that hold of `true` … `true` if of
    `false` … `false`; nothing else is restricted. -/
def Tilt (j : Nat) : RPart Bool
  | .ind, _ => True
  | .pred as _, v => lenA as = j → diag false as v → diag true as v
theorem diag_default (b b' : Bool) : ∀ as, diag b as (dom_default true (eraseA as)) → diag b' as (dom_default true (eraseA as))
  | .nil, h => h
  | .cons .ind r, h => diag_default b b' r h
  | .cons (.pred _ _) _, h => h
theorem tilt_default (j : Nat) (a : RTy) : Tilt j a (dom_default true (erase a)) := by
  cases a with | ind => trivial | pred as n => exact fun _ => diag_default _ _ as
theorem diag_neg {j : Nat} {σ : Nat → TV Bool} (b : Bool) : ∀ {as : Args} {t : T} {v f : Dom Bool (eraseA as)} {ρ : Nat → TV Bool}, AllInd as → Ev σ t (lenA as) as v ρ →
    agr (Tilt j) as (sat (Tilt j) σ (.neg (.atom (sp (lenA as) t)))) f ρ → (diag b as f ↔ ¬ diag b as v)
  | .nil, t, v, f, ρ, _, e, h => by
    have h : ¬ taccepts (tev σ t ρ) ↔ f := h
    rw [e ρ fun _ => rfl] at h; exact h.symm
  | .cons .ind r, t, v, f, ρ, i, e, h => diag_neg b (as := r) i (ev_step e b) (h b trivial)
def onlyTrue : (m : Nat) → Bool → Dom Bool (eraseA (inds m))
  | 0, b => b = true
  | m+1, b => fun x : Bool => onlyTrue m (b && x)
theorem diag_only (b : Bool) : ∀ m c, diag b (inds m) (onlyTrue m c) ↔ (m = 0 ∧ c = true ∨ m ≠ 0 ∧ (c && b) = true)
  | 0, c => by simp [diag, onlyTrue, inds]
  | m+1, c => by
    refine (diag_only b m (c && b)).trans ?_
    cases m <;> cases b <;> cases c <;> simp

/-- **CC-076.** Strict comprehension at j ≥ 1 individuals does not follow from
    reducibility for expressions at any other arities. -/
theorem tilt_independent {j z : Nat} {ks : List Nat} (hj : 1 ≤ j) (nj : j ∉ ks) (hz : G z = some (.pred (inds j) 1)) :
    HMat G (compN (inds j) 1 (.neg (.atom (sp j (free z))))) ∧ ¬ HTrace G (Hist G .off .expressions ks) (compN (inds j) 1 (.neg (.atom (sp j (free z))))) := by
  obtain ⟨pj, mo, ai, le⟩ := predicative_inds j
  constructor
  · have h : HMat G (compN (inds j) (maxOrder (inds j) + 1) (.neg (.atom (sp (lenA (inds j)) (free z))))) := by
      refine .mk ⟨⟨predicativeA_wf _ pj, Nat.lt_succ_self _⟩, ⟨_, sp_has _ (.var hz)⟩, sp_ord _ (B := rnil) (Nat.le_succ _) ?_⟩ pj trivial
      show look G z ≤ _
      simp only [look, hz]; exact Nat.le_add_left _ _
    rwa [mo, le] at h
  intro d
  obtain ⟨σ, m, e⟩ := fm_assign (d := true) (S := Tilt j) (tilt_default j) hz (v := onlyTrue j true) fun _ h => by
    have := (diag_only false j true).mp h
    simp only [Bool.and_false, Bool.false_eq_true, and_false, or_false] at this; omega
  have h := r_sound (S := Tilt j) (fun u h => ?_) (d.toR fun _ => .ax) σ m fun _ => none
  · obtain ⟨f, hf, c⟩ := (compN_sat σ _).mp h
    have ev : Ev σ (free z) (lenA (inds j)) (inds j) (onlyTrue j true) fun _ => none := fun _ _ => e
    have c' : agr (Tilt j) (inds j) (sat (Tilt j) σ (.neg (.atom (sp (lenA (inds j)) (free z))))) f fun _ => none := by rw [le]; exact c
    have t := diag_neg true ai ev c'
    have u := diag_neg false ai ev c'
    rw [diag_only] at t u
    have a : diag false (inds j) f := u.mpr (by simp; omega)
    exact t.mp (hf le a) (.inr ⟨by omega, rfl⟩)
  · rcases h with h | ⟨k, mk, h⟩
    · exact h.elim
    · cases h with
      | mk l _ _ _ =>
        intro σ m ρ
        exact (compN_sat σ ρ).mpr ⟨_, fun q => absurd (q ▸ l ▸ mk) nj, agr_cur _ _ _⟩

/-! ## 3. The chains -/

/-- **CC-073, expressions.** Both readings of comprehension, any well-formed rich
    context with names of the types mentioned. -/
theorem expression_chain (hG : WFC G) (rich : Rich G) {x y f g h : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y)
    (hf : G f = some (one .ind 2)) (hg : G g = some (two .ind .ind 2)) (hh : G h = some (.pred (inds 3) 2)) (c : CompMode) :
    -- A0 < A, for either reading
    (¬ HTrace G (Hist G .off .expressions []) (symF .ind x y) ∧ HTrace G (Hist G .strict .expressions []) (symF .ind x y)) ∧
    -- A < B
    (¬ HTrace G (Hist G c .expressions []) (redN (inds 1) f) ∧ HTrace G (Hist G c .expressions [1]) (redN (inds 1) f)) ∧
    -- B < C
    (¬ HTrace G (Hist G c .expressions [1]) (redN (inds 2) g) ∧ HTrace G (Hist G c .expressions [2]) (redN (inds 2) g)) ∧
    -- C = D
    (∀ u, HTrace G (Hist G .strict .expressions [2]) u ↔ HTrace G (Hist G .strict .expressions [1, 2]) u) ∧
    -- D is not reducibility at every arity
    ¬ HTrace G (Hist G c .expressions [1, 2]) (redN (inds 3) h) :=
  have p := fun j => (predicative_inds j).1
  ⟨⟨fun d => letters_not_symm hx hy ne (ks := []) (d.mono fun _ a => a.elim False.elim fun ⟨_, m, _⟩ => by cases m), strict_symm hG rich (a := .ind) trivial hx hy⟩,
   ⟨arity_survives (k := 0) hG rich (by simp) hf (Nat.le_refl _), .ax (.inr ⟨1, by simp, letters_expressions (.mk (as := inds 1) rfl (p 1) hf)⟩)⟩,
   ⟨arity_survives (k := 1) hG rich (by simp) hg (Nat.le_refl _), .ax (.inr ⟨2, by simp, letters_expressions (.mk (as := inds 2) rfl (p 2) hg)⟩)⟩,
   fun _ => E_C_eq_D hG rich,
   arity_survives (k := 2) hG rich (by simp) hh (Nat.le_refl _)⟩
/-- C = D in the order reading too. -/
theorem order_C_eq_D (hG : WFC G) (rich : Rich G) {u : RF} : HTrace G (Hist G .order .expressions [2]) u ↔ HTrace G (Hist G .order .expressions [1, 2]) u := by
  refine ⟨HTrace.mono fun _ h => .ax (hist_mono (by simp) h), HTrace.mono ?_⟩
  rintro w (h | ⟨k, m, h⟩)
  · exact .ax (.inl h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e | e <;> subst e
    · exact (descend hG rich h).mono fun _ h => .ax (hist_strict_order h)
    · exact .ax (.inr ⟨2, .head _, h⟩)

/-- **CC-073, function letters.** B and C are incomparable, and D is above both. -/
theorem letter_chain (hG : WFC G) (rich : Rich G) {f g h : Nat} (hf : G f = some (one .ind 2)) (hg : G g = some (two .ind .ind 2)) (hh : G h = some (.pred (inds 3) 2)) (c : CompMode) :
    (¬ HTrace G (Hist G c .letters [2]) (redN (inds 1) f) ∧ HTrace G (Hist G c .letters [1]) (redN (inds 1) f)) ∧
    (¬ HTrace G (Hist G c .letters [1]) (redN (inds 2) g) ∧ HTrace G (Hist G c .letters [2]) (redN (inds 2) g)) ∧
    ¬ HTrace G (Hist G c .letters [1, 2]) (redN (inds 3) h) :=
  have p := fun j => (predicative_inds j).1
  ⟨⟨fun d => HC_not_unary hG hf (Nat.le_refl _) (d.mono fun w a => by
      rcases a with a | ⟨k, m, a⟩
      · cases c with
        | off => exact a.elim
        | strict => exact .ax (.inl (hmat_order a))
        | order => exact .ax (.inl a)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m; exact .ax (.inr (.inr ⟨rfl, a⟩))),
     .ax (.inr ⟨1, by simp, .mk (as := inds 1) rfl (p 1) hf⟩)⟩,
   ⟨arity_survives (k := 1) hG rich (by simp) hg (Nat.le_refl _), .ax (.inr ⟨2, by simp, .mk (as := inds 2) rfl (p 2) hg⟩)⟩,
   arity_survives (k := 2) hG rich (by simp) hh (Nat.le_refl _)⟩
/-- Without comprehension, C and D differ for expressions as well: ∗12·11 then does
    not even give the negation of a property of individuals. -/
theorem C_ne_D_without_comprehension {z : Nat} (hz : G z = some (one .ind 1)) :
    ¬ HTrace G (Hist G .off .expressions [2]) (compN (inds 1) 1 (.neg (.atom (sp 1 (free z))))) ∧
    HTrace G (Hist G .off .expressions [1, 2]) (compN (inds 1) 1 (.neg (.atom (sp 1 (free z))))) :=
  ⟨(tilt_independent (j := 1) (Nat.le_refl _) (by simp) hz).2, .ax (.inr ⟨1, by simp, .mk (as := inds 1) rfl (predicative_inds 1).1 ⟨1, .ap (.var hz) (.idx rfl)⟩ trivial⟩)⟩

end M3

#print axioms M3.sred_upto
#print axioms M3.hist_upto
#print axioms M3.arity_survives
#print axioms M3.higher_types_survive
#print axioms M3.functions_of_functions
#print axioms M3.diag_default
#print axioms M3.tilt_default
#print axioms M3.diag_neg
#print axioms M3.diag_only
#print axioms M3.tilt_independent
#print axioms M3.expression_chain
#print axioms M3.order_C_eq_D
#print axioms M3.letter_chain
#print axioms M3.C_ne_D_without_comprehension
