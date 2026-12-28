import Research.M3.MatrixPredicativity
/-
CC-048, CC-049, CC-050 · Only predicative functions as apparent variables.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM p. 173: a function whose order is not assigned "will not be used as an
apparent variable; the only functions which will be so used will be predicative
functions, because, as we have just seen, this restriction involves no loss of
generality."

`HTrace` is `RTrace` with that restriction on every formula. Functions of any
order remain available as names (PM's real variables). Comprehension is then
expressible with predicative witnesses only (`HComp`). Reducibility for a name of
any order is expressible, since its witness is predicative.

`HTrace.toR`           : the fragment is part of M3.
`low_order_free`       : up to order 2 every matrix is in the fragment.
`restricted_independent` : in the fragment reducibility at j individuals does not
    follow from reducibility at *all other* arities, higher ones included.
`unrestricted_proves_more` : M3 proves it. So M3 with ∗12·11 is not conservative
    over its historical fragment, and C = D fails in the fragment when ∗12·11 is
    taken at function variables.
`schematic_descends`   : with ∗12·11 taken at every matrix, C = D is restored.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. The fragment -/

/-- Every apparent variable is an individual or a predicative function, its
    arguments likewise. -/
def PBound : RF → Prop
  | .atom _ => True
  | .neg p => PBound p
  | .disj p r => PBound p ∧ PBound r
  | .bind _ a p => Predicative a ∧ PBound p

inductive HTrace (G : RCtx) (Ax : RF → Prop) : RF → Prop
  | taut {p} : Ok G p → PBound p → HTrace G Ax (.imp (.disj p p) p)
  | add {p q} : Ok G p → Ok G q → PBound p → PBound q → HTrace G Ax (.imp q (.disj p q))
  | perm {p q} : Ok G p → Ok G q → PBound p → PBound q → HTrace G Ax (.imp (.disj p q) (.disj q p))
  | assoc {p q r} : Ok G p → Ok G q → Ok G r → PBound p → PBound q → PBound r → HTrace G Ax (.imp (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum {p q r} : Ok G p → Ok G q → Ok G r → PBound p → PBound q → PBound r → HTrace G Ax (.imp (.imp q r) (.imp (.disj p q) (.disj p r)))
  | mp {p q} : HTrace G Ax p → HTrace G Ax (.imp p q) → HTrace G Ax q
  | inst {y a u} : G y = some a → RTyped G (rpush a rnil) u → Predicative a → PBound u → HTrace G Ax (.imp (.all a u) (rat y u))
  | exI {y a u} : G y = some a → RTyped G (rpush a rnil) u → Predicative a → PBound u → HTrace G Ax (.imp (rat y u) (.ex a u))
  | dist {a p u} : WF a → Ok G p → RTyped G (rpush a rnil) u → Predicative a → PBound p → PBound u →
      HTrace G Ax (.imp (.all a (.disj (rshift p) u)) (.disj p (.all a u)))
  | exDef {a u} : WF a → RTyped G (rpush a rnil) u → Predicative a → PBound u → HTrace G Ax (.imp (.ex a u) (.neg (.all a (.neg u))))
  | gen {y a u} : G y = some a → Predicative a → HTrace G Ax u → HTrace G Ax (rgen y a u)
  | ax {u} : Ax u → HTrace G Ax u

theorem pbound_apply {p : RF} : ∀ {s : Action}, PBound p → PBound (rapply s p) := by
  induction p with
  | atom => exact fun h => h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
/-- Every formula of a derivation is in the fragment, if the axioms are. -/
theorem htrace_pbound (hA : ∀ u, Ax u → PBound u) {u : RF} (d : HTrace G Ax u) : PBound u := by
  induction d with
  | taut _ h => exact ⟨⟨h, h⟩, h⟩
  | add _ _ h k => exact ⟨k, h, k⟩
  | perm _ _ h k => exact ⟨⟨h, k⟩, k, h⟩
  | assoc _ _ _ h k l => exact ⟨⟨h, k, l⟩, k, h, l⟩
  | sum _ _ _ h k l => exact ⟨⟨k, l⟩, ⟨h, k⟩, h, l⟩
  | mp _ _ _ jh => exact jh.2
  | inst _ _ a h => exact ⟨⟨a, h⟩, pbound_apply h⟩
  | exI _ _ a h => exact ⟨pbound_apply h, a, h⟩
  | dist _ _ _ a h k => exact ⟨⟨a, pbound_apply h, k⟩, h, a, k⟩
  | exDef _ _ a h => exact ⟨⟨a, h⟩, a, h⟩
  | gen _ a _ ih => exact ⟨a, pbound_apply ih⟩
  | ax h => exact hA _ h

/-- **CC-049, embedding.** -/
theorem HTrace.toR {Bx : RF → Prop} (h : ∀ u, Ax u → RTrace G Bx u) {u : RF} (d : HTrace G Ax u) : RTrace G Bx u := by
  induction d with
  | taut a => exact .taut a
  | add a b => exact .add a b
  | perm a b => exact .perm a b
  | assoc a b c => exact .assoc a b c
  | sum a b c => exact .sum a b c
  | mp _ _ ih jh => exact .mp ih jh
  | inst a b => exact .inst a b
  | exI a b => exact .exI a b
  | dist a b c => exact .dist a b c
  | exDef a b => exact .exDef a b
  | gen a _ _ ih => exact .gen a ih
  | ax k => exact h _ k

/-- Comprehension as far as the fragment can express it. -/
inductive HComp (G : RCtx) : RF → Prop
  | mk {as p} : AdmissibleN G as (maxOrder as + 1) p → PredicativeA as → PBound p → HComp G (compN as (maxOrder as + 1) p)
/-- Reducibility at arity k, for names of any order whose arguments are
    predicative. -/
inductive HRed (G : RCtx) (k : Nat) : RF → Prop
  | mk {as y n} : lenA as = k → PredicativeA as → G y = some (.pred as n) → HRed G k (redN as y)
theorem hcomp_sub {u : RF} (h : HComp G u) : CompN G u := by cases h with | mk h => exact .mk h
theorem hred_sub {k : Nat} {u : RF} (h : HRed G k u) : RedK G k u := by cases h with | mk e _ h => exact .mk e h

theorem pbound_allN : ∀ {as : Args} {p : RF}, PredicativeA as → PBound p → PBound (allN as p)
  | .nil, _, _, h => h
  | .cons _ _, _, a, h => ⟨a.1, pbound_allN a.2 h⟩
theorem hcomp_pbound {u : RF} (h : HComp G u) : PBound u := by
  cases h with
  | mk _ a p => exact ⟨⟨a, rfl⟩, pbound_allN a ⟨⟨pbound_apply p, trivial⟩, trivial, pbound_apply p⟩⟩
theorem hred_pbound {k : Nat} {u : RF} (h : HRed G k u) : PBound u := by
  cases h with | mk _ a _ => exact ⟨⟨a, rfl⟩, pbound_allN a ⟨⟨trivial, trivial⟩, trivial, trivial⟩⟩

/-! ## 2. Where the restriction begins to bite -/

theorem allInd_predicative : ∀ {as : Args}, AllInd as → PredicativeA as ∧ maxOrder as = 0
  | .nil, _ => ⟨trivial, rfl⟩
  | .cons .ind r, h => ⟨⟨trivial, (allInd_predicative (as := r) h).1⟩, by show max 0 (maxOrder r) = 0; rw [(allInd_predicative (as := r) h).2]; rfl⟩
theorem low_predicative {a : RTy} (w : WF a) (h : order a ≤ 1) : Predicative a := by
  cases a with
  | ind => trivial
  | pred as n =>
    have l : maxOrder as < n := w.2
    have h : n ≤ 1 := h
    have := allInd_predicative (all_ind w.1 (by omega))
    exact ⟨this.1, by rw [this.2]; omega⟩
/-- A matrix or expression of order at most 2 binds predicative variables only.
    The first type excluded by the restriction is that of functions of individuals
    of order 2, bound in expressions of order 3 or more. -/
theorem low_order_free {p : RF} : ∀ {B : RCtx}, RTyped G B p → ordF G B p ≤ 2 → PBound p := by
  induction p with
  | atom => exact fun _ _ => trivial
  | neg _ ih => exact fun h o => ih h o
  | disj _ _ ih jh => exact fun h o => ⟨ih h.1 (Nat.le_trans (Nat.le_max_left _ _) o), jh h.2 (Nat.le_trans (Nat.le_max_right _ _) o)⟩
  | bind q a p ih => exact fun h o => ⟨low_predicative h.1 (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) o)), ih h.2 (Nat.le_trans (Nat.le_max_right _ _) o)⟩
theorem first_exclusion : WF (one .ind 2) ∧ ¬ Predicative (one .ind 2) ∧ order (one .ind 2) + 1 = 3 :=
  ⟨⟨⟨trivial, trivial⟩, by decide⟩, fun h => by have : 2 = 1 := h.2; omega, rfl⟩

/-! ## 3. The separations that survive -/

/-- The four historical theories, arities as in PM. -/
abbrev HTh (G : RCtx) (unary binary : Bool) : RF → Prop := fun u => HComp G u ∨ (unary = true ∧ HRed G 1 u) ∨ (binary = true ∧ HRed G 2 u)

theorem predicative_inds : ∀ m, PredicativeA (inds m) ∧ maxOrder (inds m) = 0 ∧ AllInd (inds m) ∧ lenA (inds m) = m
  | 0 => ⟨trivial, rfl, trivial, rfl⟩
  | m+1 => by
    obtain ⟨a, b, c, d⟩ := predicative_inds m
    exact ⟨⟨trivial, a⟩, by show max 0 (maxOrder (inds m)) = 0; rw [b]; rfl, c, by show lenA (inds m) + 1 = _; rw [d]⟩

/-- A does not give ∗12·1. -/
theorem HA_not_unary {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) : ¬ HTrace G (HTh G false false) (redN (inds 1) y) := fun d =>
  A_not_redN (as := inds 1) hy (.inl trivial) (by show max 0 0 + 1 < n; omega) <| d.toR fun u h => by
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact .ax (hcomp_sub h) | cases h
/-- ∗12·1 does not give ∗12·11. -/
theorem HB_not_binary {y n : Nat} (hG : WFC G) (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) : ¬ HTrace G (HTh G true false) (redN (inds 2) y) := fun d =>
  arity_strict 1 hG hy hn <| d.toR fun u h => by
    rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact .ax (.inl (hcomp_sub h))
    · exact .ax (.inr ⟨1, Nat.le_refl _, hred_sub h⟩)
    · cases h
/-- ∗12·1 and ∗12·11 do not give reducibility at three individuals. -/
theorem HD_not_ternary {y n : Nat} (hG : WFC G) (hy : G y = some (.pred (inds 3) n)) (hn : 2 ≤ n) : ¬ HTrace G (HTh G true true) (redN (inds 3) y) := fun d =>
  arity_strict 2 hG hy hn <| d.toR fun u h => by
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact .ax (.inl (hcomp_sub h))
    · exact .ax (.inr ⟨1, by decide, hred_sub h⟩)
    · exact .ax (.inr ⟨2, by decide, hred_sub h⟩)

/-! ## 4. The one that does not: C = D -/

/-- Functions of j individuals above order 1 arbitrary; other functions of
    individuals supported; functions with other arguments arbitrary. -/
def Lone (j : Nat) : RPart Nat
  | .ind, _ => True
  | .pred as n, v => AllInd as → (n ≤ 1 ∨ lenA as ≠ j) → Supp Pm.Ok (eraseA as) v
theorem lone_default (j : Nat) (a : RTy) : Lone j a (dom_default 0 (erase a)) := by
  cases a with | ind => trivial | pred as n => exact fun _ _ => ⟨[0], supp_default ok_grp 0 _⟩
/-- One finite list of individuals serves all names of order ≤ 1. -/
theorem lone_cover {j : Nat} (hG : WFC G) {σ : Nat → TV Nat} (m : RMod (Lone j) G σ) : ∀ N, ∃ A : List Nat, ∀ i : Pm Nat, i.Ok → (∀ x ∈ A, i.f x = x) → Fixed i G σ N 1
  | 0 => ⟨[], fun _ _ _ y h => absurd h (Nat.not_lt_zero y)⟩
  | N+1 => by
    obtain ⟨A, k⟩ := lone_cover hG m N
    have new : ∃ M : List Nat, ∀ i : Pm Nat, i.Ok → (∀ x ∈ M, i.f x = x) → ∀ a, G N = some a → order a ≤ 1 →
        ∃ v, σ N = some ⟨erase a, v⟩ ∧ mv (erase a) i v = v := by
      cases e : G N with
      | none => exact ⟨[], fun _ _ _ a h => by cases h⟩
      | some a =>
        obtain ⟨v, s, hv⟩ := m N a e
        cases a with
        | ind => exact ⟨[v], fun i _ f b h _ => by cases h; exact ⟨v, hv, f v (.head _)⟩⟩
        | pred bs n =>
          by_cases o : n ≤ 1
          · have w := hG N _ e
            obtain ⟨M, s⟩ := s (all_ind w.1 (Nat.lt_of_lt_of_le w.2 o)) (.inl o)
            exact ⟨M, fun i hi f b h _ => by cases h; exact ⟨v, hv, s i hi f⟩⟩
          · exact ⟨[], fun _ _ _ b h k => by cases h; exact absurd k o⟩
    obtain ⟨M, new⟩ := new
    refine ⟨A ++ M, fun i hi f y hy a e o => ?_⟩
    by_cases c : y = N
    · subst c; exact new i hi (fun x hx => f x (List.mem_append_right _ hx)) a e o
    · exact k i hi (fun x hx => f x (List.mem_append_left _ hx)) y (by omega) a e o
theorem lone_comp (j : Nat) (hG : WFC G) : ∀ u, HComp G u → Holds (Lone j) G u := by
  intro u h σ m ρ
  cases h with | @mk as p h _ _ => ?_
  refine (compN_sat σ ρ).mpr ⟨_, fun i _ => ?_, agr_cur _ _ _⟩
  -- the parameters have order 1, so they are supported
  have o := Nat.le_trans h.ord (Nat.le_of_eq (by rw [(allInd_predicative i).2]))
  obtain ⟨A, c⟩ := lone_cover hG m (top p)
  refine ⟨A, fun i hi f => mv_cur hi _ (B := rnil) (fun r => ?_) (fun _ _ e => by cases e)⟩
  refine mv_form hi (c i hi f) (fun a l v _ => ?_) _ r h.ty (Nat.le_refl _) o
  cases a with
  | ind => exact ⟨trivial, trivial⟩
  | pred as n =>
    have : n = 0 := by have : n < 1 := l; omega
    subst this
    have sc : ∀ i : Pm Nat, i.Ok → Lone j (.pred as 0) v → Lone j (.pred as 0) (mv (eraseA as) i v) := fun i hi s a b => supp_mv ok_grp hi (s a b)
    exact ⟨sc i hi ‹_›, sc _ hi.symm ‹_›⟩
theorem lone_red {i j : Nat} (ne : i ≠ j) : ∀ u, RedK G i u → Holds (Lone j) G u := by
  rintro _ ⟨e1, hy⟩ σ m ρ
  obtain ⟨φ, s, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, fun a _ => s a (.inr (e1 ▸ ne)), coF_refl _ _⟩

/-- **CC-050.** With predicative apparent variables only, reducibility at j ≥ 1
    individuals does not follow from comprehension with reducibility at every
    other arity. The logic may even be the unrestricted one. -/
theorem restricted_independent {j y n : Nat} (hj : 1 ≤ j) (hG : WFC G) (hy : G y = some (.pred (inds j) n)) (hn : 2 ≤ n) :
    ¬ RTrace G (fun u => HComp G u ∨ ∃ i, i ≠ j ∧ HRed G i u) (redN (inds j) y) := fun d => by
  obtain ⟨φ, k⟩ := wild 0 (inds j) (by cases j with | zero => omega | succ j => exact .inl trivial)
  have p := predicative_inds j
  obtain ⟨σ, m, e⟩ := sym_assign (S := Lone j) (fun a _ _ => lone_default j a) hy (v := φ) fun _ h => by
    rcases h with h | h; omega; exact absurd p.2.2.2 h
  obtain ⟨f, hf, c⟩ := (redN_sat e _).mp (r_sound (S := Lone j) (fun u h => h.elim (lone_comp j hG u) fun ⟨_, ne, h⟩ => lone_red ne u (hred_sub h)) d σ m fun _ => none)
  have := coF_rel (S := Lone j) (fun _ => trivial) _ _ _ c
  subst this
  exact k φ (hf p.2.2.1 (.inl (by rw [p.2.1]; exact Nat.le_refl _))) (coF_refl _ _)

/-- In the fragment ∗12·11 does not give ∗12·1: B and C are incomparable, and D
    is stronger than either. -/
theorem HC_not_unary {y n : Nat} (hG : WFC G) (hy : G y = some (one .ind n)) (hn : 2 ≤ n) : ¬ HTrace G (HTh G false true) (redN (inds 1) y) := fun d =>
  restricted_independent (j := 1) (Nat.le_refl _) hG hy hn <| d.toR fun u h => by
    rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact .ax (.inl h)
    · cases h
    · exact .ax (.inr ⟨2, by decide, h⟩)

/-- **CC-049.** The unrestricted calculus proves a formula of the fragment that
    the fragment does not prove from the same two principles. -/
theorem unrestricted_proves_more {y n : Nat} (hG : WFC G) (sup : ∀ a, WF a → Sup G a) (hy : G y = some (one .ind n)) (hn : 2 ≤ n) :
    PBound (redN (inds 1) y) ∧ RTrace G (Or' (CompN G) (RedK G 2)) (redN (inds 1) y) ∧ ¬ HTrace G (Or' (HComp G) (HRed G 2)) (redN (inds 1) y) :=
  ⟨hred_pbound (G := G) (k := 1) (.mk rfl (predicative_inds 1).1 hy), lower (a := .ind) (r := .nil) hG hy sup, fun d =>
    restricted_independent (j := 1) (Nat.le_refl _) hG hy hn <| d.toR fun _ h => .ax (h.imp id fun h => ⟨2, by decide, h⟩)⟩

/-! ## 5. ∗12·11 at every matrix -/

/-- Reducibility at arity k stated for expressions, of whatever order, in place
    of function variables. -/
inductive SRed (G : RCtx) (k : Nat) : RF → Prop
  | mk {as p} : lenA as = k → WFA as → RTyped G (pushN as rnil) p → SRed G k (compN as (maxOrder as + 1) p)

/-- Comprehension with a predicative witness. -/
inductive PComp (G : RCtx) : RF → Prop
  | mk {as p} : AdmissibleN G as (maxOrder as + 1) p → PComp G (compN as (maxOrder as + 1) p)

theorem undN_typed : ∀ (as : Args) {s : Action} {B D : RCtx} {p : RF}, RMaps s G B D → RTyped G (pushN as B) p → RTyped G (pushN as D) (rapply (undN (lenA as) s) p)
  | .nil, _, _, _, _, h, k => rtyped_apply h k
  | .cons b r, _, _, _, _, h, k => undN_typed r (rmaps_under h b) k

/-- **C = D restored.** In this form reducibility at k+1 gives it at k with
    predicative comprehension; the idle argument needs no function of a higher
    order. The names used are of the types of `as`, or predicative over them. -/
theorem schematic_descends {a : RTy} {r : Args} {p : RF} (hG : WFC G) (sup : ∀ b, WF b → Sup G b) (w : WFA (.cons a r)) (tp : RTyped G (pushN (.cons a r) rnil) p) :
    RTrace G (Or' (PComp G) (SRed G (lenA (.cons a r) + 1))) (compN (.cons a r) (maxOrder (.cons a r) + 1) p) := by
  let as : Args := .cons a r
  let Ax := Or' (PComp G) (SRed G (lenA as + 1))
  have mo : maxOrder (.cons a as) = maxOrder as := Nat.max_eq_right (Nat.le_max_left _ _)
  have wf : WF (.pred (.cons a as) (maxOrder as + 1)) := ⟨⟨w.1, w⟩, by show maxOrder (.cons a as) < _; omega⟩
  have wg : WF (.pred as (maxOrder as + 1)) := ⟨w, Nat.lt_succ_self _⟩
  obtain ⟨x, x1, hx⟩ := sup a w.1 (top p)
  obtain ⟨f, f1, hf⟩ := sup _ wf (x+1)
  obtain ⟨v, v1, hv⟩ := sup _ wg (f+1)
  let W := compN as (maxOrder as + 1) p
  have oW : Ok G W := compN_ok hG tp hv
  have tfx : RHas G rnil (app (free f) (free x)) (.pred as (maxOrder as + 1)) := .ap (.var hf) (.var hx)
  have tq : RTyped G (pushN as rnil) (.atom (sp (lenA as) (app (free f) (free x)))) := ⟨_, sp_has as (has_cl (cl_app _ _) tfx)⟩
  have tg : RTyped G (pushN as rnil) (.atom (sp (lenA as) (free v))) := ⟨_, sp_has as (.var hv)⟩
  let K := allN as (.iff p (.atom (sp (lenA as) (app (free f) (free x)))))
  have oK : Ok G K := allN_typed w ⟨⟨tp, tq⟩, tq, tp⟩
  have fr : ∀ {v : Nat}, top p ≤ v → ¬ mentions v W := fun h m => by
    have := mentions_allN.mp m
    simp only [mentions, mentions_undN, fv_sp, FV, or_false, false_or, or_self] at this
    exact top_fresh h this
  have t := allN_trans (Ax := Ax) as (supA_of sup w) w tp tq tg
  have last : RTrace G Ax (.imp (IsN as p v) W) := by
    have := RTrace.exI (Ax := Ax) hv oW.2
    rwa [compN_open as p v] at this
  have o2 : Ok G (EQ as (app (free f) (free x)) (free v)) := allN_typed w ⟨⟨tq, tg⟩, tg, tq⟩
  have o3 := isN_typed w tp hv
  have d3 : RTrace G Ax (exEQ as (maxOrder as + 1) (app (free f) (free x))) := by
    rw [← comp_closed (t := app (free f) (free x)) (cl_app _ _)]
    refine .ax (.inl (.mk ⟨wg, tq, sp_ord as (B := rnil) (Nat.le_succ _) ?_⟩))
    simp only [ordT, look, hf, hx]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)⟩
  have k3 : RTrace G Ax (.imp K W) := by
    refine use_ex wg hv (cl_app _ _) tfx ⟨oK, oW⟩ (fun h => h.elim (fun m => ?_) (fr (by omega)))
      (fun e => by rcases e with (e : f = v) | (e : x = v) <;> omega) d3 ?_
    · have := mentions_allN.mp m
      simp only [mentions, fv_sp, FV] at this
      rcases this with (a | a) | (a | a) <;> first | exact top_fresh (by omega) a | omega
    · exact .mp last (.mp t (tautL [K, EQ as (app (free f) (free x)) (free v), IsN as p v, W]
        (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.i (.v 2) (.v 3)) (.i (.v 1) (.i (.v 0) (.v 3))))) (by oks) oW (by table)))
  -- the idle argument, filled with x
  let p' := rapply (undN (lenA as) weak) p
  let M := RF.all a (allN as (.iff p' (.atom (sp (lenA as) (app (free f) (bound (lenA as)))))))
  have tpl : RTyped G (pushN as (rpush a rnil)) p' := undN_typed as (weak_rmaps a rnil) tp
  have tfb : RTyped G (pushN as (rpush a rnil)) (.atom (sp (lenA as) (app (free f) (bound (lenA as))))) := ⟨_, sp_has as (.ap (.var hf) (.idx (pushN_at as _ 0)))⟩
  have oM : Ok G M := ⟨w.1, allN_typed w ⟨⟨tpl, tfb⟩, tfb, tpl⟩⟩
  have undo : rapply (undN (lenA as) (openA (free x))) p' = p :=
    away_rf (y := top p) (away_undN _ ⟨fun _ _ => rfl, fun _ => rfl⟩) (top_fresh (Nat.le_refl _))
  have e1 : RTrace G Ax (.imp M K) := by
    have := RTrace.inst (Ax := Ax) hx oM.2
    rw [show rat x (allN as _) = _ from apply_allN as (openA (free x)) _] at this
    rwa [show rapply (undN (lenA as) (openA (free x))) (.iff p' (.atom (sp (lenA as) (app (free f) (bound (lenA as)))))) =
        .iff p (.atom (sp (lenA as) (app (free f) (free x)))) from by
      show RF.iff (rapply _ p') (.atom (act _ (sp _ _))) = _
      rw [undo, act_sp _ _ _ fun i h => undN_lt _ h]
      show RF.iff p (.atom (sp _ (app ((undN _ _).name f) ((undN _ _).idx _)))) = _
      rw [undN_name _ (openA (free x)) (fun _ => rfl) f, show (undN (lenA as) (openA (free x))).idx (lenA as) = free x from undN_free (lenA as) (openA (free x)) 0 x rfl]] at this
  have d1 : RTrace G Ax (compN (.cons a as) (maxOrder as + 1) p') := by
    have := SRed.mk (G := G) (k := lenA as + 1) (as := .cons a as) (p := p') rfl ⟨w.1, w⟩ tpl
    rw [mo] at this; exact .ax (.inr this)
  have oD : Ok G (compN (.cons a as) (maxOrder as + 1) p') := compN_ok (as := .cons a as) hG tpl hf
  refine .mp d1 (ex_elim hf wf oW oD.2 (fr (by omega)) (fun m => ?_) ?_)
  · have := mentions_allN (as := .cons a as) |>.mp m
    simp only [mentions, mentions_undN, fv_sp, FV, or_false, false_or, or_self] at this
    have : mentions f p := (mentions_undN (as := as)).mp this
    exact top_fresh (by omega) this
  · rw [compN_open (.cons a as) _ f]
    exact imp_trans (q := K) e1 k3 oM oK oW

end M3

#print axioms M3.pbound_apply
#print axioms M3.htrace_pbound
#print axioms M3.HTrace.toR
#print axioms M3.hcomp_sub
#print axioms M3.hred_sub
#print axioms M3.pbound_allN
#print axioms M3.hcomp_pbound
#print axioms M3.hred_pbound
#print axioms M3.allInd_predicative
#print axioms M3.low_predicative
#print axioms M3.low_order_free
#print axioms M3.first_exclusion
#print axioms M3.predicative_inds
#print axioms M3.HA_not_unary
#print axioms M3.HB_not_binary
#print axioms M3.HD_not_ternary
#print axioms M3.lone_default
#print axioms M3.lone_cover
#print axioms M3.lone_comp
#print axioms M3.lone_red
#print axioms M3.restricted_independent
#print axioms M3.HC_not_unary
#print axioms M3.unrestricted_proves_more
#print axioms M3.undN_typed
#print axioms M3.schematic_descends
