import Research.M3.Structures
import Research.M3.OrderRaising
/-
CC-067, CC-068, CC-070 · The provisional historical calculus.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

One logic, `HTrace`: apparent variables are individuals or predicative functions
(PM p. 173). Its axioms are chosen by three switches, in `Hist G c r ks`:

  c  comprehension : `off`, `strict` (predicative witnesses for matrices only,
                     PM pp. 172, 174) or `order` (the reading used before, for
                     comparison).
  r  reducibility  : `letters` (∗12·1 at a function variable, for comparison) or
                     `expressions` (∗12·1 at any admissible expression).
  ks arities       : [1] for ∗12·1, [2] for ∗12·11. No other arity is assumed.

Theories, for each c and r: A0 = off, []; A = c, []; B = c, r, [1]; C = c, r, [2];
D = c, r, [1, 2]. These are readings of PM, adopted provisionally; none is claimed
to be PM's own system.

`ERed` states what an admissible instance of ∗12·1 or ∗12·11 is (CC-070):
 * the k arguments are of individual or predicative type;
 * φ is any expression typed in those k variables, with names of the context as
   parameters, of any order and of any well-formed type;
 * its apparent variables are individuals or predicative functions;
 * the new function f does not occur in φ (φ is lifted past the binder of f);
 * no other variable is loose in φ.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. The axioms -/

inductive CompMode | off | strict | order
inductive RedMode | letters | expressions

/-- Strict comprehension: a matrix with constituents of the orders allowed so far. -/
inductive HMat (G : RCtx) : RF → Prop
  | mk {as p} : AdmissibleN G as (maxOrder as + 1) p → PredicativeA as → Matrix p → HMat G (compN as (maxOrder as + 1) p)
/-- **Reducibility at k arguments for expressions.** -/
inductive ERed (G : RCtx) (k : Nat) : RF → Prop
  | mk {as p} : lenA as = k → PredicativeA as → RTyped G (pushN as rnil) p → PBound p → ERed G k (compN as (maxOrder as + 1) p)

def CompAx (G : RCtx) : CompMode → RF → Prop
  | .off => None'
  | .strict => HMat G
  | .order => HComp G
def RedAx (G : RCtx) : RedMode → Nat → RF → Prop
  | .letters => HRed G
  | .expressions => ERed G
def Hist (G : RCtx) (c : CompMode) (r : RedMode) (ks : List Nat) : RF → Prop := fun u => CompAx G c u ∨ ∃ k ∈ ks, RedAx G r k u

/-! ## 2. Inclusions -/

theorem matrix_pbound {p : RF} (h : Matrix p) : PBound p := by
  induction p with
  | atom => trivial
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim
theorem hmat_order {u : RF} (h : HMat G u) : HComp G u := by cases h with | mk a b c => exact .mk a b (matrix_pbound c)
theorem hmat_mat {u : RF} (h : HMat G u) : MatComp G u := by cases h with | mk a _ c => exact .matrix a c
/-- ∗12·1 at a function letter is a case of ∗12·1 at expressions. -/
theorem letters_expressions {k : Nat} {u : RF} (h : HRed G k u) : ERed G k u := by
  cases h with
  | @mk as y n l a e =>
    rw [redN_eq, ← comp_closed (t := free y) trivial]
    exact .mk l a ⟨n, sp_has as (.var e)⟩ trivial
/-- At its own arity, expression reducibility contains comprehension in the order
    reading, so also in the strict one. -/
theorem order_in_expressions {u : RF} (h : HComp G u) : ∃ k, ERed G k u := by cases h with | mk a b c => exact ⟨_, .mk rfl b a.ty c⟩
theorem order_at_arity {as : Args} {p : RF} (a : AdmissibleN G as (maxOrder as + 1) p) (b : PredicativeA as) (c : PBound p) : ERed G (lenA as) (compN as (maxOrder as + 1) p) :=
  .mk rfl b a.ty c
theorem ered_general {k : Nat} {u : RF} (h : ERed G k u) : SRed G k u := by cases h with | mk a b c _ => exact .mk a (predicativeA_wf _ b) c
theorem hist_mono {c : CompMode} {r : RedMode} {ks ls : List Nat} (s : ∀ k ∈ ks, k ∈ ls) {u : RF} (h : Hist G c r ks u) : Hist G c r ls u :=
  h.imp id fun ⟨k, m, h⟩ => ⟨k, s k m, h⟩
theorem hist_letters {c : CompMode} {ks : List Nat} {u : RF} (h : Hist G c .letters ks u) : Hist G c .expressions ks u :=
  h.imp id fun ⟨k, m, h⟩ => ⟨k, m, letters_expressions h⟩
theorem hist_strict_order {r : RedMode} {ks : List Nat} {u : RF} (h : Hist G .strict r ks u) : Hist G .order r ks u := h.imp hmat_order id
theorem hist_off {c : CompMode} {r : RedMode} {ks : List Nat} {u : RF} (h : Hist G .off r ks u) : Hist G c r ks u := h.imp False.elim id

theorem HTrace.mono {A B : RF → Prop} (h : ∀ u, A u → HTrace G B u) {u : RF} (d : HTrace G A u) : HTrace G B u :=
  qtrace_predicative.mp ((qtrace_predicative.mpr d).mono (fun _ => id) fun w a => qtrace_predicative.mpr (h w a))

/-! ## 3. The axioms are typed and closed under changes of names -/

theorem ered_typed {as : Args} {p : RF} (a : PredicativeA as) (t : RTyped G (pushN as rnil) p) (b : PBound p) : QOk Predicative G (compN as (maxOrder as + 1) p) := by
  have w := predicativeA_wf _ a
  have x : RTyped G (pushN as (rpush (.pred as (maxOrder as + 1)) rnil)) (rapply (undN (lenA as) weak) p) := undN_typed as (weak_rmaps _ _) t
  have y : RTyped G (pushN as (rpush (.pred as (maxOrder as + 1)) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
  exact qtyped_predicative.mpr ⟨⟨⟨w, Nat.lt_succ_self _⟩, allN_typed w ⟨⟨x, y⟩, y, x⟩⟩, ⟨a, rfl⟩, pbound_allN a ⟨⟨pbound_apply b, trivial⟩, trivial, pbound_apply b⟩⟩

theorem renA_under (r : Nat → Nat) : under (renA r) = renA r := by
  have : (under (renA r)).idx = (renA r).idx := funext fun i => by cases i <;> rfl
  exact congrArg (Action.mk fun z => free (r z)) this
theorem renA_undN (r : Nat → Nat) : ∀ k, undN k (renA r) = renA r
  | 0 => rfl
  | k+1 => by show undN k (under (renA r)) = _; rw [renA_under, renA_undN r k]
theorem renA_comm (r : Nat → Nat) (k : Nat) (p : RF) : rapply (renA r) (rapply (undN k weak) p) = rapply (undN k weak) (rapply (renA r) p) := by
  have n : ∀ z, (undN k weak).name z = free z := undN_name k weak fun _ => rfl
  have b : ∀ i, ∃ j, (undN k weak).idx i = bound j := by
    have : ∀ k {s : Action}, Bare s → Bare (undN k s) := by
      intro k; induction k with
      | zero => exact fun h => h
      | succ k ih => exact fun h => ih (bare_under h)
    exact (this k bare_weak).indices
  refine (rapply_then (e := ⟨fun z => free (r z), (undN k weak).idx⟩) ⟨fun z => ?_, fun i => ?_⟩).trans (rapply_then ⟨fun z => ?_, fun _ => rfl⟩).symm
  · rw [n]; rfl
  · obtain ⟨j, e⟩ := b i; show act _ _ = (undN k weak).idx i; rw [e]; rfl
  · exact n (r z)
theorem ren_compN (r : Nat → Nat) (as : Args) (n : Nat) (p : RF) : rapply (renA r) (compN as n p) = compN as n (rapply (renA r) p) := by
  show RF.bind exist _ (rapply (under (renA r)) (allN as _)) = _
  rw [renA_under, apply_allN, renA_undN]
  show RF.bind exist _ (allN as (.iff (rapply (renA r) (rapply (undN _ weak) p)) (.atom (act (renA r) (sp _ (bound _)))))) = _
  rw [renA_comm, act_sp _ _ _ fun _ _ => rfl]; rfl
theorem matrix_apply {p : RF} : ∀ {s : Action}, Matrix p → Matrix (rapply s p) := by
  induction p with
  | atom => exact fun h => h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind => exact fun h => h.elim
theorem wfc_pushN : ∀ {as : Args} {B : RCtx}, WFA as → WFC B → WFC (pushN as B)
  | .nil, _, _, h => h
  | .cons _ r, _, w, h => wfc_pushN (as := r) w.2 (wfc_push h w.1)

/-- **Reducibility is closed under changes of names** (typical instances). -/
theorem ered_ren {k : Nat} {r : Nat → Nat} (hr : ∀ y a, G y = some a → G (r y) = some a) {u : RF} (h : ERed G k u) : ERed G k (rapply (renA r) u) := by
  cases h with
  | mk a b c d => rw [ren_compN]; exact .mk a b (rtyped_apply (renA_maps hr _) c) (pbound_apply d)
theorem hcomp_ren (hG : WFC G) {r : Nat → Nat} (hr : ∀ y a, G y = some a → G (r y) = some a) {u : RF} (h : HComp G u) : HComp G (rapply (renA r) u) := by
  cases h with
  | mk a b c =>
    rw [ren_compN]
    have w := wfc_pushN a.wf.1 wfc_nil
    have k := order_preserved hG w w (renA_maps hr _) a.ty
    exact .mk ⟨a.wf, k.1, k.2 ▸ a.ord⟩ b (pbound_apply c)
theorem hmat_ren (hG : WFC G) {r : Nat → Nat} (hr : ∀ y a, G y = some a → G (r y) = some a) {u : RF} (h : HMat G u) : HMat G (rapply (renA r) u) := by
  cases h with
  | mk a b c =>
    rw [ren_compN]
    have w := wfc_pushN a.wf.1 wfc_nil
    have k := order_preserved hG w w (renA_maps hr _) a.ty
    exact .mk ⟨a.wf, k.1, k.2 ▸ a.ord⟩ b (matrix_apply c)
theorem hred_ren {k : Nat} {r : Nat → Nat} (hr : ∀ y a, G y = some a → G (r y) = some a) {u : RF} (h : HRed G k u) : HRed G k (rapply (renA r) u) := by
  cases h with
  | @mk as y n l a e =>
    have : rapply (renA r) (redN as y) = redN as (r y) := by
      rw [redN_eq, ← comp_closed (t := free y) trivial, ren_compN, redN_eq, ← comp_closed (t := free (r y)) trivial]
      show compN as _ (.atom (act _ (sp _ _))) = _
      rw [act_sp _ _ _ fun _ _ => rfl]; rfl
    rw [this]; exact .mk l a (hr _ _ e)

theorem hist_closed (hG : WFC G) (c : CompMode) (r : RedMode) (ks : List Nat) : Closed Predicative G (Hist G c r ks) := by
  constructor
  · rintro u (h | ⟨k, _, h⟩)
    · have : HComp G u → QOk Predicative G u := fun h => by cases h with | mk a b c => exact ered_typed b a.ty c
      cases c with
      | off => exact h.elim
      | strict => exact this (hmat_order h)
      | order => exact this h
    · have : ERed G k u → QOk Predicative G u := fun h => by cases h with | mk _ b c d => exact ered_typed b c d
      cases r with
      | letters => exact this (letters_expressions h)
      | expressions => exact this h
  · rintro u (h | ⟨k, m, h⟩) s hs
    · refine .ax (.inl ?_)
      cases c with
      | off => exact h.elim
      | strict => exact hmat_ren hG hs h
      | order => exact hcomp_ren hG hs h
    · refine .ax (.inr ⟨k, m, ?_⟩)
      cases r with
      | letters => exact hred_ren hs h
      | expressions => exact ered_ren hs h

/-- **Truth in structures is derivability** in each of the historical theories. -/
theorem hist_iff (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {u : RF} (o : Ok G u) (b : PBound u) :
    HTrace G (Hist G c r ks) u ↔ ∀ M : Str, (∀ w, Hist G c r ks w → M.Valid G w) → M.Valid G u :=
  qtrace_predicative.symm.trans (derives_iff (fun a h => rich a (predicative_wf a h)) (hist_closed hG c r ks) (qtyped_predicative.mpr ⟨o, b⟩))
/-- **CC-077, first part.** The logic of all apparent variables is conservative
    over that of predicative ones, for every choice of historical axioms. -/
theorem logic_conservative (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {u : RF} (o : Ok G u) (b : PBound u) :
    RTrace G (Hist G c r ks) u ↔ HTrace G (Hist G c r ks) u :=
  ⟨fun d => qtrace_predicative.mp (conservative (fun a h => rich a (predicative_wf a h)) (hist_closed hG c r ks) (qtyped_predicative.mpr ⟨o, b⟩) ((qtrace_wf hG).mpr d)),
   fun d => d.toR fun _ => .ax⟩

/-! ## 4. The schemata in a structure -/

variable {M : Str}

/-- P, as a relation of the pushed values, agrees with the object f. -/
def Str.agS (M : Str) : Args → ((Nat → M.D) → Prop) → M.D → (Nat → M.D) → Prop
  | .nil, P, f, ρ => (P ρ ↔ M.tr f)
  | .cons a r, P, f, ρ => ∀ v, M.S a v → M.agS r P (M.app f v) (scons v ρ)
/-- Two objects agree on arguments of the types as. -/
def Str.coS (M : Str) : Args → M.D → M.D → Prop
  | .nil, f, g => (M.tr f ↔ M.tr g)
  | .cons a r, f, g => ∀ v, M.S a v → M.coS r (M.app f v) (M.app g v)
def pushL {X : Type} : List X → (Nat → X) → Nat → X
  | [], ρ => ρ
  | v :: l, ρ => pushL l (scons v ρ)
theorem pushL_at {X : Type} : ∀ (l : List X) (ρ : Nat → X) (i : Nat), pushL l ρ (l.length + i) = ρ i
  | [], ρ, i => by show ρ (0 + i) = _; rw [Nat.zero_add]
  | v :: l, ρ, i => by
    have := pushL_at l (scons v ρ) (i+1)
    rw [show (v :: l).length + i = l.length + (i+1) by simp only [List.length_cons]; omega]; exact this
/-- After k further values t still denotes f. -/
def Str.Still (M : Str) (σ : Nat → M.D) (k : Nat) (t : T) (f : M.D) (ρ : Nat → M.D) : Prop := ∀ l : List M.D, l.length = k → M.val σ (pushL l ρ) t = f
theorem still_step {σ ρ : Nat → M.D} {k : Nat} {t : T} {f : M.D} (h : M.Still σ (k+1) t f ρ) (v : M.D) : M.Still σ k (app t (bound k)) (M.app f v) (scons v ρ) := fun l e => by
  have a := h (v :: l) (by simp [e])
  have b := pushL_at l (scons v ρ) 0
  rw [e] at b
  show M.app (M.val σ (pushL l (scons v ρ)) t) (pushL l (scons v ρ) (k + 0)) = _
  rw [b]; exact congrArg (M.app · v) a
theorem still_free (σ ρ : Nat → M.D) (k y : Nat) : M.Still σ k (free y) (σ y) ρ := fun _ _ => rfl
theorem still_bound (σ ρ : Nat → M.D) (k : Nat) (f : M.D) : M.Still σ k (bound k) f (scons f ρ) := fun l e => by
  have := pushL_at l (scons f ρ) 0; rw [e] at this; exact this

theorem tru_iff (σ ρ : Nat → M.D) (p r : RF) : M.tru σ (.iff p r) ρ ↔ (M.tru σ p ρ ↔ M.tru σ r ρ) := by
  show ¬ (¬ (¬ M.tru σ p ρ ∨ M.tru σ r ρ) ∨ ¬ (¬ M.tru σ r ρ ∨ M.tru σ p ρ)) ↔ _
  by_cases a : M.tru σ p ρ <;> by_cases b : M.tru σ r ρ <;> simp [a, b]
theorem tru_agS {σ : Nat → M.D} {p : RF} : ∀ (as : Args) {s : Action} {t : T} {ρ' ρ : Nat → M.D} {f : M.D}, SRep M s σ ρ' σ ρ → M.Still σ (lenA as) t f ρ' →
    (M.tru σ (allN as (.iff (rapply (undN (lenA as) s) p) (.atom (sp (lenA as) t)))) ρ' ↔ M.agS as (M.tru σ p) f ρ)
  | .nil, s, t, ρ', ρ, f, h, e => by
    refine (tru_iff σ _ _ _).trans (iff_congr (tru_apply h) ?_)
    show M.tr (M.val σ ρ' t) ↔ _
    rw [show M.val σ ρ' t = f from e [] rfl]
  | .cons a r, s, t, ρ', ρ, f, h, e => forall_congr' fun v => imp_congr .rfl (tru_agS r (h.under v) (still_step e v))
/-- What comprehension at p says of a structure. -/
theorem tru_compN {as : Args} {n : Nat} {p : RF} (σ ρ : Nat → M.D) : M.tru σ (compN as n p) ρ ↔ ∃ f, M.S (.pred as n) f ∧ M.agS as (M.tru σ p) f ρ :=
  exists_congr fun f => and_congr .rfl (tru_agS as ⟨fun _ => rfl, fun _ => rfl⟩ (still_bound σ ρ (lenA as) f))
theorem agS_coS : ∀ {as : Args} {P : (Nat → M.D) → Prop} {f g : M.D} {ρ : Nat → M.D}, M.agS as P f ρ → M.coS as f g → M.agS as P g ρ
  | .nil, _, _, _, _, h, k => h.trans k
  | .cons _ _, _, _, _, _, h, k => fun v s => agS_coS (h v s) (k v s)
theorem agS_sp {σ : Nat → M.D} : ∀ (as : Args) {t : T} {f g : M.D} {ρ : Nat → M.D}, M.Still σ (lenA as) t f ρ → (M.agS as (M.tru σ (.atom (sp (lenA as) t))) g ρ ↔ M.coS as f g)
  | .nil, t, f, g, ρ, e => by show (M.tr (M.val σ ρ t) ↔ _) ↔ _; rw [show M.val σ ρ t = f from e [] rfl]; exact .rfl
  | .cons a r, t, f, g, ρ, e => forall_congr' fun v => imp_congr .rfl (agS_sp r (still_step e v))
theorem agS_lift {σ : Nat → M.D} {p : RF} : ∀ (as : Args) {s : Action} {f : M.D} {ρ' ρ : Nat → M.D}, SRep M s σ ρ' σ ρ →
    (M.agS as (M.tru σ (rapply (undN (lenA as) s) p)) f ρ' ↔ M.agS as (M.tru σ p) f ρ)
  | .nil, _, _, _, _, h => iff_congr (tru_apply h) .rfl
  | .cons _ r, _, _, _, _, h => forall_congr' fun v => imp_congr .rfl (agS_lift r (h.under v))
theorem tru_redN {as : Args} {y : Nat} (σ ρ : Nat → M.D) : M.tru σ (redN as y) ρ ↔ ∃ f, M.S (.pred as (maxOrder as + 1)) f ∧ M.coS as (σ y) f := by
  rw [redN_eq, ← comp_closed (t := free y) trivial]
  exact (tru_compN σ ρ).trans (exists_congr fun f => and_congr .rfl (agS_sp as (still_free σ ρ _ y)))
theorem mod_update {σ : Nat → M.D} (m : M.Mod G σ) {y : Nat} {a : RTy} (hy : G y = some a) {v : M.D} (s : M.S a v) : M.Mod G fun i => if i = y then v else σ i := fun i b e => by
  by_cases c : i = y
  · subst c; rw [hy] at e; cases e; simpa using s
  · simpa [c] using m i b e

/-! ## 5. ∗12·11 gives ∗12·1 when stated for expressions -/

/-- In a structure: from reducibility at one more argument, of individual type. -/
theorem descend_struct (rich : Rich G) (hm : ∀ u, HMat G u → M.Valid G u) {as : Args} {p : RF} (a : PredicativeA as) (t : RTyped G (pushN as rnil) p) (b : PBound p)
    (hr : ∀ u, ERed G (lenA as + 1) u → M.Valid G u) : M.Valid G (compN as (maxOrder as + 1) p) := fun σ m ρ => by
  let bs : Args := .cons .ind as
  have mo : maxOrder bs = maxOrder as := Nat.max_eq_right (Nat.zero_le _)
  have pb : PredicativeA bs := ⟨trivial, a⟩
  have wa := predicativeA_wf _ a
  obtain ⟨x, _, hx⟩ := rich .ind trivial 0
  obtain ⟨f, f1, hf⟩ := rich (.pred bs (maxOrder bs + 1)) ⟨predicativeA_wf _ pb, Nat.lt_succ_self _⟩ (x+1)
  have h1 := hr _ (.mk (as := bs) (p := rapply (undN (lenA as) weak) p) rfl pb (undN_typed as (weak_rmaps _ _) t) (pbound_apply b)) σ m ρ
  obtain ⟨F, sF, h1⟩ := (tru_compN σ ρ).mp h1
  have h2 := (agS_lift as (s := weak) (ρ' := scons (σ x) ρ) (ρ := ρ) ⟨fun _ => rfl, fun _ => rfl⟩).mp (h1 _ (m x _ hx))
  -- the matrix f(x, …)
  let σ' : Nat → M.D := fun i => if i = f then F else σ i
  have m' : M.Mod G σ' := mod_update m hf sF
  have tf : RHas G rnil (app (free f) (free x)) (.pred as (maxOrder bs + 1)) := .ap (.var hf) (.var hx)
  have ad : AdmissibleN G as (maxOrder as + 1) (.atom (sp (lenA as) (app (free f) (free x)))) := by
    refine ⟨⟨wa, Nat.lt_succ_self _⟩, ⟨_, sp_has as (has_cl (cl_app _ _) tf)⟩, sp_ord as (B := rnil) (Nat.le_succ _) ?_⟩
    simp only [ordT, look, hf, hx]
    exact Nat.max_le.mpr ⟨by show maxOrder bs + 1 ≤ _; omega, Nat.zero_le _⟩
  obtain ⟨g, sg, h3⟩ := (tru_compN σ' ρ).mp (hm _ (.mk ad a trivial) σ' m' ρ)
  have st : M.Still σ' (lenA as) (app (free f) (free x)) (M.app F (σ x)) ρ := fun l _ => by
    show M.app (σ' f) (σ' x) = _
    simp [σ', show x ≠ f by omega]
  exact (tru_compN σ ρ).mpr ⟨g, sg, agS_coS h2 ((agS_sp as st).mp h3)⟩

/-- **C = D for expressions**, inside the historical calculus and with strict
    comprehension only: reducibility at k+1 arguments gives it at k. -/
theorem descend (hG : WFC G) (rich : Rich G) {k : Nat} {u : RF} (h : ERed G k u) : HTrace G (Hist G .strict .expressions [k+1]) u := by
  cases h with
  | @mk as p l a t b =>
    subst l
    have q := qtyped_predicative.mp (ered_typed a t b)
    exact (hist_iff hG rich q.1 q.2).mpr fun M v => descend_struct rich (fun u h => v u (.inl h)) a t b fun u h => v u (.inr ⟨_, .head _, h⟩)
theorem E_C_eq_D (hG : WFC G) (rich : Rich G) {u : RF} : HTrace G (Hist G .strict .expressions [2]) u ↔ HTrace G (Hist G .strict .expressions [1, 2]) u := by
  refine ⟨HTrace.mono fun _ h => .ax (hist_mono (by simp) h), HTrace.mono ?_⟩
  rintro w (h | ⟨k, m, h⟩)
  · exact .ax (.inl h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with e | e <;> subst e
    · exact descend hG rich h
    · exact .ax (.inr ⟨2, .head _, h⟩)
/-- **CC-069, up to two arguments.** Under expression reducibility the two readings
    of "predicative" have the same theorems of comprehension at 0, 1 and 2
    arguments: both are reducibility itself. No all-arity theorem is used. -/
theorem order_up_to_two (hG : WFC G) (rich : Rich G) {as : Args} {p : RF} (l : lenA as ≤ 2) (a : AdmissibleN G as (maxOrder as + 1) p) (b : PredicativeA as) (c : PBound p) :
    HTrace G (Hist G .strict .expressions [1, 2]) (compN as (maxOrder as + 1) p) := by
  have e := order_at_arity a b c
  revert e; generalize lenA as = k at l; intro e
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with h | h | h <;> subst h
  · exact (descend hG rich e).mono fun _ h => .ax (hist_mono (by simp) h)
  · exact .ax (.inr ⟨1, by simp, e⟩)
  · exact .ax (.inr ⟨2, by simp, e⟩)

end M3

#print axioms M3.matrix_pbound
#print axioms M3.hmat_order
#print axioms M3.hmat_mat
#print axioms M3.letters_expressions
#print axioms M3.order_in_expressions
#print axioms M3.order_at_arity
#print axioms M3.ered_general
#print axioms M3.hist_mono
#print axioms M3.hist_letters
#print axioms M3.hist_strict_order
#print axioms M3.hist_off
#print axioms M3.HTrace.mono
#print axioms M3.ered_typed
#print axioms M3.renA_under
#print axioms M3.renA_undN
#print axioms M3.renA_comm
#print axioms M3.ren_compN
#print axioms M3.matrix_apply
#print axioms M3.wfc_pushN
#print axioms M3.ered_ren
#print axioms M3.hcomp_ren
#print axioms M3.hmat_ren
#print axioms M3.hred_ren
#print axioms M3.hist_closed
#print axioms M3.hist_iff
#print axioms M3.logic_conservative
#print axioms M3.pushL_at
#print axioms M3.still_step
#print axioms M3.still_free
#print axioms M3.still_bound
#print axioms M3.tru_iff
#print axioms M3.tru_agS
#print axioms M3.tru_compN
#print axioms M3.agS_coS
#print axioms M3.agS_sp
#print axioms M3.agS_lift
#print axioms M3.tru_redN
#print axioms M3.mod_update
#print axioms M3.descend_struct
#print axioms M3.descend
#print axioms M3.E_C_eq_D
#print axioms M3.order_up_to_two
