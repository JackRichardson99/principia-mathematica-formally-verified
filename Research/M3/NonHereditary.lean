import Research.M3.Unrestricted
import Research.M3.Descriptions
/-
CC-092, CC-093, CC-094, CC-096 · Predicative at the top only.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM p. 173 restricts the functions that may be apparent variables to predicative
ones. That their *arguments* be predicative in turn is not printed. Here the
restriction is read at the top only: the bound function is of the order next above
its arguments, whatever these are. `NHist G c r ks` has the switches of `Hist`; the
logic is `QTrace TopPred`.

What is found:

* `hereditary_largest`  The hereditary condition is not arbitrary. It is what the
  top-level condition becomes if the arguments of a bindable function are to be
  bindable themselves. Comprehension and reducibility bind their arguments
  (`instance_binds`), so of a function of a non-bindable type nothing can be laid down
  in this language (`no_instance`).
* `nonhereditary_conservative`  With strict comprehension, with order comprehension,
  or with reducibility at every number of arguments, the two readings have the same
  theorems among the formulas of the narrower language.
* `n_strict_order`, `n_expression_chain`, `n_letter_chain`  The difference between the
  strict and the order reading, and the hierarchy of reducibility by arities, are as
  before.
Not decided: the first statement with ∗12·1 and ∗12·11 only.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. The two restrictions -/

def AllA (Q : RTy → Prop) : Args → Prop
  | .nil => True
  | .cons a r => Q a ∧ AllA Q r
theorem predicativeA_all : ∀ {as : Args}, PredicativeA as ↔ AllA Predicative as
  | .nil => .rfl
  | .cons _ _ => and_congr .rfl predicativeA_all
theorem allA_mono {P Q : RTy → Prop} (h : ∀ a, P a → Q a) : ∀ {as : Args}, AllA P as → AllA Q as
  | .nil, _ => trivial
  | .cons _ _, k => ⟨h _ k.1, allA_mono h k.2⟩
theorem allA_wf {as : Args} (h : AllA TopPred as) : WFA as := by
  induction as using Args.rec (motive_1 := fun _ => True) with
  | ind => trivial
  | pred => trivial
  | nil => trivial
  | cons a r _ ih => exact ⟨top_wf h.1, ih h.2⟩

mutual
/-- **The hereditary condition is the largest part of the top-level condition in
    which the arguments of a function are again in the class.** -/
theorem hereditary_largest {Q : RTy → Prop} (top : ∀ a, Q a → TopPred a) (args : ∀ as n, Q (.pred as n) → AllA Q as) : (a : RTy) → Q a → Predicative a
  | .ind, _ => trivial
  | .pred as n, h => ⟨hereditary_largestA top args as (args as n h), (top _ h).2⟩
theorem hereditary_largestA {Q : RTy → Prop} (top : ∀ a, Q a → TopPred a) (args : ∀ as n, Q (.pred as n) → AllA Q as) : (as : Args) → AllA Q as → PredicativeA as
  | .nil, _ => trivial
  | .cons a r, h => ⟨hereditary_largest top args a h.1, hereditary_largestA top args r h.2⟩
end
theorem hereditary_closed : (∀ a, Predicative a → TopPred a) ∧ ∀ as n, Predicative (.pred as n) → AllA Predicative as :=
  ⟨fun _ => predicative_top, fun _ _ h => predicativeA_all.mp h.1⟩

theorem allN_binds {Q : RTy → Prop} : ∀ {as : Args} {B : RCtx} {p : RF}, QTyped Q G B (allN as p) → AllA Q as
  | .nil, _, _, _ => trivial
  | .cons _ _, _, _, h => ⟨h.1, allN_binds h.2⟩
/-- An instance of comprehension or reducibility has its arguments as apparent
    variables: they must be of bindable types. -/
theorem instance_binds {Q : RTy → Prop} {as : Args} {n : Nat} {p : RF} (h : QOk Q G (compN as n p)) : Q (.pred as n) ∧ AllA Q as := ⟨h.1, allN_binds h.2⟩
/-- Φ, a predicative function of the second-order functions of individuals, may be
    an apparent variable if only the top is asked to be predicative. But that there
    is such a function with given values cannot be stated. -/
theorem no_instance (n : Nat) (p : RF) : TopPred (one (one .ind 2) 3) ∧ ¬ QOk TopPred G (compN (.cons (one .ind 2) .nil) n p) :=
  ⟨top_not_hereditary.1, fun h => absurd (instance_binds h).2.1.2 (by decide)⟩

/-! ## 2. The systems -/

abbrev NTrace (G : RCtx) (Ax : RF → Prop) : RF → Prop := QTrace TopPred G Ax
inductive NMat (G : RCtx) : RF → Prop
  | mk {as p} : AdmissibleN G as (maxOrder as + 1) p → AllA TopPred as → Matrix p → NMat G (compN as (maxOrder as + 1) p)
inductive NComp (G : RCtx) : RF → Prop
  | mk {as p} : AdmissibleN G as (maxOrder as + 1) p → AllA TopPred as → QTyped TopPred G (pushN as rnil) p → NComp G (compN as (maxOrder as + 1) p)
inductive NRed (G : RCtx) (k : Nat) : RF → Prop
  | mk {as y n} : lenA as = k → AllA TopPred as → G y = some (.pred as n) → NRed G k (redN as y)
inductive NERed (G : RCtx) (k : Nat) : RF → Prop
  | mk {as p} : lenA as = k → AllA TopPred as → QTyped TopPred G (pushN as rnil) p → NERed G k (compN as (maxOrder as + 1) p)
def NCompAx (G : RCtx) : CompMode → RF → Prop
  | .off => None'
  | .strict => NMat G
  | .order => NComp G
def NRedAx (G : RCtx) : RedMode → Nat → RF → Prop
  | .letters => NRed G
  | .expressions => NERed G
def NHist (G : RCtx) (c : CompMode) (r : RedMode) (ks : List Nat) : RF → Prop := fun u => NCompAx G c u ∨ ∃ k ∈ ks, NRedAx G r k u

theorem matrix_qtyped {Q : RTy → Prop} {p : RF} : ∀ {B : RCtx}, Matrix p → RTyped G B p → QTyped Q G B p := by
  induction p with
  | atom => exact fun _ h => h
  | neg _ ih => exact fun m h => ih m h
  | disj _ _ ih jh => exact fun m h => ⟨ih m.1 h.1, jh m.2 h.2⟩
  | bind => exact fun m => m.elim
theorem nmat_ncomp {u : RF} (h : NMat G u) : NComp G u := by cases h with | mk a b c => exact .mk a b (matrix_qtyped c a.ty)
theorem nletters_expressions {k : Nat} {u : RF} (h : NRed G k u) : NERed G k u := by
  cases h with
  | @mk as y n l a e =>
    rw [redN_eq, ← comp_closed (t := free y) trivial]
    exact .mk l a ⟨n, sp_has as (.var e)⟩
theorem nhist_mono {c : CompMode} {r : RedMode} {ks ls : List Nat} (s : ∀ k ∈ ks, k ∈ ls) {u : RF} (h : NHist G c r ks u) : NHist G c r ls u :=
  h.imp id fun ⟨k, m, h⟩ => ⟨k, s k m, h⟩

/-- **The hereditary system is part of the other**, for all the switches. -/
theorem hist_nhist {c : CompMode} {r : RedMode} {ks : List Nat} {u : RF} (h : Hist G c r ks u) : NHist G c r ks u := by
  have up : ∀ {as}, PredicativeA as → AllA TopPred as := fun a => allA_mono (fun _ => predicative_top) (predicativeA_all.mp a)
  have qt : ∀ {B p}, RTyped G B p → PBound p → QTyped TopPred G B p := fun a b => qtyped_mono (fun _ => predicative_top) (qtyped_predicative.mpr ⟨a, b⟩)
  rcases h with h | ⟨k, m, h⟩
  · refine .inl ?_
    cases c with
    | off => exact h
    | strict => cases h with | mk a b c => exact .mk a (up b) c
    | order => cases h with | mk a b c => exact .mk a (up b) (qt a.ty c)
  · refine .inr ⟨k, m, ?_⟩
    cases r with
    | letters => cases h with | mk l a e => exact .mk l (up a) e
    | expressions => cases h with | mk l a t b => exact .mk l (up a) (qt t b)
theorem hist_embed {c : CompMode} {r : RedMode} {ks : List Nat} {u : RF} (d : HTrace G (Hist G c r ks) u) : NTrace G (NHist G c r ks) u :=
  (qtrace_predicative.mpr d).mono (fun _ => predicative_top) fun _ h => .ax (hist_nhist h)

/-! ## 3. Conservativity -/

theorem NTrace.toR (hG : WFC G) {Bx : RF → Prop} (h : ∀ u, Ax u → RTrace G Bx u) {u : RF} (d : NTrace G Ax u) : RTrace G Bx u :=
  (qtrace_wf hG).mp (d.mono (fun _ => top_wf) fun w a => (qtrace_wf hG).mpr (h w a))
theorem vcomp_strict {u : RF} : VComp .strict G u ↔ HMat G u := by
  constructor
  · rintro ⟨a, t, k⟩
    exact .mk ⟨⟨predicativeA_wf _ a, Nat.lt_succ_self _⟩, (qtyped_predicative.mp t).1, k.2⟩ a k.1
  · rintro ⟨h, a, k⟩
    exact .mk a (qtyped_predicative.mpr ⟨h.ty, matrix_pbound k⟩) ⟨k, h.ord⟩
theorem vcomp_order {u : RF} : VComp .order G u ↔ HComp G u := by
  constructor
  · rintro ⟨a, t, k⟩
    have q := qtyped_predicative.mp t
    exact .mk ⟨⟨predicativeA_wf _ a, Nat.lt_succ_self _⟩, q.1, k⟩ a q.2
  · rintro ⟨h, a, k⟩
    exact .mk a (qtyped_predicative.mpr ⟨h.ty, k⟩) h.ord
theorem vcomp_free {u : RF} : VComp .free G u ↔ ∃ k, ERed G k u := by
  constructor
  · rintro ⟨a, t, _⟩
    have q := qtyped_predicative.mp t
    exact ⟨_, .mk rfl a q.1 q.2⟩
  · rintro ⟨k, _, a, t, b⟩
    exact .mk a (qtyped_predicative.mpr ⟨t, b⟩) trivial
theorem wcomp_order {u : RF} : WComp .order G u ↔ CompN G u :=
  ⟨fun ⟨w, t, k⟩ => .mk ⟨w, t, k⟩, fun ⟨h⟩ => .mk h.wf h.ty h.ord⟩

/-- **CC-095, in the terms used there.** Comprehension in the order reading, for
    functions of all types and with apparent variables of all types, is conservative
    over its historical fragment. No reducibility. -/
theorem order_conservative_all (hG : WFC G) (rich : Rich G) {u : RF} (o : Ok G u) (b : PBound u) : RTrace G (CompN G) u ↔ HTrace G (HComp G) u :=
  ⟨fun d => ((all_types_conservative hG rich .order o b).mp (RTrace.mono (fun _ h => wcomp_order.mpr h) d)).mono fun _ h => .ax (vcomp_order.mp h),
   fun d => d.toR fun _ h => .ax (hcomp_sub h)⟩
/-- Strict comprehension likewise, if its witnesses are for matrices only, at every
    order. So what `strict_not_conservative` used is comprehension for expressions
    that are no matrices, at the higher orders. -/
theorem matrix_conservative_all (hG : WFC G) (rich : Rich G) {u : RF} (o : Ok G u) (b : PBound u) : RTrace G (WComp .strict G) u ↔ HTrace G (HMat G) u :=
  (all_types_conservative hG rich .strict o b).trans ⟨HTrace.mono fun _ h => .ax (vcomp_strict.mp h), HTrace.mono fun _ h => .ax (vcomp_strict.mpr h)⟩
/-- And full comprehension, over reducibility at every number of arguments. -/
theorem reducibility_conservative_all (hG : WFC G) (rich : Rich G) {u : RF} (o : Ok G u) (b : PBound u) : RTrace G (WComp .free G) u ↔ HTrace G (fun w => ∃ k, ERed G k w) u :=
  (all_types_conservative hG rich .free o b).trans ⟨HTrace.mono fun _ h => .ax (vcomp_free.mp h), HTrace.mono fun _ h => .ax (vcomp_free.mpr h)⟩

/-- **CC-093, CC-094.** Dropping the hereditary clause adds nothing to what is
    provable in the hereditary language: (1) with strict comprehension, (2) with
    order comprehension, (3) with reducibility at every number of arguments. -/
theorem nonhereditary_conservative (hG : WFC G) (rich : Rich G) {u : RF} (o : Ok G u) (b : PBound u) :
    (NTrace G (NMat G) u ↔ HTrace G (HMat G) u) ∧ (NTrace G (NComp G) u ↔ HTrace G (HComp G) u) ∧
    (NTrace G (fun w => ∃ k, NERed G k w) u ↔ HTrace G (fun w => ∃ k, ERed G k w) u) := by
  have em : ∀ {A : RF → Prop} {B : RF → Prop}, (∀ w, A w → B w) → HTrace G A u → NTrace G B u := fun h d =>
    (qtrace_predicative.mpr d).mono (fun _ => predicative_top) fun w a => .ax (h w a)
  refine ⟨⟨fun d => (matrix_conservative_all hG rich o b).mp (NTrace.toR hG ?_ d), em ?_⟩, ⟨fun d => (order_conservative_all hG rich o b).mp (NTrace.toR hG ?_ d), em ?_⟩,
    ⟨fun d => (reducibility_conservative_all hG rich o b).mp (NTrace.toR hG ?_ d), em ?_⟩⟩
  · rintro w ⟨h, _, m⟩; exact .ax (.mk h.wf h.ty ⟨m, h.ord⟩)
  · exact fun w h => (hist_nhist (c := .strict) (r := .letters) (ks := []) (.inl h)).elim id fun ⟨_, m, _⟩ => nomatch m
  · rintro w ⟨h, _, _⟩; exact .ax (.mk h)
  · exact fun w h => (hist_nhist (c := .order) (r := .letters) (ks := []) (.inl h)).elim id fun ⟨_, m, _⟩ => nomatch m
  · rintro w ⟨k, _, a, t⟩; exact .ax (.mk ⟨allA_wf a, Nat.lt_succ_self _⟩ (qtyped_wf.mp (qtyped_mono (fun _ => top_wf) t)) trivial)
  · rintro w ⟨k, h⟩
    rcases hist_nhist (c := .off) (r := .expressions) (ks := [k]) (.inr ⟨k, .head _, h⟩) with h | ⟨k', _, h⟩
    · exact h.elim
    · exact ⟨k', h⟩

/-- The wider system does say more in its own language: that there is a function of
    the functions Φ of `no_instance`, with given values. The formula has no reading in
    the hereditary language. -/
theorem wider_language {z : Nat} (hz : G z = some (one (one (one .ind 2) 3) 4)) :
    NTrace G (NMat G) (compN (.cons (one (one .ind 2) 3) .nil) 4 (.neg (.atom (app (free z) (bound 0))))) ∧
    ¬ PBound (compN (.cons (one (one .ind 2) 3) .nil) 4 (.neg (.atom (app (free z) (bound 0))))) := by
  constructor
  · refine .ax (.mk (as := .cons (one (one .ind 2) 3) .nil) ⟨⟨⟨top_wf top_not_hereditary.1, trivial⟩, by decide⟩, ⟨_, .ap (.var hz) (.idx rfl)⟩, ?_⟩ ⟨top_not_hereditary.1, trivial⟩ trivial)
    show max (look G z) (look _ 0) ≤ 4
    simp [look, hz, pushN, rpush, order]
  · exact fun h => top_not_hereditary.2 h.1.1.1

/-! ## 4. The strict and the order reading (CC-094) -/

/-- **Without the hereditary clause strict and order comprehension still differ**:
    in both systems the order reading proves `launder` and the strict does not, even
    with reducibility at the function letters of every arity. So the failure of
    conservativity found in CC-077 came from *binding* functions of non-predicative
    order, not from functions with such arguments. -/
theorem n_strict_order (hG : WFC G) {z : Nat} (hz : G z = some (two (one .ind 1) .ind 2)) :
    NTrace G (NHist G .order .letters []) (launder z) ∧ ¬ NTrace G (NMat G) (launder z) ∧ ¬ NTrace G (Or' (NMat G) (RedN G)) (launder z) := by
  have no : ¬ RTrace G (Or' (WComp .strict G) (RedN G)) (launder z) := fun d => by
    obtain ⟨σ, m, e⟩ := fm_assign (d := 0) (S := EqM) eq_default hz psi_admitted
    obtain ⟨f, hf, c⟩ := (compN_sat (as := as2) σ _).mp (r_sound (S := EqM) (fun u h => h.elim (fun h => by cases h with | mk _ t k => exact eq_matrix t k.1) (eq_letters u)) d σ m fun _ => none)
    have hf : VaryA as2 fun _ => f := hf
    have := (hf.2 (fun _ => fun y : Nat => y ≤ 0) (initial_admitted 0)).2 (fun s => s 0) (.inr ⟨0, rfl⟩)
    refine even_refused (small_iff (show Small _ from this) fun s => ?_)
    refine (c (fun y : Nat => y ≤ 0) (initial_admitted 0) (s 0) (.inl ⟨_, rfl⟩)).symm.trans ?_
    have step : ∀ X : Nat → Prop, taccepts (tapp (tapp (σ z) (some ⟨.arr .ind .prop, X⟩)) (some ⟨.ind, s 0⟩)) ↔ Psi X (s 0) := fun X => by
      rw [e, show tapp (some ⟨erase (two (one .ind 1) .ind 2), Psi⟩) (some ⟨.arr .ind .prop, X⟩) = some ⟨.arr .ind .prop, Psi X⟩ from tapp_same (a := .arr .ind .prop) (b := .arr .ind .prop) Psi X,
        show tapp (some ⟨.arr .ind .prop, Psi X⟩) (some ⟨.ind, s 0⟩) = some ⟨.prop, Psi X (s 0)⟩ from tapp_same (a := .ind) (b := .prop) (Psi X) (s 0)]
      exact .rfl
    show (∃ X : Nat → Prop, EqM (one .ind 1) X ∧ taccepts _) ↔ _
    exact ⟨fun ⟨X, _, h⟩ => ((step X).mp h).1, fun h => ⟨fun y => y ≤ s 0, initial_admitted _, (step _).mpr ⟨h, fun _ => .rfl⟩⟩⟩
  have nm : ∀ u, NMat G u → WComp .strict G u := by rintro u ⟨h, _, m⟩; exact .mk h.wf h.ty ⟨m, h.ord⟩
  exact ⟨hist_embed (.ax (.inl (launder_order hz))), fun d => no (NTrace.toR hG (fun _ h => .ax (.inl (nm _ h))) d), fun d => no (NTrace.toR hG (fun _ h => .ax (h.imp (nm _) id)) d)⟩

/-- At three individuals the readings differ under ∗12·1 and ∗12·11 for expressions
    (CC-069), here too. -/
theorem n_readings_part {z : Nat} (hG : WFC G) (hz : G z = some (.pred (inds 4) 1)) :
    NTrace G (NHist G .order .expressions [1, 2]) (compN (inds 3) 1 (dom3 z)) ∧ ¬ NTrace G (NHist G .strict .expressions [1, 2]) (compN (inds 3) 1 (dom3 z)) := by
  refine ⟨hist_embed (.ax (.inl (dom3_order hz))), fun d => general_separate hG hz (NTrace.toR hG ?_ d)⟩
  rintro u (h | ⟨k, m, h⟩)
  · cases h with | mk a _ c => exact .ax (.inl (.matrix a c))
  · cases h with
    | mk l a t =>
      refine .ax (.inr ⟨k, ?_, .mk l (allA_wf a) (qtyped_wf.mp (qtyped_mono (fun _ => top_wf) t))⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega

/-! ## 5. The hierarchy of arities (CC-096) -/

theorem nhist_upto (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {u : RF} (d : NTrace G (NHist G c r ks) u) : RTrace G (UpTo G k) u := by
  refine NTrace.toR hG ?_ d
  rintro w (h | ⟨i, m, h⟩)
  · have : NComp G w → RTrace G (UpTo G k) w := fun h => by cases h with | mk a _ _ => exact .ax (.inl (.mk a))
    cases c with
    | off => exact h.elim
    | strict => exact this (nmat_ncomp h)
    | order => exact this h
  · have : NERed G i w → RTrace G (UpTo G k) w := fun h => by
      cases h with | mk e a t => exact sred_upto hG rich (l i m) (.mk e (allA_wf a) (qtyped_wf.mp (qtyped_mono (fun _ => top_wf) t)))
    cases r with
    | letters => exact this (nletters_expressions h)
    | expressions => exact this h
/-- Reducibility up to k arguments does not give it at k+1. -/
theorem n_arity_survives (hG : WFC G) (rich : Rich G) {c : CompMode} {r : RedMode} {ks : List Nat} {k : Nat} (l : ∀ i ∈ ks, i ≤ k) {y n : Nat}
    (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) : ¬ NTrace G (NHist G c r ks) (redN (inds (k+1)) y) := fun d =>
  arity_strict k hG hy hn (nhist_upto hG rich l d)

theorem nhist_closed (hG : WFC G) (c : CompMode) (ks : List Nat) : Closed TopPred G (NHist G c .expressions ks) := by
  have ok : ∀ {as : Args} {p : RF}, AllA TopPred as → QTyped TopPred G (pushN as rnil) p → QOk TopPred G (compN as (maxOrder as + 1) p) := fun {as p} a t => by
    have un : ∀ (as : Args) {s : Action} {B D : RCtx}, RMaps s G B D → RMaps (undN (lenA as) s) G (pushN as B) (pushN as D) := fun as => undN_maps as
    have x := qtyped_apply (un as (weak_rmaps (G := G) (.pred as (maxOrder as + 1)) rnil)) t
    have y : QTyped TopPred G (pushN as (rpush (.pred as (maxOrder as + 1)) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
    have al : ∀ {as : Args} {B : RCtx} {p : RF}, AllA TopPred as → QTyped TopPred G (pushN as B) p → QTyped TopPred G B (allN as p) := fun {as} => by
      induction as using Args.rec (motive_1 := fun _ => True) with
      | ind => trivial
      | pred => trivial
      | nil => exact fun _ h => h
      | cons a r _ ih => exact fun a h => ⟨a.1, ih a.2 h⟩
    exact ⟨⟨allA_wf a, rfl⟩, al a ⟨⟨x, y⟩, y, x⟩⟩
  constructor
  · rintro u (h | ⟨k, _, h⟩)
    · have : NComp G u → QOk TopPred G u := fun h => by cases h with | mk _ a t => exact ok a t
      cases c with
      | off => exact h.elim
      | strict => exact this (nmat_ncomp h)
      | order => exact this h
    · cases h with | mk _ a t => exact ok a t
  · rintro u (h | ⟨k, m, h⟩) r hr
    · refine .ax (.inl ?_)
      cases c with
      | off => exact h.elim
      | strict =>
        cases h with
        | mk h a k =>
          rw [ren_compN]
          have w := wfc_pushN h.wf.1 wfc_nil
          have j := order_preserved hG w w (renA_maps hr _) h.ty
          exact .mk ⟨h.wf, j.1, j.2 ▸ h.ord⟩ a (matrix_apply k)
      | order =>
        cases h with
        | mk h a k =>
          rw [ren_compN]
          have w := wfc_pushN h.wf.1 wfc_nil
          have j := order_preserved hG w w (renA_maps hr _) h.ty
          exact .mk ⟨h.wf, j.1, j.2 ▸ h.ord⟩ a (qtyped_apply (renA_maps hr _) k)
    · cases h with
      | mk l a t => rw [ren_compN]; exact .ax (.inr ⟨k, m, .mk l a (qtyped_apply (renA_maps hr _) t)⟩)

/-- Reducibility at k+1 arguments gives it at k, with strict comprehension. -/
theorem n_descend (hG : WFC G) (rich : Rich G) {k : Nat} {u : RF} (h : NERed G k u) : NTrace G (NHist G .strict .expressions [k+1]) u := by
  have cl := nhist_closed (G := G) hG .strict [k+1]
  have qu : QOk TopPred G u := (nhist_closed (G := G) hG .off [k]).ok u (.inr ⟨k, .head _, h⟩)
  cases h with
  | @mk as p l a t =>
    subst l
    refine complete (fun a h => rich a (top_wf h)) cl qu fun M v σ m ρ => ?_
    let bs : Args := .cons .ind as
    have mo : maxOrder bs = maxOrder as := Nat.max_eq_right (Nat.zero_le _)
    have ab : AllA TopPred bs := ⟨trivial, a⟩
    have wa := allA_wf a
    obtain ⟨x, _, hx⟩ := rich .ind trivial 0
    obtain ⟨f, f1, hf⟩ := rich (.pred bs (maxOrder bs + 1)) ⟨allA_wf ab, Nat.lt_succ_self _⟩ (x+1)
    have h1 := v _ (.inr ⟨_, .head _, .mk (as := bs) (p := rapply (undN (lenA as) weak) p) rfl ab (qtyped_apply (undN_maps as (weak_rmaps _ _)) t)⟩) σ m ρ
    obtain ⟨F, sF, h1⟩ := (tru_compN σ ρ).mp h1
    have h2 := (agS_lift as (s := weak) (ρ' := scons (σ x) ρ) (ρ := ρ) ⟨fun _ => rfl, fun _ => rfl⟩).mp (h1 _ (m x _ hx))
    let σ' : Nat → M.D := fun i => if i = f then F else σ i
    have m' : M.Mod G σ' := mod_update m hf sF
    have tf : RHas G rnil (app (free f) (free x)) (.pred as (maxOrder bs + 1)) := .ap (.var hf) (.var hx)
    have ad : AdmissibleN G as (maxOrder as + 1) (.atom (sp (lenA as) (app (free f) (free x)))) := by
      refine ⟨⟨wa, Nat.lt_succ_self _⟩, ⟨_, sp_has as (has_cl (cl_app _ _) tf)⟩, sp_ord as (B := rnil) (Nat.le_succ _) ?_⟩
      simp only [ordT, look, hf, hx]
      exact Nat.max_le.mpr ⟨by show maxOrder bs + 1 ≤ _; omega, Nat.zero_le _⟩
    obtain ⟨g, sg, h3⟩ := (tru_compN σ' ρ).mp (v _ (.inl (.mk ad a trivial)) σ' m' ρ)
    have st : M.Still σ' (lenA as) (app (free f) (free x)) (M.app F (σ x)) ρ := fun l _ => by
      show M.app (σ' f) (σ' x) = _
      simp [σ', show x ≠ f by omega]
    exact (tru_compN σ ρ).mpr ⟨g, sg, agS_coS h2 ((agS_sp as st).mp h3)⟩

/-- **The chain for expressions is the same without the hereditary clause**:
    A0 < A < B < C = D, and D is not reducibility at three arguments. -/
theorem n_expression_chain (hG : WFC G) (rich : Rich G) {x y f g h : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (ne : x ≠ y)
    (hf : G f = some (one .ind 2)) (hg : G g = some (two .ind .ind 2)) (hh : G h = some (.pred (inds 3) 2)) (c : CompMode) :
    (¬ NTrace G None' (symF .ind x y) ∧ NTrace G (NHist G .strict .expressions []) (symF .ind x y)) ∧
    (¬ NTrace G (NHist G c .expressions []) (redN (inds 1) f) ∧ NTrace G (NHist G c .expressions [1]) (redN (inds 1) f)) ∧
    (¬ NTrace G (NHist G c .expressions [1]) (redN (inds 2) g) ∧ NTrace G (NHist G c .expressions [2]) (redN (inds 2) g)) ∧
    (∀ u, NTrace G (NHist G .strict .expressions [2]) u ↔ NTrace G (NHist G .strict .expressions [1, 2]) u) ∧
    ¬ NTrace G (NHist G c .expressions [1, 2]) (redN (inds 3) h) := by
  have old := expression_chain hG rich hx hy ne hf hg hh c
  refine ⟨⟨fun d => old.1.1 ?_, hist_embed old.1.2⟩, ⟨n_arity_survives (k := 0) hG rich (by simp) hf (Nat.le_refl _), hist_embed old.2.1.2⟩,
    ⟨n_arity_survives (k := 1) hG rich (by simp) hg (Nat.le_refl _), hist_embed old.2.2.1.2⟩, fun u => ⟨fun d => d.mono (fun _ => id) fun _ h => .ax (nhist_mono (by simp) h), fun d => d.mono (fun _ => id) ?_⟩,
    n_arity_survives (k := 2) hG rich (by simp) hh (Nat.le_refl _)⟩
  · have cl : Closed Predicative G (Hist G .off .expressions []) := hist_closed hG _ _ _
    have s : HTrace G (Hist G .strict .expressions []) (symF .ind x y) := old.1.2
    have o : QOk Predicative G (symF .ind x y) := ⟨q_ident (a := .ind) trivial (.var hx) (.var hy), q_ident (a := .ind) trivial (.var hy) (.var hx)⟩
    exact qtrace_predicative.mp (conservative (fun a h => rich a (predicative_wf a h)) cl o (d.mono (fun _ => id) fun _ h => h.elim))
  · rintro w (h | ⟨k, m, h⟩)
    · exact .ax (.inl h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with e | e <;> subst e
      · exact n_descend hG rich h
      · exact .ax (.inr ⟨2, .head _, h⟩)

end M3

#print axioms M3.predicativeA_all
#print axioms M3.allA_mono
#print axioms M3.allA_wf
#print axioms M3.hereditary_largest
#print axioms M3.hereditary_largestA
#print axioms M3.hereditary_closed
#print axioms M3.allN_binds
#print axioms M3.instance_binds
#print axioms M3.no_instance
#print axioms M3.matrix_qtyped
#print axioms M3.nmat_ncomp
#print axioms M3.nletters_expressions
#print axioms M3.nhist_mono
#print axioms M3.hist_nhist
#print axioms M3.hist_embed
#print axioms M3.NTrace.toR
#print axioms M3.vcomp_strict
#print axioms M3.vcomp_order
#print axioms M3.vcomp_free
#print axioms M3.wcomp_order
#print axioms M3.order_conservative_all
#print axioms M3.matrix_conservative_all
#print axioms M3.reducibility_conservative_all
#print axioms M3.nonhereditary_conservative
#print axioms M3.wider_language
#print axioms M3.n_strict_order
#print axioms M3.n_readings_part
#print axioms M3.nhist_upto
#print axioms M3.n_arity_survives
#print axioms M3.nhist_closed
#print axioms M3.n_descend
#print axioms M3.n_expression_chain
