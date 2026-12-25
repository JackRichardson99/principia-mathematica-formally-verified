import Research.M3.ClassTheorems
/-
CC-111, CC-113, CC-115 · Where the premisses of ∗20 and ∗21 come from, and that they are
needed.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

* `Mem` (so `Leib`) for classes and for binary relations: from strict comprehension with
  no reducibility (`mem_strict_1`, `mem_strict_2`), or from ∗12·1 for expressions with no
  comprehension (`mem_expressions_1`, `mem_expressions_2`). It is **∗12·1**, one
  argument, for relations also: the argument is the relation.
* `RedAt as ψ`: ∗12·1 for expressions if as has one member, ∗12·11 if it has two
  (`red_expressions`). For function letters and for matrices see `red_letter`, `red_matrix`.

Needed: `need_red` takes RedAt ψ back from ∗20·12 ·13 ·15 ·151 ·2, and `need_leib` takes
Leib back from ∗20·14 (and so ·15), `need_leib_18` from ∗20·18.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str} {a b : RTy}
local notation "TY" => QTyped Predicative

/-! ## 1. ∗12·1 and ∗12·11 at ψ -/

section Red
variable {as : Args} (pa : PredicativeA as)
include pa
theorem red_expressions {ψ : RF} (hψ : TY G (pushN as rnil) ψ) {c : CompMode} {ks : List Nat} (k : lenA as ∈ ks) : RedAt G (Hist G c .expressions ks) as ψ :=
  have h := qtyped_predicative.mp hψ
  .ax (.inr ⟨_, k, .mk rfl pa h.1 h.2⟩)
/-- ψ a function letter, of any order: ∗12·1 as PM print it. -/
theorem red_letter {y n : Nat} (hy : G y = some (.pred as n)) {c : CompMode} {ks : List Nat} (k : lenA as ∈ ks) : RedAt G (Hist G c .letters ks) as (.atom (sp (lenA as) (free y))) := by
  have h : HTrace G (Hist G c .letters ks) (redN as y) := .ax (.inr ⟨_, k, .mk rfl pa hy⟩)
  rw [redN_eq, ← comp_closed (t := free y) trivial] at h; exact h
/-- ψ a matrix whose constituents have orders at most that of a predicative function: no
    reducibility. -/
theorem red_matrix {ψ : RF} (h : AdmissibleN G as (maxOrder as + 1) ψ) (mm : Matrix ψ) {r : RedMode} {ks : List Nat} : RedAt G (Hist G .strict r ks) as ψ := .ax (.inl (.mk h pa mm))
/-- ψ itself predicative: nothing is assumed. -/
theorem red_predicative (rich : Rich G) (cc : Closed Predicative G Ax) {y : Nat} (hy : G y = some (cl as)) : RedAt G Ax as (.atom (sp (lenA as) (free y))) := by
  have t : TY G (pushN as rnil) (.atom (sp (lenA as) (free y))) := ⟨_, sp_has as (.var hy)⟩
  refine c_valid (c := .base (compN as (maxOrder as + 1) _)) rich cc ?_ fun M v σ m ρ => (tru_compN σ ρ).mpr ⟨_, m y _ hy, (agS_sp as (still_free σ ρ _ y)).mpr (co_refl _ _)⟩
  have c := cv_typed (G := G) as rnil; have l := q_lN (as := as) t (cl as)
  exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
end Red

/-! ## 2. `Mem` -/

abbrev A1 (a : RTy) : Args := .cons a .nil
abbrev A2 (a b : RTy) : Args := .cons a (.cons b .nil)
theorem pa1 (pa : Predicative a) : PredicativeA (A1 a) := ⟨pa, trivial⟩
theorem pa2 (pa : Predicative a) (pb : Predicative b) : PredicativeA (A2 a b) := ⟨pa, pb, trivial⟩
theorem memF_typed1 (pa : Predicative a) (s : Bool) : TY G rnil (memF s (A1 a)) := by
  have q := cl_pred (pa1 pa)
  have t : TY G (rpush (cl (A1 a)) (rpush (P1 (cl (A1 a))) (rpush a rnil))) (sgn s (.atom (app (bound 0) (bound 2)))) := by cases s <;> exact ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  have u : TY G (rpush (cl (A1 a)) (rpush (P1 (cl (A1 a))) (rpush a rnil))) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨pa, pred_one q, q, ⟨t, u⟩, u, t⟩
theorem memF_typed2 (pa : Predicative a) (pb : Predicative b) (s : Bool) : TY G rnil (memF s (A2 a b)) := by
  have q := cl_pred (pa2 pa pb)
  have t : TY G (rpush (cl (A2 a b)) (rpush (P1 (cl (A2 a b))) (rpush b (rpush a rnil)))) (sgn s (.atom (app (app (bound 0) (bound 3)) (bound 2)))) := by cases s <;> exact ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩
  have u : TY G (rpush (cl (A2 a b)) (rpush (P1 (cl (A2 a b))) (rpush b (rpush a rnil)))) (.atom (app (bound 1) (bound 0))) := ⟨_, .ap (.idx rfl) (.idx rfl)⟩
  exact ⟨pa, pb, pred_one q, q, ⟨t, u⟩, u, t⟩
theorem tru_sgn (σ ρ : Nat → M.D) (s : Bool) (p : RF) : M.tru σ (sgn s p) ρ ↔ if s then M.tru σ p ρ else ¬ M.tru σ p ρ := by cases s <;> exact .rfl
/-- `Mem` from comprehension at "φ!x" and "∼φ!x", as functions of φ. -/
theorem mem_of_1 (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a)
    (h : ∀ x, G x = some a → ∀ s, HTrace G Ax (comp (cl (A1 a)) (order (cl (A1 a)) + 1) (sgn s (.atom (app (bound 0) (free x)))))) : Mem G Ax (A1 a) := fun s =>
  d_valid (d := .base (memF s (A1 a))) rich cc (memF_typed1 pa s) fun M v σ m ρ => (mem_read s (A1 a) (bound 0) ρ id fun _ _ _ _ => rfl).mpr <| by
    obtain ⟨x, _, hx⟩ := rich a (predicative_wf _ pa) 0
    intro v1 s1
    obtain ⟨F, sF, k⟩ := v _ (h x hx s) _ (mod_update m hx s1) ρ
    refine ⟨F, sF, fun g sg => ?_⟩
    have := (tru_iff _ _ _ _).mp (k g sg)
    rw [tru_lift1, tru_sgn] at this
    simpa [Str.tru, Str.val, scons] using this
theorem mem_of_2 (rich : Rich G) (cc : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b)
    (h : ∀ x y, G x = some a → G y = some b → ∀ s, HTrace G Ax (comp (cl (A2 a b)) (order (cl (A2 a b)) + 1) (sgn s (.atom (app (app (bound 0) (free x)) (free y)))))) : Mem G Ax (A2 a b) := fun s =>
  d_valid (d := .base (memF s (A2 a b))) rich cc (memF_typed2 pa pb s) fun M v σ m ρ => (mem_read s (A2 a b) (bound 0) ρ id fun _ _ _ _ => rfl).mpr <| by
    obtain ⟨x, _, hx⟩ := rich a (predicative_wf _ pa) 0
    obtain ⟨y, y1, hy⟩ := rich b (predicative_wf _ pb) (x+1)
    have ne : x ≠ y := by omega
    intro v1 s1 v2 s2
    obtain ⟨F, sF, k⟩ := v _ (h x y hx hy s) _ (mod_update (mod_update m hx s1) hy s2) ρ
    refine ⟨F, sF, fun g sg => ?_⟩
    have := (tru_iff _ _ _ _).mp (k g sg)
    rw [tru_lift1, tru_sgn] at this
    simpa [Str.tru, Str.val, scons, ne] using this

section Hist
variable (hG : WFC G) (rich : Rich G) (pa : Predicative a) (pb : Predicative b)
include hG rich pa
theorem mem_expressions_1 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : Mem G (Hist G c .expressions ks) (A1 a) :=
  mem_of_1 rich (hist_closed hG _ _ _) pa fun x hx s => by
    rw [comp_one]
    exact red_expressions (as := A1 (cl (A1 a))) (pa1 (cl_pred (pa1 pa))) (by cases s <;> exact ⟨_, .ap (.idx rfl) (.var hx)⟩) k
theorem mem_strict_1 {r : RedMode} {ks : List Nat} : Mem G (Hist G .strict r ks) (A1 a) :=
  mem_of_1 rich (hist_closed hG _ _ _) pa fun x hx s => by
    rw [comp_one]
    have p := pa1 (cl_pred (pa1 pa))
    have o : max (order (cl (A1 a))) (look G x) ≤ maxOrder (A1 (cl (A1 a))) + 1 := by
      simp only [look, hx]
      show max (max (order a) 0 + 1) (order a) ≤ max (max (order a) 0 + 1) 0 + 1
      omega
    exact red_matrix p ⟨⟨predicativeA_wf _ p, Nat.lt_succ_self _⟩, by cases s <;> exact ⟨_, .ap (.idx rfl) (.var hx)⟩, by cases s <;> exact o⟩ (by cases s <;> trivial)
include pb
theorem mem_expressions_2 {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) : Mem G (Hist G c .expressions ks) (A2 a b) :=
  mem_of_2 rich (hist_closed hG _ _ _) pa pb fun x y hx hy s => by
    rw [comp_one]
    exact red_expressions (as := A1 (cl (A2 a b))) (pa1 (cl_pred (pa2 pa pb))) (by cases s <;> exact ⟨_, .ap (.ap (.idx rfl) (.var hx)) (.var hy)⟩) k
theorem mem_strict_2 {r : RedMode} {ks : List Nat} : Mem G (Hist G .strict r ks) (A2 a b) :=
  mem_of_2 rich (hist_closed hG _ _ _) pa pb fun x y hx hy s => by
    rw [comp_one]
    have p := pa1 (cl_pred (pa2 pa pb))
    have o : max (max (order (cl (A2 a b))) (look G x)) (look G y) ≤ maxOrder (A1 (cl (A2 a b))) + 1 := by
      simp only [look, hx, hy]
      show max (max (max (order a) (max (order b) 0) + 1) (order a)) (order b) ≤ max (max (order a) (max (order b) 0) + 1) 0 + 1
      omega
    exact red_matrix p ⟨⟨predicativeA_wf _ p, Nat.lt_succ_self _⟩, by cases s <;> exact ⟨_, .ap (.ap (.idx rfl) (.var hx)) (.var hy)⟩, by cases s <;> exact o⟩ (by cases s <;> trivial)
end Hist

/-! ## 3. The premisses are needed -/

section Needed
variable (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {ψ : RF} (hψ : TY G (pushN as rnil) ψ)
include rich cc pa
include hψ in
/-- ∗12·1 (or ∗12·11) at ψ from ∗20·12, ·13, ·15, ·151, ·2 at ψ (∗21·…, for two arguments). -/
theorem need_red :
    (∀ f, CThm G Ax (.ex (cl as) (.conj (.base (fitF as ψ)) f)) → RedAt G Ax as ψ) ∧
    (CThm G Ax (.imp (.base (allN as (.iff ψ ψ))) (eqC as ψ ψ)) → RedAt G Ax as ψ) ∧
    (CThm G Ax (.iff (.base (allN as (.iff ψ ψ))) (eqC as ψ ψ)) → RedAt G Ax as ψ) ∧
    (CThm G Ax (.ex (cl as) (eqC as (lN as ψ) (cv as))) → RedAt G Ax as ψ) ∧
    (CThm G Ax (eqC as ψ ψ) → RedAt G Ax as ψ) := by
  have o : CTyped G rnil (.base (compN as (maxOrder as + 1) ψ)) := by
    have c := cv_typed (G := G) as rnil; have l := q_lN (as := as) hψ (cl as)
    exact ⟨cl_pred pa, allN_q pa ⟨⟨l, c⟩, c, l⟩⟩
  refine ⟨fun f d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, (g_2 rich cc pa hψ).mp⟩ <;>
    refine c_valid (c := .base (compN as (maxOrder as + 1) ψ)) rich cc o fun M v σ m ρ => (tru_compN σ ρ).mpr ?_ <;>
    have h := (cel_true σ ρ _).mp (v _ d σ m ρ)
  · obtain ⟨g, sg, k⟩ := h
    exact ⟨g, sg, (tru_fit as σ ρ g ψ).mp ((c_conj _ _ _ _).mp k).1⟩
  · obtain ⟨g, sg, k, _⟩ := (sem_eqC as σ ρ ψ ψ).mp ((c_imp _ _ _ _).mp h ((tru_co as ρ ψ ψ).mpr (allS_all (fun _ => .rfl) as ρ)))
    exact ⟨g, sg, k⟩
  · obtain ⟨g, sg, k, _⟩ := (sem_eqC as σ ρ ψ ψ).mp (((c_iff _ _ _ _).mp h).mp ((tru_co as ρ ψ ψ).mpr (allS_all (fun _ => .rfl) as ρ)))
    exact ⟨g, sg, k⟩
  · obtain ⟨g, _, k⟩ := h
    obtain ⟨u, su, k, _⟩ := (sem_eqC as σ _ _ _).mp k
    exact ⟨u, su, (agS_lN as σ ρ g u ψ).mp k⟩
/-- φ = θ .⊃. φ!x ≡ₓ θ!x from ∗20·14, taken at predicative functions. -/
theorem need_leib (h : ∀ x y, G x = some (cl as) → G y = some (cl as) →
      CThm G Ax (.imp (eqC as (.atom (sp (lenA as) (free x))) (.atom (sp (lenA as) (free y)))) (.base (allN as (.iff (.atom (sp (lenA as) (free x))) (.atom (sp (lenA as) (free y)))))))) : Leib G Ax as :=
  c_valid (c := .base (leibF as)) rich cc (leibF_typed pa) fun M v σ m ρ => (tru_leib as σ ρ).mpr fun f sf g sg s => by
    have w := predicative_wf _ (cl_pred pa)
    obtain ⟨x, _, hx⟩ := rich _ w 0
    obtain ⟨y, y1, hy⟩ := rich _ w (x+1)
    have ne : x ≠ y := by omega
    have m' := mod_update (mod_update m hx sf) hy sg
    have k := (c_imp _ _ _ _).mp ((cel_true _ ρ _).mp (v _ (h x y hx hy) _ m' ρ))
    generalize hσ : (fun i => if i = y then g else (fun i => if i = x then f else σ i) i) = τ at *
    have ex : τ x = f := by rw [← hσ]; simp [ne]
    have ey : τ y = g := by rw [← hσ]; simp
    have k := k ((sem_eqC as τ ρ _ _).mpr ⟨f, sf, (agS_sp as (still_free τ ρ _ x)).mpr (by rw [ex]; exact co_refl _ _), g, sg, (agS_sp as (still_free τ ρ _ y)).mpr (by rw [ey]; exact co_refl _ _), s⟩)
    have k := (tru_co as ρ _ _).mp k
    have a1 : M.agS as (M.tru τ (.atom (sp (lenA as) (free x)))) f ρ := (agS_sp as (still_free τ ρ _ x)).mpr (by rw [ex]; exact co_refl _ _)
    have r : M.coS as (τ y) f := (agS_sp as (still_free τ ρ _ y)).mp (ag_change k a1)
    rw [ey] at r; exact co_symm r
/-- The same from ∗20·18, taken at the function "φ!x .≡ₓ. θ!x" of φ̂. -/
theorem need_leib_18 (h : ∀ x y, G x = some (cl as) → G y = some (cl as) →
      CThm G Ax (.imp (eqC as (.atom (sp (lenA as) (free x))) (.atom (sp (lenA as) (free y))))
        (.iff (.cls as (.base (.atom (sp (lenA as) (free x)))) (.base (fitF as (.atom (sp (lenA as) (free x))))))
              (.cls as (.base (.atom (sp (lenA as) (free y)))) (.base (fitF as (.atom (sp (lenA as) (free x))))))))) : Leib G Ax as :=
  need_leib rich cc pa fun x y hx hy => by
    have tx : TY G (pushN as rnil) (.atom (sp (lenA as) (free x))) := ⟨_, sp_has as (.var hx)⟩
    have ty : TY G (pushN as rnil) (.atom (sp (lenA as) (free y))) := ⟨_, sp_has as (.var hy)⟩
    refine c_valid rich cc ⟨t_eqC pa tx ty, q_co pa tx ty⟩ fun M v σ m ρ => (c_imp _ _ _ _).mpr fun e => ?_
    have k := (c_iff _ _ _ _).mp ((c_imp _ _ _ _).mp (c_sound (h x y hx hy) (fun w a => v w (.ax a)) m ρ) e)
    obtain ⟨f, sf, kf, _⟩ := (sem_eqC as σ ρ _ _).mp e
    obtain ⟨g, sg, kg, kg'⟩ := (sem_cl as σ ρ _ _).mp (k.mp ((sem_cl as σ ρ _ _).mpr ⟨f, sf, kf, (tru_fit as σ ρ f _).mpr kf⟩))
    exact (tru_co as ρ _ _).mpr (ag_two ((tru_fit as σ ρ g _).mp kg') kg)
end Needed
end M3

#print axioms M3.red_expressions
#print axioms M3.red_letter
#print axioms M3.red_matrix
#print axioms M3.red_predicative
#print axioms M3.pa1
#print axioms M3.pa2
#print axioms M3.memF_typed1
#print axioms M3.memF_typed2
#print axioms M3.tru_sgn
#print axioms M3.mem_of_1
#print axioms M3.mem_of_2
#print axioms M3.mem_expressions_1
#print axioms M3.mem_strict_1
#print axioms M3.mem_expressions_2
#print axioms M3.mem_strict_2
#print axioms M3.need_red
#print axioms M3.need_leib
#print axioms M3.need_leib_18
