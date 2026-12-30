import Research.M3.Star23
/-
CC-160, CC-161, CC-162 · Relations as incomplete symbols in ∗23: types, order of the arguments, substitution
and scope.
Experimental, AI-drafted, provisional. Codex's reviews of December 2026 read part of this round's records and Lean text, without running Lean; nothing here is independently verified.

The language and its elimination are those of `Classes`, where `cls as ψ f` has a list `as` of argument types.
Nothing is added for ∗23. This file proves for two arguments, written out, what is proved there for every list,
and what is asked of relations in particular:

  `rel_typed_iff`      "f{x̂ŷψ(x,y)}" is significant exactly when ψ is, for x of type a and y of type b, and f is
  `xRy_typed_iff`      so "xRy" is, and nothing is lost in the elimination: from the formula of the calculus
                       one gets back the type of ψ (`untype`)
  `rel_subst`          elimination commutes with every substitution, so that no variable is captured
  `xRy_subst` …        the same for "xRy", ⋐, ∩̇, ⊍ and ∸
  `xRy_at`             "xRy" at names x, y, in primitive terms: x is the first argument
  `rel_inside`         relations in the determining function, or in f, may be eliminated first
  `two_symbols`        two relations (or a class and a relation) in one formula may be eliminated in either order
  `turn_turn`, `turn_typed`  the two arguments exchanged
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {M : Str}
local notation "TY" => QTyped Predicative

/-! ## 1. Types -/

/-- What `CTyped` says for a relation. -/
theorem rel_typed_iff {a b : RTy} {B : RCtx} {ψ f : RF} : CTyped G B (.cls (A2 a b) (.base ψ) (.base f)) ↔
    (Predicative a ∧ Predicative b) ∧ TY G (rpush b (rpush a B)) ψ ∧ TY G (rpush (cl (A2 a b)) B) f :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, h.2.2⟩, fun h => ⟨pa2 h.1.1 h.1.2, h.2.1, h.2.2⟩⟩
/-- The formula of the calculus is then significant. -/
theorem rel_elim_typed {a b : RTy} {B : RCtx} {ψ f : RF} (pa : Predicative a) (pb : Predicative b) (h : TY G (rpush b (rpush a B)) ψ) (k : TY G (rpush (cl (A2 a b)) B) f) :
    TY G B (ClR a b ψ f) := cel_typed (rel_typed_iff.mpr ⟨⟨pa, pb⟩, h, k⟩)
/-- A renaming of apparent variables does not hide a failure of type. -/
theorem untype_t {B D : RCtx} (r : Nat → Nat) (hr : ∀ i, D (r i) = B i) : ∀ (t : T) {a : RTy}, RHas G D (ren r t) a → RHas G B t a
  | .free _, _, .var e => .var e
  | .bound i, _, .idx e => .idx ((hr i).symm.trans e)
  | .app f u, _, .ap h k => .ap (untype_t r hr f h) (untype_t r hr u k)
theorem act_ren (r : Nat → Nat) {s : Action} (h : ∀ z, s.name z = free z) (k : ∀ i, s.idx i = bound (r i)) : ∀ {t : T} {G D : RCtx} {a : RTy}, RHas G D (act s t) a → act s t = ren r t
  | .free z, _, _, _, _ => h z
  | .bound i, _, _, _, _ => k i
  | .app _ _, _, _, _, .ap p q => congrArg₂ T.app (act_ren r h k p) (act_ren r h k q)
theorem untype : ∀ (p : RF) {B D : RCtx} (r : Nat → Nat) {s : Action}, (∀ z, s.name z = free z) → (∀ i, s.idx i = bound (r i)) → (∀ i, D (r i) = B i) → TY G D (rapply s p) → TY G B p
  | .atom t, _, _, r, _, h, k, hr, ⟨n, d⟩ => ⟨n, untype_t r hr t (by have e := act_ren r h k d; rw [e] at d; exact d)⟩
  | .neg p, _, _, r, _, h, k, hr, d => untype p r h k hr d
  | .disj p q, _, _, r, _, h, k, hr, d => ⟨untype p r h k hr d.1, untype q r h k hr d.2⟩
  | .bind _ _ p, _, _, r, _, h, k, hr, d => ⟨d.1, untype p (fun | 0 => 0 | i+1 => r i + 1) (fun z => by show liftT _ = _; rw [h]; rfl)
      (fun i => by cases i with | zero => rfl | succ i => show liftT _ = _; rw [k]; rfl) (fun i => by cases i with | zero => rfl | succ i => exact hr i) d.2⟩
/-- A shift past the two arguments. -/
theorem untype2 {a b c : RTy} {B : RCtx} {ψ : RF} (h : TY G (rpush b (rpush a (rpush c B))) (lift2 ψ)) : TY G (rpush b (rpush a B)) ψ :=
  untype ψ (fun | 0 => 0 | 1 => 1 | i+2 => i+3) (fun _ => rfl) (fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl) (fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl) h
/-- **"xRy" is significant exactly when ψ(x,y) is**, x being of type a and y of type b. -/
theorem xRy_typed_iff {a b : RTy} (pa : Predicative a) (pb : Predicative b) {B : RCtx} {ψ : RF} : TY G (rpush b (rpush a B)) (inR a b ψ) ↔ TY G (rpush b (rpush a B)) ψ :=
  ⟨fun h => untype2 (untype2 (untype2 (c := cl (A2 a b)) (B := rpush b (rpush a B)) (((allN_untyped (as := A2 a b) (conj_typed h.2).1).2.1)))), in_typed (pa2 pa pb)⟩
where
  conj_typed {B : RCtx} {p q : RF} (h : TY G B (.conj p q)) : TY G B p ∧ TY G B q := h
  allN_untyped : ∀ {as : Args} {B : RCtx} {p q : RF}, TY G B (allN as (.iff p q)) → TY G (pushN as B) p ∧ TY G (pushN as B) q ∧ True
    | .nil, _, _, _, h => ⟨h.1.1, h.1.2, trivial⟩
    | .cons _ r, _, _, _, h => allN_untyped (as := r) h.2
/-- So R ∩̇ S, R ⊍ S and R ⋐ S are significant only for relations of the same types. -/
theorem same_types {a b : RTy} (pa : Predicative a) (pb : Predicative b) {ψ χ : RF} :
    (TY G (rpush b (rpush a rnil)) (capR a b ψ χ) ↔ TY G (rpush b (rpush a rnil)) ψ ∧ TY G (rpush b (rpush a rnil)) χ) ∧
    (TY G (rpush b (rpush a rnil)) (cupR a b ψ χ) ↔ TY G (rpush b (rpush a rnil)) ψ ∧ TY G (rpush b (rpush a rnil)) χ) ∧
    (TY G (rpush b (rpush a rnil)) (negR a b ψ) ↔ TY G (rpush b (rpush a rnil)) ψ) ∧
    (TY G rnil (SubR a b ψ χ) ↔ TY G (rpush b (rpush a rnil)) ψ ∧ TY G (rpush b (rpush a rnil)) χ) := by
  have i := @xRy_typed_iff G a b pa pb rnil ψ
  have j := @xRy_typed_iff G a b pa pb rnil χ
  exact ⟨and_congr i j, and_congr i j, i, ⟨fun h => ⟨i.mp h.2.2.1, j.mp h.2.2.2⟩, fun h => ⟨pa, pb, i.mpr h.1, j.mpr h.2⟩⟩⟩

/-! ## 2. Substitution -/

/-- **Substitution in "f{x̂ŷψ(x,y)}"** may be made before the relation is eliminated or after: x̂ and ŷ bind in ψ, and the
    φ that ∗21·01 brings in binds in f only. -/
theorem rel_subst (a b : RTy) (ψ f : RF) (s : Action) : rapply s (ClR a b ψ f) = ClR a b (rapply (under (under s)) ψ) (rapply (under s) f) :=
  (cel_apply (.cls (A2 a b) (.base ψ) (.base f)) s).symm
theorem xRy_subst (a b : RTy) (ψ : RF) (s : Action) : rapply (under (under s)) (inR a b ψ) = inR a b (rapply (under (under s)) ψ) := apply_inC (A2 a b) s ψ
theorem sub_subst (a b : RTy) (ψ χ : RF) (s : Action) : rapply s (SubR a b ψ χ) = SubR a b (rapply (under (under s)) ψ) (rapply (under (under s)) χ) := by
  show RF.all a (.all b (.imp (rapply _ (inR a b ψ)) (rapply _ (inR a b χ)))) = _
  rw [xRy_subst, xRy_subst]; rfl
theorem ops_subst (a b : RTy) (ψ χ : RF) (s : Action) :
    rapply (under (under s)) (capR a b ψ χ) = capR a b (rapply (under (under s)) ψ) (rapply (under (under s)) χ) ∧
    rapply (under (under s)) (cupR a b ψ χ) = cupR a b (rapply (under (under s)) ψ) (rapply (under (under s)) χ) ∧
    rapply (under (under s)) (negR a b ψ) = negR a b (rapply (under (under s)) ψ) := by
  have e := xRy_subst a b ψ s; have e' := xRy_subst a b χ s
  refine ⟨?_, ?_, ?_⟩
  · show RF.conj (rapply _ (inR a b ψ)) (rapply _ (inR a b χ)) = _; rw [e, e']
  · show RF.disj (rapply _ (inR a b ψ)) (rapply _ (inR a b χ)) = _; rw [e, e']
  · show RF.neg (rapply _ (inR a b ψ)) = _; rw [e]
/-- **"xRy" at names**, in primitive terms: (∃φ) : φ!(x,y) .≡ₓ,ᵧ. ψ(x,y) : φ!(x,y), the name x standing first. -/
theorem xRy_at (a b : RTy) (ψ : RF) (x y : Nat) : rat2 x y (inR a b ψ) = ClR a b ψ (.atom (app (app (bound 0) (free x)) (free y))) := by
  have h : ∀ p : RF, rapply (under (under (openA (free y)))) (rapply (under (under (under (openA (free x))))) (lift2 (lift2 p))) = p := fun p => by
    let d : Action := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩
    have e1 : lift2 (lift2 p) = rapply d p := rapply_then (⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩ : Then (under (under weak)) (under (under weak)) d)
    have e2 : rapply (under (under (under (openA (free x))))) (rapply d p) = rapply (under (under weak)) p :=
      rapply_then (⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩ : Then d (under (under (under (openA (free x))))) (under (under weak)))
    rw [e1, e2]
    exact open_lN (A2 a b) y p
  show rat y (rapply (under (openA (free x))) (ClR a b (lift2 (lift2 ψ)) (.atom (app (app (bound 0) (bound 2)) (bound 1))))) = _
  rw [rel_subst]
  show rat y (ClR a b _ (.atom (app (app (bound 0) (free x)) (bound 1)))) = _
  rw [show rat y (ClR a b _ _) = _ from rel_subst a b _ _ (openA (free y)), h]
  rfl

/-! ## 3. Several incomplete symbols -/

/-- A relation inside the determining function of another, or inside f, may be eliminated first. -/
theorem rel_inside (a b : RTy) (ψ f : CF) : cel (.cls (A2 a b) ψ f) = ClR a b (cel ψ) (cel f) := cel_inside (A2 a b) ψ f
/-- **Two symbols in one formula**, f{x̂ŷψ, x̂ŷχ} (or one a class): which has the larger scope makes no difference *between the
    two of them*, both having the whole formula for scope. No premiss: this is logic, like ∗14·113. In f the first is bound 1. -/
theorem two_symbols (rich : Rich G) (cc : Closed Predicative G Ax) {as bs : Args} (pa : PredicativeA as) (pb : PredicativeA bs) {ψ χ f : RF}
    (h : TY G (pushN as rnil) ψ) (k : TY G (pushN bs rnil) χ) (hf : TY G (rpush (cl bs) (rpush (cl as) rnil)) f) :
    CThm G Ax (.iff (.cls as (.base ψ) (.cls bs (.base (lN bs χ)) (.base f))) (.cls bs (.base χ) (.cls as (.base (lN as ψ)) (.base (exch f))))) := by
  have ex : TY G (rpush (cl as) (rpush (cl bs) rnil)) (exch f) := qtyped_apply ⟨fun _ _ => .var, fun i c e => by
    match i with
    | 0 => exact .idx e
    | 1 => exact .idx e
    | _+2 => cases e⟩ hf
  have l : CTyped G rnil (.cls as (.base ψ) (.cls bs (.base (lN bs χ)) (.base f))) := ⟨pa, h, pb, q_lN k _, hf⟩
  have r : CTyped G rnil (.cls bs (.base χ) (.cls as (.base (lN as ψ)) (.base (exch f)))) := ⟨pb, k, pa, q_lN h _, ex⟩
  refine c_valid rich cc ⟨⟨l, r⟩, r, l⟩ fun M v σ m ρ => (c_iff _ _ _ _).mpr ?_
  have sw : ∀ g u, M.tru σ (exch f) (scons g (scons u ρ)) ↔ M.tru σ f (scons u (scons g ρ)) := fun g u =>
    tru_apply ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
  constructor
  · rintro ⟨g, sg, e, u, su, e', t⟩
    exact ⟨u, su, (agS_lN bs σ ρ g u χ).mp e', g, sg, (agS_lN as σ ρ u g ψ).mpr e, (sw g u).mpr t⟩
  · rintro ⟨u, su, e', g, sg, e, t⟩
    exact ⟨g, sg, (agS_lN as σ ρ u g ψ).mp e, u, su, (agS_lN bs σ ρ g u χ).mpr e', (sw g u).mp t⟩

/-! ## 4. The two arguments exchanged -/

theorem turn_turn (ψ : RF) : turn (turn ψ) = ψ :=
  (rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans (rapply_same ψ _ (fun _ => rfl) fun _ => rfl)
/-- If R relates things of type a to things of type b, then R turned about relates things of type b to things of type a. -/
theorem turn_typed {a b : RTy} {B : RCtx} {ψ : RF} : TY G (rpush b (rpush a B)) ψ ↔ TY G (rpush a (rpush b B)) (turn ψ) := by
  have go : ∀ {a b : RTy} {p : RF}, TY G (rpush b (rpush a B)) p → TY G (rpush a (rpush b B)) (turn p) := fun h => qtyped_apply ⟨fun _ _ => .var, fun i c e => by
    match i with
    | 0 => exact .idx e
    | 1 => exact .idx e
    | _+2 => exact .idx e⟩ h
  exact ⟨go, fun h => by have := go h; rwa [turn_turn] at this⟩
end M3

#print axioms M3.rel_typed_iff
#print axioms M3.rel_elim_typed
#print axioms M3.untype_t
#print axioms M3.act_ren
#print axioms M3.untype
#print axioms M3.untype2
#print axioms M3.xRy_typed_iff
#print axioms M3.same_types
#print axioms M3.rel_subst
#print axioms M3.xRy_subst
#print axioms M3.sub_subst
#print axioms M3.ops_subst
#print axioms M3.xRy_at
#print axioms M3.rel_inside
#print axioms M3.two_symbols
#print axioms M3.turn_turn
#print axioms M3.turn_typed
