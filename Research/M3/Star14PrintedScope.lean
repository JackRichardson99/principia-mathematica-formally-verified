import Research.M3.Star14PrintedB
/-
CC-099 · The printed demonstrations of ∗14, ·3 to ·34.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

∗14·242 is used at the functions p ∨ χx̂ and so on; it asks for ∗13·101 there, and that
comes from ∗13·101 at χ and ∗13·16 (`subs_dsub`).
For ∗14·3 see also `PropositionVariables.lean`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

section Scope
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ p : RF} (hφ : TY G (rpush a rnil) φ)
/-- The formula made from a pattern of ∼ and ∨. -/
def psub (s : Nat → RF) : PF → RF
  | .v i => s i
  | .n p => .neg (psub s p)
  | .d p r => .disj (psub s p) (psub s r)
theorem psub_typed {B : RCtx} {s : Nat → RF} (h : ∀ i, TY G B (s i)) : ∀ P : PF, TY G B (psub s P)
  | .v i => h i
  | .n p => psub_typed h p
  | .d p r => ⟨psub_typed h p, psub_typed h r⟩
theorem psub_rat (y : Nat) (s : Nat → RF) : ∀ P : PF, rat y (psub s P) = psub (fun i => rat y (s i)) P
  | .v _ => rfl
  | .n p => congrArg RF.neg (psub_rat y s p)
  | .d p r => by show RF.disj (rat y _) (rat y _) = RF.disj _ _; rw [psub_rat y s p, psub_rat y s r]
theorem psub_elim (s : Nat → DF) : ∀ P : PF, elim (dsub s P) = psub (fun i => elim (s i)) P
  | .v _ => rfl
  | .n p => congrArg RF.neg (psub_elim s p)
  | .d p r => by show RF.disj _ _ = _; rw [psub_elim s p, psub_elim s r]; rfl
include cl in
/-- "p ≡ q .⊃. f(p) ≡ f(q)", for the f that are truth-functions: ∗4·11·37. -/
theorem psub_ext {C : RF} (hC : OK G C) {s s' : Nat → RF} (h : ∀ i, OK G (s i)) (h' : ∀ i, OK G (s' i)) (d : ∀ i, Pr G Ax (.imp C (.iff (s i) (s' i)))) :
    ∀ P : PF, Pr G Ax (.imp C (.iff (psub s P) (psub s' P)))
  | .v i => d i
  | .n p => by
    have o := psub_typed h p; have o' := psub_typed h' p
    have k := psub_ext hC h h' d p
    show Pr G Ax (.imp C (.iff (.neg _) (.neg _)))
    exact line [k]
  | .d p r => by
    have o := psub_typed h p; have o' := psub_typed h' p; have u := psub_typed h r; have u' := psub_typed h' r
    have k := psub_ext hC h h' d p; have k' := psub_ext hC h h' d r
    show Pr G Ax (.imp C (.iff (.disj _ _) (.disj _ _)))
    exact line [k, k']
include cl pa in
/-- ∗13·101 at a truth-function of χx̂ and of propositions, from ∗13·101 at χ and ∗13·16. -/
theorem subs_psub (sy : HSymm G Ax a) {s : Nat → RF} (h : ∀ i, TY G (rpush a rnil) (s i)) (d : ∀ i, HSubs G Ax a (s i)) (P : PF) : HSubs G Ax a (psub s P) := fun {x y} hx hy => by
  refine qtrace_predicative.mp ?_
  have k := psub_ext (Ax := Ax) cl (C := ident' a x y) (by typ2) (s := fun i => rat x (s i)) (s' := fun i => rat y (s i)) (fun i => qrat_ok hx (h i)) (fun i => qrat_ok hy (h i)) (fun i => by
    have o1 := qrat_ok hx (h i); have o2 := qrat_ok hy (h i)
    exact line [qtrace_predicative.mpr (d i hx hy), qtrace_predicative.mpr (d i hy hx), cite16 cl sy hx hy]) P
  have o1 := qrat_ok hx (psub_typed h P); have o2 := qrat_ok hy (psub_typed h P)
  have e : ∀ z, rat z (psub s P) = psub (fun i => rat z (s i)) P := fun z => psub_rat z s P
  rw [← e x, ← e y] at k
  exact line [k]
theorem subs_const (_cl : Closed Predicative G Ax) (pa : Predicative a) (hp : OK G p) : HSubs G Ax a (rshift p) := fun {x y} hx hy => by
  refine qtrace_predicative.mp ?_
  show Pr G Ax (.imp _ (.imp (rat x (rshift p)) (rat y (rshift p))))
  rw [ratShift, ratShift]
  have cl := _cl
  exact line []
/-- χ at 0, propositions elsewhere. -/
abbrev one0 (χ : RF) (q : Nat → RF) : Nat → RF | 0 => χ | i+1 => q i
include rich cl pa hφ
/-- **∗14·3** as a schema, line by line. The premiss "p ≡ q .⊃. f(p) ≡ f(q)" is `psub_ext`. -/
theorem p14_3 (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) {q : Nat → RF} (hq : ∀ i, OK G (q i)) (P : PF) :
    Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P))
      (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P)))) := by
  have t := q_isThe pa hφ
  have oD : OK G (Ds a φ χ) := by typ2
  have e1 : elim (dsub (fun | 0 => .base χ | i+1 => .base (rshift (q i))) P) = psub (one0 χ fun i => rshift (q i)) P := by
    rw [psub_elim]; congr 1; funext i; cases i <;> rfl
  have e2 : elim (dsub (fun | 0 => .scope a (.base φ) (.base χ) | i+1 => .base (q i)) P) = psub (one0 (Ds a φ χ) q) P := by
    rw [psub_elim]; congr 1; funext i; cases i <;> rfl
  have h1 : ∀ i, TY G (rpush a rnil) (one0 χ (fun i => rshift (q i)) i) := fun i => by cases i with | zero => exact hχ | succ i => exact q_shift (hq i) a
  have h2 : ∀ i, OK G (one0 (Ds a φ χ) q i) := fun i => by cases i with | zero => exact oD | succ i => exact hq i
  have T := psub_typed h1 P; have T2 := psub_typed h2 P
  show Pr G Ax (.imp (.ex a (isThe a φ)) (.iff (Ds a φ (elim (dsub _ P))) (elim (dsub _ P))))
  rw [e1, e2]
  refine exE rich pa (by typ2) t fun b hb => ?_
  have o := ok_isN pa hφ hb
  have ob := qrat_ok hb hχ; have oT := qrat_ok hb T
  have l1 := p14_242 rich cl pa hφ sy hχ sχ hb
  -- (2)
  have l2 := psub_ext (Ax := Ax) cl o h2 (s' := fun i => rat b (one0 χ (fun i => rshift (q i)) i)) (fun i => qrat_ok hb (h1 i)) (fun i => by
    cases i with
    | zero => simp only [elim] at l1; show Pr G Ax (.imp _ (.iff (Ds a φ χ) (rat b χ))); exact line [l1]
    | succ i => have := hq i; show Pr G Ax (.imp _ (.iff (q i) (rat b (rshift (q i))))); rw [ratShift]; exact line []) P
  rw [← psub_rat] at l2
  -- (3)
  have l3 := p14_242 rich cl pa hφ sy T (subs_psub cl pa sy h1 (fun i => by cases i with | zero => exact sχ | succ i => exact subs_const cl pa (hq i)) P) hb
  simp only [elim] at l3
  generalize psub (one0 χ fun i => rshift (q i)) P = f at *
  generalize psub (one0 (Ds a φ χ) q) P = g at *
  exact line [l2, l3]

/-- The uniform plan of ∗14·31 to ·332: "always by means of ∗14·242, ∗10·23 and ∗14·11". -/
theorem by_242 (sy : HSymm G Ax a) {θ u : RF} (hθ : TY G (rpush a rnil) θ) (sθ : HSubs G Ax a θ) (hu : OK G u)
    (d : ∀ b, G b = some a → Pr G Ax (.imp (isN a φ b) (.iff (rat b θ) u))) : Pr G Ax (.imp (.ex a (isThe a φ)) (.iff (Ds a φ θ) u)) := by
  have t := q_isThe pa hφ
  refine exE rich pa (by typ2) t fun b hb => ?_
  have o := ok_isN pa hφ hb; have o' := qrat_ok hb hθ
  have l1 := p14_242 rich cl pa hφ sy hθ sθ hb
  simp only [elim] at l1
  exact line [l1, d b hb]
variable (sy : HSymm G Ax a) (hχ : TY G (rpush a rnil) χ) (sχ : HSubs G Ax a χ) (hp : OK G p)
include sy hχ sχ
omit rich hφ in
include hp in
theorem subs_two (P : PF) : HSubs G Ax a (psub (one0 χ fun _ => rshift p) P) :=
  subs_psub cl pa sy (fun i => by cases i with | zero => exact hχ | succ i => exact q_shift hp a) (fun i => by cases i with | zero => exact sχ | succ i => exact subs_const cl pa hp) P
/-- [χ(ιx)(φx)] ≡ χb under φx .≡ₓ. x = b. -/
theorem at_242 {b : Nat} (hb : G b = some a) : Pr G Ax (.imp (isN a φ b) (.iff (rat b χ) (Ds a φ χ))) := p14_242 rich cl pa hφ sy hχ sχ hb
include hp
/-- **∗14·31** [∗14·242 . ∗14·242 . ∗4·37 . ∗10·23 . ∗14·11]. -/
theorem p14_31 : Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.disj (.base (rshift p)) (.base χ))) (.disj (.base p) (.scope a (.base φ) (.base χ)))))) := by
  have t := q_isThe pa hφ
  refine by_242 rich cl pa hφ sy (θ := .disj (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.v 1) (.v 0))) (u := .disj p (Ds a φ χ)) (by typ2) fun b hb => ?_
  have o := ok_isN pa hφ hb; have op := qrat_ok hb (q_shift hp a)
  exact line [at_242 rich cl pa hφ sy hχ sχ hb]
/-- **∗14·33** [∗14·242 . ∗4·85 . ∗10·23 . ∗14·11]. -/
theorem p14_33 : Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.imp (.base (rshift p)) (.base χ))) (.imp (.base p) (.scope a (.base φ) (.base χ)))))) := by
  have t := q_isThe pa hφ
  refine by_242 rich cl pa hφ sy (θ := .imp (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.n (.v 1)) (.v 0))) (u := .imp p (Ds a φ χ)) (by typ2) fun b hb => ?_
  have o := ok_isN pa hφ hb; have op := qrat_ok hb (q_shift hp a)
  exact line [at_242 rich cl pa hφ sy hχ sχ hb]
/-- **∗14·331** [∗4·84 . ∗14·242 . ∗10·23 . ∗14·11]. -/
theorem p14_331 : Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.imp (.base χ) (.base (rshift p)))) (.imp (.scope a (.base φ) (.base χ)) (.base p))))) := by
  have t := q_isThe pa hφ
  refine by_242 rich cl pa hφ sy (θ := .imp χ (rshift p)) (by typ2) (subs_two cl pa sy hχ sχ hp (.d (.n (.v 0)) (.v 1))) (u := .imp (Ds a φ χ) p) (by typ2) fun b hb => ?_
  have o := ok_isN pa hφ hb; have op := qrat_ok hb (q_shift hp a)
  exact line [at_242 rich cl pa hφ sy hχ sχ hb]
/-- **∗14·332** [∗4·86 . ∗14·242 . ∗10·23 . ∗14·11]. -/
theorem p14_332 : Pr G Ax (elim (.imp (.E a (.base φ)) (.iff (.scope a (.base φ) (.iff (.base (rshift p)) (.base χ))) (.iff (.base p) (.scope a (.base φ) (.base χ)))))) := by
  have t := q_isThe pa hφ
  refine by_242 rich cl pa hφ sy (θ := .iff (rshift p) χ) (by typ2) (subs_two cl pa sy hχ sχ hp (.n (.d (.n (.d (.n (.v 1)) (.v 0))) (.n (.d (.n (.v 0)) (.v 1)))))) (u := .iff p (Ds a φ χ)) (by typ2) fun b hb => ?_
  have o := ok_isN pa hφ hb; have op := qrat_ok hb (q_shift hp a)
  exact line [at_242 rich cl pa hφ sy hχ sχ hb]
omit hp in
/-- **∗14·32** [∗14·242 . ∗4·11 . ∗10·23 . ∗14·11]: this gives the implication from
    E!(ιx)(φx). The converse, asserted by the printed "≡", is said in the text after
    the proposition and is not covered by the citations: it is ∗14·21 at ∼χ and, for
    the case that ∼{χ(ιx)(φx)} fails, ∗14·21 at χ. -/
theorem p14_32 : Pr G Ax (elim (.iff (.E a (.base φ)) (.iff (.scope a (.base φ) (.neg (.base χ))) (.neg (.scope a (.base φ) (.base χ)))))) := by
  have t := q_isThe pa hφ
  have l1 : Pr G Ax (.imp (.ex a (isThe a φ)) (.iff (Ds a φ (.neg χ)) (.neg (Ds a φ χ)))) := by
    refine by_242 rich cl pa hφ sy (θ := .neg χ) (by typ2) (subs_psub cl pa sy (s := fun _ => χ) (fun _ => hχ) (fun _ => sχ) (.n (.v 0))) (u := .neg (Ds a φ χ)) (by typ2) fun b hb => ?_
    have o := ok_isN pa hφ hb
    exact line [at_242 rich cl pa hφ sy hχ sχ hb]
  have wa := predicative_wf _ pa
  have hn : TY G (rpush a rnil) (.neg χ) := hχ
  have l2 := route_21 (Ax := Ax) pa hφ hn (rich a wa)
  have l3 := route_21 (Ax := Ax) pa hφ hχ (rich a wa)
  simp only [elim] at l2 l3 ⊢
  exact line [l1, l2, l3]
omit sy sχ in
/-- **∗14·34** [∗14·1 . ∗10·35 . ∗14·1]. No hypothesis of existence, no premiss on =. -/
theorem p14_34 : Pr G Ax (elim (.iff (.conj (.base p) (.scope a (.base φ) (.base χ))) (.scope a (.base φ) (.conj (.base (rshift p)) (.base χ))))) := by
  have t := q_isThe pa hφ
  simp only [elim]
  have tu : TY G (rpush a rnil) (.conj (rshift p) (.conj (isThe a φ) χ)) := by typ2
  have k1 : Pr G Ax (.imp (Ds a φ χ) (.imp p (.ex a (.conj (rshift p) (.conj (isThe a φ) χ))))) := exE rich pa (by typ2) (by typ2) fun y hy => line [.exI hy tu pa]
  have k2 : Pr G Ax (.imp (.ex a (.conj (rshift p) (.conj (isThe a φ) χ))) (.conj p (Ds a φ χ))) := exE rich pa (by typ2) tu fun y hy => line [.exI hy (u := .conj (isThe a φ) χ) (by typ2) pa]
  have k3 := ex_iff rich cl pa (Ax := Ax) (u := .conj (rshift p) (.conj (isThe a φ) χ)) (w := .conj (isThe a φ) (.conj (rshift p) χ)) (by typ2) (by typ2) fun y hy => by
    have op := qrat_ok hy (q_shift hp a)
    exact line []
  exact line [k1, k2, k3]
end Scope
end M3

#print axioms M3.psub_typed
#print axioms M3.psub_rat
#print axioms M3.psub_elim
#print axioms M3.psub_ext
#print axioms M3.subs_psub
#print axioms M3.subs_const
#print axioms M3.p14_3
#print axioms M3.by_242
#print axioms M3.subs_two
#print axioms M3.at_242
#print axioms M3.p14_31
#print axioms M3.p14_33
#print axioms M3.p14_331
#print axioms M3.p14_332
#print axioms M3.p14_32
#print axioms M3.p14_34
