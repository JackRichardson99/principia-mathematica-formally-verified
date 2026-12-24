import Research.M3.Star14Routes
/-
CC-080 · The printed demonstrations of ∗13·192, ∗13·21 and ∗13·22 in the historical
calculus, beside others that use less.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Three things are kept apart for each proposition: the *printed* route, with the
premisses its steps use, cited or not; an *alternative* route; and what the
proposition itself *needs* (`HistoricalStar13`).

* ∗13·192 (p. 179). Line (2) passes from b = c . ψc to ψb by ∗13·13, which gives
  ψc . c = b .⊃. ψb. The change from b = c to c = b is not cited: it is ∗13·16
  (`printed_192`). Taking the hypothesis at c instead of b gives c = b directly
  (`other_192`), so ∗13·16 is a premiss of the route and not of the proposition.
* ∗13·21, ∗13·22 (pp. 179–180). ∗13·191 and ∗13·195 are applied first to
  "(w) : w = y .⊃. φ(z,w)" and "(∃w) . w = y . φ(z,w)" as functions of z
  (`printed_21`, `printed_22`). These contain two apparent variables more than φ,
  one of them a function (∗13·01), so are not matrices (`printed_step_not_matrix`) and
  are above the predicative order (`printed_step_order`): to replace z in them by
  ∗13·101 as PM proves it, ∗12·1 is used at those *expressions*, even where φ is
  elementary.
* That is a cost of the route. Replacement in φ(z,w) gives replacement in those
  two (`inner_steps`), so the propositions follow from ∗13·16 and
  ∗13·101 at φ alone, and for a matrix φ from strict comprehension without ∗12·1
  (`star13_21_strict`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative

section One
variable (rich : Rich G) (pa : Predicative a) {p : RF} (tp : QTyped Predicative G (rpush a rnil) p) {x : Nat} (hx : G x = some a)
include rich pa tp hx

omit rich in
theorem ok_body : QTyped Predicative G (rpush a rnil) (body192 a x p) := by typ
/-- Both routes end alike: ∗10·24 for one direction, ∗10·11·23 for the other. -/
theorem close_192 (k : ∀ c, G c = some a → Pr G Ax (.imp (rat c (body192 a x p)) (rat x p))) : Pr G Ax (.iff (.ex a (body192 a x p)) (rat x p)) := by
  have tb := ok_body pa tp hx
  have o := qrat_ok hx tp
  obtain ⟨c, c1, hc⟩ := rich _ (predicative_wf _ pa) (top (rat x p) + top (body192 a x p))
  refine BT.iff_mk ⟨pa, tb⟩ o (BT.ex_elim hc pa o tb (top_fresh (by omega)) (top_fresh (by omega)) (k c hc)) ?_
  have r : Pr G Ax (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free x)))) := by
    let u : RF := .iff (identT a (bound 0) (free x)) (identT a (bound 0) (free x))
    obtain ⟨z, z1, hz⟩ := rich _ (predicative_wf _ pa) (top u)
    exact BT.gen_all (u := u) hz pa (top_fresh (by omega)) (BT.iff_refl (p := ident' a z x) (by typ))
  have os : OK G (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free x)))) := by typ
  exact .mp r (.mp (.exI (u := body192 a x p) hx tb pa) (BT.tautL [.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free x))), rat x p, .ex a (body192 a x p)]
    (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.v 0) (.i (.v 1) (.v 2)))) (by oks) o (by table)))
omit rich in
theorem at_192 {c z : Nat} (hc : G c = some a) (hz : G z = some a) : Pr G Ax (.imp (rat c (body192 a x p)) (.conj (.iff (ident' a z x) (ident' a z c)) (rat c p))) := by
  have t : QTyped Predicative G (rpush a rnil) (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free c))) := by typ
  have o1 : OK G (.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free c)))) := ⟨pa, t⟩
  have o2 : OK G (.iff (ident' a z x) (ident' a z c)) := by typ
  have o3 := qrat_ok hc tp
  exact .mp (.inst hz t pa) (BT.tautL [.all a (.iff (identT a (bound 0) (free x)) (identT a (bound 0) (free c))), .iff (ident' a z x) (ident' a z c), rat c p]
    (.i (.i (.v 0) (.v 1)) (.i (.c (.v 0) (.v 2)) (.c (.v 1) (.v 2)))) (by oks) o1 (by table))
/-- **∗13·192, printed**: at b, by ∗13·15, ∗13·13 and, uncited, ∗13·16. -/
theorem printed_192 (c16 : HSymm G Ax a) (c13 : HSubs G Ax a p) : HTrace G Ax (.iff (.ex a (body192 a x p)) (rat x p)) :=
  qtrace_predicative.mp <| close_192 rich pa tp hx fun c hc => by
    have o1 : OK G (ident' a x x) := by typ
    have o2 : OK G (ident' a x c) := by typ
    have o3 : OK G (ident' a c x) := by typ
    have o4 := qrat_ok hc tp; have o5 := qrat_ok hx tp; have o6 := qrat_ok hc (ok_body pa tp hx)
    exact .mp (qtrace_predicative.mpr (c13 hc hx)) (.mp (qtrace_predicative.mpr (c16 hx hc)) (.mp (q_refl rich pa hx) (.mp (at_192 pa tp hx hc hx)
      (BT.tautL [rat c (body192 a x p), ident' a x x, ident' a x c, ident' a c x, rat c p, rat x p]
        (.i (.i (.v 0) (.c (.e (.v 1) (.v 2)) (.v 4))) (.i (.v 1) (.i (.i (.v 2) (.v 3)) (.i (.i (.v 3) (.i (.v 4) (.v 5))) (.i (.v 0) (.v 5))))))
        (by oks) o1 (by table)))))
/-- **∗13·192, otherwise**: at c. ∗13·16 is not used. -/
theorem other_192 (c13 : HSubs G Ax a p) : HTrace G Ax (.iff (.ex a (body192 a x p)) (rat x p)) :=
  qtrace_predicative.mp <| close_192 rich pa tp hx fun c hc => by
    have o1 : OK G (ident' a c c) := by typ
    have o3 : OK G (ident' a c x) := by typ
    have o4 := qrat_ok hc tp; have o5 := qrat_ok hx tp; have o6 := qrat_ok hc (ok_body pa tp hx)
    exact .mp (qtrace_predicative.mpr (c13 hc hx)) (.mp (q_refl rich pa hc) (.mp (at_192 pa tp hx hc hc)
      (BT.tautL [rat c (body192 a x p), ident' a c c, ident' a c x, rat c p, rat x p]
        (.i (.i (.v 0) (.c (.e (.v 2) (.v 1)) (.v 3))) (.i (.v 1) (.i (.i (.v 2) (.i (.v 3) (.v 4))) (.i (.v 0) (.v 4)))))
        (by oks) o1 (by table))))
end One

section Two
variable (hG : WFC G) (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b) {p : RF} (tp : QTyped Predicative G (rpush b (rpush a rnil)) p)
  {x y : Nat} (hx : G x = some a) (hy : G y = some b)

/-- "(w) : w = y .⊃. φ(z,w)" and "(∃w) . w = y . φ(z,w)" as functions of z. -/
abbrev step21 (b : RTy) (y : Nat) (p : RF) : RF := .all b (.imp (identT b (bound 0) (free y)) p)
abbrev step22 (b : RTy) (y : Nat) (p : RF) : RF := .ex b (.conj (identT b (bound 0) (free y)) p)
theorem printed_step_not_matrix : ¬ Matrix (step21 b y p) ∧ ¬ Matrix (step22 b y p) := ⟨id, id⟩

include rich pa pb tp hx hy
/-- ∗11·62 and ∗11·55 for these matrices, without any axiom. -/
theorem split_two : HTrace G None' (.iff (.all a (.all b (.imp (at2 a b x y) p))) (.all a (.imp (identT a (bound 0) (free x)) (step21 b y p)))) ∧
    HTrace G None' (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (.ex a (.conj (identT a (bound 0) (free x)) (step22 b y p)))) := by
  constructor
  · refine d_valid (d := .base (.iff _ (.all a (.imp (identT a (bound 0) (free x)) (step21 b y p))))) rich (none_closed G) (by typ) fun M _ σ _ ρ => ?_
    sem; grind
  · refine d_valid (d := .base (.iff _ (.ex a (.conj (identT a (bound 0) (free x)) (step22 b y p))))) rich (none_closed G) (by typ) fun M _ σ _ ρ => ?_
    sem; grind
include hG cl
/-- **∗13·21, printed**: ∗11·62, then ∗13·191 at "(w) : w = y .⊃. φ(z,w)" in z, then
    ∗13·191 at φ(x,w) in w. The third and fourth premisses are ∗13·101 there. -/
theorem printed_21 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (r1 : HSubs G Ax a (step21 b y p)) (r2 : HSubs G Ax b (rapply (under (openA (free x))) p)) :
    HTrace G Ax (.iff (.all a (.all b (.imp (at2 a b x y) p))) (rat2 x y p)) := by
  have t1 : QTyped Predicative G (rpush a rnil) (step21 b y p) := by typ
  have t2 : QTyped Predicative G (rpush b rnil) (rapply (under (openA (free x))) p) := qtyped_apply (rmaps_under (open_maps hx) b) tp
  obtain ⟨t1a, t1b⟩ := qtyped_predicative.mp t1; obtain ⟨t2a, t2b⟩ := qtyped_predicative.mp t2
  have l1 := h_none (Ax := Ax) (split_two rich pa pb tp hx hy).1
  have l2 := (twelve hG rich pa cl sa t1a t1b r1 hx hx).2.2.2.1
  have l3 : HTrace G Ax (.iff (rat x (step21 b y p)) (rat2 x y p)) := (twelve hG rich pb cl sb t2a t2b r2 hy hy).2.2.2.1
  have q1 : QTyped Predicative G rnil (.all a (.all b (.imp (at2 a b x y) p))) := by typ
  have q2 : QTyped Predicative G rnil (.all a (.imp (identT a (bound 0) (free x)) (step21 b y p))) := by typ
  have q3 := qrat_ok hx t1; have q4 : OK G (rat2 x y p) := qrat_ok hy t2
  exact qtrace_predicative.mp (.mp (qtrace_predicative.mpr l3) (.mp (qtrace_predicative.mpr l2) (.mp (qtrace_predicative.mpr l1)
    (BT.tautL [.all a (.all b (.imp (at2 a b x y) p)), .all a (.imp (identT a (bound 0) (free x)) (step21 b y p)), rat x (step21 b y p), rat2 x y p]
      (.i (.e (.v 0) (.v 1)) (.i (.e (.v 1) (.v 2)) (.i (.e (.v 2) (.v 3)) (.e (.v 0) (.v 3))))) (by oks) q1 (by table)))))
/-- **∗13·22, printed**: ∗11·55, then ∗13·195 twice. -/
theorem printed_22 (sa : HSymm G Ax a) (sb : HSymm G Ax b) (r1 : HSubs G Ax a (step22 b y p)) (r2 : HSubs G Ax b (rapply (under (openA (free x))) p)) :
    HTrace G Ax (.iff (.ex a (.ex b (.conj (at2 a b x y) p))) (rat2 x y p)) := by
  have t1 : QTyped Predicative G (rpush a rnil) (step22 b y p) := by typ
  have t2 : QTyped Predicative G (rpush b rnil) (rapply (under (openA (free x))) p) := qtyped_apply (rmaps_under (open_maps hx) b) tp
  obtain ⟨t1a, t1b⟩ := qtyped_predicative.mp t1; obtain ⟨t2a, t2b⟩ := qtyped_predicative.mp t2
  have l1 := h_none (Ax := Ax) (split_two rich pa pb tp hx hy).2
  have l2 := (twelve hG rich pa cl sa t1a t1b r1 hx hx).2.2.2.2.2.2.2.1
  have l3 : HTrace G Ax (.iff (rat x (step22 b y p)) (rat2 x y p)) := (twelve hG rich pb cl sb t2a t2b r2 hy hy).2.2.2.2.2.2.2.1
  have q1 : QTyped Predicative G rnil (.ex a (.ex b (.conj (at2 a b x y) p))) := by typ
  have q2 : QTyped Predicative G rnil (.ex a (.conj (identT a (bound 0) (free x)) (step22 b y p))) := by typ
  have q3 := qrat_ok hx t1; have q4 : OK G (rat2 x y p) := qrat_ok hy t2
  exact qtrace_predicative.mp (.mp (qtrace_predicative.mpr l3) (.mp (qtrace_predicative.mpr l2) (.mp (qtrace_predicative.mpr l1)
    (BT.tautL [.ex a (.ex b (.conj (at2 a b x y) p)), .ex a (.conj (identT a (bound 0) (free x)) (step22 b y p)), rat x (step22 b y p), rat2 x y p]
      (.i (.e (.v 0) (.v 1)) (.i (.e (.v 1) (.v 2)) (.i (.e (.v 2) (.v 3)) (.e (.v 0) (.v 3))))) (by oks) q1 (by table)))))
omit hG hx in
/-- **The extra premiss is not needed**: ∗13·101 at φ(z,w), for each w, gives it at
    the two longer expressions. -/
theorem inner_steps (r : ∀ w, G w = some b → HSubs G Ax a (rat w p)) : HSubs G Ax a (step21 b y p) ∧ HSubs G Ax a (step22 b y p) := by
  have go : ∀ M : Str, (∀ w, HTrace G Ax w → M.Valid G w) → ∀ {σ : Nat → M.D}, M.Mod G σ → ∀ ρ, ∀ {u u' w : M.D}, M.S a u → M.S a u' → M.S b w → M.same a u u' →
      M.tru σ p (scons w (scons u ρ)) → M.tru σ p (scons w (scons u' ρ)) := by
    intro M v σ m ρ u u' w hu hu' hw e h
    obtain ⟨n, n1, hn⟩ := rich b (predicative_wf _ pb) (top p)
    have fn : ¬ mentions n p := top_fresh (by omega)
    have aw : ∀ {t : M.D} {r : Nat → M.D}, M.tru (fun i => if i = n then t else σ i) p r ↔ M.tru σ p r := tru_away fun z hz => by
      have : z ≠ n := fun q => fn (q ▸ hz)
      simp [this]
    have h1 := subs_sem rich pa (r n hn) v (mod_update m hn hw) ρ hu hu' e
    rw [tru_open, tru_open, aw, aw] at h1
    simp only [ite_true] at h1
    exact h1 h
  have t1 : QTyped Predicative G (rpush a rnil) (step21 b y p) := by typ
  have t2 : QTyped Predicative G (rpush a rnil) (step22 b y p) := by typ
  constructor <;> intro z z' hz hz'
  · refine d_valid (d := .base (sub101 a (step21 b y p) z z')) rich cl (by typ) fun M v σ m ρ => ?_
    sem
    exact fun e h w hw k => go M v m ρ (m z _ hz) (m z' _ hz') hw e (h w hw k)
  · refine d_valid (d := .base (sub101 a (step22 b y p) z z')) rich cl (by typ) fun M v σ m ρ => ?_
    sem
    exact fun e ⟨w, hw, k, h⟩ => ⟨w, hw, k, go M v m ρ (m z _ hz) (m z' _ hz') hw e h⟩
end Two

/-- **∗13·21 and ∗13·22 for an elementary function of two variables, without ∗12·1**:
    strict comprehension is enough. The printed route would apply ∗12·1 here, to an
    expression that is not a matrix. -/
theorem star13_21_strict (hG : WFC G) (rich : Rich G) (pa : Predicative a) {f x y : Nat} (hf : G f = some (two a a (order a + 1))) (hx : G x = some a) (hy : G y = some a) :
    HTrace G (Hist G .strict .letters []) (.iff (.all a (.all a (.imp (at2 a a x y) (.atom (app (app (free f) (bound 1)) (bound 0)))))) (rat2 x y (.atom (app (app (free f) (bound 1)) (bound 0))))) ∧
    HTrace G (Hist G .strict .letters []) (.iff (.ex a (.ex a (.conj (at2 a a x y) (.atom (app (app (free f) (bound 1)) (bound 0)))))) (rat2 x y (.atom (app (app (free f) (bound 1)) (bound 0))))) := by
  have cl := hist_closed hG .strict .letters []
  have s : HSymm G (Hist G .strict .letters []) a := fun h1 h2 => strict_symm hG rich pa h1 h2
  refine twelve_two hG rich pa cl pa s s (p := .atom (app (app (free f) (bound 1)) (bound 0))) ⟨_, .ap (.ap (.var hf) (.idx rfl)) (.idx rfl)⟩ trivial (fun w hw => ?_) (fun z hz => ?_) hx hy
  · refine fun h1 h2 => subs_of_comp hG rich pa cl (p := .atom (app (app (free f) (bound 0)) (free w))) ⟨_, .ap (.ap (.var hf) (.idx rfl)) (.var hw)⟩ trivial ?_ h1 h2
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hf) (.idx rfl)) (.var hw)⟩, ?_⟩ (pa_one pa) trivial))
    show max (max (look G f) (order a)) (look G w) ≤ max (order a) 0 + 1
    simp only [look, hf, hw]; show max (max (order a + 1) (order a)) (order a) ≤ _; omega
  · refine fun h1 h2 => subs_of_comp hG rich pa cl (p := .atom (app (app (free f) (free z)) (bound 0))) ⟨_, .ap (.ap (.var hf) (.var hz)) (.idx rfl)⟩ trivial ?_ h1 h2
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨_, .ap (.ap (.var hf) (.var hz)) (.idx rfl)⟩, ?_⟩ (pa_one pa) trivial))
    show max (max (look G f) (look G z)) (order a) ≤ max (order a) 0 + 1
    simp only [look, hf, hz]; show max (max (order a + 1) (order a)) (order a) ≤ _; omega
/-- **∗13·21 and ∗13·22 give ∗13·101 back**, at a function letter of any order, for
    any closed theory of the historical calculus (∗13·21 with ∗13·16). By CC-058
    and the conservativity of the logic. -/
theorem two_back {G : RCtx} {Ax : RF → Prop} {a b : RTy} {n x y v f : Nat} (hG : WFC G) (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) (pb : Predicative b)
    (s : HSymm G Ax a) (hx : G x = some a) (hy : G y = some a) (hv : G v = some b) (hf : G f = some (one a n)) :
    (HTrace G Ax (.iff (.all a (.all b (.imp (at2 a b x v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free x)))) →
      HTrace G Ax (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y)))))) ∧
    (HTrace G Ax (.iff (.ex a (.ex b (.conj (at2 a b y v) (.atom (app (free f) (bound 1)))))) (.atom (app (free f) (free y)))) →
      HTrace G Ax (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y)))))) := by
  have b0 : PBound (.imp (ident' a x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) := ⟨pb_ident pa _ _, trivial, trivial⟩
  have sb := rich _ (predicative_wf _ (pred_one pb))
  constructor <;> intro d <;> refine to_h rich cl hG ?_ b0
  · exact subst_of_21 (predicative_wf _ pa) (predicative_wf _ pb) sb hf hx hy hv (of_h (s hx hy)) (of_h d)
  · exact subst_of_22 (predicative_wf _ pa) (predicative_wf _ pb) sb hf hx hy hv (of_h d)

end M3

#print axioms M3.ok_body
#print axioms M3.close_192
#print axioms M3.at_192
#print axioms M3.printed_192
#print axioms M3.other_192
#print axioms M3.printed_step_not_matrix
#print axioms M3.split_two
#print axioms M3.printed_21
#print axioms M3.printed_22
#print axioms M3.inner_steps
#print axioms M3.star13_21_strict
#print axioms M3.two_back
