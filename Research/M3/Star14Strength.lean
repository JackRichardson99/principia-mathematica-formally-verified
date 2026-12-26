import Research.M3.Star14
/-
CC-086 · What the propositions of ∗14 need.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`Star14` derives each proposition from stated premisses. Here an instance of each
gives its premiss back, in any closed theory of the historical calculus, so that
no weaker theory has the proposition as a schema:

* `need_symm`: ∗13·16 from ∗14·12, ·13, ·131, ·145, ·16, ·202, ·205, ·27 and the
  first half of ·26;
* `need_subs`: ∗13·101 at p, given ∗13·16, from ∗14·122, ·15, ·203, ·242, ·25,
  ·32, ·331, ·332;
* `need_17`: from ∗14·17 or ∗14·171 both ∗13·16 and "(∃ψ).ψ!b".

None of them needs ∗12·1 itself: ∗13·101 for all expressions does not yield it
(`subs_not_reducibility`), and (∃ψ).ψ!b comes from strict comprehension
(`some_strict`, `star14_17_without_reducibility`). But ∗14·17 does not come from ∗13·101 alone (`subs_not_17`).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}

/-- The condition "x = y", in x. -/
abbrev eqz (a : RTy) (y : Nat) : RF := identT a (bound 0) (free y)

section
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {x y : Nat} (hx : G x = some a) (hy : G y = some a)
include rich cl pa hx hy

theorem need_symm :
    (DThm G Ax (.imp (.E a (.base (eqz a y))) (.base (uniq a (eqz a y)))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.iff (eqD a (eqz a y) x) (dEq a (eqz a y) x)) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.iff (dd a (eqz a x) (eqz a y)) (dd a (eqz a y) (eqz a x))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.imp (.conj (eqD a (eqz a y) x) (eqD a (eqz a x) x)) (dd a (eqz a y) (eqz a x))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.imp (dd a (eqz a x) (eqz a y)) (.iff (.scope a (.base (eqz a x)) (.base (eqz a x))) (.scope a (.base (eqz a y)) (.base (eqz a x))))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.iff (.base (isN a (eqz a x) y)) (dEq a (eqz a x) y)) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.iff (.scope a (.base (eqz a y)) (.base (eqz a x))) (.ex a (.conj (.scope a (.base (lift1 (eqz a y))) (.base (identT a (bound 1) (bound 0)))) (.base (eqz a x))))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a x))) (.iff (.base (co a (eqz a x) (eqz a y))) (dd a (eqz a x) (eqz a y)))) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a y))) (.iff (.base (.ex a (.conj (eqz a y) (eqz a x)))) (.scope a (.base (eqz a y)) (.base (eqz a x))))) → HTrace G Ax (symF a x y)) := by
  have o : DTyped G rnil (.base (symF a x y)) := by typ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro d <;> refine d_valid (d := .base (symF a x y)) rich cl o fun M v σ m ρ => ?_ <;>
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ) <;> have x' := m x _ hx <;> have y' := m y _ hy <;>
    have t := @same_trans a M <;> have r := @same_refl a M <;>
    simp only [↓d_imp, ↓d_conj, d_base, d_ex, d_scope, d_E, ↓tru_imp, ↓tru_conj, tru_all, tru_ex, ↓tru_identT, tru_lift1, tru_shift, v0, v1, vf] at e ⊢ <;> intro h
  · exact e ⟨_, y', fun _ _ => .rfl⟩ _ y' _ x' ⟨r _, h⟩
  · obtain ⟨b, _, k, q⟩ := e.1 ⟨_, y', fun _ _ => .rfl, h⟩
    exact t ((k _ y').1 (r _)) q
  · obtain ⟨b, _, k, c, hc, l, q⟩ := e.1 ⟨_, x', fun _ _ => .rfl, _, y', fun _ _ => .rfl, h⟩
    exact t ((k _ y').1 (r _)) (t q ((l c hc).2 (r _)))
  · obtain ⟨b, _, k, c, hc, l, q⟩ := e ⟨⟨_, y', fun _ _ => .rfl, h⟩, _, x', fun _ _ => .rfl, r _⟩
    exact t ((k _ y').1 (r _)) (t q ((l c hc).2 (r _)))
  · obtain ⟨c, _, k, q⟩ := (e ⟨_, x', fun _ _ => .rfl, _, y', fun _ _ => .rfl, h⟩).1 ⟨_, x', fun _ _ => .rfl, r _⟩
    exact t ((k _ y').1 (r _)) q
  · exact (e.2 ⟨_, x', fun _ _ => .rfl, h⟩ _ y').2 (r _)
  · obtain ⟨c, _, k, q⟩ := e.2 ⟨_, x', ⟨_, y', fun _ _ => .rfl, h⟩, r _⟩
    exact t ((k _ y').1 (r _)) q
  · exact ((e ⟨_, x', fun _ _ => .rfl⟩).2 ⟨_, x', fun _ _ => .rfl, _, y', fun _ _ => .rfl, h⟩ _ y').2 (r _)
  · obtain ⟨c, _, k, q⟩ := (e ⟨_, y', fun _ _ => .rfl⟩).1 ⟨_, x', h, r _⟩
    exact t ((k _ y').1 (r _)) q

/-- ∗13·101 at p, from an instance of each of eight propositions; ∗13·16 is given,
    or comes from the instance of the same schema where p is "x = z". -/
theorem need_subs (s : HSymm G Ax a) {p : RF} (hp : QTyped Predicative G (rpush a rnil) p) :
    (DThm G Ax (.base (.iff (isN a (.conj p (eqz a x)) x) (.conj (onlyN a (.conj p (eqz a x)) x) (rat x (.conj p (eqz a x)))))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.imp (dEq a (eqz a x) y) (.iff (.scope a (.base (eqz a x)) (.base p)) (.base (rat y p)))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.iff (.E a (.base (.conj p (eqz a x)))) (.base (.conj (.ex a (.conj p (eqz a x))) (uniq a (.conj p (eqz a x)))))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.imp (.base (isN a (eqz a y) y)) (.iff (.base (rat y p)) (.scope a (.base (eqz a y)) (.base p)))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a x))) (.iff (.base (.all a (.imp (eqz a x) p))) (.scope a (.base (eqz a x)) (.base p)))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.iff (.E a (.base (eqz a y))) (.iff (.scope a (.base (eqz a y)) (.neg (.base p))) (.neg (.scope a (.base (eqz a y)) (.base p))))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a y))) (.iff (.scope a (.base (eqz a y)) (.imp (.base p) (.base (rshift (.neg (ident' a x x)))))) (.imp (.scope a (.base (eqz a y)) (.base p)) (.base (.neg (ident' a x x)))))) → HTrace G Ax (sub101 a p x y)) ∧
    (DThm G Ax (.imp (.E a (.base (eqz a y))) (.iff (.scope a (.base (eqz a y)) (.iff (.base (rshift (.neg (ident' a x x)))) (.base p))) (.iff (.base (.neg (ident' a x x))) (.scope a (.base (eqz a y)) (.base p))))) → HTrace G Ax (sub101 a p x y)) := by
  have o : DTyped G rnil (.base (sub101 a p x y)) := by typ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro d <;> refine d_valid (d := .base (sub101 a p x y)) rich cl o fun M v σ m ρ => ?_ <;>
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ) <;> have x' := m x _ hx <;> have y' := m y _ hy <;>
    have t := @same_trans a M <;> have r := @same_refl a M <;> have S := (fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w) <;>
    simp only [↓d_imp, ↓d_conj, d_base, d_neg, d_scope, d_E, ↓tru_imp, ↓tru_conj, tru_all, tru_ex, tru_neg, ↓tru_identT, tru_lift1, tru_shift, tru_open, v0, v1, vf] at e ⊢ <;> intro h q
  · exact ((e.2 ⟨fun _ _ k => k.2, q, r _⟩ _ y').2 (S x' y' h)).1
  · exact (e ⟨_, x', fun _ _ => .rfl, h⟩).1 ⟨_, x', fun _ _ => .rfl, q⟩
  · obtain ⟨c, hc, k⟩ := e.2 ⟨⟨_, x', q, r _⟩, fun u hu w hw k => t k.1.2 (S hw x' k.2.2)⟩
    exact ((k _ y').2 (t (S x' y' h) ((k _ x').1 ⟨q, r _⟩))).1
  · exact (e fun _ _ => ⟨id, id⟩).2 ⟨_, x', fun z hz => ⟨fun k => t k (S x' y' h), fun k => t k h⟩, q⟩
  · exact (e ⟨_, x', fun _ _ => .rfl⟩).2 ⟨_, x', fun _ _ => .rfl, q⟩ _ y' (S x' y' h)
  · refine Classical.byContradiction fun n => (e.1 ⟨_, y', fun _ _ => .rfl⟩).1 ⟨_, y', fun _ _ => .rfl, n⟩ ?_
    exact ⟨_, x', fun z hz => ⟨fun k => t k (S x' y' h), fun k => t k h⟩, q⟩
  · refine Classical.byContradiction fun n => (e ⟨_, y', fun _ _ => .rfl⟩).1 ⟨_, y', fun _ _ => .rfl, fun k => (n k).elim⟩ ?_ (r _)
    exact ⟨_, x', fun z hz => ⟨fun k => t k (S x' y' h), fun k => t k h⟩, q⟩
  · refine Classical.byContradiction fun n => ((e ⟨_, y', fun _ _ => .rfl⟩).1 ⟨_, y', fun _ _ => .rfl, fun k => (k (r _)).elim, fun k => (n k).elim⟩).2 ?_ (r _)
    exact ⟨_, x', fun z hz => ⟨fun k => t k (S x' y' h), fun k => t k h⟩, q⟩

/-- **∗14·17 and ∗14·171** give ∗13·16, taken at "x = y", and "(∃ψ).ψ!x", taken at
    a condition that nothing satisfies. So their price is exactly these two. -/
abbrev f17 (a : RTy) (φ : RF) (x : Nat) : DF :=
  .iff (dEq a φ x) (.all (P1 a) (.iff (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0))))) (.base (.atom (app (bound 0) (free x))))))
abbrev f171 (a : RTy) (φ : RF) (x : Nat) : DF :=
  .iff (dEq a φ x) (.all (P1 a) (.imp (.base (.atom (app (bound 0) (free x)))) (.scope a (.base (lift1 φ)) (.base (.atom (app (bound 1) (bound 0)))))))
abbrev someP (a : RTy) (x : Nat) : RF := .ex (P1 a) (.atom (app (bound 0) (free x)))
theorem need_17 :
    (DThm G Ax (f17 a (eqz a x) y) → HTrace G Ax (symF a x y)) ∧ (DThm G Ax (f171 a (eqz a x) y) → HTrace G Ax (symF a x y)) ∧
    (DThm G Ax (f17 a (.neg (identT a (bound 0) (bound 0))) x) → HTrace G Ax (someP a x)) ∧
    (DThm G Ax (f171 a (.neg (identT a (bound 0) (bound 0))) x) → HTrace G Ax (someP a x)) := by
  have hP : Predicative (P1 a) := pred_one pa
  have o1 : DTyped G rnil (.base (symF a x y)) := by typ
  have o2 : DTyped G rnil (.base (someP a x)) := ⟨hP, _, .ap (.idx rfl) (.var hx)⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro d
  · refine d_valid (d := .base (symF a x y)) rich cl o1 fun M v σ m ρ => ?_
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ)
    have x' := m x _ hx
    simp only [↓d_iff, d_base, d_all, d_scope, ↓tru_imp, ↓tru_identT, tru_lift1, tru_atom1, v0, v1, vf] at e ⊢
    intro h ψ hψ q
    obtain ⟨c, hc, k, q⟩ := (e.1 ⟨_, x', fun _ _ => .rfl, h⟩ ψ hψ).2 q
    exact (k c hc).2 (same_refl c) ψ hψ q
  · refine d_valid (d := .base (symF a x y)) rich cl o1 fun M v σ m ρ => ?_
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ)
    have x' := m x _ hx
    simp only [↓d_imp, ↓d_iff, d_base, d_all, d_scope, ↓tru_imp, ↓tru_identT, tru_lift1, tru_atom1, v0, v1, vf] at e ⊢
    intro h ψ hψ q
    obtain ⟨c, hc, k, q⟩ := e.1 ⟨_, x', fun _ _ => .rfl, h⟩ ψ hψ q
    exact (k c hc).2 (same_refl c) ψ hψ q
  all_goals
    refine d_valid (d := .base (someP a x)) rich cl o2 fun M v σ m ρ => ?_
    have e := (elim_true σ _ ρ).mp (v _ d σ m ρ)
    simp only [↓d_imp, ↓d_iff, d_base, d_all, d_scope, tru_ex, tru_neg, ↓tru_identT, tru_lift1, tru_atom1, v0, v1, vf] at e ⊢
    refine Classical.byContradiction fun n => ?_
    have n : ∀ ψ, M.S (P1 a) ψ → ¬ M.tr (M.app ψ (σ x)) := fun ψ h q => n ⟨ψ, h, q⟩
    have no : ∀ c, M.S a c → ¬ ∀ z, M.S a z → (¬ M.same a z z ↔ M.same a z c) := fun c hc k => (k c hc).2 (same_refl c) (same_refl c)
  · obtain ⟨c, hc, k, _⟩ := e.2 fun ψ hψ => ⟨fun ⟨c, hc, k, _⟩ => (no c hc k).elim, fun q => (n ψ hψ q).elim⟩
    exact no c hc k
  · obtain ⟨c, hc, k, _⟩ := e.2 fun ψ hψ q => (n ψ hψ q).elim
    exact no c hc k
end

/-! ## Independence -/

/-- One object, all of whose functions are false of everything. -/
def Blank : Str := ⟨Unit, fun _ _ => (), fun _ => False, fun _ _ => True, ()⟩
theorem blank_subs {u : RF} (h : SubE G u) : Blank.Valid G u := by
  cases h with
  | mk wa hx hy tp =>
    intro σ m ρ
    rw [tru_imp, tru_imp, tru_open, tru_open]
    exact fun _ h => h
/-- Where every function is false of everything, ∗14·17 and ∗14·171 fail. -/
theorem no_17 {M : Str} (all : ∀ b u, M.S b u) (no : ∀ u, ¬ M.tr u) {x : Nat} (σ ρ : Nat → M.D) :
    ¬ dtru M σ (f17 a (.neg (identT a (bound 0) (bound 0))) x) ρ ∧ ¬ dtru M σ (f171 a (.neg (identT a (bound 0) (bound 0))) x) ρ := by
  have k : ∀ b, ¬ ∀ z, M.S a z → (¬ M.same a z z ↔ M.same a z b) := fun b k => (k b (all _ _)).2 (same_refl b) (same_refl b)
  constructor <;> intro e <;>
    simp only [↓d_iff, ↓d_imp, d_base, d_all, d_scope, tru_neg, ↓tru_identT, tru_lift1, tru_atom1, v0, v1, vf] at e
  · obtain ⟨b, _, h, _⟩ := e.2 fun ψ _ => ⟨fun ⟨b, _, h, _⟩ => (k b h).elim, fun h => (no _ h).elim⟩
    exact k b h
  · obtain ⟨b, _, h, _⟩ := e.2 fun ψ _ h => (no _ h).elim
    exact k b h
/-- **∗13·101 for all expressions does not give ∗14·17 or ∗14·171.** What is missing
    says that some predicative function is true of x. -/
theorem subs_not_17 {x : Nat} : ¬ HTrace G (SubE G) (someP a x) ∧ ¬ DThm G (SubE G) (f17 a (.neg (identT a (bound 0) (bound 0))) x) ∧
    ¬ DThm G (SubE G) (f171 a (.neg (identT a (bound 0) (bound 0))) x) := by
  have m : Blank.Mod G fun _ => () := fun _ _ _ => trivial
  have n := no_17 (M := Blank) (a := a) (x := x) (fun _ _ => trivial) (fun _ => id) (fun _ => ()) fun _ => ()
  refine ⟨fun d => ?_, fun d => n.1 (d_sound d (fun _ => blank_subs) m _), fun d => n.2 (d_sound d (fun _ => blank_subs) m _)⟩
  obtain ⟨_, _, h⟩ := s_sound (fun _ => blank_subs) (qtrace_predicative.mpr d) _ m (fun _ => ())
  exact h

/-! ## What the axioms supply -/

variable (hG : WFC G) (rich : Rich G) (pa : Predicative a)
include hG rich pa
omit hG in
/-- "(∃ψ).ψ!x" where the condition "f!z ∨ ∼f!z" has a predicative equivalent. -/
theorem some_of_comp (cl : Closed Predicative G Ax) {x : Nat} (hx : G x = some a)
    (c : ∀ f, G f = some (P1 a) → HTrace G Ax (comp a (order a + 1) (.disj (.atom (app (free f) (bound 0))) (.neg (.atom (app (free f) (bound 0))))))) : HTrace G Ax (someP a x) := by
  have hP : Predicative (P1 a) := pred_one pa
  obtain ⟨f, _, hf⟩ := rich _ (predicative_wf _ hP) 0
  refine d_valid (d := .base (someP a x)) rich cl ⟨hP, _, .ap (.idx rfl) (.var hx)⟩ fun M v σ m ρ => ?_
  obtain ⟨ψ, hψ, k⟩ := v _ (c f hf) σ m ρ
  have k := (tru_iff _ _ _ _).mp (k _ (m x _ hx))
  exact ⟨ψ, hψ, k.mp (Classical.em _)⟩
theorem some_strict {r : RedMode} {ks : List Nat} {x : Nat} (hx : G x = some a) : HTrace G (Hist G .strict r ks) (someP a x) :=
  some_of_comp rich pa (hist_closed hG _ _ _) hx fun f hf => by
    have tf : RTyped G (rpush a rnil) (.atom (app (free f) (bound 0))) := ⟨_, .ap (.var hf) (.idx rfl)⟩
    rw [comp_one]
    refine .ax (.inl (.mk (as := .cons a .nil) ⟨⟨predicativeA_wf _ (pa_one pa), Nat.lt_succ_self _⟩, ⟨tf, tf⟩, ?_⟩ (pa_one pa) ⟨trivial, trivial⟩))
    show max (max (look G f) (order a)) (max (look G f) (order a)) ≤ max (order a) 0 + 1
    rw [show look G f = order a + 1 by simp [look, hf]; rfl]
    omega
theorem some_expressions {c : CompMode} {ks : List Nat} (k : 1 ∈ ks) {x : Nat} (hx : G x = some a) : HTrace G (Hist G c .expressions ks) (someP a x) :=
  some_of_comp rich pa (hist_closed hG _ _ _) hx fun f hf => by
    have tf : RTyped G (rpush a rnil) (.atom (app (free f) (bound 0))) := ⟨_, .ap (.var hf) (.idx rfl)⟩
    rw [comp_one]; exact .ax (.inr ⟨1, k, .mk (as := .cons a .nil) rfl (pa_one pa) ⟨tf, tf⟩ ⟨trivial, trivial⟩⟩)

/-- **∗14·17 and ∗14·171 without ∗12·1**: strict comprehension suffices. -/
theorem star14_17_without_reducibility {φ : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) {x : Nat} (hx : G x = some a) :
    DThm G (Hist G .strict .letters []) (f17 a φ x) ∧ DThm G (Hist G .strict .letters []) (f171 a φ x) :=
  have cl := hist_closed hG .strict .letters []
  ⟨star14_17 rich cl pa (fun h1 h2 => strict_symm hG rich pa h1 h2) hφ hx (some_strict hG rich pa hx), star14_171 rich cl pa (fun h1 h2 => strict_symm hG rich pa h1 h2) hφ hx (some_strict hG rich pa hx)⟩

omit pa in
/-- With ∗12·1 for function letters and strict comprehension, ∗14·15 fails at the
    expression f(z, c), as ∗13·101 does. -/
theorem letters_not_15 {x y c f n : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (hc : G c = some .ind) (hf : G f = some (two .ind .ind n)) (hn : 2 ≤ n)
    (ne : x ≠ y) (cx : c ≠ x) (cy : c ≠ y) :
    ¬ DThm G (Hist G .strict .letters [1]) (.imp (dEq .ind (eqz .ind x) y) (.iff (.scope .ind (.base (eqz .ind x)) (.base (.atom (app (app (free f) (bound 0)) (free c)))))
      (.base (rat y (.atom (app (app (free f) (bound 0)) (free c))))))) := fun d =>
  have pi : Predicative .ind := trivial
  letters_not_subs hG hx hy hc hf hn ne cx cy
    ((need_subs (p := .atom (app (app (free f) (bound 0)) (free c))) rich (hist_closed hG _ _ _) pi hx hy (fun h1 h2 => strict_symm hG rich pi h1 h2) ⟨_, .ap (.ap (.var hf) (.idx rfl)) (.var hc)⟩).2.1 d)
end M3

#print axioms M3.need_symm
#print axioms M3.need_subs
#print axioms M3.need_17
#print axioms M3.blank_subs
#print axioms M3.no_17
#print axioms M3.subs_not_17
#print axioms M3.some_of_comp
#print axioms M3.some_strict
#print axioms M3.some_expressions
#print axioms M3.star14_17_without_reducibility
#print axioms M3.letters_not_15
