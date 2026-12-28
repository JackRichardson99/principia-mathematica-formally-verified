import Research.M3.TypicalAmbiguity
import Research.M3.Star13Models
/-
CC-031 · Raising the order of a function, and cumulativity.
Experimental, AI-drafted, pending review by Codex. Exact typing stays the baseline.

Five senses of "a function of order n is also one of order m, n ≤ m":

1. syntactic reclassification   the same term gets both types. Refuted here:
                                `rhas_unique`, `no_reclassification`.
2. coextensional representation some function of order m has the same values.
                                A theorem of theory A: `represent_up`.
3. inclusion of domains         D(n) ⊆ D(m). True in the partition models,
                                `mon_inclusion`; in any model of comprehension
                                up to agreement on the arguments, `model_up`.
4. an explicit embedding        for functions as arguments of functions, by a
                                definable F', `argument_raising`.
5. implicit cumulative typing   Church's clause "of type β or directly lower" (1976, as
                                given by B. Linsky, *Russell* 10 (1990) p. 126
                                n. 2). A separate relation `CHas`; not used by
                                `RTrace`.

Nothing goes down: `no_lowering` for types, `A_not_unary` for functions,
`degree_not_up` for PM's identities of different degrees.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a : RTy}

/-! ## 1. No reclassification -/

theorem no_reclassification {B : RCtx} {t : T} {r : Args} {n m : Nat} (h : RHas G B t (.pred r n)) (k : RHas G B t (.pred r m)) :
    n = m := (RTy.pred.inj (rhas_unique h k)).2

/-! ## 2. Coextensional representation -/

/-- An admissible matrix is admissible at every higher order. -/
theorem admissible_up {n m : Nat} {p : RF} (h : Admissible G a n p) (le : n ≤ m) : Admissible G a m p :=
  ⟨⟨h.wf.1, Nat.lt_of_lt_of_le h.wf.2 le⟩, h.ty, Nat.le_trans h.ord le⟩
theorem admissible2_up {b : RTy} {n m : Nat} {p : RF} (h : Admissible2 G a b n p) (le : n ≤ m) : Admissible2 G a b m p :=
  ⟨⟨h.wf.1, Nat.lt_of_lt_of_le h.wf.2 le⟩, h.ty, Nat.le_trans h.ord le⟩

theorem name_admissible {f n : Nat} (hG : WFC G) (hf : G f = some (one a n)) : Admissible G a n (.atom (app (free f) (bound 0))) := by
  have lt := argument_below a .nil n (hG _ _ hf)
  refine ⟨hG _ _ hf, ⟨n, .ap (.var hf) (.idx rfl)⟩, ?_⟩
  show max (look G f) (order a) ≤ n
  rw [look_some hf]; show max n (order a) ≤ n; omega

/-- **Raising is a theorem of theory A**: (∃g)(x) . fx ≡ gx, g of any order m ≥ n. -/
theorem represent_up {f n m : Nat} (hG : WFC G) (hf : G f = some (one a n)) (le : n ≤ m) :
    RTrace G (ThA G) (comp a m (.atom (app (free f) (bound 0)))) :=
  .ax (.inl (.inl (.mk (admissible_up (name_admissible hG hf) le))))
theorem represent_up2 {b : RTy} {f n m : Nat} (hG : WFC G) (hf : G f = some (two a b n)) (le : n ≤ m) :
    RTrace G (ThA G) (comp2 a b m (.atom (app (app (free f) (bound 1)) (bound 0)))) := by
  have w := hG _ _ hf
  have lt : max (order a) (max (order b) 0) < n := w.2
  refine .ax (.inl (.inr (.mk ⟨⟨w.1, Nat.lt_of_lt_of_le w.2 le⟩, ⟨n, .ap (.ap (.var hf) (.idx rfl)) (.idx rfl)⟩, ?_⟩)))
  show max (max (look G f) (order a)) (order b) ≤ m
  rw [look_some hf]; show max (max n (order a)) (order b) ≤ m; omega

/-! ## 3. Domains -/

theorem mon_inclusion {α : Type} {𝒜 : (α → Prop) → Prop} {as : Args} {n m : Nat} (le : n ≤ m) {v : Dom α (eraseA as)}
    (h : Mon 𝒜 low (.pred as n) v) : Mon 𝒜 low (.pred as m) v := fun k => h (Nat.le_trans le k)

/-- In every model of comprehension a function has an equivalent one at each
    higher order. The two agree on the arguments in the domain. -/
theorem model_up {α : Type} {S : RPart α} (hc : ∀ u, Comp G u → Holds S G u) {f n m : Nat} (hG : WFC G)
    (hf : G f = some (one a n)) (le : n ≤ m) {σ : Nat → TV α} (s : RMod S G σ) {v : Dom α (erase a) → Prop} (hv : S (one a n) v) :
    ∃ w : Dom α (erase a) → Prop, S (one a m) w ∧ ∀ x, S a x → (v x ↔ w x) := by
  have m' := rmod_update (y := f) (a := one a n) (v := v) hv s hf
  obtain ⟨w, hw, k⟩ := (comp_sat _ _).mp (hc _ (.mk (admissible_up (name_admissible hG hf) le)) _ m' fun _ => none)
  refine ⟨w, hw, fun x hx => Iff.trans ?_ (k x hx)⟩
  show _ ↔ taccepts (tapp (tupdate σ f _ f) _)
  simp only [tupdate, ite_true]; exact (val_app v x).symm

/-! ## 4. Functions as arguments -/

/-- F'(g) := (∃f)((x)(fx ≡ gx) . F f), for g of order m and f of order n ≤ m. It is
    a function of g by comprehension. For F that respects coextension, F'(g) and
    F(f) agree when f and g are coextensive; that premise is not a theorem here. -/
theorem argument_raising {F n m k : Nat} (hG : WFC G) (hF : G F = some (one (one a n) k)) (le : n ≤ m) (wa : WF a) :
    RTrace G (ThA G) (comp (one a m) (max k (m+1)) (.ex (one a n) (.conj
      (.all a (.iff (.atom (app (bound 1) (bound 0))) (.atom (app (bound 2) (bound 0))))) (.atom (app (free F) (bound 0)))))) := by
  have wF := hG _ _ hF
  have wn : WF (one a n) := wF.1.1
  have l1 := argument_below a .nil n wn
  have l2 : n < k := argument_below (one a n) .nil k wF
  have wm : WF (one a m) := ⟨wn.1, Nat.lt_of_lt_of_le wn.2 le⟩
  have t1 : RTyped G (rpush a (rpush (one a n) (rpush (one a m) rnil))) (.atom (app (bound 1) (bound 0))) := ⟨n, .ap (.idx rfl) (.idx rfl)⟩
  have t2 : RTyped G (rpush a (rpush (one a n) (rpush (one a m) rnil))) (.atom (app (bound 2) (bound 0))) := ⟨m, .ap (.idx rfl) (.idx rfl)⟩
  refine .ax (.inl (.inl (.mk ⟨⟨⟨wm, trivial⟩, by show max m 0 < _; omega⟩,
    ⟨wn, ⟨wa, ⟨t1, t2⟩, t2, t1⟩, k, .ap (.var hF) (.idx rfl)⟩, ?_⟩)))
  show max (n + 1) (max (max (order a + 1) (max (max (max n (order a)) (max m (order a))) (max (max m (order a)) (max n (order a)))))
    (max (look G F) n)) ≤ _
  rw [look_some hF]
  show max (n + 1) (max (max (order a + 1) (max (max (max n (order a)) (max m (order a))) (max (max m (order a)) (max n (order a)))))
    (max k n)) ≤ _
  omega

/-! ## 5. Cumulative typing, a separate relation -/

/-- b, or directly lower: the same arguments and a smaller order. -/
inductive Below : RTy → RTy → Prop
  | refl (c : RTy) : Below c c
  | lower {as n m} : n < m → Below (.pred as n) (.pred as m)

/-- Church's application clause. -/
inductive CHas (G : RCtx) : RCtx → T → RTy → Prop
  | var {B y a} : G y = some a → CHas G B (free y) a
  | idx {B i a} : B i = some a → CHas G B (bound i) a
  | ap {B f u a b r n} : CHas G B f (.pred (.cons a r) n) → CHas G B u b → Below b a → CHas G B (app f u) (.pred r n)

/-- Exact typing is a special case. -/
theorem exact_cumulative {B : RCtx} {t : T} {b : RTy} (h : RHas G B t b) : CHas G B t b := by
  induction h with
  | var e => exact .var e
  | idx e => exact .idx e
  | ap _ _ ih jh => exact .ap ih jh (.refl _)
/-- The order of a term is still unique: the clause relaxes arguments, not terms. -/
theorem chas_unique {B : RCtx} {t : T} {b c : RTy} (h : CHas G B t b) (k : CHas G B t c) : b = c := by
  induction h generalizing c with
  | var e => cases k with | var e' => exact Option.some.inj (e.symm.trans e')
  | idx e => cases k with | idx e' => exact Option.some.inj (e.symm.trans e')
  | ap _ _ _ ih _ =>
    cases k with
    | ap k1 _ _ => have := RTy.pred.inj (ih k1); rw [(Args.cons.inj this.1).2, this.2]
theorem below_erase {b c : RTy} (h : Below b c) : erase b = erase c := by cases h <;> rfl
theorem below_order {b c : RTy} (h : Below b c) : order b ≤ order c := by
  cases h with
  | refl => exact Nat.le_refl _
  | lower l => exact Nat.le_of_lt l
/-- Erasure into M2 still preserves typing. -/
theorem cumulative_erase {B : RCtx} {t : T} {b : RTy} (h : CHas G B t b) : Has (eraseC G) (eraseC B) t (erase b) := by
  induction h with
  | var e => exact .var (by simp [eraseC, e])
  | idx e => exact .idx (by simp [eraseC, e])
  | ap _ _ l ih jh => exact .ap ih (below_erase l ▸ jh)

/-- Three names: individuals' predicates of orders 1 and 2, and a function of
    predicates of order 2. -/
def Gc : RCtx := fun | 0 => some (one .ind 1) | 1 => some (one .ind 2) | 2 => some (one (one .ind 2) 3) | 3 => some (one (one .ind 1) 2) | _ => none
/-- **Strictness**: cumulative typing accepts an argument that exact typing rejects. -/
theorem cumulative_is_wider : CHas Gc rnil (app (free 2) (free 0)) (.pred .nil 3) ∧ ∀ b, ¬ RHas Gc rnil (app (free 2) (free 0)) b := by
  refine ⟨.ap (.var rfl) (.var rfl) (.lower (by decide)), fun b h => ?_⟩
  cases h with
  | ap h1 h2 => cases h1 with | var e => cases h2 with | var e' => cases e; cases e'
/-- **No lowering**: neither relation accepts an argument of higher order. -/
theorem no_lowering : ∀ b, ¬ CHas Gc rnil (app (free 3) (free 1)) b := fun b h => by
  cases h with
  | ap h1 h2 l => cases h1 with
    | var e => cases h2 with
      | var e' => cases e; cases e'; cases l with | lower l => exact absurd l (by decide)
/-- The vicious-circle principle survives: no function takes itself. -/
theorem cumulative_no_self {B : RCtx} (hG : WFC G) (hB : WFC B) (t : T) (b : RTy) : ¬ CHas G B (app t t) b := fun h => by
  have wf : ∀ {t b}, CHas G B t b → WF b := by
    intro t b h
    induction h with
    | var e => exact hG _ _ e
    | idx e => exact hB _ _ e
    | @ap f u a b r n _ _ _ ih _ =>
      have w := ih; exact ⟨w.1.2, by have := w.2; simp only [maxOrder] at this; omega⟩
  cases h with
  | @ap _ _ a c r n h1 h2 l =>
    have e := chas_unique h1 h2
    have lt := argument_below a r n (wf h1)
    have := below_order l
    rw [← e] at this; exact Nat.not_le_of_lt lt this

/-! ## 6. PM's "identities of different degrees" (p. 177) -/

/-- x and y agree in all functions of order n. -/
abbrev identD (a : RTy) (n x y : Nat) : RF := .all (one a n) (.imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y))))
theorem identD_predicative (x y : Nat) : identD a (order a + 1) x y = ident' a x y := rfl
theorem identD_ok {n x y : Nat} (w : WF (one a n)) (hx : G x = some a) (hy : G y = some a) : Ok G (identD a n x y) :=
  ⟨w, ⟨_, .ap (.idx rfl) (.var hx)⟩, ⟨_, .ap (.idx rfl) (.var hy)⟩⟩

theorem degree_step {n m x y : Nat} (wn : WF (one a n)) (wm : WF (one a m)) (sn : Sup G (one a n)) (sm : Sup G (one a m))
    (hx : G x = some a) (hy : G y = some a)
    (r : ∀ f, G f = some (one a n) → RTrace G Ax (comp a m (.atom (app (free f) (bound 0))))) :
    RTrace G Ax (.imp (identD a m x y) (identD a n x y)) := by
  obtain ⟨f, f1, hf⟩ := sn (x + y + 1)
  obtain ⟨g, g1, hg⟩ := sm (f + 1)
  have n1 : x ≠ f ∧ y ≠ f := ⟨by omega, by omega⟩
  have n2 : x ≠ g ∧ y ≠ g ∧ f ≠ g := ⟨by omega, by omega, by omega⟩
  have wa : WF a := wn.1.1
  have oM := identD_ok (G := G) wm hx hy
  have oN := identD_ok (G := G) wn hx hy
  let p : RF := .atom (app (free f) (bound 0))
  have tp : RTyped G (rpush a rnil) p := ⟨_, .ap (.var hf) (.idx rfl)⟩
  have tg : RTyped G (rpush a rnil) (.atom (app (free g) (bound 0))) := ⟨_, .ap (.var hg) (.idx rfl)⟩
  let A : RF := .all a (.iff p (.atom (app (free g) (bound 0))))
  have oA : Ok G A := ⟨wa, ⟨tp, tg⟩, tg, tp⟩
  have at' : ∀ {z w k : Nat}, G z = some (one a k) → G w = some a → Ok G (.atom (app (free z) (free w))) := fun h k => ⟨_, .ap (.var h) (.var k)⟩
  have fx := at' hf hx; have fy := at' hf hy; have gx := at' hg hx; have gy := at' hg hy
  have i1 : RTrace G Ax (.imp A (.iff (.atom (app (free f) (free x))) (.atom (app (free g) (free x))))) := .inst hx oA.2
  have i2 : RTrace G Ax (.imp A (.iff (.atom (app (free f) (free y))) (.atom (app (free g) (free y))))) := .inst hy oA.2
  have i3 : RTrace G Ax (.imp (identD a m x y) (.imp (.atom (app (free g) (free x))) (.atom (app (free g) (free y))))) := .inst hg oM.2
  have k : RTrace G Ax (.imp A (.imp (identD a m x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y)))))) :=
    .mp i3 (.mp i2 (.mp i1 (tautL [A, identD a m x y, .atom (app (free f) (free x)), .atom (app (free f) (free y)),
      .atom (app (free g) (free x)), .atom (app (free g) (free y))]
      (.i (.i (.v 0) (.e (.v 2) (.v 4))) (.i (.i (.v 0) (.e (.v 3) (.v 5))) (.i (.i (.v 1) (.i (.v 4) (.v 5)))
        (.i (.v 0) (.i (.v 1) (.i (.v 2) (.v 3))))))) (by oks) fx (by table))))
  have e : RTrace G Ax (.imp (identD a m x y) (.imp (.atom (app (free f) (free x))) (.atom (app (free f) (free y))))) :=
    .mp (r f hf) (ex_elim (u := .all a (.iff (rapply (under weak) p) (.atom (app (bound 1) (bound 0))))) hg wm ⟨oM, fx, fy⟩
      (comp_typed wm tp).2 (by simp [mentions, FV, n2]) (by simp [p, mentions, FV, rapply, act, under, weak, ren, n2]) (by rw [comp_open]; exact k))
  exact gen_imp (u := .imp (.atom (app (bound 0) (free x))) (.atom (app (bound 0) (free y)))) hf wn oM oN.2
    (by simp [mentions, FV, n1]) (by simp [mentions, FV, n1]) e

/-- A higher degree gives every lower one, in theory A. -/
theorem degree_down {n m x y : Nat} (hG : WFC G) (wn : WF (one a n)) (le : n ≤ m) (sn : Sup G (one a n)) (sm : Sup G (one a m))
    (hx : G x = some a) (hy : G y = some a) : RTrace G (ThA G) (.imp (identD a m x y) (identD a n x y)) :=
  degree_step wn ⟨wn.1, Nat.lt_of_lt_of_le wn.2 le⟩ sn sm hx hy fun _ hf => represent_up hG hf le

/-- **With ∗12·1 there is one identity**: the predicative degree gives all. -/
theorem degree_collapse {n x y : Nat} (wn : WF (one a n)) (sn : Sup G (one a n)) (sp : Sup G (one a (order a + 1)))
    (hx : G x = some a) (hy : G y = some a) : RTrace G (ThB G) (.imp (ident' a x y) (identD a n x y)) :=
  degree_step wn (pred_wf wn.1.1) sn sp hx hy fun _ hf => rep_name hf

/-- **Without it the degrees differ**: PM's remark on p. 177, as a theorem about A. -/
theorem degree_not_up {n x y : Nat} (hx : G x = some .ind) (hy : G y = some .ind) (hn : 2 ≤ n) (ne : x ≠ y) :
    ¬ RTrace G (ThA G) (.imp (ident' .ind x y) (identD .ind n x y)) := fun d => by
  obtain ⟨σ, m, e1⟩ := mon_assign (𝒜 := noSets) (g := low) true hx (v := true) trivial
  have m' := rmod_update (y := y) (a := .ind) (v := false) trivial m hy
  have h := r_sound (S := K') (fun u h => mon_base u (thA_iff.mp h)) d _ m' (fun _ => none)
  have e1' : tupdate σ y (some ⟨erase .ind, (false : Bool)⟩) x = some ⟨erase .ind, true⟩ := by simp [tupdate, ne, e1]
  have e2 : tupdate σ y (some ⟨erase .ind, (false : Bool)⟩) y = some ⟨erase .ind, false⟩ := by simp [tupdate]
  rcases h with h | h
  · exact h ((ident_sat (a := .ind) e1' e2 _).mpr fun f hf => indiscernible_not_equal.1 f hf)
  · have h := h (fun b : Bool => b = true) (fun k => absurd k (by show ¬ n ≤ 1; omega))
    rcases h with h | h
    · refine h ?_
      show taccepts (tapp _ (tupdate σ y _ x))
      rewrite [e1']; exact (val_app (a := .ind) (fun b : Bool => b = true) true).mpr rfl
    · have h : taccepts (tapp _ (tupdate σ y _ y)) := h
      rewrite [e2] at h; cases (val_app (a := .ind) (fun b : Bool => b = true) false).mp h

end M3

#print axioms M3.no_reclassification
#print axioms M3.admissible_up
#print axioms M3.admissible2_up
#print axioms M3.name_admissible
#print axioms M3.represent_up
#print axioms M3.represent_up2
#print axioms M3.mon_inclusion
#print axioms M3.model_up
#print axioms M3.argument_raising
#print axioms M3.exact_cumulative
#print axioms M3.chas_unique
#print axioms M3.below_erase
#print axioms M3.below_order
#print axioms M3.cumulative_erase
#print axioms M3.cumulative_is_wider
#print axioms M3.no_lowering
#print axioms M3.cumulative_no_self
#print axioms M3.identD_predicative
#print axioms M3.identD_ok
#print axioms M3.degree_step
#print axioms M3.degree_down
#print axioms M3.degree_collapse
#print axioms M3.degree_not_up
