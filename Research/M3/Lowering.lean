import Research.M3.HigherArity
/-
CC-052, CC-054 · Reducibility at k+1 arguments gives it at k, and what that uses.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`lower_exact` derives ∗12-reducibility for one name y of type (as)/n from three
closed formulas and nothing else:

  D1  comprehension at c, as for the matrix φ(ȳ), x idle          order n
  D2  reducibility at c, as for one name z                        (the axiom)
  D3  comprehension at as for the matrix w(c₀, ȳ)                 predicative

with four fresh names: z, w, v for functions, and c₀ of the type c of the idle
argument. D1 and D3 are admissible when the order of c does not exceed that of as. For k = 1 the diagonal
w(x, x) of `unary_from_binary` is not needed.

`unary_needs_comp1` : without comprehension for one argument ∗12·11 does not
give ∗12·1; `binary_needs_comp2` (Reducibility.lean) says the same of
comprehension for two arguments.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Actions under k quantifiers -/

theorem undN_lt : ∀ {k i : Nat} (s : Action), i < k → (undN k s).idx i = bound i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k+1, i, s, h => by
    by_cases e : i < k
    · exact undN_lt (under s) e
    · have : i = k := by omega
      subst this
      have : ∀ (k : Nat) (s : Action) (j m : Nat), s.idx j = bound m → (undN k s).idx (k+j) = bound (k+m) := by
        intro k; induction k with
        | zero => intro s j m h; rw [Nat.zero_add, Nat.zero_add]; exact h
        | succ k ih => intro s j m h; have := ih (under s) (j+1) (m+1) (by show liftT (s.idx j) = _; rw [h]; rfl)
                       rw [show k + 1 + j = k + (j+1) by omega, show k + 1 + m = k + (m+1) by omega]; exact this
      exact this i (under s) 0 0 rfl
theorem undN_free : ∀ (k : Nat) (s : Action) (j x : Nat), s.idx j = free x → (undN k s).idx (k+j) = free x
  | 0, _, _, _, h => by rw [Nat.zero_add]; exact h
  | k+1, s, j, x, h => by
    rw [show k + 1 + j = k + (j+1) by omega]
    exact undN_free k (under s) (j+1) x (by show liftT (s.idx j) = _; rw [h]; rfl)
theorem undN_bound : ∀ (k : Nat) (s : Action) (j m : Nat), s.idx j = bound m → (undN k s).idx (k+j) = bound (k+m)
  | 0, _, _, _, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | k+1, s, j, m, h => by
    rw [show k + 1 + j = k + (j+1) by omega, show k + 1 + m = k + (m+1) by omega]
    exact undN_bound k (under s) (j+1) (m+1) (by show liftT (s.idx j) = _; rw [h]; rfl)
theorem undN_name : ∀ (k : Nat) (s : Action), (∀ z, s.name z = free z) → ∀ z, (undN k s).name z = free z
  | 0, _, h => h
  | k+1, s, h => undN_name k (under s) fun z => by show liftT (s.name z) = _; rw [h z]; rfl

theorem apply_allN : ∀ (as : Args) (s : Action) (p : RF), rapply s (allN as p) = allN as (rapply (undN (lenA as) s) p)
  | .nil, _, _ => rfl
  | .cons a r, s, p => congrArg (RF.bind univ a) (apply_allN r (under s) p)
theorem act_sp (s : Action) : ∀ (k : Nat) (t : T), (∀ i < k, s.idx i = bound i) → act s (sp k t) = sp k (act s t)
  | 0, _, _ => rfl
  | k+1, t, h => by
    show act s (sp k (app t (bound k))) = sp k (app (act s t) (bound k))
    rw [act_sp s k _ fun i hi => h i (by omega)]
    show sp k (app (act s t) (s.idx k)) = _
    rw [h k (by omega)]

/-- Terms built from names by application. -/
def Cl : T → Prop
  | .free _ => True
  | .app f a => Cl f ∧ Cl a
  | _ => False
theorem cl_app (z x : Nat) : Cl (app (free z) (free x)) := ⟨trivial, trivial⟩
theorem act_cl {s : Action} (h : ∀ z, s.name z = free z) : ∀ {t : T}, Cl t → act s t = t
  | .free z, _ => h z
  | .app _ _, c => congrArg₂ app (act_cl h c.1) (act_cl h c.2)
  | .bound _, c => c.elim
  | .all _ _, c => c.elim
theorem has_cl {B D : RCtx} {t : T} {a : RTy} (c : Cl t) (h : RHas G B t a) : RHas G D t a := by
  induction h with
  | var e => exact .var e
  | idx => exact c.elim
  | ap _ _ ih jh => exact .ap (ih c.1) (jh c.2)

/-! ## 2. Typing and order of the k-ary forms -/

theorem pushN_at : ∀ (r : Args) (B : RCtx) (i : Nat), pushN r B (lenA r + i) = B i
  | .nil, _, i => by show _ = _; rw [show lenA .nil + i = i from Nat.zero_add i]; rfl
  | .cons a r, B, i => by
    have := pushN_at r (rpush a B) (i+1)
    rw [show lenA (.cons a r) + i = lenA r + (i+1) by show lenA r + 1 + i = _; omega]; exact this
theorem sp_has : ∀ (as : Args) {B : RCtx} {t : T} {n : Nat}, RHas G (pushN as B) t (.pred as n) → RHas G (pushN as B) (sp (lenA as) t) (.pred .nil n)
  | .nil, _, _, _, h => h
  | .cons a r, B, _, _, h => sp_has r (B := rpush a B) (.ap h (.idx (by have := pushN_at r (rpush a B) 0; exact this)))
theorem sp_ord : ∀ (as : Args) {B : RCtx} {t : T} {n : Nat}, maxOrder as ≤ n → ordT G (pushN as B) t ≤ n → ordT G (pushN as B) (sp (lenA as) t) ≤ n
  | .nil, _, _, _, _, h => h
  | .cons a r, B, _, n, m, h => sp_ord r (B := rpush a B) (Nat.le_trans (Nat.le_max_right _ _) m) (Nat.max_le.mpr ⟨h, by
      have := pushN_at r (rpush a B) 0
      show look (pushN r (rpush a B)) (lenA r) ≤ n
      rw [look, show pushN r (rpush a B) (lenA r) = some a from this]
      exact Nat.le_trans (Nat.le_max_left _ _) m⟩)
theorem allN_typed : ∀ {as : Args} {B : RCtx} {p : RF}, WFA as → RTyped G (pushN as B) p → RTyped G B (allN as p)
  | .nil, _, _, _, h => h
  | .cons _ _, _, _, w, h => ⟨w.1, allN_typed w.2 h⟩
theorem mentions_allN {y : Nat} : ∀ {as : Args} {p : RF}, mentions y (allN as p) ↔ mentions y p
  | .nil, _ => .rfl
  | .cons _ r, _ => mentions_allN (as := r)
theorem fv_sp {y : Nat} : ∀ {k : Nat} {t : T}, FV y (sp k t) ↔ FV y t
  | 0, _ => .rfl
  | k+1, _ => (fv_sp (k := k)).trans ⟨fun h => h.elim id fun h => h.elim, .inl⟩

/-- (ȳ)(t(ȳ) ≡ u(ȳ)). -/
abbrev EQ (as : Args) (t u : T) : RF := allN as (.iff (.atom (sp (lenA as) t)) (.atom (sp (lenA as) u)))
theorem eq_typed {as : Args} {B : RCtx} {t u : T} {n m : Nat} (w : WFA as) (ht : RHas G (pushN as B) t (.pred as n)) (hu : RHas G (pushN as B) u (.pred as m)) :
    RTyped G B (EQ as t u) :=
  have a : RTyped G (pushN as B) (.atom (sp (lenA as) t)) := ⟨n, sp_has as ht⟩
  have b : RTyped G (pushN as B) (.atom (sp (lenA as) u)) := ⟨m, sp_has as hu⟩
  allN_typed w ⟨⟨a, b⟩, b, a⟩
theorem eq_apply (as : Args) (s : Action) (t u : T) : rapply s (EQ as t u) = EQ as (act (undN (lenA as) s) t) (act (undN (lenA as) s) u) := by
  rw [apply_allN]
  show allN as (.iff (.atom (act _ (sp _ t))) (.atom (act _ (sp _ u)))) = _
  rw [act_sp _ _ _ fun i h => undN_lt s h, act_sp _ _ _ fun i h => undN_lt s h]
theorem eq_fresh {as : Args} {t u : T} {y : Nat} (h : ¬ FV y t) (k : ¬ FV y u) : ¬ mentions y (EQ as t u) := fun m => by
  have := mentions_allN.mp m
  simp only [mentions, fv_sp] at this
  rcases this with (a | a) | (a | a) <;> first | exact h a | exact k a

/-- Opening the first of the variables. -/
theorem eq_open {r : Args} {t u : T} (ht : Cl t) (hu : Cl u) (x : Nat) :
    rat x (EQ r (app t (bound (lenA r))) (app u (bound (lenA r)))) = EQ r (app t (free x)) (app u (free x)) := by
  show rapply (openA (free x)) _ = _
  rw [eq_apply]
  have e : (undN (lenA r) (openA (free x))).idx (lenA r) = free x := undN_free (lenA r) (openA (free x)) 0 x rfl
  have n := undN_name (lenA r) (openA (free x)) fun _ => rfl
  show EQ r (app (act _ t) ((undN _ _).idx _)) (app (act _ u) ((undN _ _).idx _)) = _
  rw [e, act_cl n ht, act_cl n hu]

def SupA (G : RCtx) : Args → Prop
  | .nil => True
  | .cons a r => Sup G a ∧ SupA G r

/-- **Formal equivalence at k arguments is transitive.** -/
theorem eq_trans' : ∀ (as : Args) {t u v : T} {n m l : Nat}, SupA G as → WFA as → Cl t → Cl u → Cl v → RHas G rnil t (.pred as n) → RHas G rnil u (.pred as m) →
    RHas G rnil v (.pred as l) → RTrace G Ax (.imp (.conj (EQ as t u) (EQ as u v)) (EQ as t v))
  | .nil, t, u, v, n, m, l, _, _, _, _, _, ht, hu, hv => by
    have a : Ok G (.atom t) := ⟨n, ht⟩; have b : Ok G (.atom u) := ⟨m, hu⟩; have c : Ok G (.atom v) := ⟨l, hv⟩
    exact tautL [.atom t, .atom u, .atom v] (.i (.c (.e (.v 0) (.v 1)) (.e (.v 1) (.v 2))) (.e (.v 0) (.v 2))) (by oks) a (by table)
  | .cons a r, t, u, v, n, m, l, sup, w, ct, cu, cv, ht, hu, hv => by
    obtain ⟨x, hx, gx⟩ := sup.1 (max (topT t) (max (topT u) (topT v)))
    have ft : ¬ FV x t := topT_fresh (by omega); have fu : ¬ FV x u := topT_fresh (by omega); have fv : ¬ FV x v := topT_fresh (by omega)
    have ty : ∀ {t : T} {n : Nat}, Cl t → RHas G rnil t (.pred (.cons a r) n) → RHas G rnil (app t (free x)) (.pred r n) := fun _ h => .ap h (.var gx)
    have hyp : ∀ {t u : T} {n m : Nat}, Cl t → Cl u → RHas G rnil t (.pred (.cons a r) n) → RHas G rnil u (.pred (.cons a r) m) →
        Ok G (EQ (.cons a r) t u) ∧ Ok G (EQ r (app t (free x)) (app u (free x))) ∧
        RTyped G (rpush a rnil) (EQ r (app t (bound (lenA r))) (app u (bound (lenA r)))) ∧
        RTrace G Ax (.imp (EQ (.cons a r) t u) (EQ r (app t (free x)) (app u (free x)))) := fun {t u n m} ct cu ht hu => by
      have o := eq_typed (as := .cons a r) (B := rnil) w (has_cl ct ht) (has_cl cu hu)
      have i := RTrace.inst (Ax := Ax) (u := EQ r (app t (bound (lenA r))) (app u (bound (lenA r)))) gx o.2
      rw [eq_open ct cu x] at i
      exact ⟨o, eq_typed w.2 (has_cl (t := app t (free x)) ⟨ct, trivial⟩ (ty ct ht)) (has_cl (t := app u (free x)) ⟨cu, trivial⟩ (ty cu hu)), o.2, i⟩
    obtain ⟨o1, p1, _, i1⟩ := hyp ct cu ht hu
    obtain ⟨o2, p2, _, i2⟩ := hyp cu cv hu hv
    obtain ⟨o3, p3, q3, _⟩ := hyp ct cv ht hv
    have ih := eq_trans' r (t := app t (free x)) (u := app u (free x)) (v := app v (free x)) (n := n) (m := m) (l := l) sup.2 w.2 ⟨ct, trivial⟩ ⟨cu, trivial⟩ ⟨cv, trivial⟩ (ty ct ht) (ty cu hu) (ty cv hv)
    refine gen_imp (u := EQ r (app t (bound (lenA r))) (app v (bound (lenA r)))) gx w.1 (by exact ⟨o1, o2⟩) q3
      (fun h => h.elim (eq_fresh ft fu) (eq_fresh fu fv)) (eq_fresh (fun h => h.elim ft id) (fun h => h.elim fv id)) ?_
    rw [eq_open ct cv x]
    exact .mp ih (.mp i2 (.mp i1 (tautL [EQ (.cons a r) t u, EQ (.cons a r) u v, _, _, _]
      (.i (.i (.v 0) (.v 2)) (.i (.i (.v 1) (.v 3)) (.i (.i (.c (.v 2) (.v 3)) (.v 4)) (.i (.c (.v 0) (.v 1)) (.v 4)))))
      (by oks) o1 (by table))))

/-! ## 3. From k+1 arguments to k -/

/-- (∃f)(ȳ)(t(ȳ) ≡ f(ȳ)), f of order n. -/
abbrev exEQ (as : Args) (n : Nat) (t : T) : RF := .ex (.pred as n) (EQ as t (bound (lenA as)))
theorem comp_closed {as : Args} {n : Nat} {t : T} (c : Cl t) : compN as n (.atom (sp (lenA as) t)) = exEQ as n t := by
  show RF.ex _ (allN as (.iff (.atom (act _ (sp _ t))) _)) = _
  rw [act_sp _ _ _ fun i h => undN_lt weak h, act_cl (undN_name _ _ fun _ => rfl) c]
theorem redN_eq (as : Args) (y : Nat) : redN as y = exEQ as (maxOrder as + 1) (free y) := rfl
/-- D1: the idle argument. -/
abbrev dummy (c : RTy) (as : Args) (n y : Nat) : RF := compN (.cons c as) n (.atom (sp (lenA as) (free y)))
theorem dummy_eq (c : RTy) (as : Args) (n y : Nat) : dummy c as n y =
    .ex (.pred (.cons c as) n) (.all c (EQ as (free y) (app (bound (lenA as + 1)) (bound (lenA as))))) := by
  show RF.ex _ (RF.all c (allN as (.iff (.atom (act _ (sp _ (free y)))) _))) = _
  rw [show act (undN (lenA (.cons c as)) weak) (sp (lenA as) (free y)) = sp (lenA as) (free y) from by
    show act (undN (lenA as) (under weak)) _ = _
    rw [act_sp _ _ _ fun i h => undN_lt (under weak) h, act_cl (undN_name _ (under weak) fun _ => rfl) (t := free y) trivial]]
  rfl

/-- An existential of this shape is used through one fresh name. -/
theorem use_ex {as : Args} {n v : Nat} {t : T} {C : RF} (w : WF (.pred as n)) (hv : G v = some (.pred as n)) (ct : Cl t) {m : Nat}
    (ht : RHas G rnil t (.pred as m)) (hC : Ok G C) (fC : ¬ mentions v C) (ft : ¬ FV v t)
    (d : RTrace G Ax (exEQ as n t)) (e : RTrace G Ax (.imp (EQ as t (free v)) C)) : RTrace G Ax C := by
  have hB : (pushN as (rpush (.pred as n) rnil)) (lenA as) = some (.pred as n) := pushN_at as (rpush (.pred as n) rnil) 0
  refine .mp d (ex_elim hv w hC (eq_typed w.1 (has_cl ct ht) (.idx hB)) fC (eq_fresh ft id) ?_)
  show RTrace G Ax (.imp (rapply (openA (free v)) _) C)
  rw [eq_apply, act_cl (undN_name _ _ fun _ => rfl) ct]
  show RTrace G Ax (.imp (EQ as t ((undN _ _).idx _)) C)
  rw [show (undN (lenA as) (openA (free v))).idx (lenA as) = free v from undN_free (lenA as) (openA (free v)) 0 v rfl]; exact e

/-- **Every assumption of the descent, listed.** -/
theorem lower_exact {as : Args} {c : RTy} {n y z w v x : Nat} (hG : WFC G) (hy : G y = some (.pred as n))
    (hz : G z = some (.pred (.cons c as) n)) (hw : G w = some (.pred (.cons c as) (maxOrder (.cons c as) + 1)))
    (hv : G v = some (.pred as (maxOrder as + 1))) (hx : G x = some c)
    (fz : z ≠ y) (fw : w ≠ y ∧ w ≠ z) (fv : v ≠ y ∧ v ≠ w ∧ v ≠ x) (sup : SupA G as)
    (D1 : RTrace G Ax (dummy c as n y)) (D2 : RTrace G Ax (redN (.cons c as) z))
    (D3 : RTrace G Ax (compN as (maxOrder as + 1) (.atom (sp (lenA as) (app (free w) (free x)))))) : RTrace G Ax (redN as y) := by
  have wy := hG _ _ hy; have wz := hG _ _ hz; have ww := hG _ _ hw; have wv := hG _ _ hv; have wc := hG _ _ hx
  let W := redN as y
  have hB : ∀ (as : Args) (a : RTy), (pushN as (rpush a rnil)) (lenA as) = some a := fun as a => pushN_at as (rpush a rnil) 0
  have oW : Ok G W := ⟨wv, eq_typed wy.1 (.var hy) (.idx (hB _ _))⟩
  have nW : ∀ {q}, q ≠ y → ¬ mentions q W := fun h => eq_fresh (fun e => h (Eq.symm e)) id
  have tz : RHas G rnil (app (free z) (free x)) (.pred as n) := .ap (.var hz) (.var hx)
  have tw : RHas G rnil (app (free w) (free x)) (.pred as (maxOrder (.cons c as) + 1)) := .ap (.var hw) (.var hx)
  have ty : RHas G rnil (free y) (.pred as n) := .var hy
  have tv : RHas G rnil (free v) (.pred as (maxOrder as + 1)) := .var hv
  -- the matrix of D1 at z, and its instance at x
  let M1 : RF := .all c (EQ as (free y) (app (free z) (bound (lenA as))))
  have tB : ∀ {D : RCtx}, RHas G (pushN as (rpush c D)) (app (free z) (bound (lenA as))) (.pred as n) := .ap (.var hz) (.idx (pushN_at as (rpush c _) 0))
  have oM1 : Ok G M1 := ⟨wc, eq_typed wy.1 (.var hy) tB⟩
  have e1 : RTrace G Ax (.imp M1 (EQ as (free y) (app (free z) (free x)))) := by
    have := RTrace.inst (Ax := Ax) hx oM1.2
    rw [show rat x _ = _ from eq_apply as (openA (free x)) (free y) (app (free z) (bound (lenA as)))] at this
    rwa [show act (undN (lenA as) (openA (free x))) (app (free z) (bound (lenA as))) = app (free z) (free x) from
        congrArg₂ app (undN_name _ (openA (free x)) (fun _ => rfl) z) (undN_free (lenA as) (openA (free x)) 0 x rfl),
      act_cl (undN_name _ _ fun _ => rfl) (t := free y) trivial] at this
  let M2 : RF := EQ (.cons c as) (free z) (free w)
  have oM2 : Ok G M2 := eq_typed wz.1 (.var hz) (.var hw)
  have e2 : RTrace G Ax (.imp M2 (EQ as (app (free z) (free x)) (app (free w) (free x)))) := by
    have := RTrace.inst (Ax := Ax) (u := EQ as (app (free z) (bound (lenA as))) (app (free w) (bound (lenA as)))) hx oM2.2
    rwa [eq_open (t := free z) (u := free w) trivial trivial x] at this
  have oE : ∀ {t u : T} {n m : Nat}, Cl t → Cl u → RHas G rnil t (.pred as n) → RHas G rnil u (.pred as m) → Ok G (EQ as t u) :=
    fun ct cu ht hu => eq_typed wy.1 (has_cl ct ht) (has_cl cu hu)
  have o1 := oE (t := free y) trivial (cl_app _ _) ty tz
  have o2 := oE (cl_app _ _) (cl_app _ _) tz tw
  have o3 := oE (u := free v) (cl_app _ _) trivial tw tv
  have o4 := oE (t := free y) trivial (cl_app _ _) ty tw
  have o5 := oE (t := free y) (u := free v) trivial trivial ty tv
  have t1 := eq_trans' (Ax := Ax) as sup wy.1 (t := free y) trivial (cl_app _ _) (cl_app _ _) ty tz tw
  have t2 := eq_trans' (Ax := Ax) as sup wy.1 (t := free y) (v := free v) trivial (cl_app _ _) trivial ty tw tv
  have last : RTrace G Ax (.imp (EQ as (free y) (free v)) W) := by
    have := RTrace.exI (Ax := Ax) (u := EQ as (free y) (bound (lenA as))) hv oW.2
    rw [show rat v _ = _ from eq_apply as (openA (free v)) (free y) (bound (lenA as))] at this
    rwa [show act (undN (lenA as) (openA (free v))) (bound (lenA as)) = free v from undN_free (lenA as) (openA (free v)) 0 v rfl,
      act_cl (undN_name _ _ fun _ => rfl) (t := free y) trivial] at this
  -- D3 at v
  let E := EQ as (free y) (app (free w) (free x))
  have k3 : RTrace G Ax (.imp E W) := by
    rw [comp_closed (t := app (free w) (free x)) (cl_app _ _)] at D3
    refine use_ex wv hv (cl_app _ _) tw ⟨o4, oW⟩ (fun h => h.elim (eq_fresh (fun e => fv.1 (Eq.symm e)) (fun e => e.elim (fun e => fv.2.1 (Eq.symm e)) (fun e => fv.2.2 (Eq.symm e)))) (nW fv.1))
      (fun e => e.elim (fun e => fv.2.1 (Eq.symm e)) (fun e => fv.2.2 (Eq.symm e))) D3 ?_
    exact .mp last (.mp t2 (tautL [E, EQ as (app (free w) (free x)) (free v), EQ as (free y) (free v), W]
      (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.i (.v 2) (.v 3)) (.i (.v 1) (.i (.v 0) (.v 3))))) (by oks) oW (by table)))
  -- D2 at w
  have k2 : RTrace G Ax (.imp M1 W) := by
    refine use_ex ww hw (t := free z) trivial (.var hz) ⟨oM1, oW⟩ (fun h => h.elim (eq_fresh (fun e => fw.1 (Eq.symm e)) (fun e => e.elim (fun e => fw.2 (Eq.symm e)) id)) (nW fw.1))
      (fun e => fw.2 (Eq.symm e)) D2 ?_
    exact .mp k3 (.mp t1 (.mp e2 (.mp e1 (tautL [M1, M2, _, _, E, W]
      (.i (.i (.v 0) (.v 2)) (.i (.i (.v 1) (.v 3)) (.i (.i (.c (.v 2) (.v 3)) (.v 4)) (.i (.i (.v 4) (.v 5)) (.i (.v 1) (.i (.v 0) (.v 5)))))))
      (by oks) oW (by table)))))
  -- D1 at z
  rw [dummy_eq] at D1
  have hBz : (pushN as (rpush c (rpush (.pred (.cons c as) n) rnil))) (lenA as + 1) = some (.pred (.cons c as) n) := pushN_at as _ 1
  refine .mp D1 (ex_elim hz wz oW ⟨wc, eq_typed wy.1 (.var hy) (.ap (.idx hBz) (.idx (pushN_at as _ 0)))⟩ (nW fz)
    (eq_fresh (fun e => fz (Eq.symm e)) (fun e => e.elim id id)) ?_)
  have : rat z (.all c (EQ as (free y) (app (bound (lenA as + 1)) (bound (lenA as))))) = M1 := by
    show RF.all c (rapply (under (openA (free z))) _) = _
    rw [eq_apply, act_cl (undN_name _ (under (openA (free z))) fun _ => rfl) (t := free y) trivial]
    refine congrArg (RF.all c) (congrArg (EQ as (free y)) (congrArg₂ app ?_ ?_))
    · exact undN_free (lenA as) (under (openA (free z))) 1 z rfl
    · exact undN_bound (lenA as) (under (openA (free z))) 0 0 rfl
  rw [this]; exact k2

/-- The first two comprehension instances are admissible. -/
theorem dummy_adm {as : Args} {c : RTy} {n y : Nat} (hG : WFC G) (hy : G y = some (.pred as n)) (wc : WF c) (lc : order c ≤ maxOrder as) :
    CompN G (dummy c as n y) := by
  have wy := hG _ _ hy
  refine .mk ⟨⟨⟨wc, wy.1⟩, Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt lc wy.2, wy.2⟩⟩, ⟨n, sp_has as (B := rpush c rnil) (.var hy)⟩, ?_⟩
  exact sp_ord as (B := rpush c rnil) (Nat.le_of_lt wy.2) (by simp [ordT, look, hy, order])
theorem inst_adm {as : Args} {c : RTy} {w x : Nat} (wa : WFA as) (lc : order c ≤ maxOrder as)
    (hw : G w = some (.pred (.cons c as) (maxOrder (.cons c as) + 1))) (hx : G x = some c) :
    CompN G (compN as (maxOrder as + 1) (.atom (sp (lenA as) (app (free w) (free x))))) := by
  have m : maxOrder (.cons c as) = maxOrder as := Nat.max_eq_right lc
  refine .mk ⟨⟨wa, Nat.lt_succ_self _⟩, ⟨_, sp_has as (B := rnil) (.ap (.var hw) (.var hx))⟩, ?_⟩
  refine sp_ord as (B := rnil) (Nat.le_succ _) ?_
  simp only [ordT, look, hw, hx, m]; exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_trans lc (Nat.le_succ _)⟩

/-- **CC-054, the other direction.** With comprehension, reducibility at exactly
    k+1 arguments gives it at k ≥ 1 arguments. -/
theorem lower {a : RTy} {r : Args} {n y : Nat} (hG : WFC G) (hy : G y = some (.pred (.cons a r) n)) (sup : ∀ b, WF b → Sup G b) :
    RTrace G (fun u => CompN G u ∨ RedK G (lenA (.cons a r) + 1) u) (redN (.cons a r) y) := by
  have wy := hG _ _ hy
  have lc : order a ≤ maxOrder (.cons a r) := Nat.le_max_left _ _
  have wa : WF a := wy.1.1
  have wz : WF (.pred (.cons a (.cons a r)) n) := ⟨⟨wa, wy.1⟩, Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt lc wy.2, wy.2⟩⟩
  obtain ⟨z, z1, hz⟩ := sup _ wz (y+1)
  obtain ⟨w, w1, hw⟩ := sup (.pred (.cons a (.cons a r)) (maxOrder (.cons a (.cons a r)) + 1)) ⟨wz.1, Nat.lt_succ_self _⟩ (z+1)
  obtain ⟨x, x1, hx⟩ := sup a wa (w+1)
  obtain ⟨v, v1, hv⟩ := sup (.pred (.cons a r) (maxOrder (.cons a r) + 1)) ⟨wy.1, Nat.lt_succ_self _⟩ (x+1)
  have supA : ∀ {as : Args}, WFA as → SupA G as := by
    intro as; induction as using Args.rec (motive_1 := fun _ => True) with
    | nil => exact fun _ => trivial
    | cons b s _ ih => exact fun h => ⟨sup b h.1, ih h.2⟩
    | _ => trivial
  exact lower_exact hG hy hz hw hv hx (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ (supA wy.1)
    (.ax (.inl (dummy_adm hG hy wa lc))) (.ax (.inr (.mk rfl hz))) (.ax (.inl (inst_adm wy.1 lc hw hx)))

/-! ## 4. Comprehension for one argument cannot be left out -/

/-- Predicative functions of one individual are constant; all else is arbitrary. -/
def OneConst : RPart Bool
  | .pred (.cons .ind .nil) 1, v => (v : Bool → Prop) true ↔ (v : Bool → Prop) false
  | _, _ => True
theorem oneConst_big : ∀ (a b : RTy) (n : Nat) (v : Dom Bool (erase (two a b n))), OneConst (two a b n) v := fun a b n v => by
  cases a <;> trivial
theorem unary_needs_comp1 {y n : Nat} (hy : G y = some (one .ind n)) (hn : 2 ≤ n) :
    ¬ RTrace G (Or' (Comp2 G) (Red2 G)) (pm121 .ind y) := fun d => by
  have s : ∀ u, Or' (Comp2 G) (Red2 G) u → Holds OneConst G u := by
    rintro u (h | h)
    · cases h with | @mk a b n p h => exact fun σ _ ρ => (compN_sat (as := .cons a (.cons b .nil)) (n := n) (p := p) σ ρ).mpr ⟨cur _ _ ρ, oneConst_big a b n _, agr_cur _ _ _⟩
    · cases h with
      | @mk a b y n e =>
        rw [← redN_two]; intro σ m ρ
        obtain ⟨φ, _, e⟩ := m _ _ e
        exact (redN_sat (as := .cons a (.cons b .nil)) e ρ).mpr ⟨φ, oneConst_big a b _ _, coF_refl _ _⟩
  have dflt : ∀ a, OneConst a (dom_default true (erase a)) := fun a => by unfold OneConst; split; exact .rfl; trivial
  have base : RMod OneConst G fun i => match G i with | some a => some ⟨erase a, dom_default true _⟩ | none => none :=
    fun i b e => ⟨dom_default true _, dflt b, by simp [e]⟩
  have hv : OneConst (one .ind n) (fun x : Bool => x = true) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact trivial
  have m := rmod_update hv base hy
  obtain ⟨f, hf, c⟩ := (redN_sat (as := .cons .ind .nil) (y := y) (φ := (fun x : Bool => x = true)) (ite_eq_left rfl) _).mp
    (by rw [redN_one]; exact r_sound (S := OneConst) s d _ m fun _ => none)
  have hf : (f : Bool → Prop) true ↔ (f : Bool → Prop) false := hf
  have c1 : (true = true) ↔ (f : Bool → Prop) true := c true trivial
  have c2 : (false = true) ↔ (f : Bool → Prop) false := c false trivial
  exact absurd (c2.mpr (hf.mp (c1.mp rfl))) (by decide)

end M3

#print axioms M3.undN_lt
#print axioms M3.undN_free
#print axioms M3.undN_bound
#print axioms M3.undN_name
#print axioms M3.apply_allN
#print axioms M3.act_sp
#print axioms M3.cl_app
#print axioms M3.act_cl
#print axioms M3.has_cl
#print axioms M3.pushN_at
#print axioms M3.sp_has
#print axioms M3.sp_ord
#print axioms M3.allN_typed
#print axioms M3.mentions_allN
#print axioms M3.fv_sp
#print axioms M3.eq_typed
#print axioms M3.eq_apply
#print axioms M3.eq_fresh
#print axioms M3.eq_open
#print axioms M3.eq_trans'
#print axioms M3.comp_closed
#print axioms M3.redN_eq
#print axioms M3.dummy_eq
#print axioms M3.use_ex
#print axioms M3.lower_exact
#print axioms M3.dummy_adm
#print axioms M3.inst_adm
#print axioms M3.lower
#print axioms M3.oneConst_big
#print axioms M3.unary_needs_comp1
