import Research.M3.Lowering
/-
CC-046, CC-047 · Predicativity read as "is a matrix".
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM p. 172: "A function is said to be predicative when it is a matrix." The
calculus of `RamifiedCalculus` reads predicativity by order: a function is
predicative when its order is the least that its arguments allow. Two readings by
form are set beside it, at every arity:

* `MatComp` (strict): a predicative witness needs a matrix, with constituents of
  the orders allowed so far. Functions given by quantified expressions get a
  witness of a higher order only.
* `LitComp` (literal): any matrix whatever has a predicative witness, however
  high the order of the functions named in it.

Results.
`matrix_not_order`, `order_not_matrix` : neither property includes the other.
`matrix_strict` : the strict reading proves less than the order reading.
`strict_with_reducibility` : with reducibility at every arity, the same theorems.
`literal_is_reducibility` : the literal reading has exactly the theorems of the
    order reading *with* reducibility at every arity, ∗12·1 and ∗12·11 included.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Formal equivalence of arbitrary matrices of k arguments -/

theorem allN_inv : ∀ {as : Args} {B : RCtx} {p : RF}, RTyped G B (allN as p) → RTyped G (pushN as B) p
  | .nil, _, _, h => h
  | .cons _ r, _, _, h => allN_inv (as := r) h.2

theorem allN_trans : ∀ (as : Args) {P Q R : RF}, SupA G as → WFA as → RTyped G (pushN as rnil) P → RTyped G (pushN as rnil) Q → RTyped G (pushN as rnil) R →
    RTrace G Ax (.imp (.conj (allN as (.iff P Q)) (allN as (.iff Q R))) (allN as (.iff P R)))
  | .nil, P, Q, R, _, _, a, b, c =>
    tautL [P, Q, R] (.i (.c (.e (.v 0) (.v 1)) (.e (.v 1) (.v 2))) (.e (.v 0) (.v 2))) (by oks) a (by table)
  | .cons a r, P, Q, R, sup, w, tP, tQ, tR => by
    obtain ⟨x, hx, gx⟩ := sup.1 (max (top P) (max (top Q) (top R)))
    have fP : ¬ mentions x P := top_fresh (by omega)
    have fQ : ¬ mentions x Q := top_fresh (by omega)
    have fR : ¬ mentions x R := top_fresh (by omega)
    let s := undN (lenA r) (openA (free x))
    have ty : ∀ {P : RF}, RTyped G (pushN (.cons a r) rnil) P → RTyped G (pushN r rnil) (rapply s P) := fun {P} h => by
      have := rat_ok gx (allN_typed (as := r) w.2 h)
      rw [show rat x (allN r P) = _ from apply_allN r (openA (free x)) P] at this
      exact allN_inv this
    have hyp : ∀ {P Q : RF}, RTyped G (pushN (.cons a r) rnil) P → RTyped G (pushN (.cons a r) rnil) Q →
        Ok G (allN (.cons a r) (.iff P Q)) ∧ Ok G (allN r (.iff (rapply s P) (rapply s Q))) ∧
        RTrace G Ax (.imp (allN (.cons a r) (.iff P Q)) (allN r (.iff (rapply s P) (rapply s Q)))) := fun {P Q} h k => by
      have o : Ok G (allN (.cons a r) (.iff P Q)) := allN_typed (as := .cons a r) w ⟨⟨h, k⟩, k, h⟩
      have i := RTrace.inst (Ax := Ax) (u := allN r (.iff P Q)) gx o.2
      rw [show rat x (allN r (.iff P Q)) = _ from apply_allN r (openA (free x)) _] at i
      exact ⟨o, allN_typed w.2 ⟨⟨ty h, ty k⟩, ty k, ty h⟩, i⟩
    obtain ⟨o1, p1, i1⟩ := hyp tP tQ
    obtain ⟨o2, p2, i2⟩ := hyp tQ tR
    obtain ⟨o3, p3, _⟩ := hyp tP tR
    have ih := allN_trans r sup.2 w.2 (ty tP) (ty tQ) (ty tR)
    have fr : ∀ {P Q : RF}, ¬ mentions x P → ¬ mentions x Q → ¬ mentions x (allN r (.iff P Q)) := fun h k m => by
      have := mentions_allN.mp m
      simp only [mentions] at this
      rcases this with (a | a) | (a | a) <;> first | exact h a | exact k a
    refine gen_imp (u := allN r (.iff P R)) gx w.1 (by exact ⟨o1, o2⟩) o3.2 (fun h => h.elim (fr fP fQ) (fr fQ fR)) (fr fP fR) ?_
    rw [show rat x (allN r (.iff P R)) = _ from apply_allN r (openA (free x)) _]
    exact .mp ih (.mp i2 (.mp i1 (tautL [allN (.cons a r) (.iff P Q), allN (.cons a r) (.iff Q R), _, _, _]
      (.i (.i (.v 0) (.v 2)) (.i (.i (.v 1) (.v 3)) (.i (.i (.c (.v 2) (.v 3)) (.v 4)) (.i (.c (.v 0) (.v 1)) (.v 4)))))
      (by oks) o1 (by table))))

theorem away_undN {y : Nat} : ∀ (k : Nat) {s d : Action}, Away y s d → Away y (undN k s) (undN k d)
  | 0, _, _, h => h
  | k+1, _, _, h => away_undN k (away_under h)
/-- The value of the schema's witness, at the name v. -/
abbrev IsN (as : Args) (p : RF) (v : Nat) : RF := allN as (.iff p (.atom (sp (lenA as) (free v))))
theorem compN_open (as : Args) (p : RF) (v : Nat) :
    rat v (allN as (.iff (rapply (undN (lenA as) weak) p) (.atom (sp (lenA as) (bound (lenA as)))))) = IsN as p v := by
  rw [show rat v (allN as _) = _ from apply_allN as (openA (free v)) _]
  have e : (undN (lenA as) (openA (free v))).idx (lenA as) = free v := undN_free (lenA as) (openA (free v)) 0 v rfl
  have h1 : rapply (undN (lenA as) (openA (free v))) (rapply (undN (lenA as) weak) p) = p :=
    away_rf (y := top p) (away_undN _ ⟨fun _ _ => rfl, fun _ => rfl⟩) (top_fresh (Nat.le_refl _))
  have h2 : act (undN (lenA as) (openA (free v))) (sp (lenA as) (bound (lenA as))) = sp (lenA as) (free v) := by
    rw [act_sp _ _ _ fun i h => undN_lt _ h]; show sp _ ((undN _ _).idx _) = _; rw [e]
  show allN as (.iff (rapply _ (rapply _ p)) (.atom (act _ (sp _ _)))) = _
  rw [h1, h2]
theorem isN_typed {as : Args} {p : RF} {v m : Nat} (w : WFA as) (tp : RTyped G (pushN as rnil) p) (hv : G v = some (.pred as m)) : Ok G (IsN as p v) :=
  have b : RTyped G (pushN as rnil) (.atom (sp (lenA as) (free v))) := ⟨m, sp_has as (.var hv)⟩
  allN_typed w ⟨⟨tp, b⟩, b, tp⟩
theorem compN_ok {as : Args} {n v : Nat} {p : RF} (hG : WFC G) (tp : RTyped G (pushN as rnil) p) (hv : G v = some (.pred as n)) : Ok G (compN as n p) := by
  have w := hG _ _ hv
  refine ⟨w, allN_typed w.1 ?_⟩
  have a : RTyped G (pushN as (rpush (.pred as n) rnil)) (rapply (undN (lenA as) weak) p) := by
    have : ∀ (as : Args) {s : Action} {B D : RCtx} {p : RF}, RMaps s G B D → RTyped G (pushN as B) p → RTyped G (pushN as D) (rapply (undN (lenA as) s) p) := by
      intro as; induction as using Args.rec (motive_1 := fun _ => True) with
      | nil => exact fun h k => rtyped_apply h k
      | cons b r _ ih => exact fun h k => ih (rmaps_under h b) k
      | _ => trivial
    exact this as (weak_rmaps _ _) tp
  have b : RTyped G (pushN as (rpush (.pred as n) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨n, sp_has as (.idx (pushN_at as _ 0))⟩
  exact ⟨⟨a, b⟩, b, a⟩
theorem mentions_undN {y : Nat} {as : Args} {p : RF} : mentions y (rapply (undN (lenA as) weak) p) ↔ mentions y p :=
  mentions_bare (by have : ∀ k {s : Action}, Bare s → Bare (undN k s) := by
                      intro k; induction k with
                      | zero => exact fun h => h
                      | succ k ih => exact fun h => ih (bare_under h)
                    exact this _ bare_weak)

/-- **Reduction of a matrix**: from a witness of order n for p and reducibility at
    its name, a predicative witness for p. -/
theorem reduceN {as : Args} {n f g : Nat} {p : RF} (hG : WFC G) (tp : RTyped G (pushN as rnil) p) (hf : G f = some (.pred as n))
    (hg : G g = some (.pred as (maxOrder as + 1))) (ff : top p ≤ f) (fg : f < g) (sup : SupA G as)
    (d1 : RTrace G Ax (compN as n p)) (d2 : RTrace G Ax (redN as f)) : RTrace G Ax (compN as (maxOrder as + 1) p) := by
  have wf := hG _ _ hf; have wg := hG _ _ hg
  let W := compN as (maxOrder as + 1) p
  have oW : Ok G W := compN_ok hG tp hg
  have tf : RTyped G (pushN as rnil) (.atom (sp (lenA as) (free f))) := ⟨n, sp_has as (.var hf)⟩
  have tg : RTyped G (pushN as rnil) (.atom (sp (lenA as) (free g))) := ⟨_, sp_has as (.var hg)⟩
  have oA := isN_typed wf.1 tp hf
  have oB : Ok G (EQ as (free f) (free g)) := isN_typed wf.1 tf hg
  have oC := isN_typed wf.1 tp hg
  have t := allN_trans (Ax := Ax) as sup wf.1 tp tf tg
  have last : RTrace G Ax (.imp (IsN as p g) W) := by
    have := RTrace.exI (Ax := Ax) hg oW.2
    rwa [compN_open as p g] at this
  have fr : ∀ {v : Nat}, top p ≤ v → ¬ mentions v W := fun h m => by
    have := mentions_allN.mp m
    simp only [mentions, mentions_undN, fv_sp, FV, or_false, false_or, or_self] at this
    exact top_fresh h this
  have k2 : RTrace G Ax (.imp (IsN as p f) W) := by
    refine use_ex (t := free f) wg hg trivial (.var hf) ⟨oA, oW⟩ (fun h => h.elim (fun m => ?_) (fr (by omega))) (fun e => by have : f = g := e; omega) d2 ?_
    · have := mentions_allN.mp m
      simp only [mentions, fv_sp, FV] at this
      rcases this with (a | a) | (a | a) <;> first | exact top_fresh (by omega) a | omega
    · exact .mp last (.mp t (tautL [IsN as p f, EQ as (free f) (free g), IsN as p g, W]
        (.i (.i (.c (.v 0) (.v 1)) (.v 2)) (.i (.i (.v 2) (.v 3)) (.i (.v 1) (.i (.v 0) (.v 3))))) (by oks) oW (by table)))
  have oD := compN_ok hG tp hf
  refine .mp d1 (ex_elim hf wf oW oD.2 (fr ff) (fun m => ?_) ?_)
  · have := mentions_allN.mp m
    simp only [mentions, mentions_undN, fv_sp, FV, or_false, false_or, or_self] at this
    exact top_fresh ff this
  · rw [compN_open as p f]; exact k2

/-! ## 2. The two readings by form -/

/-- No apparent variable. -/
def Matrix : RF → Prop
  | .atom _ => True
  | .neg p => Matrix p
  | .disj p r => Matrix p ∧ Matrix r
  | .bind _ _ _ => False

/-- Strict: predicative witnesses for matrices only. -/
inductive MatComp (G : RCtx) : RF → Prop
  | matrix {as p} : AdmissibleN G as (maxOrder as + 1) p → Matrix p → MatComp G (compN as (maxOrder as + 1) p)
  | higher {as n p} : AdmissibleN G as n p → maxOrder as + 2 ≤ n → MatComp G (compN as n p)
/-- Literal: every matrix has a predicative witness. -/
inductive LitComp (G : RCtx) : RF → Prop
  | matrix {as p} : WFA as → RTyped G (pushN as rnil) p → Matrix p → LitComp G (compN as (maxOrder as + 1) p)
  | higher {as n p} : AdmissibleN G as n p → maxOrder as + 2 ≤ n → LitComp G (compN as n p)

/-- The order reading includes the strict one. -/
theorem mat_sub {u : RF} (h : MatComp G u) : CompN G u := by cases h with | matrix h _ => exact .mk h | higher h _ => exact .mk h
/-- The literal reading includes the strict one. -/
theorem mat_lit {u : RF} (h : MatComp G u) : LitComp G u := by
  cases h with | matrix h m => exact .matrix h.wf.1 h.ty m | higher h l => exact .higher h l

/-- Where every constituent is of an order allowed, a matrix is predicative by order. -/
theorem matrix_low {N : Nat} {p : RF} : ∀ {B : RCtx}, Matrix p → (∀ y, mentions y p → look G y ≤ N) → (∀ i, look B i ≤ N) →
    ordF G B p ≤ N := by
  have tm : ∀ {t : T} {B : RCtx}, (∀ y, FV y t → look G y ≤ N) → (∀ i, look B i ≤ N) → ordT G B t ≤ N := by
    intro t B h k
    induction t with
    | free y => exact h y rfl
    | bound i => exact k i
    | app f u ih jh => exact Nat.max_le.mpr ⟨ih fun y e => h y (.inl e), jh fun y e => h y (.inr e)⟩
    | all _ _ _ => exact Nat.zero_le _
  induction p with
  | atom t => exact fun _ h k => tm h k
  | neg _ ih => exact fun m h k => ih m h k
  | disj _ _ ih jh => exact fun m h k => Nat.max_le.mpr ⟨ih m.1 (fun y e => h y (.inl e)) k, jh m.2 (fun y e => h y (.inr e)) k⟩
  | bind => exact fun m => m.elim

/-! ## 3. Neither property includes the other -/

/-- φx with φ of order 2: a matrix, not of the predicative order. -/
theorem matrix_not_order {f : Nat} (hf : G f = some (one .ind 2)) :
    Matrix (.atom (app (free f) (bound 0))) ∧ ordF G (rpush .ind rnil) (.atom (app (free f) (bound 0))) = 2 := by
  refine ⟨trivial, ?_⟩
  show max (look G f) (look (rpush .ind rnil) 0) = 2
  simp [look, hf, rpush, order]
/-- (∃y) . R!(x, y): of the predicative order, not a matrix. -/
abbrev domR (z : Nat) : RF := .ex .ind (.atom (app (app (free z) (bound 1)) (bound 0)))
theorem order_not_matrix {z : Nat} (hz : G z = some (two .ind .ind 1)) :
    ¬ Matrix (domR z) ∧ AdmissibleN G (.cons .ind .nil) 1 (domR z) := by
  refine ⟨id, ⟨⟨trivial, trivial⟩, by decide⟩, ⟨trivial, 1, .ap (.ap (.var hz) (.idx rfl)) (.idx rfl)⟩, ?_⟩
  show max (0 + 1) (max (max (look G z) (look (rpush .ind (rpush .ind rnil)) 1)) (look (rpush .ind (rpush .ind rnil)) 0)) ≤ 1
  simp [look, hz, rpush, order]

/-! ## 4. The strict reading proves less -/

/-- Eventually constant along every line x ↦ (e₁x, …, e_kx), each e a constant or x. -/
def ev : (as : Args) → (Nat → Dom Nat (eraseA as)) → Prop
  | .nil, v => ∃ N, ∀ x ≥ N, ∀ y ≥ N, ((v x : Prop) ↔ v y)
  | .cons .ind r, v => (∀ c : Nat, ev r fun x => (v x : Nat → Dom Nat (eraseA r)) c) ∧ ev r fun x => (v x : Nat → Dom Nat (eraseA r)) x
  | .cons (.pred _ _) _, _ => True
/-- Functions of order 1 are eventually constant on lines; the rest arbitrary. -/
def Line : RPart Nat
  | .ind, _ => True
  | .pred as n, v => n ≤ 1 → ev as fun _ => v
theorem ev_const (d : Nat) : ∀ as, ev as fun _ => dom_default d (eraseA as)
  | .nil => ⟨0, fun _ _ _ _ => .rfl⟩
  | .cons .ind r => ⟨fun _ => ev_const d r, ev_const d r⟩
  | .cons (.pred _ _) _ => trivial
theorem line_default (a : RTy) : Line a (dom_default 0 (erase a)) := by cases a with | ind => trivial | pred as n => exact fun _ => ev_const 0 as

/-- Loose variables are individuals, each constant or x along the line. -/
def OnLine (B : RCtx) (ρ : Nat → Nat → TV Nat) : Prop := ∀ j a, B j = some a →
  a = .ind ∧ ((∃ c : Nat, ∀ x, ρ x j = some ⟨.ind, c⟩) ∨ ∀ x : Nat, ρ x j = some ⟨.ind, x⟩)
theorem line_term {σ : Nat → TV Nat} (hG : WFC G) (m : RMod Line G σ) {B : RCtx} {ρ : Nat → Nat → TV Nat} (r : OnLine B ρ) {t : T} {a : RTy} (h : RHas G B t a)
    (o : ordT G B t ≤ 1) : (a = .ind ∧ ((∃ c : Nat, ∀ x, tev σ t (ρ x) = some ⟨.ind, c⟩) ∨ ∀ x : Nat, tev σ t (ρ x) = some ⟨.ind, x⟩)) ∨
    ∃ as n v, a = .pred as n ∧ AllInd as ∧ (∀ x, tev σ t (ρ x) = some ⟨eraseA as, v x⟩) ∧ ev as v := by
  induction h with
  | @var y a e =>
    obtain ⟨v, s, hv⟩ := m y a e
    cases a with
    | ind => exact .inl ⟨rfl, .inl ⟨v, fun _ => hv⟩⟩
    | pred as n =>
      have o : n ≤ 1 := by have : look G y ≤ 1 := o; rwa [look, e] at this
      have w := hG y _ e
      exact .inr ⟨as, n, fun _ => v, rfl, all_ind w.1 (Nat.lt_of_lt_of_le w.2 o), fun _ => hv, s o⟩
  | @idx j a e => exact .inl (r j a e)
  | @ap f u a s l hf hu ih jh =>
    rcases ih (Nat.le_trans (Nat.le_max_left _ _) o) with ⟨q, _⟩ | ⟨as, n, v, q, i, h1, h2⟩
    · cases q
    cases q
    cases a with
    | pred _ _ => exact i.elim
    | ind =>
      rcases jh (Nat.le_trans (Nat.le_max_right _ _) o) with ⟨_, ⟨c, k⟩ | k⟩ | ⟨_, _, _, q, _⟩
      · refine .inr ⟨s, l, fun x => (v x : Nat → Dom Nat (eraseA s)) c, rfl, i, fun x => ?_, h2.1 c⟩
        show tapp (tev σ f (ρ x)) (tev σ u (ρ x)) = _
        rw [h1, k]; exact tapp_same (a := .ind) (b := eraseA s) (v x) c
      · refine .inr ⟨s, l, fun x => (v x : Nat → Dom Nat (eraseA s)) x, rfl, i, fun x => ?_, h2.2⟩
        show tapp (tev σ f (ρ x)) (tev σ u (ρ x)) = _
        rw [h1, k]; exact tapp_same (a := .ind) (b := eraseA s) (v x) x
      · cases q
theorem line_form {σ : Nat → TV Nat} (hG : WFC G) (m : RMod Line G σ) {B : RCtx} {ρ : Nat → Nat → TV Nat} (r : OnLine B ρ) {p : RF} (mp : Matrix p) (h : RTyped G B p)
    (o : ordF G B p ≤ 1) : ∃ N, ∀ x ≥ N, ∀ y ≥ N, (sat Line σ p (ρ x) ↔ sat Line σ p (ρ y)) := by
  induction p with
  | atom t =>
    obtain ⟨l, h⟩ := h
    rcases line_term hG m r h o with ⟨q, _⟩ | ⟨as, n, v, q, _, h1, h2⟩
    · cases q
    cases q
    obtain ⟨N, h2⟩ : ∃ N, ∀ x ≥ N, ∀ y ≥ N, ((v x : Prop) ↔ v y) := h2
    refine ⟨N, fun x hx y hy => ?_⟩
    show taccepts (tev σ t (ρ x)) ↔ taccepts (tev σ t (ρ y))
    rw [h1, h1]; exact h2 x hx y hy
  | neg _ ih => obtain ⟨N, k⟩ := ih mp h o; exact ⟨N, fun x hx y hy => not_congr (k x hx y hy)⟩
  | disj _ _ ih jh =>
    obtain ⟨N, k⟩ := ih mp.1 h.1 (Nat.le_trans (Nat.le_max_left _ _) o)
    obtain ⟨M, l⟩ := jh mp.2 h.2 (Nat.le_trans (Nat.le_max_right _ _) o)
    exact ⟨max N M, fun x hx y hy => or_congr (k x (by omega) y (by omega)) (l x (by omega) y (by omega))⟩
  | bind => exact mp.elim
theorem line_cur {P : (Nat → TV Nat) → Prop} : ∀ (as : Args) {B : RCtx} {ρ : Nat → Nat → TV Nat},
    (∀ {ρ}, OnLine (pushN as B) ρ → ∃ N, ∀ x ≥ N, ∀ y ≥ N, (P (ρ x) ↔ P (ρ y))) → OnLine B ρ → ev as fun x => cur as P (ρ x)
  | .nil, _, _, h, r => h r
  | .cons .ind s, B, ρ, h, r => by
    have push : ∀ (e : Nat → Nat), ((∃ c, ∀ x, e x = c) ∨ ∀ x, e x = x) → OnLine (rpush .ind B) fun x => tcons (some ⟨.ind, e x⟩) (ρ x) := fun e he j a q => by
      cases j with
      | zero =>
        cases q
        rcases he with ⟨c, he⟩ | he
        · exact ⟨rfl, .inl ⟨c, fun x => by show some _ = _; rw [he]⟩⟩
        · exact ⟨rfl, .inr fun x => by show some _ = _; rw [he]⟩
      | succ j => exact r j a q
    exact ⟨fun c => line_cur s h (push (fun _ => c) (.inl ⟨c, fun _ => rfl⟩)), line_cur s h (push (fun x => x) (.inr fun _ => rfl))⟩
  | .cons (.pred _ _) _, _, _, _, _ => trivial

theorem line_mat (hG : WFC G) : ∀ u, MatComp G u → Holds Line G u := by
  intro u h σ m ρ
  cases h with
  | @matrix as p h mp =>
    exact (compN_sat σ ρ).mpr ⟨_, fun o => line_cur as (B := rnil) (ρ := fun _ => ρ) (fun r => line_form hG m r mp h.ty (Nat.le_trans h.ord o)) (fun _ _ e => by cases e), agr_cur _ _ _⟩
  | @higher as n p h l => exact (compN_sat σ ρ).mpr ⟨_, fun o => absurd o (by omega), agr_cur _ _ _⟩

/-- **CC-047, a separating example.** The class of the x that have R to something,
    of the predicative order for R! of two individuals, has no predicative witness
    on the strict matrix reading. -/
theorem matrix_strict {z : Nat} (hG : WFC G) (hz : G z = some (two .ind .ind 1)) :
    CompN G (compN (.cons .ind .nil) 1 (domR z)) ∧ ¬ RTrace G (MatComp G) (compN (.cons .ind .nil) 1 (domR z)) := by
  refine ⟨.mk (order_not_matrix hz).2, fun d => ?_⟩
  let R : Nat → Nat → Prop := fun x y => x = 2*y
  have hR : Line (two .ind .ind 1) R := fun _ => by
    refine ⟨fun c => ⟨fun c' => ⟨0, fun _ _ _ _ => .rfl⟩, c+1, fun x hx y hy => ?_⟩, fun c => ⟨2*c+1, fun x hx y hy => ?_⟩, 1, fun x hx y hy => ?_⟩
    · show c = 2*x ↔ c = 2*y; omega
    · show x = 2*c ↔ y = 2*c; omega
    · show x = 2*x ↔ y = 2*y; omega
  obtain ⟨σ, m, e⟩ := sym_assign (S := Line) (fun a _ _ => line_default a) hz hR
  obtain ⟨f, hf, c⟩ := (compN_sat σ _).mp (r_sound (S := Line) (line_mat hG) d σ m fun _ => none)
  have key : ∀ x : Nat, ((∃ y, x = 2*y) ↔ (f : Nat → Prop) x) := fun x => by
    refine Iff.trans ?_ (c x trivial)
    refine exists_congr fun y => ?_
    show x = 2*y ↔ True ∧ taccepts (tapp (tapp (σ z) (some ⟨.ind, x⟩)) (some ⟨.ind, y⟩))
    rw [e, show tapp (some ⟨erase (two .ind .ind 1), R⟩) (some ⟨.ind, x⟩) = some ⟨.arr .ind .prop, R x⟩ from tapp_same (a := .ind) (b := .arr .ind .prop) R x,
      show tapp (some ⟨.arr .ind .prop, R x⟩) (some ⟨.ind, y⟩) = some ⟨.prop, R x y⟩ from tapp_same (a := .ind) (b := .prop) (R x) y]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  obtain ⟨N, h⟩ := (hf (Nat.le_refl _)).2
  have h := h (2*N) (by omega) (2*N+1) (by omega)
  obtain ⟨y, hy⟩ := (key (2*N+1)).mpr (h.mp ((key (2*N)).mp ⟨N, rfl⟩))
  omega

/-! ## 5. With reducibility at every arity the readings coincide -/

theorem supA_of (sup : ∀ a, WF a → Sup G a) : ∀ {as : Args}, WFA as → SupA G as := by
  intro as; induction as using Args.rec (motive_1 := fun _ => True) with
  | nil => exact fun _ => trivial
  | cons b s _ ih => exact fun h => ⟨sup b h.1, ih h.2⟩
  | _ => trivial
/-- A matrix or expression of any order has a predicative witness, given
    comprehension at some order above the predicative one and reducibility. -/
theorem reduced {as : Args} {n : Nat} {p : RF} (hG : WFC G) (sup : ∀ a, WF a → Sup G a) (w : WF (.pred as n)) (tp : RTyped G (pushN as rnil) p)
    (d : RTrace G Ax (compN as n p)) (red : ∀ u, RedN G u → Ax u) : RTrace G Ax (compN as (maxOrder as + 1) p) := by
  obtain ⟨f, f1, hf⟩ := sup _ w (top p)
  obtain ⟨g, g1, hg⟩ := sup (.pred as (maxOrder as + 1)) ⟨w.1, Nat.lt_succ_self _⟩ (f+1)
  exact reduceN hG tp hf hg f1 g1 (supA_of sup w.1) d (.ax (red _ (.mk hf)))

theorem cut_ax {A B : RF → Prop} (h : ∀ u, A u → RTrace G B u) {u : RF} (d : RTrace G A u) : RTrace G B u := by
  induction d with
  | taut h => exact .taut h
  | add h k => exact .add h k
  | perm h k => exact .perm h k
  | assoc h k l => exact .assoc h k l
  | sum h k l => exact .sum h k l
  | mp _ _ ih jh => exact .mp ih jh
  | inst e k => exact .inst e k
  | exI e k => exact .exI e k
  | dist wa k l => exact .dist wa k l
  | exDef wa k => exact .exDef wa k
  | gen e _ ih => exact .gen e ih
  | ax k => exact h _ k

/-- **CC-047, coincidence.** With reducibility at every arity the strict matrix
    reading and the order reading have the same theorems. -/
theorem strict_with_reducibility (hG : WFC G) (sup : ∀ a, WF a → Sup G a) {u : RF} :
    RTrace G (Or' (MatComp G) (RedN G)) u ↔ RTrace G (Or' (CompN G) (RedN G)) u := by
  refine ⟨fun d => d.mono fun _ h => h.imp mat_sub id, cut_ax fun u h => ?_⟩
  rcases h with h | h
  · cases h with | @mk as n p h => ?_
    by_cases e : n = maxOrder as + 1
    · subst e
      have w : WF (.pred as (maxOrder as + 2)) := ⟨h.wf.1, by show maxOrder as < maxOrder as + 2; omega⟩
      exact reduced hG sup w h.ty (.ax (.inl (.higher ⟨w, h.ty, Nat.le_trans h.ord (Nat.le_succ _)⟩ (Nat.le_refl _)))) fun _ => .inr
    · exact .ax (.inl (.higher h (by have : maxOrder as < n := h.wf.2; omega)))
  · exact .ax (.inr h)

/-- Reducibility at a name is the literal reading at the matrix φ(x, y, …). -/
theorem red_is_literal (hG : WFC G) {u : RF} (h : RedN G u) : LitComp G u := by
  cases h with
  | @mk as y n e =>
    rw [redN_eq, ← comp_closed (t := free y) trivial]
    exact .matrix (hG _ _ e).1 ⟨n, sp_has as (.var e)⟩ trivial
/-- **CC-047, the literal reading.** Without a condition on the orders of its
    constituents, "predicative when it is a matrix" is reducibility itself. -/
theorem literal_is_reducibility (hG : WFC G) (sup : ∀ a, WF a → Sup G a) {u : RF} :
    RTrace G (LitComp G) u ↔ RTrace G (Or' (CompN G) (RedN G)) u := by
  constructor
  · refine cut_ax fun u h => ?_
    cases h with
    | @matrix as p w tp _ =>
      let n := max (ordF G (pushN as rnil) p) (maxOrder as + 1)
      have wn : WF (.pred as n) := ⟨w, by show maxOrder as < n; omega⟩
      exact reduced hG sup wn tp (.ax (.inl (.mk ⟨wn, tp, Nat.le_max_left _ _⟩))) fun _ => .inr
    | higher h _ => exact .ax (.inl (.mk h))
  · intro d
    refine cut_ax (fun u h => ?_) ((strict_with_reducibility hG sup).mpr d)
    exact .ax (h.elim mat_lit (red_is_literal hG))

end M3

#print axioms M3.allN_inv
#print axioms M3.allN_trans
#print axioms M3.away_undN
#print axioms M3.compN_open
#print axioms M3.isN_typed
#print axioms M3.compN_ok
#print axioms M3.mentions_undN
#print axioms M3.reduceN
#print axioms M3.mat_sub
#print axioms M3.mat_lit
#print axioms M3.matrix_low
#print axioms M3.matrix_not_order
#print axioms M3.order_not_matrix
#print axioms M3.ev_const
#print axioms M3.line_default
#print axioms M3.line_term
#print axioms M3.line_form
#print axioms M3.line_cur
#print axioms M3.line_mat
#print axioms M3.matrix_strict
#print axioms M3.supA_of
#print axioms M3.reduced
#print axioms M3.cut_ax
#print axioms M3.strict_with_reducibility
#print axioms M3.red_is_literal
#print axioms M3.literal_is_reducibility
