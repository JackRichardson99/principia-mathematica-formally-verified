import Research.M3.Laundering
/-
CC-077 · In the order reading, functions of non-predicative order add nothing.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`strict_not_conservative` shows that strict comprehension proves more about
predicative functions when functions of other orders may be apparent variables.
Here is the opposite for the order reading, for apparent variables that are
functions, of *any* order, of individuals and predicative functions (`ArgPred`):

  `order_conservative`   what comprehension with such variables proves about
                         predicative ones is provable with predicative ones only.
  `readings_differ`      strict comprehension with the same variables is not so.

The idea is an idle argument. A function g(x̂) of order n above the least is
coextensive with F(ζ, x̂), F a function of ζ and x, where ζ is of order n - 1. F is then
*predicative*, the order of its highest argument being n - 1. So "(∃g) … g …" may be read
"(∃F, ζ) … F(ζ, x̂) …", and an instance of comprehension becomes an instance with
predicative apparent variables, of the same order (`co_typed`).

Given a structure for the predicative calculus, its domains at the other orders are
replaced by the values F(ζ), and the finitely many values that the formula names
(`widen`). The new structure validates comprehension (`widen_comp`) and agrees
with the old one on the formula. Nothing is assumed about reducibility.

Not covered: apparent variables whose *arguments* are of non-predicative types,
such as a function of all functions of second order. For them the question stays open.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Types -/

/-- A function of any order above its arguments, these being predicative. -/
def ArgPred : RTy → Prop
  | .ind => True
  | .pred as n => PredicativeA as ∧ maxOrder as < n
/-- Of an order above the least. -/
def Gap (a : RTy) : Prop := ArgPred a ∧ ¬ Predicative a
def padT : Nat → RTy
  | 0 => .ind
  | n+1 => one (padT n) (n+1)
def padOf (a : RTy) : RTy := padT (order a - 1)
/-- The type of F: one more argument, in front. -/
def wide : RTy → RTy
  | .ind => .ind
  | .pred as n => .pred (.cons (padT (n-1)) as) n

theorem order_pad : ∀ n, order (padT n) = n
  | 0 => rfl
  | _+1 => rfl
theorem pad_predicative : ∀ n, Predicative (padT n)
  | 0 => trivial
  | n+1 => ⟨⟨pad_predicative n, trivial⟩, by show n+1 = max (order (padT n)) 0 + 1; rw [order_pad, Nat.max_zero]⟩
theorem argpred_wf {a : RTy} (h : ArgPred a) : WF a := by
  cases a with | ind => trivial | pred as n => exact ⟨predicativeA_wf as h.1, h.2⟩
theorem predicative_argpred {a : RTy} (h : Predicative a) : ArgPred a := by
  cases a with | ind => trivial | pred as n => exact ⟨h.1, by have := h.2; omega⟩
theorem wide_wf {a : RTy} (h : WF a) : WF (wide a) := by
  cases a with
  | ind => trivial
  | pred as n =>
    have := h.2
    exact ⟨⟨predicative_wf _ (pad_predicative _), h.1⟩, by show max (order (padT (n-1))) (maxOrder as) < n; rw [order_pad]; omega⟩
theorem order_wide (a : RTy) : order (wide a) = order a := by cases a <;> rfl
theorem gap_lt {as : Args} {n : Nat} (h : Gap (.pred as n)) : maxOrder as + 1 < n := by
  have a := h.1.2
  have : n ≠ maxOrder as + 1 := fun e => h.2 ⟨h.1.1, e⟩
  omega
theorem gap_max {as : Args} {n : Nat} (h : Gap (.pred as n)) : maxOrder (.cons (padT (n-1)) as) + 1 = n := by
  have := gap_lt h
  show max (order (padT (n-1))) (maxOrder as) + 1 = n; rw [order_pad]; omega
theorem wide_predicative {a : RTy} (h : Gap a) : Predicative (wide a) := by
  cases a with
  | ind => trivial
  | pred as n => exact ⟨⟨pad_predicative _, h.1.1⟩, (gap_max h).symm⟩
theorem gap_pos {a : RTy} (h : Gap a) : 0 < order a := by
  cases a with | ind => exact (h.2 trivial).elim | pred as n => have := gap_lt h; show 0 < n; omega
theorem app_wide {G B : RCtx} {t u : T} {a : RTy} (h : Gap a) (ht : RHas G B t (wide a)) (hu : RHas G B u (padOf a)) : RHas G B (app t u) a := by
  cases a with | ind => exact (h.2 trivial).elim | pred as n => exact .ap ht hu

/-! ## 2. The translation -/

def ext (s : Action) (t : T) : Action := ⟨s.name, fun | 0 => t | i+1 => s.idx i⟩
/-- Past F and ζ, with F(ζ) for the variable. -/
def fuse (s : Action) : Action := ⟨fun y => ren (· + 2) (s.name y), fun | 0 => app (bound 1) (bound 0) | i+1 => ren (· + 2) (s.idx i)⟩
def altE : List Nat → (Nat → RF) → RF → RF
  | [], _, r => r
  | c :: l, f, r => .disj (f c) (altE l f r)
def altA : List Nat → (Nat → RF) → RF → RF
  | [], _, r => r
  | c :: l, f, r => .conj (f c) (altA l f r)
open Classical in
noncomputable def co (K : RTy → List Nat) : RF → Action → RF
  | .atom t, s => .atom (act s t)
  | .neg p, s => .neg (co K p s)
  | .disj p r, s => .disj (co K p s) (co K r s)
  | .bind .exist a p, s => if Gap a then altE (K a) (fun c => co K p (ext s (free c))) (.ex (wide a) (.ex (padOf a) (co K p (fuse s)))) else .ex a (co K p (under s))
  | .bind .univ a p, s => if Gap a then altA (K a) (fun c => co K p (ext s (free c))) (.all (wide a) (.all (padOf a) (co K p (fuse s)))) else .all a (co K p (under s))

variable {G : RCtx} {K : RTy → List Nat}

theorem rmaps_ext {s : Action} {B D : RCtx} (h : RMaps s G B D) {a : RTy} {t : T} (ht : RHas G D t a) : RMaps (ext s t) G (rpush a B) D :=
  ⟨h.1, fun i b e => by cases i with | zero => cases e; exact ht | succ i => exact h.2 i b e⟩
theorem rmaps_fuse {s : Action} {B D : RCtx} (h : RMaps s G B D) {a : RTy} (g : Gap a) : RMaps (fuse s) G (rpush a B) (rpush (padOf a) (rpush (wide a) D)) :=
  ⟨fun y b e => rhas_ren (h.1 y b e) _ fun _ _ k => k,
   fun i b e => by
    cases i with
    | zero => cases e; exact app_wide g (.idx rfl) (.idx rfl)
    | succ i => exact rhas_ren (h.2 i b e) _ fun _ _ k => k⟩
theorem altE_typed {l : List Nat} {f : Nat → RF} {r : RF} {D : RCtx} {m : Nat} (h : ∀ c ∈ l, QTyped Predicative G D (f c) ∧ ordF G D (f c) ≤ m) (k : QTyped Predicative G D r ∧ ordF G D r ≤ m) :
    QTyped Predicative G D (altE l f r) ∧ ordF G D (altE l f r) ≤ m := by
  induction l with
  | nil => exact k
  | cons c l ih =>
    have a := h c (.head _)
    have b := ih fun d e => h d (.tail _ e)
    exact ⟨⟨a.1, b.1⟩, Nat.max_le.mpr ⟨a.2, b.2⟩⟩
theorem altA_typed {l : List Nat} {f : Nat → RF} {r : RF} {D : RCtx} {m : Nat} (h : ∀ c ∈ l, QTyped Predicative G D (f c) ∧ ordF G D (f c) ≤ m) (k : QTyped Predicative G D r ∧ ordF G D r ≤ m) :
    QTyped Predicative G D (altA l f r) ∧ ordF G D (altA l f r) ≤ m := by
  induction l with
  | nil => exact k
  | cons c l ih =>
    have a := h c (.head _)
    have b := ih fun d e => h d (.tail _ e)
    exact ⟨⟨a.1, b.1⟩, Nat.max_le.mpr ⟨a.2, b.2⟩⟩

/-- **The translation has predicative apparent variables only, and does not raise
    the order.** -/
theorem co_typed (hG : WFC G) (hK : ∀ a, ∀ c ∈ K a, G c = some a) {p : RF} : ∀ {s : Action} {B D : RCtx}, WFC B → WFC D → RMaps s G B D → QTyped ArgPred G B p →
    QTyped Predicative G D (co K p s) ∧ ordF G D (co K p s) ≤ ordF G B p := by
  induction p with
  | atom t =>
    rintro s B D wB wD h ⟨n, k⟩
    have k' := rhas_act h k
    exact ⟨⟨n, k'⟩, Nat.le_of_eq (((ordT_eq hG wD k').1).trans (ordT_eq hG wB k).1.symm)⟩
  | neg _ ih => exact fun wB wD h k => ih wB wD h k
  | disj p r ih jh =>
    intro s B D wB wD h k
    have a := ih wB wD h k.1
    have b := jh wB wD h k.2
    refine ⟨⟨a.1, b.1⟩, ?_⟩
    show max _ _ ≤ max _ _
    have := a.2; have := b.2; omega
  | bind q a p ih =>
    intro s B D wB wD h k
    have wa := argpred_wf k.1
    have wB' : WFC (rpush a B) := wfc_push wB wa
    by_cases g : Gap a
    · have w1 : WF (wide a) := wide_wf wa
      have w2 : WF (padOf a) := predicative_wf _ (pad_predicative _)
      have main := ih wB' (wfc_push (wfc_push wD w1) w2) (rmaps_fuse h g) k.2
      have pos := gap_pos g
      have big : ∀ q', QTyped Predicative G D (.bind q' (wide a) (.bind q' (padOf a) (co K p (fuse s)))) ∧
          ordF G D (.bind q' (wide a) (.bind q' (padOf a) (co K p (fuse s)))) ≤ ordF G B (.bind q a p) := fun q' => by
        refine ⟨⟨wide_predicative g, pad_predicative _, main.1⟩, ?_⟩
        show max (order (wide a) + 1) (max (order (padOf a) + 1) _) ≤ max (order a + 1) _
        have := main.2
        rw [order_wide, show order (padOf a) = order a - 1 from order_pad _]; omega
      have small : ∀ c ∈ K a, QTyped Predicative G D (co K p (ext s (free c))) ∧ ordF G D (co K p (ext s (free c))) ≤ ordF G B (.bind q a p) := fun c hc => by
        have := ih wB' wD (rmaps_ext h (.var (hK a c hc))) k.2
        exact ⟨this.1, Nat.le_trans this.2 (Nat.le_max_right _ _)⟩
      cases q with
      | exist => simp only [co, g, ite_true]; exact altE_typed small (big _)
      | univ => simp only [co, g, ite_true]; exact altA_typed small (big _)
    · have pa : Predicative a := Classical.byContradiction fun n => g ⟨k.1, n⟩
      have main := ih wB' (wfc_push wD wa) (rmaps_under h a) k.2
      have : QTyped Predicative G D (.bind q a (co K p (under s))) ∧ ordF G D (.bind q a (co K p (under s))) ≤ ordF G B (.bind q a p) := by
        refine ⟨⟨pa, main.1⟩, ?_⟩
        show max _ _ ≤ max _ _
        have := main.2; omega
      cases q with
      | exist => simp only [co, g, ite_false]; exact this
      | univ => simp only [co, g, ite_false]; exact this

/-! ## 3. The widened structure -/

variable {M : Str}

/-- At the orders above the least: the objects F(ζ), and those in V. -/
def widen (M : Str) (V : RTy → M.D → Prop) : Str where
  D := M.D
  app := M.app
  tr := M.tr
  S a v := (Gap a ∧ ((∃ F ζ, M.S (wide a) F ∧ M.S (padOf a) ζ ∧ v = M.app F ζ) ∨ V a v)) ∨ (¬ Gap a ∧ M.S a v)
  junk := M.junk

theorem widen_val {V : RTy → M.D → Prop} (σ ρ : Nat → M.D) (t : T) : (widen M V).val σ ρ t = M.val σ ρ t := by
  induction t with
  | free => rfl
  | bound => rfl
  | app f u ih jh => show M.app _ _ = M.app _ _; rw [ih, jh]
  | all => rfl
theorem widen_S {V : RTy → M.D → Prop} {a : RTy} (h : Predicative a) (v : M.D) : (widen M V).S a v ↔ M.S a v :=
  ⟨fun k => k.elim (fun k => (k.1.2 h).elim) (·.2), fun k => .inr ⟨fun g => g.2 h, k⟩⟩
/-- Where only predicative variables are bound nothing has changed. -/
theorem widen_tru {V : RTy → M.D → Prop} {σ : Nat → M.D} {p : RF} : ∀ {ρ : Nat → M.D}, PBound p → ((widen M V).tru σ p ρ ↔ M.tru σ p ρ) := by
  induction p with
  | atom t => intro ρ _; show M.tr _ ↔ M.tr _; rw [widen_val]
  | neg _ ih => exact fun h => not_congr (ih h)
  | disj _ _ ih jh => exact fun h => or_congr (ih h.1) (jh h.2)
  | bind q a p ih =>
    intro ρ h
    cases q with
    | univ => exact forall_congr' fun v => imp_congr (widen_S (M := M) h.1 v) (ih h.2)
    | exist => exact exists_congr fun v => and_congr (widen_S (M := M) h.1 v) (ih h.2)

theorem tru_altE {σ ρ : Nat → M.D} {f : Nat → RF} {r : RF} : ∀ l : List Nat, M.tru σ (altE l f r) ρ ↔ (∃ c ∈ l, M.tru σ (f c) ρ) ∨ M.tru σ r ρ
  | [] => ⟨.inr, fun h => h.elim (fun ⟨_, h, _⟩ => nomatch h) id⟩
  | c :: l => by
    refine (or_congr .rfl (tru_altE l)).trans ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | ⟨d, m, h⟩ | h
      · exact .inl ⟨c, .head _, h⟩
      · exact .inl ⟨d, .tail _ m, h⟩
      · exact .inr h
    · rcases h with ⟨d, m, h⟩ | h
      · cases m with | head => exact .inl h | tail _ m => exact .inr (.inl ⟨d, m, h⟩)
      · exact .inr (.inr h)
theorem tru_conj' (σ ρ : Nat → M.D) (p r : RF) : M.tru σ (.conj p r) ρ ↔ M.tru σ p ρ ∧ M.tru σ r ρ := by
  show ¬ (¬ _ ∨ ¬ _) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction fun n => h (.inl n), Classical.byContradiction fun n => h (.inr n)⟩, fun h n => n.elim (· h.1) (· h.2)⟩
theorem tru_altA {σ ρ : Nat → M.D} {f : Nat → RF} {r : RF} : ∀ l : List Nat, M.tru σ (altA l f r) ρ ↔ (∀ c ∈ l, M.tru σ (f c) ρ) ∧ M.tru σ r ρ
  | [] => ⟨fun h => ⟨fun _ h => (nomatch h), h⟩, (·.2)⟩
  | c :: l => by
    refine (tru_conj' _ _ _ _).trans ((and_congr .rfl (tru_altA l)).trans ⟨fun h => ⟨fun d m => ?_, h.2.2⟩, fun h => ⟨h.1 c (.head _), fun d m => h.1 d (.tail _ m), h.2⟩⟩)
    cases m with | head => exact h.1 | tail _ m => exact h.2.1 d m

theorem srep_ext {s : Action} {σ' ρ' σ ρ : Nat → M.D} (h : SRep M s σ' ρ' σ ρ) (c : Nat) : SRep M (ext s (free c)) σ' ρ' σ (scons (σ' c) ρ) :=
  ⟨h.names, fun i => by cases i with | zero => rfl | succ i => exact h.indices i⟩
theorem srep_fuse {s : Action} {σ' ρ' σ ρ : Nat → M.D} (h : SRep M s σ' ρ' σ ρ) (f z : M.D) : SRep M (fuse s) σ' (scons z (scons f ρ')) σ (scons (M.app f z) ρ) :=
  ⟨fun y => (val_ren (ρ := ρ') (ρ' := scons z (scons f ρ')) (r := (· + 2)) fun _ => rfl).trans (h.names y),
   fun i => by
    cases i with
    | zero => rfl
    | succ i => exact (val_ren (ρ := ρ') (ρ' := scons z (scons f ρ')) (r := (· + 2)) fun _ => rfl).trans (h.indices i)⟩

/-- **The translation says in the old structure what the formula says in the new.** -/
theorem co_tru {V : RTy → M.D → Prop} {σ' : Nat → M.D} (hV : ∀ a v, V a v ↔ ∃ c ∈ K a, σ' c = v) {p : RF} : ∀ {s : Action} {ρ' σ ρ : Nat → M.D}, SRep M s σ' ρ' σ ρ →
    (M.tru σ' (co K p s) ρ' ↔ (widen M V).tru σ p ρ) := by
  induction p with
  | atom t => intro s ρ' σ ρ h; show M.tr _ ↔ M.tr _; rw [val_act h, widen_val]
  | neg _ ih => exact fun h => not_congr (ih h)
  | disj _ _ ih jh => exact fun h => or_congr (ih h) (jh h)
  | bind q a p ih =>
    intro s ρ' σ ρ h
    cases q with
    | exist =>
      by_cases g : Gap a
      · simp only [co, g, ite_true]
        refine (tru_altE _).trans ⟨fun k => ?_, ?_⟩
        · rcases k with ⟨c, m, k⟩ | ⟨F, sF, z, sz, k⟩
          · exact ⟨σ' c, .inl ⟨g, .inr ((hV a _).mpr ⟨c, m, rfl⟩)⟩, (ih (srep_ext h c)).mp k⟩
          · exact ⟨_, .inl ⟨g, .inl ⟨F, z, sF, sz, rfl⟩⟩, (ih (srep_fuse h F z)).mp k⟩
        · rintro ⟨v, ⟨_, ⟨F, z, sF, sz, e⟩ | m⟩ | ⟨n, _⟩, k⟩
          · subst e; exact .inr ⟨F, sF, z, sz, (ih (srep_fuse h F z)).mpr k⟩
          · obtain ⟨c, mc, e⟩ := (hV a v).mp m
            subst e; exact .inl ⟨c, mc, (ih (srep_ext h c)).mpr k⟩
          · exact (n g).elim
      · simp only [co, g, ite_false]
        exact exists_congr fun v => and_congr ⟨fun k => .inr ⟨g, k⟩, fun k => k.elim (fun k => (g k.1).elim) (·.2)⟩ (ih (h.under v))
    | univ =>
      by_cases g : Gap a
      · simp only [co, g, ite_true]
        refine (tru_altA _).trans ⟨?_, fun k => ⟨fun c m => ?_, fun F sF z sz => ?_⟩⟩
        · rintro ⟨k1, k2⟩ v (⟨_, ⟨F, z, sF, sz, e⟩ | m⟩ | ⟨n, _⟩)
          · subst e; exact (ih (srep_fuse h F z)).mp (k2 F sF z sz)
          · obtain ⟨c, mc, e⟩ := (hV a v).mp m
            subst e; exact (ih (srep_ext h c)).mp (k1 c mc)
          · exact (n g).elim
        · exact (ih (srep_ext h c)).mpr (k (σ' c) (.inl ⟨g, .inr ((hV a _).mpr ⟨c, m, rfl⟩)⟩))
        · exact (ih (srep_fuse h F z)).mpr (k _ (.inl ⟨g, .inl ⟨F, z, sF, sz, rfl⟩⟩))
      · simp only [co, g, ite_false]
        exact forall_congr' fun v => imp_congr ⟨fun k => .inr ⟨g, k⟩, fun k => k.elim (fun k => (g k.1).elim) (·.2)⟩ (ih (h.under v))

/-! ## 4. The new structure validates comprehension -/

/-- Comprehension with apparent variables of any order over predicative arguments. -/
inductive AComp (G : RCtx) : RF → Prop
  | mk {as n p} : PredicativeA as → maxOrder as < n → QTyped ArgPred G (pushN as rnil) p → ordF G (pushN as rnil) p ≤ n → AComp G (compN as n p)

theorem names_for (rich : Rich G) (T : Nat → RTy) (w : ∀ n, WF (T n)) : ∃ r : Nat → Nat, (∀ n, G (r n) = some (T n)) ∧ ∀ n m, r n = r m → n = m := by
  let r : Nat → Nat := fun n => Nat.rec (rich _ (w 0) 0).choose (fun n y => (rich _ (w (n+1)) (y+1)).choose) n
  have ty : ∀ n, G (r n) = some (T n) := fun n => by
    cases n with
    | zero => exact (rich _ (w 0) 0).choose_spec.2
    | succ n => exact (rich _ (w (n+1)) (r n + 1)).choose_spec.2
  have up : ∀ n, r n < r (n+1) := fun n => (rich _ (w (n+1)) (r n + 1)).choose_spec.1
  have mono : ∀ n k, r n < r (n+1+k) := fun n k => by
    induction k with
    | zero => exact up n
    | succ k ih => exact Nat.lt_trans ih (up _)
  refine ⟨r, ty, fun n m e => ?_⟩
  rcases Nat.lt_trichotomy n m with h | h | h
  · have := mono n (m-n-1); rw [show n+1+(m-n-1) = m by omega] at this; omega
  · exact h
  · have := mono m (n-m-1); rw [show m+1+(n-m-1) = n by omega] at this; omega

theorem agS_widen {V : RTy → M.D → Prop} {P P' : (Nat → M.D) → Prop} (h : ∀ ρ, P ρ ↔ P' ρ) : ∀ {as : Args} {f : M.D} {ρ : Nat → M.D}, PredicativeA as →
    ((widen M V).agS as P f ρ ↔ M.agS as P' f ρ)
  | .nil, _, _, _ => iff_congr (h _) .rfl
  | .cons _ _, _, _, a => forall_congr' fun v => imp_congr (widen_S (M := M) a.1 v) (agS_widen h a.2)

/-- The named values below N. -/
def Named (G : RCtx) (σ : Nat → M.D) (N : Nat) (a : RTy) (v : M.D) : Prop := ∃ y < N, G y = some a ∧ σ y = v

theorem undN_maps : ∀ (as : Args) {s : Action} {B D : RCtx}, RMaps s G B D → RMaps (undN (lenA as) s) G (pushN as B) (pushN as D)
  | .nil, _, _, _, h => h
  | .cons b r, _, _, _, h => undN_maps r (rmaps_under h b)

open Classical in
theorem widen_comp (hG : WFC G) (rich : Rich G) (hc : ∀ u, HComp G u → M.Valid G u) {σ : Nat → M.D} (m : M.Mod G σ) (N : Nat) :
    ∀ u, AComp G u → (widen M (Named G σ N)).Valid G u := by
  rintro _ ⟨pa, lt, tp, op⟩ τ mt ρ
  rename_i as n p
  have dflt : ∀ a, WF a → ∃ d, M.S a d := fun a w => by obtain ⟨y, _, hy⟩ := rich a w 0; exact ⟨_, m y a hy⟩
  let ga : Nat → RTy := fun y => (G y).getD .ind
  have gw : ∀ y, WF (ga y) := fun y => by
    show WF ((G y).getD .ind)
    cases e : G y with | none => trivial | some a => exact hG y a e
  have ge : ∀ {y a}, G y = some a → ga y = a := fun {y a} e => by show (G y).getD .ind = a; rw [e]; rfl
  have padw : ∀ a, WF (padOf a) := fun a => predicative_wf _ (pad_predicative _)
  -- every value in use, from the old domains
  have pick : ∀ y, ∃ q : M.D × M.D × M.D × M.D, M.S (ga y) q.1 ∧ M.S (wide (ga y)) q.2.1 ∧ M.S (padOf (ga y)) q.2.2.1 ∧ M.S (ga y) q.2.2.2 ∧
      (∀ a, G y = some a → (τ y = q.1 ∨ Gap a ∧ τ y = M.app q.2.1 q.2.2.1) ∧ σ y = q.2.2.2) := fun y => by
    obtain ⟨d0, s0⟩ := dflt _ (gw y)
    obtain ⟨d1, s1⟩ := dflt _ (wide_wf (gw y))
    obtain ⟨d2, s2⟩ := dflt _ (padw (ga y))
    cases e : G y with
    | none => exact ⟨(d0, d1, d2, d0), s0, s1, s2, s0, fun a h => (nomatch h)⟩
    | some a =>
      have ea := ge e
      have sσ : M.S (ga y) (σ y) := ea ▸ m y a e
      rcases mt y a e with ⟨g, ⟨F, z, sF, sz, h⟩ | ⟨x, _, hx, h⟩⟩ | ⟨g, h⟩
      · exact ⟨(d0, F, z, σ y), s0, ea ▸ sF, ea ▸ sz, sσ, fun b h' => by cases h'; exact ⟨.inr ⟨g, h⟩, rfl⟩⟩
      · exact ⟨(τ y, d1, d2, σ y), ea ▸ h ▸ m x a hx, s1, s2, sσ, fun b h' => by cases h'; exact ⟨.inl rfl, rfl⟩⟩
      · exact ⟨(τ y, d1, d2, σ y), ea ▸ h, s1, s2, sσ, fun b h' => by cases h'; exact ⟨.inl rfl, rfl⟩⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice pick
  let Ty : Nat → RTy := fun i => if i % 4 = 0 then ga (i/4) else if i % 4 = 1 then wide (ga (i/4)) else if i % 4 = 2 then padOf (ga (i/4)) else ga (i/4)
  let va : Nat → M.D := fun i => if i % 4 = 0 then (q (i/4)).1 else if i % 4 = 1 then (q (i/4)).2.1 else if i % 4 = 2 then (q (i/4)).2.2.1 else (q (i/4)).2.2.2
  have Tw : ∀ i, WF (Ty i) := fun i => by
    show WF (if _ then _ else _)
    split
    · exact gw _
    · split
      · exact wide_wf (gw _)
      · split
        · exact padw _
        · exact gw _
  have vs : ∀ i, M.S (Ty i) (va i) := fun i => by
    show M.S (if _ then _ else _) (if _ then _ else _)
    have h := hq (i/4)
    split
    · exact h.1
    · split
      · exact h.2.1
      · split
        · exact h.2.2.1
        · exact h.2.2.2.1
  obtain ⟨r, hr, inj⟩ := names_for rich Ty Tw
  let τ' : Nat → M.D := fun i => if h : ∃ j, r j = i then va h.choose else σ i
  have at' : ∀ j, τ' (r j) = va j := fun j => by
    have h : ∃ k, r k = r j := ⟨j, rfl⟩
    show (if h : ∃ k, r k = r j then va h.choose else _) = _
    rw [dite_eq_left h, inj _ _ h.choose_spec]
  have mod' : M.Mod G τ' := fun i a e => by
    show M.S a (if h : ∃ j, r j = i then va h.choose else σ i)
    split
    · rename_i h
      have := vs h.choose
      have e' := hr h.choose
      rw [h.choose_spec, e] at e'
      cases e'; exact this
    · exact m i a e
  have t0 : ∀ y, Ty (4*y) = ga y ∧ va (4*y) = (q y).1 := fun y => by simp [Ty, va, show 4*y%4 = 0 by omega, show 4*y/4 = y by omega]
  have t1 : ∀ y, Ty (4*y+1) = wide (ga y) ∧ va (4*y+1) = (q y).2.1 := fun y => by simp [Ty, va, show (4*y+1)%4 = 1 by omega, show (4*y+1)/4 = y by omega]
  have t2 : ∀ y, Ty (4*y+2) = padOf (ga y) ∧ va (4*y+2) = (q y).2.2.1 := fun y => by simp [Ty, va, show (4*y+2)%4 = 2 by omega, show (4*y+2)/4 = y by omega]
  have t3 : ∀ y, Ty (4*y+3) = ga y ∧ va (4*y+3) = (q y).2.2.2 := fun y => by simp [Ty, va, show (4*y+3)%4 = 3 by omega, show (4*y+3)/4 = y by omega]
  let τ₁ : Nat → M.D := fun y => if ∃ a, G y = some a then τ y else (q y).1
  let s : Action := ⟨fun y => if τ₁ y = (q y).1 then free (r (4*y)) else app (free (r (4*y+1))) (free (r (4*y+2))), bound⟩
  have rep : ∀ ρ', SRep M s τ' ρ' τ₁ ρ' := fun ρ' => ⟨fun y => by
    show M.val τ' ρ' (if _ then _ else _) = _
    split
    · rename_i h; show τ' _ = _; rw [at', (t0 y).2, h]
    · rename_i h
      show M.app (τ' _) (τ' _) = _
      rw [at', at', (t1 y).2, (t2 y).2]
      by_cases e : ∃ a, G y = some a
      · obtain ⟨a, e⟩ := e
        have h1 : τ₁ y = τ y := ite_eq_left ⟨a, e⟩
        rcases ((hq y).2.2.2.2 a e).1 with k | k
        · exact (h (h1.trans k)).elim
        · rw [h1]; exact k.2.symm
      · exact (h (ite_eq_right e)).elim, fun _ => rfl⟩
  have maps : ∀ B, RMaps s G B B := fun B => ⟨fun y a e => by
    show RHas G B (if _ then _ else _) a
    have ea := ge e
    split
    · exact .var (by rw [hr, (t0 y).1, ea])
    · rename_i h
      have h1 : τ₁ y = τ y := ite_eq_left ⟨a, e⟩
      have g : Gap a := by
        rcases ((hq y).2.2.2.2 a e).1 with k | k
        · exact (h (h1.trans k)).elim
        · exact k.1
      exact app_wide g (.var (by rw [hr, (t1 y).1, ea])) (.var (by rw [hr, (t2 y).1, ea])), fun _ _ e => .idx e⟩
  let K : RTy → List Nat := fun a => ((List.range N).filter fun y => decide (G y = some a)).map fun y => r (4*y+3)
  have hK : ∀ a, ∀ c ∈ K a, G c = some a := fun a c h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    have hy := of_decide_eq_true (List.mem_filter.mp hy).2
    rw [← e, hr, (t3 y).1, ge hy]
  have hV : ∀ a v, Named G σ N a v ↔ ∃ c ∈ K a, τ' c = v := fun a v => by
    constructor
    · rintro ⟨y, l, hy, e⟩
      refine ⟨_, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr l, decide_eq_true hy⟩, rfl⟩, ?_⟩
      rw [at', (t3 y).2, ← ((hq y).2.2.2.2 a hy).2]; exact e
    · rintro ⟨c, h, e⟩
      obtain ⟨y, hy, k⟩ := List.mem_map.mp h
      have hy := List.mem_filter.mp hy
      have gy := of_decide_eq_true hy.2
      refine ⟨y, List.mem_range.mp hy.1, gy, ?_⟩
      rw [((hq y).2.2.2.2 a gy).2, ← (t3 y).2, ← at', ← e, ← k]
  have wa := predicativeA_wf _ pa
  have wB : WFC (pushN as rnil) := wfc_pushN wa wfc_nil
  have ct := co_typed hG hK wB wB (maps _) tp
  have cty := qtyped_predicative.mp ct.1
  have tr : ∀ ρ', (widen M (Named G σ N)).tru τ p ρ' ↔ M.tru τ' (co K p s) ρ' := fun ρ' =>
    (tru_names (M := widen M (Named G σ N)) (σ' := τ₁) (fun y a e => (ite_eq_left (c := ∃ a, G y = some a) ⟨a, e⟩).symm) tp).trans (co_tru hV (rep ρ')).symm
  refine (tru_compN (M := widen M (Named G σ N)) τ ρ).mpr ?_
  by_cases g : Gap (.pred as n)
  · let bs : Args := .cons (padT (n-1)) as
    have mo : maxOrder bs + 1 = n := gap_max g
    have pb : PredicativeA bs := ⟨pad_predicative _, pa⟩
    have lift := weak_rmaps (G := G) (padT (n-1)) rnil
    have ty2 := undN_typed as lift cty.1
    have wB2 : WFC (pushN bs rnil) := wfc_pushN (predicativeA_wf _ pb) wfc_nil
    have o2 : ordF G (pushN bs rnil) (rapply (undN (lenA as) weak) (co K p s)) = ordF G (pushN as rnil) (co K p s) :=
      (order_preserved hG wB wB2 (undN_maps as lift) cty.1).2
    obtain ⟨F, sF, h⟩ := (tru_compN τ' ρ).mp (hc _ (.mk (as := bs) (p := rapply (undN (lenA as) weak) (co K p s))
      ⟨⟨predicativeA_wf _ pb, Nat.lt_succ_self _⟩, ty2, by rw [o2, mo]; exact Nat.le_trans ct.2 op⟩ pb (pbound_apply cty.2)) τ' mod' ρ)
    obtain ⟨z, sz⟩ := dflt _ (padw (.pred as n))
    rw [mo] at sF
    refine ⟨M.app F z, .inl ⟨g, .inl ⟨F, z, sF, sz, rfl⟩⟩, (agS_widen (M := M) tr pa).mpr ?_⟩
    exact (agS_lift as (s := weak) (ρ' := scons z ρ) (ρ := ρ) ⟨fun _ => rfl, fun _ => rfl⟩).mp (h z sz)
  · have e : n = maxOrder as + 1 := Classical.byContradiction fun k => g ⟨⟨pa, lt⟩, fun h => k h.2⟩
    subst e
    obtain ⟨F, sF, h⟩ := (tru_compN τ' ρ).mp (hc _ (.mk (as := as) (p := co K p s) ⟨⟨wa, Nat.lt_succ_self _⟩, cty.1, Nat.le_trans ct.2 op⟩ pa cty.2) τ' mod' ρ)
    exact ⟨F, .inr ⟨g, sF⟩, (agS_widen (M := M) tr pa).mpr h⟩

/-! ## 5. Conservativity -/

theorem tru_below {σ σ' : Nat → M.D} {N : Nat} (h : ∀ y < N, σ y = σ' y) {p : RF} : ∀ {ρ : Nat → M.D}, top p ≤ N → (M.tru σ p ρ ↔ M.tru σ' p ρ) := by
  have tm : ∀ {t : T} {ρ : Nat → M.D}, topT t ≤ N → M.val σ ρ t = M.val σ' ρ t := by
    intro t
    induction t with
    | free y => exact fun l => h y l
    | bound => exact fun _ => rfl
    | app f u ih jh => intro ρ l; show M.app _ _ = M.app _ _; rw [ih (Nat.le_trans (Nat.le_max_left _ _) l), jh (Nat.le_trans (Nat.le_max_right _ _) l)]
    | all => exact fun _ => rfl
  induction p with
  | atom t => intro ρ l; show M.tr _ ↔ M.tr _; rw [tm l]
  | neg _ ih => exact fun l => not_congr (ih l)
  | disj _ _ ih jh => exact fun l => or_congr (ih (Nat.le_trans (Nat.le_max_left _ _) l)) (jh (Nat.le_trans (Nat.le_max_right _ _) l))
  | bind q a p ih =>
    intro ρ l
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih l)
    | exist => exact exists_congr fun v => and_congr .rfl (ih l)

theorem hist_order_nil {u : RF} : Hist G .order .letters [] u ↔ HComp G u :=
  ⟨fun h => h.elim id fun ⟨_, m, _⟩ => (nomatch m), .inl⟩

open Classical in
/-- **CC-077, order reading.** Let comprehension be taken by order, with apparent
    variables of every order whose arguments are individuals or predicative
    functions. What it proves of formulas with predicative apparent variables is
    provable with predicative apparent variables. No reducibility is assumed. -/
theorem order_conservative (hG : WFC G) (rich : Rich G) {u : RF} (o : Ok G u) (b : PBound u) :
    QTrace ArgPred G (AComp G) u ↔ HTrace G (HComp G) u := by
  constructor
  · intro d
    refine HTrace.mono (fun _ h => .ax (hist_order_nil.mp h)) ((hist_iff hG rich (c := .order) (r := .letters) (ks := []) o b).mpr fun M v σ m ρ => ?_)
    have hc : ∀ w, HComp G w → M.Valid G w := fun w h => v w (.inl h)
    have dflt : ∀ a, WF a → ∃ d, M.S a d := fun a w => by obtain ⟨y, _, hy⟩ := rich a w 0; exact ⟨_, m y a hy⟩
    let W := widen M (Named G σ (top u))
    have full : ∀ a, WF a → ∃ d, W.S a d := fun a w => by
      by_cases g : Gap a
      · obtain ⟨F, sF⟩ := dflt _ (wide_wf w)
        obtain ⟨z, sz⟩ := dflt (padOf a) (predicative_wf _ (pad_predicative _))
        exact ⟨M.app F z, .inl ⟨g, .inl ⟨F, z, sF, sz, rfl⟩⟩⟩
      · obtain ⟨d, h⟩ := dflt a w; exact ⟨d, .inr ⟨g, h⟩⟩
    have pick : ∀ y, ∃ d : M.D, (∀ a, G y = some a → W.S a d) ∧ (y < top u → σ y = d) := fun y => by
      by_cases l : y < top u
      · refine ⟨σ y, fun a e => ?_, fun _ => rfl⟩
        by_cases g : Gap a
        · exact .inl ⟨g, .inr ⟨y, l, e, rfl⟩⟩
        · exact .inr ⟨g, m y a e⟩
      · cases e : G y with
        | none => exact ⟨σ y, fun a h => (nomatch h), fun k => (l k).elim⟩
        | some a => obtain ⟨d, h⟩ := full a (hG y a e); exact ⟨d, fun b k => by cases k; exact h, fun k => (l k).elim⟩
    obtain ⟨σ', hσ⟩ := Classical.axiomOfChoice pick
    have key := s_sound (M := W) (widen_comp hG rich hc m (top u)) d σ' (fun y a e => (hσ y).1 a e) ρ
    exact (tru_below (fun y l => (hσ y).2 l) (Nat.le_refl _)).mpr ((widen_tru b).mp key)
  · intro d
    refine (qtrace_predicative.mpr d).mono (fun _ => predicative_argpred) ?_
    rintro _ ⟨a, pa, pb⟩
    exact .ax (.mk pa (Nat.lt_succ_self _) (qtyped_mono (fun _ => predicative_argpred) (qtyped_predicative.mpr ⟨a.ty, pb⟩)) a.ord)

/-! ## 6. The strict reading, with the same apparent variables -/

/-- Strict comprehension: predicative witnesses for matrices only. -/
inductive AMat (G : RCtx) : RF → Prop
  | matrix {as p} : PredicativeA as → AdmissibleN G as (maxOrder as + 1) p → Matrix p → AMat G (compN as (maxOrder as + 1) p)
  | higher {as n p} : PredicativeA as → maxOrder as + 2 ≤ n → QTyped ArgPred G (pushN as rnil) p → ordF G (pushN as rnil) p ≤ n → AMat G (compN as n p)

theorem allN_qtyped {Q : RTy → Prop} (hQ : ∀ a, Predicative a → Q a) : ∀ {as : Args} {B : RCtx} {p : RF}, PredicativeA as → QTyped Q G (pushN as B) p → QTyped Q G B (allN as p)
  | .nil, _, _, _, h => h
  | .cons _ _, _, _, a, h => ⟨hQ _ a.1, allN_qtyped hQ a.2 h⟩
theorem compN_qtyped {as : Args} {n : Nat} {p : RF} (a : PredicativeA as) (l : maxOrder as < n) (t : QTyped ArgPred G (pushN as rnil) p) : QOk ArgPred G (compN as n p) := by
  have x := qtyped_apply (undN_maps as (weak_rmaps (G := G) (.pred as n) rnil)) t
  have y : QTyped ArgPred G (pushN as (rpush (.pred as n) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
  exact ⟨⟨a, l⟩, allN_qtyped (fun _ => predicative_argpred) a ⟨⟨x, y⟩, y, x⟩⟩
theorem amat_closed (hG : WFC G) : Closed ArgPred G (AMat G) := by
  have mt : ∀ {p : RF} {B : RCtx}, Matrix p → RTyped G B p → QTyped ArgPred G B p := fun h k =>
    qtyped_mono (fun _ => predicative_argpred) (qtyped_predicative.mpr ⟨k, matrix_pbound h⟩)
  constructor
  · rintro u (⟨a, h, k⟩ | ⟨a, l, h, _⟩)
    · exact compN_qtyped a (Nat.lt_succ_self _) (mt k h.ty)
    · exact compN_qtyped a (by omega) h
  · rintro u (⟨a, h, k⟩ | ⟨a, l, h, o⟩) r hr <;> rw [ren_compN]
    · have w := wfc_pushN (predicativeA_wf _ a) wfc_nil
      have j := order_preserved hG w w (renA_maps hr _) h.ty
      exact .ax (.matrix a ⟨h.wf, j.1, j.2 ▸ h.ord⟩ (matrix_apply k))
    · have w := wfc_pushN (predicativeA_wf _ a) wfc_nil
      have j := order_preserved hG w w (renA_maps hr _) (qtyped_wf.mp (qtyped_mono (fun _ => argpred_wf) h))
      exact .ax (.higher a l (qtyped_apply (renA_maps hr _) h) (j.2 ▸ o))

/-- **The two readings differ here.** With the same apparent variables strict
    comprehension proves `launder`, which strict comprehension with predicative
    apparent variables does not; in the order reading the predicative ones suffice. -/
theorem readings_differ {z : Nat} (hG : WFC G) (rich : Rich G) (hz : G z = some (two (one .ind 1) .ind 2)) :
    QTrace ArgPred G (AMat G) (launder z) ∧ ¬ HTrace G (HMat G) (launder z) ∧ HTrace G (HComp G) (launder z) := by
  refine ⟨?_, (strict_not_conservative hG rich hz).2.2.1, .ax (launder_order hz)⟩
  have pa2 : PredicativeA as2 := ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial, trivial⟩
  have pp : PBound (proj z) := ⟨⟨⟨trivial, trivial⟩, rfl⟩, trivial⟩
  have qp : ∀ B : RCtx, B 0 = some .ind → QTyped ArgPred G B (proj z) := fun B h =>
    qtyped_mono (fun _ => predicative_argpred) (qtyped_predicative.mpr ⟨proj_typed hz B h, pp⟩)
  refine complete (fun a h => rich a (argpred_wf h)) (amat_closed hG) (compN_qtyped pa2 (Nat.lt_succ_self _) (qp _ rfl)) fun M v σ m ρ => ?_
  have w1 : WF (.pred (.cons .ind .nil) 2) := ⟨⟨trivial, trivial⟩, by decide⟩
  obtain ⟨g, g1, hg⟩ := rich _ w1 (z+1)
  obtain ⟨f, sf, h1⟩ := (tru_compN σ ρ).mp (v _ (.higher (as := .cons .ind .nil) (n := 2) ⟨trivial, trivial⟩ (Nat.le_refl _) (qp _ rfl) (proj_order hz _ rfl)) σ m ρ)
  have m' := mod_update m hg sf
  have ad : AdmissibleN G as2 2 (.atom (app (free g) (bound 0))) := by
    refine ⟨⟨⟨⟨⟨trivial, trivial⟩, by decide⟩, trivial, trivial⟩, by decide⟩, ⟨2, .ap (.var hg) (.idx rfl)⟩, ?_⟩
    show max (look G g) (look _ 0) ≤ 2
    simp [look, hg, pushN, rpush, order]
  obtain ⟨F, sF, h2⟩ := (tru_compN _ ρ).mp (v _ (.matrix (as := as2) pa2 ad trivial) _ m' ρ)
  refine (tru_compN σ ρ).mpr ⟨F, sF, fun φ s1 x s2 => ?_⟩
  refine Iff.trans ?_ (h2 φ s1 x s2)
  show _ ↔ M.tr (M.app (if g = g then f else σ g) x)
  simp only [ite_true]
  exact h1 x s2

end M3

#print axioms M3.order_pad
#print axioms M3.pad_predicative
#print axioms M3.argpred_wf
#print axioms M3.predicative_argpred
#print axioms M3.wide_wf
#print axioms M3.order_wide
#print axioms M3.gap_lt
#print axioms M3.gap_max
#print axioms M3.wide_predicative
#print axioms M3.gap_pos
#print axioms M3.app_wide
#print axioms M3.rmaps_ext
#print axioms M3.rmaps_fuse
#print axioms M3.altE_typed
#print axioms M3.altA_typed
#print axioms M3.co_typed
#print axioms M3.widen_val
#print axioms M3.widen_S
#print axioms M3.widen_tru
#print axioms M3.tru_altE
#print axioms M3.tru_conj'
#print axioms M3.tru_altA
#print axioms M3.srep_ext
#print axioms M3.srep_fuse
#print axioms M3.co_tru
#print axioms M3.names_for
#print axioms M3.agS_widen
#print axioms M3.undN_maps
#print axioms M3.widen_comp
#print axioms M3.tru_below
#print axioms M3.hist_order_nil
#print axioms M3.order_conservative
#print axioms M3.allN_qtyped
#print axioms M3.compN_qtyped
#print axioms M3.amat_closed
#print axioms M3.readings_differ
