import Research.M3.Coding
/-
CC-093, CC-094, CC-095 · Apparent variables of all types, against predicative ones.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`all_types_conservative`: comprehension for functions of all types and orders, with
apparent variables of all types, proves no formula with predicative apparent
variables that the same comprehension for predicative functions does not prove. It
holds for each of three demands `Rd` on the expressions:
  strict  matrices, of no higher order than the function;
  order   any expression of no higher order than the function;
  free    any expression (reducibility at every number of arguments).
This settles the case left open in CC-077 (`order_conservative`).

The proof is semantic. Let M be a structure for the narrower system in which u fails.
The objects of `MS` are those of M, the finitely many names in u of a non-predicative
type, and codes (see `Coding`). A formula about objects is turned by `tl` into one
about M (`tl_tru`), no matrix losing that character and no order being raised, so
comprehension about objects is comprehension in M (`objects_comp`). On u the two
structures agree (`old_tru`). Completeness then gives a derivation; no translation of
derivations is exhibited.

Conditions: the context G is well formed (`WFC`) and has names enough of every type
(`Rich`). The two can hold together: `GR_ok`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {K : RTy → List Nat}

/-! ## 1. The translation -/

/-- The variables k-1, …, 0. -/
def vs : Nat → List T
  | 0 => []
  | k+1 => bound k :: vs k
abbrev liftO (k : Nat) (o : Ob T) : Ob T := o.map (ren (· + k))
/-- An absurdity, of order 1. -/
abbrev fls (e : Nat) : RF := .neg (.disj (.atom (free e)) (.neg (.atom (free e))))
def fa (μ : Nat → Nat) (e : Nat) : Ob T → RF
  | .old t => .atom t
  | .nam y => .atom (free (μ y))
  | .st .nil _ ws [F, ζ] => .atom (app (apL T.app F ws) ζ)
  | _ => fls e
noncomputable def sy (K : RTy → List Nat) (μ : Nat → Nat) (ην ηβ : Nat → Ob T) : T → Ob T
  | .free y => ην y
  | .bound i => ηβ i
  | .app f u => apO K T.app (fun y => free (μ y)) (sy K μ ην ηβ f) (sy K μ ην ηβ u)
  | .all _ _ => .dead
def manyQ (q : Q) : List RTy → RF → RF
  | [], p => p
  | a :: l, p => .bind q a (manyQ q l p)
def codeOf (a : RTy) (c : List T) : Ob T := match a with
  | .ind => .dead
  | .pred as n => .st as n [] c
open Classical in
noncomputable def tl (K : RTy → List Nat) (μ : Nat → Nat) (e : Nat) : RF → (Nat → Ob T) → (Nat → Ob T) → RF
  | .atom t, ην, ηβ => fa μ e (sy K μ ην ηβ t)
  | .neg p, ην, ηβ => .neg (tl K μ e p ην ηβ)
  | .disj p r, ην, ηβ => .disj (tl K μ e p ην ηβ) (tl K μ e r ην ηβ)
  | .bind q a p, ην, ηβ =>
    if Predicative a then .bind q a (tl K μ e p (fun y => liftO 1 (ην y)) (scons (.old (bound 0)) fun i => liftO 1 (ηβ i)))
    else
      let k := (cT K a).length
      let big := manyQ q (cT K a) (tl K μ e p (fun y => liftO k (ην y)) (scons (codeOf a (vs k)) fun i => liftO k (ηβ i)))
      match q with
      | .exist => altE (K a) (fun y => tl K μ e p ην (scons (.nam y) ηβ)) big
      | .univ => altA (K a) (fun y => tl K μ e p ην (scons (.nam y) ηβ)) big

theorem altE_matrix {l : List Nat} {f : Nat → RF} {r : RF} (h : ∀ c, Matrix (f c)) (k : Matrix r) : Matrix (altE l f r) := by
  induction l with | nil => exact k | cons c l ih => exact ⟨h c, ih⟩
theorem fa_matrix (μ : Nat → Nat) (e : Nat) (o : Ob T) : Matrix (fa μ e o) := by
  unfold fa; split <;> first | trivial | exact ⟨trivial, trivial⟩
/-- A matrix is translated by a matrix. -/
theorem tl_matrix (μ : Nat → Nat) (e : Nat) {p : RF} : ∀ {ην ηβ : Nat → Ob T}, Matrix p → Matrix (tl K μ e p ην ηβ) := by
  induction p with
  | atom t => exact fun _ => fa_matrix _ _ _
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind => exact fun h => h.elim

/-! ## 2. Its types and orders -/

abbrev Ha (G D : RCtx) : RTy → T → Prop := fun a t => RHas G D t a
/-- The symbolic object o has type a, with variables in D. -/
def OT (K : RTy → List Nat) (G D : RCtx) (o : Ob T) (a : RTy) : Prop := match o with
  | .old t => RHas G D t a
  | .nam y => y ∈ K a ∧ ¬ Predicative a
  | .st as n ws c => a = .pred as n ∧ ∃ acc, Lo n acc ∧ All2 (Ha G D) acc ws ∧ All2 (Ha G D) (lv K as n acc) c
  | .dead => True

theorem has_apL {D : RCtx} {n : Nat} {l : List RTy} : ∀ {acc : List RTy} {ws : List T} {F : T}, All2 (Ha G D) acc ws → RHas G D F (.pred (ofL (acc ++ l)) n) → RHas G D (apL T.app F ws) (.pred (ofL l) n)
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: acc, _ :: ws, _, h, k => has_apL (acc := acc) (ws := ws) h.2 (.ap (r := ofL (acc ++ l)) k h.1)
theorem ot_ren {D D' : RCtx} {r : Nat → Nat} (hr : ∀ i b, D i = some b → D' (r i) = some b) {o : Ob T} {a : RTy} (h : OT K G D o a) : OT K G D' (o.map (ren r)) a := by
  cases o with
  | old t => exact rhas_ren h r hr
  | nam y => exact h
  | dead => trivial
  | st as n ws c =>
    obtain ⟨e, acc, lo, h1, h2⟩ := h
    exact ⟨e, acc, lo, all2_map (R := Ha G D') (f := ren r) (fun _ _ k => rhas_ren (G := G) k r hr) h1, all2_map (R := Ha G D') (f := ren r) (fun _ _ k => rhas_ren (G := G) k r hr) h2⟩
theorem ot_lift {D : RCtx} (l : List RTy) {o : Ob T} {a : RTy} (h : OT K G D o a) : OT K G (pushN (ofL l) D) (liftO l.length o) a :=
  ot_ren (fun i b e => by have := pushN_at (ofL l) D i; rw [lenA_ofL, Nat.add_comm] at this; exact this.trans e) h
theorem vs_typed : ∀ (l : List RTy) (D : RCtx), All2 (Ha G (pushN (ofL l) D)) l (vs l.length)
  | [], _ => trivial
  | a :: l, D => ⟨.idx (by have := pushN_at (ofL l) (rpush a D) 0; rw [lenA_ofL] at this; exact this), vs_typed l (rpush a D)⟩
theorem ot_code {D : RCtx} {a : RTy} (na : ¬ Predicative a) {c : List T} (h : All2 (Ha G D) (cT K a) c) : OT K G D (codeOf a c) a := by
  cases a with
  | ind => exact (na trivial).elim
  | pred as n => simp only [cT] at h; exact ⟨rfl, [], (fun _ m => nomatch m), trivial, h⟩

section Typing
variable {μ : Nat → Nat} {e : Nat} (hG : WFC G) (hK : ∀ a, ∀ y ∈ K a, G (μ y) = some a) (he : G e = some (.pred .nil 1))

include hK in
theorem ot_app {D : RCtx} {o v : Ob T} {a : RTy} {r : Args} {n : Nat} (w : WF (.pred (.cons a r) n)) (h : OT K G D o (.pred (.cons a r) n)) (k : OT K G D v a) :
    OT K G D (apO K T.app (fun y => free (μ y)) o v) (.pred r n) := by
  have oa : order a < n := argument_below a r n w
  have old : ∀ x, RHas G D x (.pred (.cons a r) n) → OT K G D (joinO T.app (some x) (oldOf (fun y => free (μ y)) v)) (.pred r n) := by
    intro x hx
    cases v with
    | old z => exact RHas.ap hx k
    | nam y => exact RHas.ap hx (.var (hK a y k.1))
    | st => trivial
    | dead => trivial
  cases o with
  | old x => exact old x h
  | nam y => exact old _ (.var (hK _ y h.1))
  | dead => trivial
  | st as m ws c =>
    obtain ⟨e, acc, lo, h1, h2⟩ := h
    cases e
    show OT K G D (step K a r n ws c v) _
    by_cases p : Predicative a
    · simp only [lv, p, ite_true] at h2
      cases v with
      | old x => simp only [step, p, ite_true]; exact ⟨rfl, acc ++ [a], lo_append lo (lo_one p oa), all2_append h1 ⟨k, trivial⟩, h2⟩
      | _ => simp only [step, p, ite_true]; trivial
    · simp only [lv, p, ite_false] at h2
      have sg := fun y => all2_seg (y := y) (lv_length r n acc) h2
      cases v with
      | old x => simp only [step, p, ite_false]; trivial
      | dead => simp only [step, p, ite_false]; trivial
      | nam y => simp only [step, p, ite_false, k.1, ite_true]; exact ⟨rfl, acc, lo, h1, (sg y).1 k.1⟩
      | st bs m us d =>
        cases us with
        | cons => simp only [step, p, ite_false]; trivial
        | nil =>
          obtain ⟨q, acc', _, j1, j2⟩ := k
          have := all2_nil j1; subst this; subst q
          simp only [step, p, ite_false, ite_true]
          refine ⟨rfl, acc ++ cT K _, lo_append lo (lo_mono (by omega) (cT_lo _ w.1.1 p)), all2_append h1 (by simp only [cT]; exact j2), (sg 0).2⟩
include hG hK he in
theorem fa_typed {D : RCtx} (wD : WFC D) {o : Ob T} {n : Nat} (p : 0 < n) (h : OT K G D o (.pred .nil n)) : QTyped Predicative G D (fa μ e o) ∧ ordF G D (fa μ e o) ≤ n := by
  have at' : ∀ t, RHas G D t (.pred .nil n) → QTyped Predicative G D (.atom t) ∧ ordF G D (.atom t) ≤ n := fun t k => ⟨⟨n, k⟩, Nat.le_of_eq (ordT_eq hG wD k).1⟩
  have none : QTyped Predicative G D (fls e) ∧ ordF G D (fls e) ≤ n := by
    refine ⟨⟨⟨1, .var he⟩, 1, .var he⟩, ?_⟩
    have : ordT G D (free e) = 1 := (ordT_eq hG wD (.var he)).1
    show max (ordT G D _) (ordT G D _) ≤ n
    rw [this]; exact Nat.max_le.mpr ⟨p, p⟩
  cases o with
  | old t => exact at' t h
  | nam y => exact at' _ (.var (hK _ y h.1))
  | dead => exact none
  | st as m ws c =>
    obtain ⟨q, acc, lo, h1, h2⟩ := h
    cases q
    simp only [lv] at h2
    match c, h2 with
    | [F, ζ], h2 => exact at' _ (.ap (has_apL h1 h2.1) h2.2.1)
include hG hK in
theorem sy_typed {B D : RCtx} (wB : WFC B) {ην ηβ : Nat → Ob T} (hν : ∀ y a, G y = some a → OT K G D (ην y) a) (hβ : ∀ i a, B i = some a → OT K G D (ηβ i) a) {t : T} {a : RTy}
    (h : RHas G B t a) : OT K G D (sy K μ ην ηβ t) a := by
  induction h with
  | var k => exact hν _ _ k
  | idx k => exact hβ _ _ k
  | ap hf hu ih jh => exact ot_app hK (ordT_eq hG wB hf).2 ih jh
theorem manyQ_typed {q : Q} {m : Nat} {p : RF} : ∀ {l : List RTy} {D : RCtx}, Lo m l → QTyped Predicative G (pushN (ofL l) D) p ∧ ordF G (pushN (ofL l) D) p ≤ m → QTyped Predicative G D (manyQ q l p) ∧ ordF G D (manyQ q l p) ≤ m
  | [], _, _, h => h
  | a :: l, D, lo, h => by
    have k := manyQ_typed (q := q) (l := l) (D := rpush a D) (fun b m => lo b (.tail _ m)) h
    have a1 := lo a (.head _)
    exact ⟨⟨a1.1, k.1⟩, Nat.max_le.mpr ⟨a1.2, k.2⟩⟩
theorem wfc_lo {m : Nat} : ∀ {l : List RTy} {D : RCtx}, Lo m l → WFC D → WFC (pushN (ofL l) D)
  | [], _, _, h => h
  | a :: l, _, lo, h => wfc_lo (l := l) (fun b m => lo b (.tail _ m)) (wfc_push h (predicative_wf a (lo a (.head _)).1))
include hG hK he in
/-- **The translation has predicative apparent variables only, and does not raise the order.** -/
theorem tl_typed {p : RF} : ∀ {B D : RCtx} {ην ηβ : Nat → Ob T}, WFC B → WFC D → (∀ y a, G y = some a → OT K G D (ην y) a) → (∀ i a, B i = some a → OT K G D (ηβ i) a) → RTyped G B p →
    QTyped Predicative G D (tl K μ e p ην ηβ) ∧ ordF G D (tl K μ e p ην ηβ) ≤ ordF G B p := by
  induction p with
  | atom t =>
    rintro B D ην ηβ wB wD hν hβ ⟨n, h⟩
    have k := ordT_eq hG wB h
    have := fa_typed hG hK he wD (n := n) (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2.2) (sy_typed hG hK wB hν hβ h)
    exact ⟨this.1, Nat.le_trans this.2 (Nat.le_of_eq k.1.symm)⟩
  | neg _ ih => exact fun wB wD hν hβ h => ih wB wD hν hβ h
  | disj p r ih jh =>
    intro B D ην ηβ wB wD hν hβ h
    have a := ih wB wD hν hβ h.1
    have b := jh wB wD hν hβ h.2
    refine ⟨⟨a.1, b.1⟩, ?_⟩
    show max _ _ ≤ max _ _
    have := a.2; have := b.2; omega
  | bind q a p ih =>
    intro B D ην ηβ wB wD hν hβ h
    have wB' := wfc_push wB h.1
    by_cases g : Predicative a
    · have main := ih (ην := fun y => liftO 1 (ην y)) (ηβ := scons (.old (bound 0)) fun i => liftO 1 (ηβ i)) wB' (wfc_push wD h.1) (fun y b k => ot_lift [a] (hν y b k)) (fun i b k => by
        cases i with
        | zero => cases k; exact RHas.idx rfl
        | succ i => exact ot_lift [a] (hβ i b k)) h.2
      simp only [tl, g, ite_true]
      refine ⟨⟨g, main.1⟩, ?_⟩
      show max _ _ ≤ max _ _
      have := main.2; omega
    · have lo := cT_lo (K := K) a h.1 g
      have main := ih (ην := fun y => liftO (cT K a).length (ην y)) (ηβ := scons (codeOf a (vs (cT K a).length)) fun i => liftO (cT K a).length (ηβ i)) wB' (wfc_lo lo wD) (fun y b k => ot_lift _ (hν y b k)) (fun i b k => by
        cases i with
        | zero => cases k; exact ot_code g (vs_typed _ D)
        | succ i => exact ot_lift _ (hβ i b k)) h.2
      have small : ∀ y ∈ K a, QTyped Predicative G D (tl K μ e p ην (scons (.nam y) ηβ)) ∧ ordF G D (tl K μ e p ην (scons (.nam y) ηβ)) ≤ ordF G B (.bind q a p) := fun y m => by
        have := ih (ηβ := scons (.nam y) ηβ) wB' wD hν (fun i b k => by
          cases i with
          | zero => cases k; exact ⟨m, g⟩
          | succ i => exact hβ i b k) h.2
        exact ⟨this.1, Nat.le_trans this.2 (Nat.le_max_right _ _)⟩
      have big := manyQ_typed (q := q) (m := ordF G B (.bind q a p)) (lo_mono (Nat.le_max_left _ _) lo) ⟨main.1, Nat.le_trans main.2 (Nat.le_max_right _ _)⟩
      cases q with
      | exist => simp only [tl, g, ite_false]; exact altE_typed small big
      | univ => simp only [tl, g, ite_false]; exact altA_typed small big
end Typing

/-! ## 3. The structure of objects -/

def tO (M : Str) (nm : Nat → M.D) : Ob M.D → Prop
  | .old x => M.tr x
  | .nam y => M.tr (nm y)
  | .st .nil _ ws [F, ζ] => M.tr (M.app (apL M.app F ws) ζ)
  | _ => False
open Classical in
/-- At a predicative type the old objects; at another the names kept and the codes. -/
def SO (K : RTy → List Nat) (M : Str) (a : RTy) (v : Ob M.D) : Prop :=
  if Predicative a then ∃ d, M.S a d ∧ v = .old d else (∃ y ∈ K a, v = .nam y) ∨ ∃ as n c, a = .pred as n ∧ v = .st as n [] c ∧ All2 M.S (cT K a) c
/-- The structure of objects over M. -/
noncomputable def MS (K : RTy → List Nat) (M : Str) (nm : Nat → M.D) : Str := ⟨Ob M.D, apO K M.app nm, tO M nm, SO K M, .dead⟩

variable {M : Str} {nm : Nat → M.D}
theorem so_pred {a : RTy} (h : Predicative a) (v : Ob M.D) : (MS K M nm).S a v ↔ ∃ d, M.S a d ∧ v = .old d := by show SO K M a v ↔ _; simp only [SO, h, ite_true]
theorem so_other {a : RTy} (h : ¬ Predicative a) (v : Ob M.D) : (MS K M nm).S a v ↔ (∃ y ∈ K a, v = .nam y) ∨ ∃ as n c, a = .pred as n ∧ v = .st as n [] c ∧ All2 M.S (cT K a) c := by
  show SO K M a v ↔ _; simp only [SO, h, ite_false]

theorem pushL_add {X : Type} (c : List X) (ρ : Nat → X) (i : Nat) : pushL c ρ (i + c.length) = ρ i := by rw [Nat.add_comm]; exact pushL_at c ρ i
theorem vs_val (τ : Nat → M.D) : ∀ (c : List M.D) (ρ : Nat → M.D), (vs c.length).map (M.val τ (pushL c ρ)) = c
  | [], _ => rfl
  | v :: c, ρ => by
    show pushL c (scons v ρ) c.length :: (vs c.length).map (M.val τ (pushL c (scons v ρ))) = v :: c
    rw [vs_val τ c (scons v ρ)]; exact congrArg (· :: c) (pushL_at c (scons v ρ) 0)
theorem tru_exMany (σ : Nat → M.D) (p : RF) : ∀ (l : List RTy) (ρ : Nat → M.D), M.tru σ (manyQ .exist l p) ρ ↔ ∃ c, All2 M.S l c ∧ M.tru σ p (pushL c ρ)
  | [], ρ => ⟨fun h => ⟨[], trivial, h⟩, fun ⟨c, h, k⟩ => by cases c with | nil => exact k | cons => exact h.elim⟩
  | a :: l, ρ => ⟨fun ⟨v, s, h⟩ => by obtain ⟨c, h, k⟩ := (tru_exMany σ p l _).mp h; exact ⟨v :: c, ⟨s, h⟩, k⟩,
      fun ⟨c, h, k⟩ => by cases c with | nil => exact h.elim | cons v c => exact ⟨v, h.1, (tru_exMany σ p l _).mpr ⟨c, h.2, k⟩⟩⟩
theorem tru_allMany (σ : Nat → M.D) (p : RF) : ∀ (l : List RTy) (ρ : Nat → M.D), M.tru σ (manyQ .univ l p) ρ ↔ ∀ c, All2 M.S l c → M.tru σ p (pushL c ρ)
  | [], ρ => ⟨fun h c k => (by cases c with | nil => exact h | cons => exact k.elim), fun h => h [] trivial⟩
  | a :: l, ρ => ⟨fun h c k => (by cases c with | nil => exact k.elim | cons v c => exact (tru_allMany σ p l _).mp (h v k.1) c k.2),
      fun h v s => (tru_allMany σ p l _).mpr fun c k => h (v :: c) ⟨s, k⟩⟩

section Truth
variable {μ : Nat → Nat} {e : Nat} {τ : Nat → M.D} (hτ : ∀ y, τ (μ y) = nm y)
include hτ
theorem fa_tru (ρ : Nat → M.D) (o : Ob T) : (MS K M nm).tr (o.map (M.val τ ρ)) ↔ M.tru τ (fa μ e o) ρ := by
  have none : False ↔ M.tru τ (fls e) ρ := ⟨False.elim, fun h => h (Classical.em _)⟩
  cases o with
  | old t => exact .rfl
  | nam y => show M.tr (nm y) ↔ M.tr (τ (μ y)); rw [hτ]
  | dead => exact none
  | st as n ws c =>
    cases as with
    | cons => cases c with | nil => exact none | cons _ c => cases c with | nil => exact none | cons _ c => cases c <;> exact none
    | nil =>
      match c with
      | [] => exact none
      | [_] => exact none
      | _ :: _ :: _ :: _ => exact none
      | [F, ζ] => show M.tr (M.app (apL M.app _ _) _) ↔ M.tr (M.app (M.val τ ρ (apL T.app F ws)) _); rw [map_apL (f := M.val τ ρ) (ap := T.app) (ap' := M.app) (fun _ _ => rfl)]
theorem sy_val {ρ : Nat → M.D} {ην ηβ : Nat → Ob T} {σ' ρ' : Nat → Ob M.D} (h1 : ∀ y, σ' y = (ην y).map (M.val τ ρ)) (h2 : ∀ i, ρ' i = (ηβ i).map (M.val τ ρ)) (t : T) :
    (MS K M nm).val σ' ρ' t = (sy K μ ην ηβ t).map (M.val τ ρ) := by
  induction t with
  | free y => exact h1 y
  | bound i => exact h2 i
  | app f u ih jh =>
    show apO K M.app nm _ _ = _
    rw [ih, jh]; exact (apO_map K (f := M.val τ ρ) (ap := T.app) (ap' := M.app) (nm := fun y => free (μ y)) (nm' := nm) (fun _ _ => rfl) hτ _ _).symm
  | all _ _ _ => rfl
omit hτ in
theorem lift_val (ρ : Nat → M.D) (c : List M.D) (o : Ob T) : (liftO c.length o).map (M.val τ (pushL c ρ)) = o.map (M.val τ ρ) := by
  rw [map_map]; exact map_congr (fun t => val_ren fun i => pushL_add c ρ i) o
/-- **The translation says in M what the formula says of the objects.** -/
theorem tl_tru {p : RF} : ∀ {ρ : Nat → M.D} {ην ηβ : Nat → Ob T} {σ' ρ' : Nat → Ob M.D}, (∀ y, σ' y = (ην y).map (M.val τ ρ)) → (∀ i, ρ' i = (ηβ i).map (M.val τ ρ)) →
    ((MS K M nm).tru σ' p ρ' ↔ M.tru τ (tl K μ e p ην ηβ) ρ) := by
  induction p with
  | atom t => intro ρ ην ηβ σ' ρ' h1 h2; show (MS K M nm).tr _ ↔ _; rw [sy_val hτ h1 h2]; exact fa_tru hτ ρ _
  | neg _ ih => exact fun h1 h2 => not_congr (ih h1 h2)
  | disj _ _ ih jh => exact fun h1 h2 => or_congr (ih h1 h2) (jh h1 h2)
  | bind q a p ih =>
    intro ρ ην ηβ σ' ρ' h1 h2
    by_cases g : Predicative a
    · have one : ∀ d, (MS K M nm).tru σ' p (scons (.old d) ρ') ↔ M.tru τ (tl K μ e p (fun y => liftO 1 (ην y)) (scons (.old (bound 0)) fun i => liftO 1 (ηβ i))) (scons d ρ) := fun d =>
        ih (fun y => (h1 y).trans (lift_val ρ [d] _).symm) fun i => by
          cases i with
          | zero => rfl
          | succ i => exact (h2 i).trans (lift_val ρ [d] _).symm
      cases q with
      | exist =>
        simp only [tl, g, ite_true]
        exact ⟨fun ⟨v, s, k⟩ => by obtain ⟨d, sd, e⟩ := (so_pred g v).mp s; subst e; exact ⟨d, sd, (one d).mp k⟩,
          fun ⟨d, sd, k⟩ => ⟨.old d, (so_pred g _).mpr ⟨d, sd, rfl⟩, (one d).mpr k⟩⟩
      | univ =>
        simp only [tl, g, ite_true]
        exact ⟨fun k d sd => (one d).mp (k _ ((so_pred g _).mpr ⟨d, sd, rfl⟩)), fun k v s => by obtain ⟨d, sd, e⟩ := (so_pred g v).mp s; subst e; exact (one d).mpr (k d sd)⟩
    · have nams : ∀ y, (MS K M nm).tru σ' p (scons (.nam y) ρ') ↔ M.tru τ (tl K μ e p ην (scons (.nam y) ηβ)) ρ := fun y =>
        ih h1 fun i => by cases i with | zero => rfl | succ i => exact h2 i
      have codes : ∀ as n, a = .pred as n → ∀ c, All2 M.S (cT K a) c → ((MS K M nm).tru σ' p (scons (.st as n [] c) ρ') ↔
          M.tru τ (tl K μ e p (fun y => liftO (cT K a).length (ην y)) (scons (codeOf a (vs (cT K a).length)) fun i => liftO (cT K a).length (ηβ i))) (pushL c ρ)) := by
        rintro as n rfl c hc
        rw [← all2_length hc]
        refine ih (fun y => (h1 y).trans (lift_val ρ c _).symm) fun i => ?_
        cases i with
        | zero => show Ob.st as n [] c = .st as n _ ((vs _).map _); rw [vs_val]; rfl
        | succ i => exact (h2 i).trans (lift_val ρ c _).symm
      obtain ⟨as, n, ea⟩ : ∃ as n, a = .pred as n := by cases a with | ind => exact (g trivial).elim | pred as n => exact ⟨as, n, rfl⟩
      cases q with
      | exist =>
        simp only [tl, g, ite_false]
        refine Iff.trans ?_ (tru_altE _).symm
        rw [tru_exMany]
        constructor
        · rintro ⟨v, s, k⟩
          rcases (so_other g v).mp s with ⟨y, m, e⟩ | ⟨as', n', c, e1, e2, hc⟩
          · subst e; exact .inl ⟨y, m, (nams y).mp k⟩
          · subst e2; exact .inr ⟨c, hc, (codes as' n' e1 c hc).mp k⟩
        · rintro (⟨y, m, k⟩ | ⟨c, hc, k⟩)
          · exact ⟨_, (so_other g _).mpr (.inl ⟨y, m, rfl⟩), (nams y).mpr k⟩
          · exact ⟨_, (so_other g _).mpr (.inr ⟨as, n, c, ea, rfl, hc⟩), (codes as n ea c hc).mpr k⟩
      | univ =>
        simp only [tl, g, ite_false]
        refine Iff.trans ?_ (tru_altA _).symm
        rw [tru_allMany]
        constructor
        · exact fun k => ⟨fun y m => (nams y).mp (k _ ((so_other g _).mpr (.inl ⟨y, m, rfl⟩))), fun c hc => (codes as n ea c hc).mp (k _ ((so_other g _).mpr (.inr ⟨as, n, c, ea, rfl, hc⟩)))⟩
        · rintro ⟨k1, k2⟩ v s
          rcases (so_other g v).mp s with ⟨y, m, e⟩ | ⟨as', n', c, e1, e2, hc⟩
          · subst e; exact (nams y).mpr (k1 y m)
          · subst e2; exact (codes as' n' e1 c hc).mpr (k2 c hc)
end Truth

/-! ## 4. Comprehension for all types -/

/-- What an instance of comprehension asks of the expression p, of order o, for a
    function of order n: to be a matrix of that order; to be of that order; nothing. -/
inductive Rd | strict | order | free
def Rd.ok : Rd → RF → Nat → Nat → Prop
  | .strict, p, o, n => Matrix p ∧ o ≤ n
  | .order, _, o, n => o ≤ n
  | .free, _, _, _ => True
theorem Rd.ok_mono {m : Rd} {p q : RF} {o o' n : Nat} (h : m.ok p o n) (l : o' ≤ o) (k : Matrix p → Matrix q) : m.ok q o' n := by
  cases m with
  | strict => exact ⟨k h.1, Nat.le_trans l h.2⟩
  | order => exact Nat.le_trans l h
  | free => trivial
/-- With apparent variables, arguments and functions of all types. -/
inductive WComp (m : Rd) (G : RCtx) : RF → Prop
  | mk {as n p} : WF (.pred as n) → RTyped G (pushN as rnil) p → m.ok p (ordF G (pushN as rnil) p) n → WComp m G (compN as n p)
/-- With predicative ones only. -/
inductive VComp (m : Rd) (G : RCtx) : RF → Prop
  | mk {as p} : PredicativeA as → QTyped Predicative G (pushN as rnil) p → m.ok p (ordF G (pushN as rnil) p) (maxOrder as + 1) → VComp m G (compN as (maxOrder as + 1) p)

theorem pushL_append {X : Type} : ∀ (l l' : List X) (ρ : Nat → X), pushL (l ++ l') ρ = pushL l' (pushL l ρ)
  | [], _, _ => rfl
  | _ :: l, l', _ => pushL_append l l' _
theorem apL_snoc {X : Type} (ap : X → X → X) (z : X) : ∀ (ws : List X) (F : X), apL ap F (ws ++ [z]) = ap (apL ap F ws) z
  | [], _ => rfl
  | _ :: ws, _ => apL_snoc ap z ws _
theorem agS_list {P : (Nat → M.D) → Prop} : ∀ {l : List RTy} {F : M.D} {ρ : Nat → M.D}, M.agS (ofL l) P F ρ → ∀ ws, All2 M.S l ws → (P (pushL ws ρ) ↔ M.tr (apL M.app F ws))
  | [], _, _, h, [], _ => h
  | [], _, _, _, _ :: _, k => k.elim
  | _ :: _, _, _, _, [], k => k.elim
  | _ :: l, _, _, h, v :: ws, k => agS_list (l := l) (h v k.1) ws k.2
/-- Only the typed indices matter. -/
theorem tru_idx {σ : Nat → M.D} {p : RF} : ∀ {B : RCtx} {ρ ρ' : Nat → M.D}, (∀ i a, B i = some a → ρ i = ρ' i) → RTyped G B p → (M.tru σ p ρ ↔ M.tru σ p ρ') := by
  have tm : ∀ {t : T} {B : RCtx} {a : RTy} {ρ ρ' : Nat → M.D}, (∀ i a, B i = some a → ρ i = ρ' i) → RHas G B t a → M.val σ ρ t = M.val σ ρ' t := by
    intro t B a ρ ρ' h k
    induction k with
    | var _ => rfl
    | idx e => exact h _ _ e
    | ap _ _ ih jh => show M.app _ _ = M.app _ _; rw [ih, jh]
  induction p with
  | atom t => rintro B ρ ρ' h ⟨n, k⟩; show M.tr _ ↔ M.tr _; rw [tm h k]
  | neg _ ih => exact fun h k => not_congr (ih h k)
  | disj _ _ ih jh => exact fun h k => or_congr (ih h k.1) (jh h k.2)
  | bind q a p ih =>
    intro B ρ ρ' h k
    have st : ∀ v i b, rpush a B i = some b → scons v ρ i = scons v ρ' i := fun v i b e => by cases i with | zero => rfl | succ i => exact h i b e
    cases q with
    | univ => exact forall_congr' fun v => imp_congr .rfl (ih (st v) k.2)
    | exist => exact exists_congr fun v => and_congr .rfl (ih (st v) k.2)
theorem all2_inhabited {l : List RTy} (h : ∀ a ∈ l, ∃ d, M.S a d) : ∃ c, All2 M.S l c := by
  induction l with
  | nil => exact ⟨[], trivial⟩
  | cons a l ih =>
    obtain ⟨d, s⟩ := h a (.head _)
    obtain ⟨c, k⟩ := ih fun b m => h b (.tail _ m)
    exact ⟨d :: c, s, k⟩

section Build
variable {m : Rd} {μ : Nat → Nat} {e : Nat} {τ : Nat → M.D} (hG : WFC G) (hK : ∀ a, ∀ y ∈ K a, G (μ y) = some a) (he : G e = some (.pred .nil 1))
  (hτ : ∀ y, τ (μ y) = nm y) (mτ : M.Mod G τ) (dflt : ∀ a, WF a → ∃ d, M.S a d) (hM : ∀ u, VComp m G u → M.Valid G u)
  {ην : Nat → Ob T} (hν : ∀ D y a, G y = some a → OT K G D (ην y) a) {σ' : Nat → Ob M.D} (hσ : ∀ ρ y, σ' y = (ην y).map (M.val τ ρ)) (ρ₀ : Nat → M.D)
include hG hK he hτ mτ dflt hM hν hσ

/-- **Codes for a function of arguments as, given by p**: one for each way in which
    the arguments may be given. -/
theorem build {p : RF} {n : Nat} : ∀ (as : Args) {B : RCtx} {acc : List RTy} {ηβ : Nat → Ob T}, WFA as → maxOrder as < n → Lo n acc → WFC B →
    (∀ i a, B i = some a → OT K G (pushN (ofL acc) rnil) (ηβ i) a) → RTyped G (pushN as B) p → m.ok p (ordF G (pushN as B) p) n →
    ∃ c, All2 M.S (lv K as n acc) c ∧ ∀ ws, All2 M.S acc ws → (MS K M nm).agS as ((MS K M nm).tru σ' p) (.st as n ws c) (fun i => (ηβ i).map (M.val τ (pushL ws ρ₀)))
  | .nil, B, acc, ηβ, _, l0, lo, wB, hβ, tp, ok => by
    have p0 : 0 < n := l0
    have wD : WFC (pushN (ofL acc) rnil) := wfc_lo lo wfc_nil
    have ty := tl_typed (μ := μ) hG hK he (p := p) wB wD (hν _) hβ tp
    have lo' : Lo n (acc ++ [padT (n-1)]) := lo_append lo (lo_one (pad_predicative _) (by rw [order_pad]; omega))
    have mo := fT_max lo p0
    have q1 := qtyped_apply (weak_rmaps (G := G) (padT (n-1)) (pushN (ofL acc) rnil)) ty.1
    have q2 := (order_preserved hG wD (wfc_push wD (predicative_wf _ (pad_predicative (n-1)))) (weak_rmaps (G := G) (padT (n-1)) (pushN (ofL acc) rnil)) (qtyped_predicative.mp ty.1).1).2
    rw [← pushN_snoc] at q1 q2
    have inst := hM _ (.mk (as := ofL (acc ++ [padT (n-1)])) (p := rshift (tl K μ e p ην ηβ)) (lo_args lo').1 q1
      (by rw [mo]; exact Rd.ok_mono ok (by rw [q2]; exact ty.2) fun h => matrix_apply (tl_matrix μ e h))) τ mτ ρ₀
    rw [mo] at inst
    obtain ⟨F, sF, ag⟩ := (tru_compN τ ρ₀).mp inst
    obtain ⟨ζ, sζ⟩ := dflt _ (predicative_wf _ (pad_predicative (n-1)))
    refine ⟨[F, ζ], by simp only [lv]; exact ⟨sF, sζ, trivial⟩, fun ws hw => ?_⟩
    have a := agS_list ag (ws ++ [ζ]) (all2_append hw ⟨sζ, trivial⟩)
    rw [pushL_append, apL_snoc] at a
    exact (tl_tru hτ (hσ _) fun _ => rfl).trans ((tru_shift τ _ ζ _).symm.trans a)
  | .cons a r, B, acc, ηβ, w, l0, lo, wB, hβ, tp, ok => by
    have oa : order a < n := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) l0
    have or' : maxOrder r < n := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) l0
    by_cases g : Predicative a
    · obtain ⟨c, h1, h2⟩ := build r (B := rpush a B) (acc := acc ++ [a]) (ηβ := scons (.old (bound 0)) fun i => liftO 1 (ηβ i)) w.2 or' (lo_append lo (lo_one g oa)) (wfc_push wB w.1)
        (fun i b k => by
          rw [pushN_snoc]
          cases i with
          | zero => cases k; exact RHas.idx rfl
          | succ i => exact ot_lift [a] (hβ i b k)) tp ok
      refine ⟨c, by simp only [lv, g, ite_true]; exact h1, fun ws hw v sv => ?_⟩
      obtain ⟨d, sd, ed⟩ := (so_pred g v).mp sv
      subst ed
      have k := h2 (ws ++ [d]) (all2_append hw ⟨sd, trivial⟩)
      rw [pushL_append] at k
      have e1 : (MS K M nm).app (.st (.cons a r) n ws c) (.old d) = .st r n (ws ++ [d]) c := by show step (X := M.D) K a r n ws c (.old d) = _; simp only [step, g, ite_true]
      have e2 : scons (Ob.old d) (fun i => (ηβ i).map (M.val τ (pushL ws ρ₀))) = fun i => (scons (Ob.old (bound 0)) (fun i => liftO 1 (ηβ i)) i).map (M.val τ (pushL [d] (pushL ws ρ₀))) := funext fun i => by
        cases i with
        | zero => rfl
        | succ i => exact (lift_val _ [d] _).symm
      rw [e1]; exact (congrArg (fun x => (MS K M nm).agS r ((MS K M nm).tru σ' p) (.st r n (ws ++ [d]) c) x) e2).mpr k
    · have wB' := wfc_push wB w.1
      have lc := cT_lo (K := K) a w.1 g
      have new := build r (B := rpush a B) (acc := acc ++ cT K a) (ηβ := scons (codeOf a (vs (cT K a).length)) fun i => liftO (cT K a).length (ηβ i)) w.2 or' (lo_append lo (lo_mono (by omega) lc)) wB'
        (fun i b k => by
          rw [pushN_append]
          cases i with
          | zero => cases k; exact ot_code g (vs_typed _ _)
          | succ i => exact ot_lift _ (hβ i b k)) tp ok
      have each : ∀ y ∈ K a, _ := fun y my => build r (B := rpush a B) (acc := acc) (ηβ := scons (.nam y) ηβ) w.2 or' lo wB'
        (fun i b k => by
          cases i with
          | zero => cases k; exact ⟨my, g⟩
          | succ i => exact hβ i b k) tp ok
      obtain ⟨c, h1, h2, h3⟩ := all2_assemble (lv_length r n acc) _ _ new (K a) each
      refine ⟨c, by simp only [lv, g, ite_false]; exact h1, fun ws hw v sv => ?_⟩
      rcases (so_other g v).mp sv with ⟨y, my, e⟩ | ⟨as', n', d, e1, e2, hd⟩
      · subst e
        have e1 : (MS K M nm).app (.st (.cons a r) n ws c) (.nam y) = .st r n ws (seg (ln K r) y (K a) c) := by show step (X := M.D) K a r n ws c (.nam y) = _; simp only [step, g, my, ite_true, ite_false]
        have e2 : scons (Ob.nam y) (fun i => (ηβ i).map (M.val τ (pushL ws ρ₀))) = fun i => (scons (Ob.nam y) ηβ i).map (M.val τ (pushL ws ρ₀)) := funext fun i => by cases i <;> rfl
        rw [e1]; exact (congrArg (fun x => (MS K M nm).agS r ((MS K M nm).tru σ' p) (.st r n ws (seg (ln K r) y (K a) c)) x) e2).mpr (h2 y my ws hw)
      · subst e2
        have k := h3 (ws ++ d) (all2_append hw hd)
        rw [pushL_append] at k
        have e3 : (MS K M nm).app (.st (.cons a r) n ws c) (.st as' n' [] d) = .st r n (ws ++ d) (aft (ln K r) (K a) c) := by show step (X := M.D) K a r n ws c (.st as' n' [] d) = _; simp only [step, g, ite_false]; rw [ite_eq_left e1]
        have e4 : scons (Ob.st as' n' [] d) (fun i => (ηβ i).map (M.val τ (pushL ws ρ₀))) = fun i => (scons (codeOf a (vs (cT K a).length)) (fun i => liftO (cT K a).length (ηβ i)) i).map (M.val τ (pushL d (pushL ws ρ₀))) := funext fun i => by
          rw [← all2_length hd]
          cases i with
          | zero => subst e1; show Ob.st as' n' [] d = .st as' n' _ ((vs _).map _); rw [vs_val]; rfl
          | succ i => exact (lift_val _ d _).symm
        rw [e3]; exact (congrArg (fun x => (MS K M nm).agS r ((MS K M nm).tru σ' p) (.st r n (ws ++ d) (aft (ln K r) (K a) c)) x) e4).mpr k
end Build

/-- Between predicative arguments an old function does what it did. -/
theorem agS_old {P : (Nat → M.D) → Prop} {P' : (Nat → Ob M.D) → Prop} (h : ∀ ρ : Nat → M.D, P' (fun i => .old (ρ i)) ↔ P ρ) : ∀ {as : Args} {F : M.D} {ρ : Nat → M.D}, PredicativeA as →
    M.agS as P F ρ → (MS K M nm).agS as P' (.old F) (fun i => .old (ρ i))
  | .nil, _, ρ, _, k => (h ρ).trans k
  | .cons a r, F, ρ, w, k => fun v sv => by
    obtain ⟨d, sd, e⟩ := (so_pred w.1 v).mp sv
    subst e
    have := agS_old (as := r) h w.2 (k d sd)
    exact (congrArg (fun x => (MS K M nm).agS r P' (.old (M.app F d)) x) (funext fun i => by cases i <;> rfl : scons (Ob.old d) (fun i => Ob.old (ρ i)) = fun i => Ob.old (scons d ρ i))).mpr this

/-! ## 5. Names for everything in use -/

def itemAt (z : RTy × M.D) : List RTy → List M.D → Nat → RTy × M.D
  | a :: _, v :: _, 0 => (a, v)
  | _ :: l, _ :: c, k+1 => itemAt z l c k
  | _, _, _ => z
def nsOf (g : Nat → Nat) : List RTy → List T
  | [] => []
  | _ :: l => free (g 0) :: nsOf (fun k => g (k+1)) l
theorem itemAt_ok {z : RTy × M.D} (hz : WF z.1 ∧ M.S z.1 z.2) : ∀ {l : List RTy} {c : List M.D}, (∀ a ∈ l, WF a) → All2 M.S l c → ∀ k, WF (itemAt z l c k).1 ∧ M.S (itemAt z l c k).1 (itemAt z l c k).2
  | [], _, _, _, _ => hz
  | _ :: _, [], _, h, _ => h.elim
  | a :: _, _ :: _, w, h, 0 => ⟨w a (.head _), h.1⟩
  | _ :: l, _ :: _, w, h, k+1 => itemAt_ok hz (l := l) (fun b m => w b (.tail _ m)) h.2 k
theorem nsOf_ok {z : RTy × M.D} {τ : Nat → M.D} (D : RCtx) (ρ : Nat → M.D) : ∀ {l : List RTy} {c : List M.D} {g : Nat → Nat}, All2 M.S l c → (∀ k, G (g k) = some (itemAt z l c k).1 ∧ τ (g k) = (itemAt z l c k).2) →
    All2 (Ha G D) l (nsOf g l) ∧ (nsOf g l).map (M.val τ ρ) = c
  | [], [], _, _, _ => ⟨trivial, rfl⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | a :: l, v :: c, g, h, k => by
    have ih := nsOf_ok (l := l) (c := c) (g := fun k => g (k+1)) D ρ h.2 fun j => k (j+1)
    exact ⟨⟨.var (k 0).1, ih.1⟩, by show τ (g 0) :: _ = _; rw [(k 0).2, ih.2]; rfl⟩

open Classical in
/-- **The structure of objects validates comprehension for all types.** -/
theorem objects_comp {m : Rd} (hG : WFC G) (rich : Rich G) (hK : ∀ a, ∀ y ∈ K a, G y = some a) (hn : ∀ y, M.S ((G y).getD .ind) (nm y)) (dflt : ∀ a, WF a → ∃ d, M.S a d)
    (hM : ∀ u, VComp m G u → M.Valid G u) : ∀ u, WComp m G u → (MS K M nm).Valid G u := by
  rintro _ ⟨wn, tp, ok⟩ σ₁ m₁ ρ₁
  rename_i as n p
  obtain ⟨d₀, s₀⟩ := dflt .ind trivial
  let z : RTy × M.D := (.ind, d₀)
  have hz : WF z.1 ∧ M.S z.1 z.2 := ⟨trivial, s₀⟩
  let σ' : Nat → Ob M.D := fun y => if G y = none then .dead else σ₁ y
  have σn : ∀ y, G y = none → σ' y = .dead := fun y e => ite_eq_left e
  have σs : ∀ y a, G y = some a → σ' y = σ₁ y := fun y a e => ite_eq_right fun k => by rw [e] at k; cases k
  -- each value of the assignment, by old objects
  have pick : ∀ y, ∃ q : (List RTy × List M.D) × ((Nat → Nat) → Ob T), (∀ a ∈ q.1.1, WF a) ∧ All2 M.S q.1.1 q.1.2 ∧
      ∀ (g : Nat → Nat) (τ : Nat → M.D), (∀ k, G (g k) = some (itemAt z q.1.1 q.1.2 k).1 ∧ τ (g k) = (itemAt z q.1.1 q.1.2 k).2) →
        (∀ D a, G y = some a → OT K G D (q.2 g) a) ∧ ∀ ρ, σ' y = (q.2 g).map (M.val τ ρ) := fun y => by
    cases e : G y with
    | none => exact ⟨(([], []), fun _ => .dead), (fun _ m => nomatch m), trivial, fun _ _ _ => ⟨(fun _ _ h => nomatch h), fun _ => σn y e⟩⟩
    | some a =>
      have wa := hG y a e
      have sa := m₁ y a e
      by_cases g : Predicative a
      · obtain ⟨d, sd, ed⟩ := (so_pred g _).mp sa
        refine ⟨(([a], [d]), fun g => .old (free (g 0))), (fun b m => by rcases List.mem_singleton.mp m with rfl; exact wa), ⟨sd, trivial⟩, fun g τ h => ⟨fun D b k => ?_, fun ρ => ?_⟩⟩
        · cases k; exact RHas.var (h 0).1
        · exact ((σs y a e).trans ed).trans (congrArg Ob.old (h 0).2.symm)
      · rcases (so_other g _).mp sa with ⟨y', my, ed⟩ | ⟨as', n', c, e1, e2, hc⟩
        · refine ⟨(([], []), fun _ => .nam y'), (fun _ m => nomatch m), trivial, fun g' τ h => ⟨fun D b k => ?_, fun ρ => ?_⟩⟩
          · cases k; exact ⟨my, g⟩
          · exact (σs y a e).trans ed
        · refine ⟨((cT K a, c), fun g => .st as' n' [] (nsOf g (cT K a))), (fun b m => predicative_wf b (cT_lo (K := K) a wa g b m).1), hc, fun g' τ h => ⟨fun D b k => ?_, fun ρ => ?_⟩⟩
          · cases k
            have := ot_code g (nsOf_ok D (fun _ => d₀) hc h).1
            rw [e1] at this ⊢; exact this
          · refine ((σs y a e).trans e2).trans ?_
            show _ = Ob.st as' n' [] ((nsOf g' _).map _)
            rw [(nsOf_ok (fun _ => none) ρ hc h).2]
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice pick
  let ty : Nat → RTy := fun y => (G y).getD .ind
  let V : Nat → Nat → RTy × M.D := fun y k => match k with
    | 0 => (ty y, nm y)
    | k+1 => itemAt z (q y).1.1 (q y).1.2 k
  have hV : ∀ y k, WF (V y k).1 ∧ M.S (V y k).1 (V y k).2 := fun y k => by
    cases k with
    | zero =>
      refine ⟨?_, hn y⟩
      show WF ((G y).getD .ind)
      cases e : G y with
      | none => trivial
      | some a => exact hG y a e
    | succ k => exact itemAt_ok hz (hq y).1 (hq y).2.1 k
  let W : Nat → RTy × M.D := fun j => if h : ∃ y k, j = pr y k then V h.choose h.choose_spec.choose else z
  have hW : ∀ j, WF (W j).1 ∧ M.S (W j).1 (W j).2 := fun j => by
    show WF (dite _ _ _ : RTy × M.D).1 ∧ M.S (dite _ _ _ : RTy × M.D).1 (dite _ _ _ : RTy × M.D).2
    split
    · exact hV _ _
    · exact hz
  have atW : ∀ y k, W (pr y k) = V y k := fun y k => by
    have h : ∃ y' k', pr y k = pr y' k' := ⟨y, k, rfl⟩
    show (dite _ _ _) = _
    rw [dite_eq_left h]
    have e := pr_inj h.choose_spec.choose_spec
    have g : ∀ a b, y = a → k = b → V a b = V y k := fun _ _ h1 h2 => by rw [h1, h2]
    exact g _ _ e.1 e.2
  obtain ⟨r, hr, inj⟩ := names_for rich (fun j => (W j).1) fun j => (hW j).1
  obtain ⟨e, _, he⟩ := rich (.pred .nil 1) ⟨trivial, by decide⟩ 0
  have base : ∀ y, ∃ d, ∀ a, G y = some a → M.S a d := fun y => by
    cases h : G y with
    | none => exact ⟨d₀, fun _ k => nomatch k⟩
    | some a => obtain ⟨d, s⟩ := dflt a (hG y a h); exact ⟨d, fun b k => by cases k; exact s⟩
  obtain ⟨σ₀, hσ₀⟩ := Classical.axiomOfChoice base
  let τ : Nat → M.D := fun i => if h : ∃ j, r j = i then (W h.choose).2 else σ₀ i
  have atτ : ∀ j, τ (r j) = (W j).2 := fun j => by
    have h : ∃ k, r k = r j := ⟨j, rfl⟩
    show (dite _ _ _) = _
    rw [dite_eq_left h, inj _ _ h.choose_spec]
  have mτ : M.Mod G τ := fun i a e => by
    show M.S a (dite _ _ _)
    split
    · rename_i h
      have := (hW h.choose).2
      have e' := hr h.choose
      rw [h.choose_spec, e] at e'
      rw [← Option.some.inj e'] at this; exact this
    · exact hσ₀ i a e
  let μ : Nat → Nat := fun y => r (pr y 0)
  have hK' : ∀ a, ∀ y ∈ K a, G (μ y) = some a := fun a y h => by
    show G (r _) = _; rw [hr, atW]; show some ((G y).getD _) = _; rw [hK a y h]; rfl
  have hτ : ∀ y, τ (μ y) = nm y := fun y => by show τ (r _) = _; rw [atτ, atW]
  let ην : Nat → Ob T := fun y => (q y).2 fun k => r (pr y (k+1))
  have hν' : ∀ y, _ := fun y => (hq y).2.2 (fun k => r (pr y (k+1))) τ fun k => ⟨by rw [hr, atW], by rw [atτ, atW]⟩
  have hν : ∀ D y a, G y = some a → OT K G D (ην y) a := fun D y a e => (hν' y).1 D a e
  have hσ : ∀ ρ y, σ' y = (ην y).map (M.val τ ρ) := fun ρ y => (hν' y).2 ρ
  let ρ₀ : Nat → M.D := fun _ => d₀
  have nl : Lo n [] := fun a h => by cases h
  have nx : ∀ i a, rnil i = some a → OT K G (pushN (ofL []) rnil) (.old (bound i)) a := fun i a h => by cases h
  have main : (MS K M nm).tru σ' (compN as n p) (fun i => .old (ρ₀ i)) := by
    refine (tru_compN (M := MS K M nm) σ' _).mpr ?_
    by_cases g : Predicative (.pred as n)
    · obtain ⟨pa, en⟩ := g
      subst en
      have wB := wfc_pushN (as := as) wn.1 wfc_nil
      let ηβ : Nat → Ob T := fun i => .old (bound i)
      have ty := tl_typed (μ := μ) (e := e) hG hK' he (p := p) (ηβ := ηβ) wB wB (hν _) (fun i a h => RHas.idx h) tp
      obtain ⟨F, sF, ag⟩ := (tru_compN τ ρ₀).mp (hM _ (.mk (p := tl K μ e p ην ηβ) pa ty.1 (Rd.ok_mono ok ty.2 (tl_matrix μ e))) τ mτ ρ₀)
      exact ⟨.old F, (so_pred (a := .pred as (maxOrder as + 1)) ⟨pa, rfl⟩ _).mpr ⟨F, sF, rfl⟩, agS_old (fun ρ => tl_tru hτ (hσ ρ) fun _ => rfl) pa ag⟩
    · obtain ⟨c, h1, h2⟩ := build hG hK' he hτ mτ dflt hM hν hσ ρ₀ (p := p) (n := n) as (B := rnil) (acc := []) (ηβ := fun i => .old (bound i)) wn.1 wn.2 nl wfc_nil nx tp ok
      exact ⟨.st as n [] c, (so_other g _).mpr (.inr ⟨as, n, c, rfl, rfl, by simp only [cT]; exact h1⟩), h2 [] trivial⟩
  have x := undN_typed as (weak_rmaps (.pred as n) rnil) tp
  have y : RTyped G (pushN as (rpush (.pred as n) rnil)) (.atom (sp (lenA as) (bound (lenA as)))) := ⟨_, sp_has as (.idx (pushN_at as _ 0))⟩
  have tc : RTyped G rnil (compN as n p) := ⟨wn, allN_typed wn.1 ⟨⟨x, y⟩, y, x⟩⟩
  exact (tru_names (M := MS K M nm) (fun y a e => (σs y a e).symm) (qtyped_wf.mpr tc)).mpr ((tru_idx (M := MS K M nm) (B := rnil) (fun i a h => by cases h) tc).mp main)

/-! ## 6. The theorem -/

theorem oldOf_app {o v : Ob M.D} {x w : M.D} (h : oldOf nm o = some x) (k : oldOf nm v = some w) : oldOf nm (apO K M.app nm o v) = some (M.app x w) := by
  have e : apO K M.app nm o v = joinO M.app (oldOf nm o) (oldOf nm v) := by
    cases o with
    | st => cases h
    | dead => cases h
    | old => rfl
    | nam => rfl
  rw [e, h, k]; rfl
/-- A formula with predicative apparent variables says of the objects what it says
    in M, its names having their old values. -/
theorem old_tru {σ : Nat → M.D} {σ' : Nat → Ob M.D} {N : Nat} (hσ : ∀ y a, G y = some a → y < N → oldOf nm (σ' y) = some (σ y)) {p : RF} : ∀ {B : RCtx} {ρ : Nat → M.D} {ρ' : Nat → Ob M.D},
    (∀ i a, B i = some a → oldOf nm (ρ' i) = some (ρ i)) → QTyped Predicative G B p → top p ≤ N → ((MS K M nm).tru σ' p ρ' ↔ M.tru σ p ρ) := by
  have tm : ∀ {t : T} {B : RCtx} {a : RTy} {ρ : Nat → M.D} {ρ' : Nat → Ob M.D}, (∀ i a, B i = some a → oldOf nm (ρ' i) = some (ρ i)) → RHas G B t a → topT t ≤ N →
      oldOf nm ((MS K M nm).val σ' ρ' t) = some (M.val σ ρ t) := by
    intro t B a ρ ρ' h k
    induction k with
    | var e => exact fun l => hσ _ _ e l
    | idx e => exact fun _ => h _ _ e
    | ap _ _ ih jh => exact fun l => oldOf_app (ih (Nat.le_trans (Nat.le_max_left _ _) l)) (jh (Nat.le_trans (Nat.le_max_right _ _) l))
  induction p with
  | atom t =>
    rintro B ρ ρ' h ⟨n, k⟩ l
    have := tm h k l
    show tO M nm ((MS K M nm).val σ' ρ' t) ↔ M.tr _
    revert this
    generalize (MS K M nm).val σ' ρ' t = o
    intro this
    cases o with
    | old x => rw [← Option.some.inj this]; exact .rfl
    | nam y => rw [← Option.some.inj this]; exact .rfl
    | st => cases this
    | dead => cases this
  | neg _ ih => exact fun h k l => not_congr (ih h k l)
  | disj _ _ ih jh => exact fun h k l => or_congr (ih h k.1 (Nat.le_trans (Nat.le_max_left _ _) l)) (jh h k.2 (Nat.le_trans (Nat.le_max_right _ _) l))
  | bind q a p ih =>
    intro B ρ ρ' h k l
    have st : ∀ d, (MS K M nm).tru σ' p (scons (.old d) ρ') ↔ M.tru σ p (scons d ρ) := fun d => ih (fun i b e => by cases i with | zero => rfl | succ i => exact h i b e) k.2 l
    cases q with
    | exist => exact ⟨fun ⟨v, s, t⟩ => by obtain ⟨d, sd, e⟩ := (so_pred k.1 v).mp s; subst e; exact ⟨d, sd, (st d).mp t⟩, fun ⟨d, sd, t⟩ => ⟨.old d, (so_pred k.1 _).mpr ⟨d, sd, rfl⟩, (st d).mpr t⟩⟩
    | univ => exact ⟨fun t d sd => (st d).mp (t _ ((so_pred k.1 _).mpr ⟨d, sd, rfl⟩)), fun t v s => by obtain ⟨d, sd, e⟩ := (so_pred k.1 v).mp s; subst e; exact (st d).mpr (t d sd)⟩

theorem vcomp_closed (hG : WFC G) (m : Rd) : Closed Predicative G (VComp m G) := by
  constructor
  · rintro u ⟨a, t, _⟩
    have q := qtyped_predicative.mp t
    exact ered_typed a q.1 q.2
  · rintro u ⟨a, t, k⟩ r hr
    rw [ren_compN]
    have w := wfc_pushN (predicativeA_wf _ a) wfc_nil
    have j := order_preserved hG w w (renA_maps hr _) (qtyped_predicative.mp t).1
    exact .ax (.mk a (qtyped_apply (renA_maps hr _) t) (Rd.ok_mono k (Nat.le_of_eq j.2) matrix_apply))
theorem vcomp_wcomp {m : Rd} {u : RF} (h : VComp m G u) : WComp m G u := by
  cases h with | mk a t k => exact .mk ⟨predicativeA_wf _ a, Nat.lt_succ_self _⟩ (qtyped_predicative.mp t).1 k

open Classical in
/-- **CC-095. Apparent variables of all types add nothing.** Let comprehension be
    assumed for functions of all types and orders, with apparent variables of all
    types: at matrices (m = strict), at expressions of no higher order than the
    function (order), or at all expressions (free: reducibility at every number of
    arguments). What follows for formulas with predicative apparent variables follows
    from the same comprehension for predicative functions, with predicative apparent
    variables only. -/
theorem all_types_conservative (hG : WFC G) (rich : Rich G) (m : Rd) {u : RF} (o : Ok G u) (b : PBound u) : RTrace G (WComp m G) u ↔ HTrace G (VComp m G) u := by
  constructor
  · intro d
    have qu := qtyped_predicative.mpr ⟨o, b⟩
    refine qtrace_predicative.mp (complete (fun a h => rich a (predicative_wf a h)) (vcomp_closed hG m) qu fun M hM σ mσ ρ => ?_)
    have dflt : ∀ a, WF a → ∃ d, M.S a d := fun a w => by obtain ⟨y, _, hy⟩ := rich a w 0; exact ⟨_, mσ y a hy⟩
    obtain ⟨d₀, s₀⟩ := dflt .ind trivial
    let N := top u
    let K : RTy → List Nat := fun a => (List.range N).filter fun y => decide (G y = some a)
    have hK : ∀ a, ∀ y ∈ K a, G y = some a := fun a y h => of_decide_eq_true (List.mem_filter.mp h).2
    let nm : Nat → M.D := fun y => if G y = none then d₀ else σ y
    have nms : ∀ y a, G y = some a → nm y = σ y := fun y a e => ite_eq_right fun k => by rw [e] at k; cases k
    have hn : ∀ y, M.S ((G y).getD .ind) (nm y) := fun y => by
      cases e : G y with
      | none => rw [show nm y = d₀ from ite_eq_left e]; exact s₀
      | some a => rw [nms y a e]; exact mσ y a e
    have pick : ∀ y, ∃ v : Ob M.D, (∀ a, G y = some a → (MS K M nm).S a v) ∧ ∀ a, G y = some a → y < N → oldOf nm v = some (σ y) := fun y => by
      cases e : G y with
      | none => exact ⟨.dead, (fun _ h => nomatch h), fun _ h => nomatch h⟩
      | some a =>
        by_cases g : Predicative a
        · exact ⟨.old (σ y), fun b k => by cases k; exact (so_pred g _).mpr ⟨_, mσ y a e, rfl⟩, fun _ _ _ => rfl⟩
        · by_cases l : y < N
          · exact ⟨.nam y, fun b k => by cases k; exact (so_other g _).mpr (.inl ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr l, decide_eq_true e⟩, rfl⟩), fun _ _ _ => congrArg some (nms y a e)⟩
          · obtain ⟨c, hc⟩ := all2_inhabited (M := M) (l := cT K a) fun b m => dflt b (predicative_wf b (cT_lo (K := K) a (hG y a e) g b m).1)
            obtain ⟨as, n, ea⟩ : ∃ as n, a = .pred as n := by cases a with | ind => exact (g trivial).elim | pred as n => exact ⟨as, n, rfl⟩
            exact ⟨.st as n [] c, fun b k => by cases k; exact (so_other g _).mpr (.inr ⟨as, n, c, ea, rfl, hc⟩), fun _ _ k => (l k).elim⟩
    obtain ⟨σ', hσ⟩ := Classical.axiomOfChoice pick
    have key := s_sound (M := MS K M nm) (objects_comp hG rich hK hn dflt hM) ((qtrace_wf hG).mpr d) σ' (fun y a e => (hσ y).1 a e) fun i => .old (ρ i)
    exact (old_tru (fun y a e l => (hσ y).2 a e l) (B := rnil) (fun _ _ h => nomatch h) qu (Nat.le_refl _)).mp key
  · exact fun d => d.toR fun _ h => .ax (vcomp_wcomp h)

end M3

#print axioms M3.altE_matrix
#print axioms M3.fa_matrix
#print axioms M3.tl_matrix
#print axioms M3.has_apL
#print axioms M3.ot_ren
#print axioms M3.ot_lift
#print axioms M3.vs_typed
#print axioms M3.ot_code
#print axioms M3.ot_app
#print axioms M3.fa_typed
#print axioms M3.sy_typed
#print axioms M3.manyQ_typed
#print axioms M3.wfc_lo
#print axioms M3.tl_typed
#print axioms M3.so_pred
#print axioms M3.so_other
#print axioms M3.pushL_add
#print axioms M3.vs_val
#print axioms M3.tru_exMany
#print axioms M3.tru_allMany
#print axioms M3.fa_tru
#print axioms M3.sy_val
#print axioms M3.lift_val
#print axioms M3.tl_tru
#print axioms M3.Rd.ok_mono
#print axioms M3.pushL_append
#print axioms M3.apL_snoc
#print axioms M3.agS_list
#print axioms M3.tru_idx
#print axioms M3.all2_inhabited
#print axioms M3.build
#print axioms M3.agS_old
#print axioms M3.itemAt_ok
#print axioms M3.nsOf_ok
#print axioms M3.objects_comp
#print axioms M3.oldOf_app
#print axioms M3.old_tru
#print axioms M3.vcomp_closed
#print axioms M3.vcomp_wcomp
#print axioms M3.all_types_conservative
