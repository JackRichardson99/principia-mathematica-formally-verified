import Research.M3.Historical
/-
CC-069, CC-073, CC-074 · Do the two readings of "predicative" agree when
reducibility is assumed at one and two arguments only?
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

A *frame* gives points, coordinates (functions from points to individuals, among
them the constants) and a class of small sets of points, closed under ∼ and ∨. A
relation of individuals is *smooth* if every substitution of coordinates into it
gives a small set. Smooth relations are closed under everything a matrix can do
and in general not under (∃y).

* `Lines`  points: numbers; small: eventually constant.
* `Marks`  points: pairs; small: fixed by finitely many properties of each member.
* `Pairs`  points: triples; small: fixed by finitely many binary relations.

Results (none uses reducibility at all arities as a hypothesis of agreement).
`letters_separate`      function letters: strict < order, already at one argument,
                        even with reducibility at every arity.
`expressions_separate`  expressions at one and two arguments: the readings agree up
                        to two arguments (`order_up_to_two`) and separate at three.
`general_separate`      the same in M3, all apparent variables allowed.
`E_D_not_ternary`       ∗12·1 and ∗12·11 for expressions do not give reducibility
                        at three arguments.
`E_B_not_binary`        ∗12·1 for expressions does not give ∗12·11.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Frames -/

structure Frame (U : Type) where
  P : Type
  Co : (P → U) → Prop
  Sm : (P → Prop) → Prop
  const : ∀ c, Co fun _ => c
  neg : ∀ A, Sm A → Sm fun s => ¬ A s
  disj : ∀ A B, Sm A → Sm B → Sm fun s => A s ∨ B s
  triv : Sm fun _ => False

variable {U : Type} (Φ : Frame U)

theorem Frame.iff {A B : Φ.P → Prop} (h : Φ.Sm A) (e : ∀ s, A s ↔ B s) : Φ.Sm B := funext (fun s => propext (e s)) ▸ h
theorem Frame.conj {A B : Φ.P → Prop} (h : Φ.Sm A) (k : Φ.Sm B) : Φ.Sm fun s => A s ∧ B s :=
  Φ.iff (Φ.neg _ (Φ.disj _ _ (Φ.neg _ h) (Φ.neg _ k))) fun s => by
    by_cases a : A s <;> by_cases b : B s <;> simp [a, b]
theorem Frame.all (p : Prop) : Φ.Sm fun _ => p := by
  by_cases h : p
  · exact Φ.iff (Φ.neg _ Φ.triv) fun _ => ⟨fun _ => h, fun _ => id⟩
  · exact Φ.iff Φ.triv fun _ => ⟨False.elim, h⟩

/-- Smooth families of relations of individuals. An argument that is a function
    lifts the condition. -/
def smooth : (as : Args) → (Φ.P → Dom U (eraseA as)) → Prop
  | .nil, v => Φ.Sm v
  | .cons .ind r, v => ∀ e, Φ.Co e → smooth r fun s => (v s : U → Dom U (eraseA r)) (e s)
  | .cons (.pred _ _) _, _ => True
/-- Functions whose arguments and order satisfy `lv` are smooth; the others arbitrary. -/
def FM (lv : Args → Nat → Prop) : RPart U
  | .ind, _ => True
  | .pred as n, v => lv as n → smooth Φ as fun _ => v

theorem smooth_free : ∀ {as : Args}, ¬ AllInd as → ∀ v, smooth Φ as v
  | .nil, h, _ => absurd trivial h
  | .cons .ind r, h, _ => fun _ _ => smooth_free (as := r) h _
  | .cons (.pred _ _) _, _, _ => trivial
theorem smooth_default (d : U) : ∀ as, smooth Φ as fun _ => dom_default d (eraseA as)
  | .nil => Φ.all _
  | .cons .ind r => fun _ _ => smooth_default d r
  | .cons (.pred _ _) _ => trivial
theorem fm_default (lv : Args → Nat → Prop) (d : U) (a : RTy) : FM Φ lv a (dom_default d (erase a)) := by
  cases a with | ind => trivial | pred as n => exact fun _ => smooth_default Φ d as

/-! ## 2. Matrices preserve smoothness -/

variable {Φ} {lv : Args → Nat → Prop}

/-- Loose variables are individuals and move along coordinates. -/
def Along (Φ : Frame U) (B : RCtx) (ρ : Φ.P → Nat → TV U) : Prop := ∀ j a, B j = some a → a = .ind ∧ ∃ e, Φ.Co e ∧ ∀ s, ρ s j = some ⟨.ind, e s⟩
theorem along_term (hl : ∀ as, ∀ n ≤ 1, lv as n) {σ : Nat → TV U} (hG : WFC G) (m : RMod (FM Φ lv) G σ) {B : RCtx} {ρ : Φ.P → Nat → TV U} (r : Along Φ B ρ) {t : T} {a : RTy} (h : RHas G B t a)
    (o : ordT G B t ≤ 1) : (a = .ind ∧ ∃ e, Φ.Co e ∧ ∀ s, tev σ t (ρ s) = some ⟨.ind, e s⟩) ∨
    ∃ as n v, a = .pred as n ∧ AllInd as ∧ (∀ s, tev σ t (ρ s) = some ⟨eraseA as, v s⟩) ∧ smooth Φ as v := by
  induction h with
  | @var y a e =>
    obtain ⟨v, s, hv⟩ := m y a e
    cases a with
    | ind => exact .inl ⟨rfl, _, Φ.const v, fun _ => hv⟩
    | pred as n =>
      have o : n ≤ 1 := by have : look G y ≤ 1 := o; rwa [look, e] at this
      have w := hG y _ e
      exact .inr ⟨as, n, fun _ => v, rfl, all_ind w.1 (Nat.lt_of_lt_of_le w.2 o), fun _ => hv, s (hl as n o)⟩
  | @idx j a e => exact .inl (r j a e)
  | @ap f u a q l hf hu ih jh =>
    rcases ih (Nat.le_trans (Nat.le_max_left _ _) o) with ⟨q, _⟩ | ⟨as, n, v, q', i, h1, h2⟩
    · cases q
    cases q'
    cases a with
    | pred _ _ => exact i.elim
    | ind =>
      rcases jh (Nat.le_trans (Nat.le_max_right _ _) o) with ⟨_, e, c, k⟩ | ⟨_, _, _, q, _⟩
      · refine .inr ⟨q, l, fun s => (v s : U → Dom U (eraseA q)) (e s), rfl, i, fun s => ?_, h2 e c⟩
        show tapp (tev σ f (ρ s)) (tev σ u (ρ s)) = _
        rw [h1, k]; exact tapp_same (a := .ind) (b := eraseA q) (v s) (e s)
      · cases q
theorem along_form (hl : ∀ as, ∀ n ≤ 1, lv as n) {σ : Nat → TV U} (hG : WFC G) (m : RMod (FM Φ lv) G σ) {B : RCtx} {ρ : Φ.P → Nat → TV U} (r : Along Φ B ρ) {p : RF} (mp : Matrix p) (h : RTyped G B p)
    (o : ordF G B p ≤ 1) : Φ.Sm fun s => sat (FM Φ lv) σ p (ρ s) := by
  induction p with
  | atom t =>
    obtain ⟨l, h⟩ := h
    rcases along_term hl hG m r h o with ⟨q, _⟩ | ⟨as, n, v, q, _, h1, h2⟩
    · cases q
    cases q
    exact Φ.iff h2 fun s => by show _ ↔ taccepts (tev σ t (ρ s)); rw [h1]; exact .rfl
  | neg _ ih => exact Φ.neg _ (ih mp h o)
  | disj _ _ ih jh => exact Φ.disj _ _ (ih mp.1 h.1 (Nat.le_trans (Nat.le_max_left _ _) o)) (jh mp.2 h.2 (Nat.le_trans (Nat.le_max_right _ _) o))
  | bind => exact mp.elim
theorem along_cur {A : (Nat → TV U) → Prop} : ∀ (as : Args) {B : RCtx} {ρ : Φ.P → Nat → TV U},
    (∀ {ρ}, Along Φ (pushN as B) ρ → Φ.Sm fun s => A (ρ s)) → Along Φ B ρ → smooth Φ as fun s => cur as A (ρ s)
  | .nil, _, _, h, r => h r
  | .cons .ind q, B, ρ, h, r => fun e c => along_cur q (B := rpush .ind B) (ρ := fun s => tcons (some ⟨.ind, e s⟩) (ρ s)) h fun j a k => by
      cases j with
      | zero => cases k; exact ⟨rfl, e, c, fun _ => rfl⟩
      | succ j => exact r j a k
  | .cons (.pred _ _) _, _, _, _, _ => trivial

/-- A matrix of the least order over its arguments has a value in the model,
    whatever orders `lv` binds. -/
theorem fm_matrix (hl : ∀ as, ∀ n ≤ 1, lv as n) (hG : WFC G) {as : Args} {p : RF} (h : AdmissibleN G as (maxOrder as + 1) p) (mp : Matrix p) : Holds (FM Φ lv) G (compN as (maxOrder as + 1) p) := by
  intro σ m ρ
  refine (compN_sat σ ρ).mpr ⟨_, fun _ => ?_, agr_cur _ _ _⟩
  by_cases i : AllInd as
  · refine along_cur as (B := rnil) (ρ := fun _ => ρ) (fun r => along_form hl hG m r mp h.ty ?_) (fun _ _ e => by cases e)
    exact Nat.le_trans h.ord (by rw [(allInd_predicative i).2]; exact Nat.le_refl _)
  · exact smooth_free Φ i _
theorem fm_strict (hl : ∀ as, ∀ n ≤ 1, lv as n) (hG : WFC G) : ∀ u, HMat G u → Holds (FM Φ lv) G u := by
  rintro u ⟨h, _, mp⟩; exact fm_matrix hl hG h mp
theorem fm_mat (hG : WFC G) : ∀ u, MatComp G u → Holds (FM Φ fun _ n => n ≤ 1) G u := by
  rintro u (⟨h, mp⟩ | ⟨h, l⟩)
  · exact fm_matrix (fun _ _ => id) hG h mp
  · intro σ m ρ; exact (compN_sat σ ρ).mpr ⟨_, fun o => absurd o (by omega), agr_cur _ _ _⟩
/-- If all relations of k individuals are smooth, reducibility at k arguments
    holds, for any expression. -/
theorem fm_sred {k : Nat} (h : ∀ as, lenA as = k → ∀ v, smooth Φ as fun _ => v) : ∀ u, SRed G k u → Holds (FM Φ lv) G u := by
  rintro u ⟨l, _, _⟩ σ m ρ
  exact (compN_sat σ ρ).mpr ⟨_, fun _ => h _ l _, agr_cur _ _ _⟩
/-- If every order is bound alike, a function letter is its own reduct. -/
theorem fm_letters : ∀ u, RedN G u → Holds (FM Φ fun _ _ => True) G u := by
  rintro u ⟨hy⟩ σ m ρ
  obtain ⟨φ, s, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, fun _ => s trivial, coF_refl _ _⟩

theorem fm_assign {d : U} {S : RPart U} (hd : ∀ a, S a (dom_default d (erase a))) {y : Nat} {a : RTy} (hy : G y = some a) {v : Dom U (erase a)} (hv : S a v) :
    ∃ σ : Nat → TV U, RMod S G σ ∧ σ y = some ⟨erase a, v⟩ := by
  have base : RMod S G fun i => match G i with | some a => some ⟨erase a, dom_default d _⟩ | none => none :=
    fun i b e => ⟨dom_default d _, hd b, by simp [e]⟩
  exact ⟨_, rmod_update hv base hy, by simp [tupdate]⟩

/-! ## 3. Lines: function letters -/

/-- Eventually constant sets of numbers; coordinates the constants and x. -/
def Lines : Frame Nat where
  P := Nat
  Co e := (∃ c, e = fun _ => c) ∨ e = id
  Sm A := ∃ N, ∀ x ≥ N, ∀ y ≥ N, (A x ↔ A y)
  const c := .inl ⟨c, rfl⟩
  neg _ h := h.imp fun _ h x hx y hy => not_congr (h x hx y hy)
  disj _ _ := fun ⟨N, h⟩ ⟨M, k⟩ => ⟨max N M, fun x hx y hy => or_congr (h x (by omega) y (by omega)) (k x (by omega) y (by omega))⟩
  triv := ⟨0, fun _ _ _ _ => .rfl⟩

theorem lines_double (e e' : Nat → Nat) (he : Lines.Co e) (he' : Lines.Co e') : ∃ N : Nat, ∀ x : Nat, x ≥ N → ∀ y : Nat, y ≥ N → (e x = 2 * e' x ↔ e y = 2 * e' y) := by
  rcases he with ⟨c, rfl⟩ | rfl <;> rcases he' with ⟨c', rfl⟩ | rfl
  · exact ⟨0, fun _ _ _ _ => .rfl⟩
  · exact ⟨c+1, fun x hx y hy => show c = 2*x ↔ c = 2*y by omega⟩
  · exact ⟨2*c'+1, fun x hx y hy => show x = 2*c' ↔ y = 2*c' by omega⟩
  · exact ⟨1, fun x hx y hy => show x = 2*x ↔ y = 2*y by omega⟩

/-- **CC-069 for function letters.** The class (∃y).R!(x̂, y) has a predicative
    witness in the order reading. It has none by strict comprehension, even if
    ∗12·1 is assumed for the function letters of every arity and order. -/
theorem letters_separate {z : Nat} (hG : WFC G) (hz : G z = some (two .ind .ind 1)) :
    HComp G (compN (inds 1) 1 (domR z)) ∧ ¬ RTrace G (Or' (HMat G) (RedN G)) (compN (inds 1) 1 (domR z)) := by
  refine ⟨.mk (as := inds 1) (order_not_matrix hz).2 ⟨trivial, trivial⟩ ⟨trivial, trivial⟩, fun d => ?_⟩
  let R : Nat → Nat → Prop := fun x y => x = 2*y
  have hR : FM Lines (fun _ _ => True) (two .ind .ind 1) R := fun _ e he e' he' => lines_double e e' he he'
  obtain ⟨σ, m, e⟩ := fm_assign (d := 0) (S := FM Lines fun _ _ => True) (fm_default Lines _ 0) hz hR
  obtain ⟨f, hf, c⟩ := (compN_sat (as := inds 1) σ _).mp (r_sound (S := FM Lines fun _ _ => True) (fun u h => h.elim (fm_strict (fun _ _ _ => trivial) hG u) (fm_letters u)) d σ m fun _ => none)
  have key : ∀ x : Nat, ((∃ y, x = 2*y) ↔ (f : Nat → Prop) x) := fun x => by
    refine Iff.trans ?_ (c x trivial)
    refine exists_congr fun y => ?_
    show x = 2*y ↔ True ∧ taccepts (tapp (tapp (σ z) (some ⟨.ind, x⟩)) (some ⟨.ind, y⟩))
    rw [e, show tapp (some ⟨erase (two .ind .ind 1), R⟩) (some ⟨.ind, x⟩) = some ⟨.arr .ind .prop, R x⟩ from tapp_same (a := .ind) (b := .arr .ind .prop) R x,
      show tapp (some ⟨.arr .ind .prop, R x⟩) (some ⟨.ind, y⟩) = some ⟨.prop, R x y⟩ from tapp_same (a := .ind) (b := .prop) (R x) y]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  obtain ⟨N, h⟩ : ∃ N : Nat, ∀ x : Nat, x ≥ N → ∀ y : Nat, y ≥ N → ((f : Nat → Prop) x ↔ (f : Nat → Prop) y) := hf trivial id (.inr rfl)
  have h := h (2*N) (by omega) (2*N+1) (by omega)
  obtain ⟨y, hy⟩ := (key (2*N+1)).mpr (h.mp ((key (2*N)).mp ⟨N, rfl⟩))
  omega

/-! ## 4. Finitely many tests -/

/-- Some two numbers pass the same tests. -/
theorem same_tests : ∀ (L : List (Nat → Prop)), ∃ i j, i ≠ j ∧ ∀ A ∈ L, (A i ↔ A j) := by
  have big : ∀ (L : List (Nat → Prop)) (I : Nat → Prop), (∀ N, ∃ x ≥ N, I x) → ∃ J : Nat → Prop, (∀ N, ∃ x ≥ N, J x) ∧ (∀ x, J x → I x) ∧ ∀ A ∈ L, ∀ x y, J x → J y → (A x ↔ A y) := by
    intro L; induction L with
    | nil => exact fun I h => ⟨I, h, fun _ => id, fun _ h => by cases h⟩
    | cons A L ih =>
      intro I h
      by_cases k : ∀ N, ∃ x ≥ N, I x ∧ A x
      · obtain ⟨J, a, b, c⟩ := ih _ k
        refine ⟨J, a, fun x j => (b x j).1, fun B hB x y hx hy => ?_⟩
        cases hB with
        | head => exact ⟨fun _ => (b y hy).2, fun _ => (b x hx).2⟩
        | tail _ hB => exact c B hB x y hx hy
      · obtain ⟨N, k⟩ := Classical.not_forall.mp k
        have k : ∀ x ≥ N, I x → ¬ A x := fun x hx i a => k ⟨x, hx, i, a⟩
        obtain ⟨J, a, b, c⟩ := ih (fun x => I x ∧ ¬ A x) fun n => by
          obtain ⟨x, hx, i⟩ := h (max n N); exact ⟨x, by omega, i, k x (by omega) i⟩
        refine ⟨J, a, fun x j => (b x j).1, fun B hB x y hx hy => ?_⟩
        cases hB with
        | head => exact ⟨fun h => absurd h (b x hx).2, fun h => absurd h (b y hy).2⟩
        | tail _ hB => exact c B hB x y hx hy
  intro L
  obtain ⟨J, a, _, c⟩ := big L (fun _ => True) fun N => ⟨N, Nat.le_refl _, trivial⟩
  obtain ⟨i, _, hi⟩ := a 0
  obtain ⟨j, l, hj⟩ := a (i+1)
  exact ⟨i, j, by omega, fun A h => c A h i j hi hj⟩

/-- A frame on k-tuples from finitely many relations of m members: an abstract
    form of `Marks` and `Pairs`. Tests are relations of two members; on one
    member a test ignores its second place. -/
def Tuples (U : Type) (k : Type) (T2 : (U → U → Prop) → Prop) : Frame U where
  P := k → U
  Co e := (∃ c, e = fun _ => c) ∨ ∃ i, e = fun s => s i
  Sm A := ∃ L : List (U → U → Prop), (∀ B ∈ L, T2 B) ∧ ∀ s t : k → U, (∀ B ∈ L, ∀ i j, (B (s i) (s j) ↔ B (t i) (t j))) → (A s ↔ A t)
  const c := .inl ⟨c, rfl⟩
  neg _ := fun ⟨L, a, h⟩ => ⟨L, a, fun s t k => not_congr (h s t k)⟩
  disj _ _ := fun ⟨L, a, h⟩ ⟨L', a', h'⟩ => ⟨L ++ L', fun B m => (List.mem_append.mp m).elim (a B) (a' B), fun s t k =>
    or_congr (h s t fun B m => k B (List.mem_append_left _ m)) (h' s t fun B m => k B (List.mem_append_right _ m))⟩
  triv := ⟨[], (fun _ h => by cases h), fun _ _ _ => Iff.rfl⟩

/-- Two coordinates under a test. -/
theorem tuples_test {U k : Type} {T2 : (U → U → Prop) → Prop} (B : U → U → Prop) (h : T2 B) (h1 : ∀ c, T2 fun a _ => B c a) (h2 : ∀ c, T2 fun a _ => B a c) {e e' : (k → U) → U}
    (he : (Tuples U k T2).Co e) (he' : (Tuples U k T2).Co e') : (Tuples U k T2).Sm fun s => B (e s) (e' s) := by
  rcases he with ⟨c, rfl⟩ | ⟨i, rfl⟩ <;> rcases he' with ⟨c', rfl⟩ | ⟨j, rfl⟩
  · exact Frame.all _ _
  · exact ⟨[fun a _ => B c a], (fun B m => by cases m with | head => exact h1 c | tail _ m => cases m), fun s t k => k _ (.head _) j j⟩
  · exact ⟨[fun a _ => B a c'], (fun B m => by cases m with | head => exact h2 c' | tail _ m => cases m), fun s t k => k _ (.head _) i i⟩
  · exact ⟨[B], (fun B m => by cases m with | head => exact h | tail _ m => cases m), fun s t k => k _ (.head _) i j⟩

/-! ## 5. Marks: ∗12·1 for expressions does not give ∗12·11 -/

/-- Pairs of numbers; the tests are properties of one member. -/
def Marks : Frame Nat := Tuples Nat Bool fun B => ∀ a b b', B a b = B a b'
theorem marks_unary : ∀ as, lenA as = 1 → ∀ v, smooth Marks as fun _ => v
  | .cons .ind .nil, _, v => fun e he => by
    exact tuples_test (e := e) (e' := e) (fun a _ => (v : Nat → Prop) a) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) he he
  | .cons (.pred _ _) _, _, _ => trivial
/-- Identity is not smooth. -/
theorem marks_ident : ¬ Marks.Sm fun s => s true = s false := by
  rintro ⟨L, u, h⟩
  obtain ⟨i, j, ne, k⟩ := same_tests (L.map fun B n => B n n)
  have := h (fun _ => i) (fun b => if b then i else j) fun B m p q => by
    have t := k _ (List.mem_map_of_mem m)
    have e := fun a b => u B m a b a
    cases p <;> cases q <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> first | exact .rfl | exact t | skip
    · rw [e j i]; exact t
    · rw [e i j]
  exact ne (this.mp rfl)

/-- **∗12·1 for expressions does not give ∗12·11**, with strict comprehension; the
    logic may be the unrestricted one. -/
theorem E_B_not_binary {y n : Nat} (hG : WFC G) (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) : ¬ RTrace G (Or' (MatComp G) (SRed G 1)) (redN (inds 2) y) := fun d => by
  obtain ⟨σ, m, e⟩ := fm_assign (d := 0) (S := FM Marks fun _ n => n ≤ 1) (fm_default Marks _ 0) hy (v := fun a b : Nat => a = b) fun h => by omega
  obtain ⟨f, hf, c⟩ := (redN_sat (as := inds 2) e _).mp (r_sound (S := FM Marks fun _ n => n ≤ 1) (fun u h => h.elim (fm_mat hG u) (fm_sred marks_unary u)) d σ m fun _ => none)
  refine marks_ident (Marks.iff (hf (Nat.le_refl _) (fun s => s true) (.inr ⟨_, rfl⟩) (fun s => s false) (.inr ⟨_, rfl⟩)) fun s => ?_)
  exact (c (s true) trivial (s false) trivial).symm

end M3

#print axioms M3.Frame.iff
#print axioms M3.Frame.conj
#print axioms M3.Frame.all
#print axioms M3.smooth_free
#print axioms M3.smooth_default
#print axioms M3.fm_default
#print axioms M3.along_term
#print axioms M3.along_form
#print axioms M3.along_cur
#print axioms M3.fm_matrix
#print axioms M3.fm_strict
#print axioms M3.fm_mat
#print axioms M3.fm_sred
#print axioms M3.fm_letters
#print axioms M3.fm_assign
#print axioms M3.lines_double
#print axioms M3.letters_separate
#print axioms M3.same_tests
#print axioms M3.tuples_test
#print axioms M3.marks_unary
#print axioms M3.marks_ident
#print axioms M3.E_B_not_binary
