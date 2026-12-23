import Research.M2.Star10Elementary

/-
CC-018 · Quantifier prefixes of any length. Experimental, AI-drafted, pending
review by Codex. No primitive is added; every positive result is a derivation.

`pre qs u`   : the matrix u under the quantifiers qs, outermost first. In u the
               innermost variable has index 0 and the outermost index n-1.
`topA n z`   : substitute the name z for the outermost of n+1 variables,
               beneath the n inner binders.
`allA n ys`  : substitute the names ys simultaneously for n variables. Nothing
               requires the names to be distinct.
`BN G n u`   : u is a typed admissible matrix of n individual variables, each
               of which occurs.

Main results: elimination, introduction, monotonicity and congruence below any
prefix (`exsE`, `exsI`, `monoPre`, `congPre`), and `con_pi2`: ∗1·2 is derivable
in `XTrace` at every formula ∀…∀∃…∃ over a quantifier-free matrix.
-/
namespace M2.SectionB.Multi
open T F Q Scope921 XScope GenX GenC GenP SupS G911X Obs S911 Star10 Quant S10 S10E
open M2.TwoBinder
open Principia.NoTaut.Package

variable {G : Ctx} {D : F → Prop}

/-! ## Actions -/

def pre : List Q → F → F
  | [], u => u
  | q :: qs, u => .bind q .ind (pre qs u)

def topA (n z : Nat) : Action :=
  ⟨free, fun i => if i < n then bound i else if i = n then free z else bound (i-1)⟩
def allA (n : Nat) (ys : Nat → Nat) : Action :=
  ⟨free, fun i => if i < n then free (ys i) else bound (i-n)⟩
def upd (ys : Nat → Nat) (n z : Nat) : Nat → Nat := fun i => if i = n then z else ys i

theorem act_ext {s t : Action} (h : ∀ y, s.name y = t.name y) (k : ∀ i, s.idx i = t.idx i) : s = t := by
  cases s; cases t; congr
  · exact funext h
  · exact funext k

theorem open_top (z : Nat) : openA (free z) = topA 0 z :=
  act_ext (fun _ => rfl) fun i => by cases i <;> simp [openA, topA]

theorem under_top (n z : Nat) : under (topA n z) = topA (n+1) z :=
  act_ext (fun _ => rfl) fun i => by
    cases i with
    | zero => simp [under, topA]
    | succ j =>
      simp only [under, topA]
      by_cases a : j < n
      · simp [a, liftT, ren]
      · by_cases b : j = n
        · subst b; simp [liftT, ren]
        · have : ¬ j + 1 < n + 1 := by omega
          have e : j - 1 + 1 = j := by omega
          simp [a, b, liftT, ren, e]

/-- Opening the outermost quantifier passes beneath the whole prefix. -/
theorem top_pre (qs : List Q) : ∀ (n z : Nat) (u : F),
    applyF (topA n z) (pre qs u) = pre qs (applyF (topA (n + qs.length) z) u) := by
  induction qs with
  | nil => intro n z u; rfl
  | cons q qs ih =>
    intro n z u
    show F.bind q .ind (applyF (under (topA n z)) (pre qs u)) = _
    rw [under_top, ih]
    have : n + 1 + qs.length = n + (q :: qs).length := by simp; omega
    rw [this]; rfl

theorem at_pre (qs : List Q) (z : Nat) (u : F) :
    at' z (pre qs u) = pre qs (applyF (topA qs.length z) u) := by
  show applyF (openA (free z)) _ = _
  rw [open_top, top_pre, Nat.zero_add]

/-- Substituting first for the outermost variable and then for the others is
    the simultaneous substitution. -/
theorem all_top (n z : Nat) (ys : Nat → Nat) (u : F) :
    applyF (allA n ys) (applyF (topA n z) u) = applyF (allA (n+1) (upd ys n z)) u :=
  comp_formula ⟨fun _ => rfl, fun i => by
    by_cases a : i < n
    · have b : i ≠ n := by omega
      have c : i < n + 1 := by omega
      simp [topA, allA, upd, a, b, c, act]
    · by_cases b : i = n
      · subst b; simp [topA, allA, upd, act]
      · have c : ¬ i < n + 1 := by omega
        have d : ¬ i - 1 < n := by omega
        have e : i - 1 - n = i - (n+1) := by omega
        simp [topA, allA, a, b, c, d, act, e]⟩ u

/-- The other order: the inner variables first, then the outermost. -/
theorem open_all (n z : Nat) (ys : Nat → Nat) (u : F) :
    at' z (applyF (allA n ys) u) = applyF (allA (n+1) (upd ys n z)) u :=
  comp_formula ⟨fun _ => rfl, fun i => by
    by_cases a : i < n
    · have b : i ≠ n := by omega
      have c : i < n + 1 := by omega
      simp [openA, allA, upd, a, b, c, act]
    · by_cases b : i = n
      · subst b; simp [openA, allA, upd, act]
      · have c : ¬ i < n + 1 := by omega
        obtain ⟨k, hk⟩ : ∃ k, i - n = k + 1 := ⟨i - n - 1, by omega⟩
        have e : i - (n+1) = k := by omega
        simp [openA, allA, a, c, act, hk, e]⟩ u

theorem all_zero (ys : Nat → Nat) (u : F) : applyF (allA 0 ys) u = u := by
  have h : ∀ (u : F) (s : Action), (∀ y, s.name y = free y) → (∀ i, s.idx i = bound i) → applyF s u = u := by
    have t : ∀ (t : T) (s : Action), (∀ y, s.name y = free y) → (∀ i, s.idx i = bound i) → act s t = t := by
      intro t
      induction t with
      | free y => exact fun s h _ => h y
      | bound i => exact fun s _ h => h i
      | app f a ih jh => intro s h k; show app _ _ = _; rw [ih s h k, jh s h k]
      | all k p ih =>
        intro s h j; show T.all k _ = _
        rw [ih (under s) (fun y => by show liftT _ = _; rw [h]; rfl)
          (fun i => by cases i with | zero => rfl | succ i => show liftT _ = _; rw [j]; rfl)]
    intro u
    induction u with
    | atom w => intro s h k; exact congrArg F.atom (t w s h k)
    | neg _ ih => intro s h k; exact congrArg F.neg (ih s h k)
    | disj _ _ ih jh => intro s h k; show F.disj _ _ = _; rw [ih s h k, jh s h k]
    | bind q k _ ih =>
      intro s h j
      exact congrArg (F.bind q k) (ih (under s) (fun y => by show liftT _ = _; rw [h]; rfl)
        (fun i => by cases i with | zero => rfl | succ i => show liftT _ = _; rw [j]; rfl))
  exact h u _ (fun _ => rfl) (fun i => by simp [allA])

theorem upd_self (ys : Nat → Nat) (n : Nat) : upd ys n (ys n) = ys :=
  funext fun i => by by_cases h : i = n <;> simp [upd, h]

/-! ## Matrices of n variables -/

def Bn (n : Nat) : Ctx := fun i => if i < n then some .ind else none

theorem push_Bn (n : Nat) : push .ind (Bn n) = Bn (n+1) := funext fun i => by
  cases i <;> simp [push, Bn]
theorem Bn_zero : Bn 0 = emptyB := funext fun i => by simp [Bn, emptyB]

structure BN (G : Ctx) (n : Nat) (u : F) : Prop where
  ty : Typed G (Bn n) u
  sc : Scope n u
  good : Good u
  us : ∀ i, i < n → GenX.Uses i u

variable {n : Nat} {u v : F}

theorem BN.neg (h : BN G n u) : BN G n (.neg u) := ⟨h.ty, h.sc, good_neg h.good, h.us⟩
/-- Each variable need occur in one of the disjuncts only. -/
theorem BN.disj (h : BN G n u) (k : BN G n v) : BN G n (.disj u v) :=
  ⟨⟨h.ty, k.ty⟩, ⟨h.sc, k.sc⟩, good_disj h.good k.good, fun i hi => .inl (h.us i hi)⟩
theorem BN.bind (q : Q) (h : BN G (n+1) u) : BN G n (.bind q .ind u) where
  ty := by show Typed G (push .ind (Bn n)) u; rw [push_Bn]; exact h.ty
  sc := h.sc
  good := ⟨h.good.adm, ⟨h.us 0 (Nat.zero_lt_succ _), h.good.nonvac⟩, ⟨rfl, h.good.ind⟩⟩
  us i hi := h.us (i+1) (Nat.succ_lt_succ hi)
theorem BN.pre (qs : List Q) : ∀ {m : Nat}, BN G (m + qs.length) u → BN G m (Multi.pre qs u) := by
  induction qs with
  | nil => intro m h; exact h
  | cons q qs ih =>
    intro m h
    refine BN.bind q (ih ?_)
    have e : m + 1 + qs.length = m + (q :: qs).length := by simp; omega
    rw [e]; exact h
theorem BN.fine (h : BN G 0 u) : Fine G u := ⟨⟨Bn_zero ▸ h.ty, h.sc⟩, h.good⟩
theorem BN.body (h : BN G 1 u) : Body G u :=
  ⟨⟨by have := h.ty; rw [← push_Bn, Bn_zero] at this; exact this, h.sc⟩, h.good⟩
theorem BN.use (h : BN G (n+1) u) : GenX.Uses 0 u := h.us 0 (Nat.zero_lt_succ _)
theorem BN.finePre {qs : List Q} (h : BN G qs.length u) : Fine G (Multi.pre qs u) :=
  (BN.pre qs (m := 0) (by rwa [Nat.zero_add])).fine

theorem BN.top {z : Nat} (hz : G z = some .ind) (h : BN G (n+1) u) :
    BN G n (applyF (topA n z) u) where
  ty := apply_ty (s := topA n z) (B := Bn (n+1)) ⟨fun _ _ e => .var e, fun i c e => by
    simp only [Bn] at e
    by_cases a : i < n
    · have a' : i < n + 1 := by omega
      simp only [a', ite_true] at e
      simp only [topA, a, ite_true]; exact .idx (by simp [Bn, a, e])
    · by_cases b : i = n
      · subst b; simp at e; subst e; simp [topA]; exact .var hz
      · have : ¬ i < n + 1 := by omega
        simp [this] at e⟩ h.ty
  sc := apply_scope (s := topA n z) ⟨fun _ => trivial, fun i e => by
    by_cases a : i < n
    · simp [topA, a, Scoped]
    · have b : i = n := by omega
      simp [topA, b, Scoped]⟩ h.sc
  good := ⟨adm_apply h.good.adm ⟨fun _ => trivial, fun i => by
      simp only [topA]; split <;> first | trivial | (split <;> trivial)⟩, nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩
  us i hi := uses_apply (h.us i (by omega)) (by simp [topA, hi])

theorem BN.inst (n : Nat) : ∀ {u : F} {ys : Nat → Nat}, (∀ i, G (ys i) = some .ind) → BN G n u →
    Fine G (applyF (allA n ys) u) := by
  induction n with
  | zero => intro u ys _ h; rw [all_zero]; exact h.fine
  | succ n ih =>
    intro u ys hy h
    have := ih hy (h.top (hy n))
    rwa [all_top, upd_self] at this

theorem plain_app {s : Action} (hs : PlainAct s) {u : F} (h : Plain u) : Plain (applyF s u) := by
  induction u with
  | atom t => exact plain_act h hs
  | neg _ ih => exact ih h
  | disj _ _ ih jh => exact ⟨ih h.1, jh h.2⟩
  | bind => exact h.elim
theorem plain_all (n : Nat) (ys : Nat → Nat) : PlainAct (allA n ys) :=
  ⟨fun _ => trivial, fun i => by simp only [allA]; split <;> trivial⟩
theorem plain_top (n z : Nat) : PlainAct (topA n z) :=
  ⟨fun _ => trivial, fun i => by simp only [topA]; split <;> first | trivial | (split <;> trivial)⟩

/-! ## Rules below a prefix -/

section rules
variable (K : Kit G D) (sup : Supply G)
include K sup

/-- **Monotonicity below any prefix.** The premise is needed at all names,
    whether distinct or not. -/
theorem monoPre (qs : List Q) : ∀ {u v : F}, BN G qs.length u → BN G qs.length v →
    (∀ ys : Nat → Nat, (∀ i, G (ys i) = some .ind) →
      D (applyF (allA qs.length ys) u ⇒ applyF (allA qs.length ys) v)) →
    D (pre qs u ⇒ pre qs v) := by
  obtain ⟨z0, h0, _⟩ := sup (.atom (free 0))
  induction qs with
  | nil => intro u v _ _ h; have := h (fun _ => z0) (fun _ => h0); rwa [List.length_nil, all_zero, all_zero] at this
  | cons q qs ih =>
    intro u v hu hv h
    have bu := (BN.pre qs (m := 1) (by rw [Nat.add_comm]; exact hu))
    have bv := (BN.pre qs (m := 1) (by rw [Nat.add_comm]; exact hv))
    have key : ∀ z, G z = some .ind → D (at' z (pre qs u) ⇒ at' z (pre qs v)) := fun z hz => by
      rw [at_pre, at_pre]
      refine ih (hu.top hz) (hv.top hz) fun ys hy => ?_
      rw [all_top, all_top]
      exact h _ fun i => by simp only [upd]; split <;> first | exact hz | exact hy i
    cases q with
    | univ => exact monoAll K sup bu.body bv.body bu.use bv.use key
    | exist => exact monoEx K sup bu.body bv.body bu.use bv.use key

/-- **Replacement of equivalents below any prefix** (CC-018, from CC-003). -/
theorem congPre (qs : List Q) {u v : F} (hu : BN G qs.length u) (hv : BN G qs.length v)
    (h : ∀ ys : Nat → Nat, (∀ i, G (ys i) = some .ind) →
      D (applyF (allA qs.length ys) u ⇔ applyF (allA qs.length ys) v)) :
    D (pre qs u ⇔ pre qs v) :=
  K.iff sup hu.finePre hv.finePre
    (monoPre K sup qs hu hv fun ys hy => K.fwd sup (hu.inst _ hy) (hv.inst _ hy) (h ys hy))
    (monoPre K sup qs hv hu fun ys hy => K.bwd sup (hu.inst _ hy) (hv.inst _ hy) (h ys hy))

abbrev exs (n : Nat) := pre (List.replicate n exist)
abbrev alls (n : Nat) := pre (List.replicate n univ)

omit K sup in
theorem BN.exs {u : F} (h : BN G n u) : Fine G (exs n u) := BN.finePre (by rwa [List.length_replicate])
omit K sup in
theorem BN.alls {u : F} (h : BN G n u) : Fine G (alls n u) := BN.finePre (by rwa [List.length_replicate])
omit K sup in
theorem at_exs (n z : Nat) (u : F) : at' z (exs n u) = exs n (applyF (topA n z) u) := by
  have := at_pre (List.replicate n exist) z u; rwa [List.length_replicate] at this
omit K sup in
theorem at_alls (n z : Nat) (u : F) : at' z (alls n u) = alls n (applyF (topA n z) u) := by
  have := at_pre (List.replicate n univ) z u; rwa [List.length_replicate] at this
omit K sup in
theorem BN.exs1 {u : F} (h : BN G (n+1) u) : BN G 1 (Multi.exs n u) :=
  BN.pre _ (m := 1) (by rw [List.length_replicate, Nat.add_comm]; exact h)
omit K sup in
theorem BN.alls1 {u : F} (h : BN G (n+1) u) : BN G 1 (Multi.alls n u) :=
  BN.pre _ (m := 1) (by rw [List.length_replicate, Nat.add_comm]; exact h)

/-- Introduction of n existential quantifiers at any names, distinct or not. -/
theorem exsI (n : Nat) : ∀ {u : F} {ys : Nat → Nat}, (∀ i, G (ys i) = some .ind) → BN G n u →
    D (applyF (allA n ys) u ⇒ exs n u) := by
  induction n with
  | zero => intro u ys _ h; rw [all_zero]; exact K.id' sup h.fine
  | succ n ih =>
    intro u ys hy h
    have s := ih hy (h.top (hy n))
    rw [← at_exs, all_top, upd_self] at s
    exact K.syl sup (h.inst _ hy) (h.exs1.body.at' (hy n)) h.exs s (K.exI (hy n) h.exs1.body)

/-- Elimination of n existential quantifiers. -/
theorem exsE (n : Nat) : ∀ {u c : F}, BN G n u → Fine G c →
    (∀ ys : Nat → Nat, (∀ i, G (ys i) = some .ind) → D (applyF (allA n ys) u ⇒ c)) → D (exs n u ⇒ c) := by
  obtain ⟨z0, h0, _⟩ := sup (.atom (free 0))
  induction n with
  | zero => intro u c _ _ h; have := h (fun _ => z0) (fun _ => h0); rwa [all_zero] at this
  | succ n ih =>
    intro u c hu hc h
    refine exElim K sup hu.exs1.use fun z hz => ?_
    rw [at_exs]
    refine ih (hu.top hz) hc fun ys hy => ?_
    rw [all_top]
    exact h _ fun i => by simp only [upd]; split <;> first | exact hz | exact hy i

/-- Instantiation of n universal quantifiers at any names, distinct or not. -/
theorem allsE (n : Nat) : ∀ {u : F} {ys : Nat → Nat}, (∀ i, G (ys i) = some .ind) → BN G n u →
    D (alls n u ⇒ applyF (allA n ys) u) := by
  induction n with
  | zero => intro u ys _ h; rw [all_zero]; exact K.id' sup h.fine
  | succ n ih =>
    intro u ys hy h
    have s := ih hy (h.top (hy n))
    rw [← at_alls, all_top, upd_self] at s
    exact K.syl sup h.alls (h.alls1.body.at' (hy n)) (h.inst _ hy) (K.spec sup (hy n) h.alls1.body h.alls1.use) s

/-- Generalization of n names under a hypothesis. -/
theorem allsI (n : Nat) : ∀ {u p : F}, BN G n u → Fine G p →
    (∀ ys : Nat → Nat, (∀ i, G (ys i) = some .ind) → D (p ⇒ applyF (allA n ys) u)) → D (p ⇒ alls n u) := by
  obtain ⟨z0, h0, _⟩ := sup (.atom (free 0))
  induction n with
  | zero => intro u c _ _ h; have := h (fun _ => z0) (fun _ => h0); rwa [all_zero] at this
  | succ n ih =>
    intro u c hu hc h
    refine allI K sup hu.alls1.use fun z hz => ?_
    rw [at_alls]
    refine ih (hu.top hz) hc fun ys hy => ?_
    rw [all_top]
    exact h _ fun i => by simp only [upd]; split <;> first | exact hz | exact hy i

/-- ∗1·2 passes to a disjunction. -/
theorem con_disj {p q : F} (hp : Fine G p) (hq : Fine G q) (h : D (p ∨' p ⇒ p)) (k : D (q ∨' q ⇒ q)) :
    D ((p ∨' q) ∨' (p ∨' q) ⇒ p ∨' q) := by
  have i {a : F} (h : Fine G a) := K.id' sup h
  have a1 : D ((p ∨' q) ∨' (p ∨' q) ⇒ p ∨' (q ∨' (p ∨' q))) :=
    K.pc sup hp hq (r := p ∨' q) (s := p) (by fine) hp (free_2_32 v0 v1 v2)
  have a2 : D (q ∨' (p ∨' q) ⇒ p ∨' (q ∨' q)) := K.pc sup hq hp hq hq (.assoc v0 v1 v2)
  have a3 : D (p ∨' (p ∨' (q ∨' q)) ⇒ (p ∨' p) ∨' (q ∨' q)) :=
    K.pc sup hp hp (r := q ∨' q) (s := p) (by fine) hp (free_2_31 v0 v1 v2)
  exact K.syl sup (by fine) (by fine) (by fine) a1 (K.syl sup (by fine) (by fine) (by fine)
    (K.mono_disj sup hp (by fine) hp (by fine) (i hp) a2)
    (K.syl sup (by fine) (by fine) (by fine) a3 (K.mono_disj sup (by fine) (by fine) hp hq h k)))

/-- ∗3·44 as a rule, given ∗1·2 at the conclusion. -/
theorem caseC {a b c : F} (ha : Fine G a) (hb : Fine G b) (hc : Fine G c) (n : D (a ∨' a ⇒ a))
    (h : D (b ⇒ a)) (k : D (c ⇒ a)) : D (b ∨' c ⇒ a) :=
  K.syl sup (by fine) (by fine) ha (K.mono_disj sup hb hc ha ha h k) n

/-- Comp (∗3·43) as a rule, given ∗1·2 at the negated hypothesis. -/
theorem compC {a b c : F} (ha : Fine G a) (hb : Fine G b) (hc : Fine G c)
    (n : D (.neg a ∨' .neg a ⇒ .neg a)) (h : D (a ⇒ b)) (k : D (a ⇒ c)) : D (a ⇒ b & c) := by
  have d : D (.neg (.neg a) ⇒ a & a) :=
    K.transp sup (p := .neg a ∨' .neg a) (q := .neg a) (by fine) (by fine) n
  exact K.syl sup ha (by fine) (by fine) (K.syl sup ha (by fine) (by fine)
    (K.pc sup ha ha ha ha (free_2_12 v0)) d) (K.mono_conj sup ha ha hb hc h k)
end rules

/-! ## Contraction in `XTrace` at every ∀…∀∃…∃ formula (CC-025) -/

/-- ∗1·2 in `XTrace` below n existential quantifiers over a quantifier-free
    matrix. The two witness lists are merged one variable at a time, each time
    by the *printed* ∗9·11 at a quantifier-free matrix. -/
theorem con_exs (sup : Supply G) (n : Nat) : ∀ {u : F}, BN G n u → Plain u → Con G (exs n u) := by
  induction n with
  | zero => intro u h pl; exact .base (.pm12 pl h.fine.ready)
  | succ n ih =>
    intro u h pl
    have b := h.exs1
    obtain ⟨x, y, hx, hy, ne, fx, fy⟩ := two_fresh sup (exs n u)
    refine con_exist hx hy ne fx fy b.use fun a c ha hc _ _ _ => ?_
    show XTrace G (at' a (exs n u) ∨' at' c (exs n u) ⇒ exs (n+1) u)
    rw [at_exs, at_exs]
    have ta := h.top ha
    have tc := h.top hc
    have two := ta.disj tc
    have pl2 : Plain (applyF (topA n a) u ∨' applyF (topA n c) u) :=
      ⟨plain_app (plain_top n a) pl, plain_app (plain_top n c) pl⟩
    have inj {w : F} (hw : BN G n w)
        (k : ∀ ys : Nat → Nat, (∀ i, G (ys i) = some .ind) → XTrace G
          (applyF (allA n ys) w ⇒ applyF (allA n ys) (applyF (topA n a) u ∨' applyF (topA n c) u))) :
        XTrace G (exs n w ⇒ exs n (applyF (topA n a) u ∨' applyF (topA n c) u)) :=
      exsE kitX sup n hw two.exs fun ys hy =>
        kitX.syl sup (hw.inst _ hy) (two.inst _ hy) two.exs (k ys hy) (exsI kitX sup n hy two)
    have l := inj ta fun ys hy =>
      kitX.pc sup (ta.inst _ hy) (tc.inst _ hy) (ta.inst _ hy) (ta.inst _ hy) (free_2_2 v0 v1)
    have r := inj tc fun ys hy =>
      kitX.pc sup (ta.inst _ hy) (tc.inst _ hy) (ta.inst _ hy) (ta.inst _ hy) (.add v0 v1)
    refine kitX.syl sup (by have := ta.exs; have := tc.exs; fine) two.exs h.exs
      (caseC kitX sup two.exs ta.exs tc.exs (ih two pl2) l r) ?_
    refine exsE kitX sup n two h.exs fun ys hy => ?_
    show XTrace G (applyF (allA n ys) (applyF (topA n a) u) ∨' applyF (allA n ys) (applyF (topA n c) u) ⇒ _)
    -- w is the matrix with its n inner variables replaced by the names ys.
    have hw : BN G 1 (applyF (allA n ys) u) := by
      have fz := fun z hz => (h.top (z := z) hz).inst n hy
      refine ⟨?_, ?_, ⟨adm_apply h.good.adm (plain_all n ys), nonvac_apply h.good.nonvac _, ind_apply h.good.ind _⟩, ?_⟩
      · exact apply_ty (s := allA n ys) (B := Bn (n+1)) ⟨fun _ _ e => .var e, fun i c e => by
          simp only [Bn] at e
          by_cases q : i < n
          · have q' : i < n + 1 := by omega
            simp only [q', ite_true] at e; cases e
            simp only [allA, q, ite_true]; exact .var (hy i)
          · by_cases s : i = n
            · subst s; simp at e; subst e; simp [allA]; exact .idx (by simp [Bn])
            · have : ¬ i < n + 1 := by omega
              simp [this] at e⟩ h.ty
      · exact apply_scope (s := allA n ys) ⟨fun _ => trivial, fun i e => by
          by_cases q : i < n
          · simp [allA, q, Scoped]
          · have : i = n := by omega
            simp [allA, this, Scoped]⟩ h.sc
      · intro i hi
        have : i = 0 := by omega
        subst this
        exact uses_apply (h.us n (Nat.lt_succ_self n)) (by simp [allA])
    have g : XTrace G (at' a (applyF (allA n ys) u) ∨' at' c (applyF (allA n ys) u) ⇒ ex (applyF (allA n ys) u)) :=
      .base (.pm911 ⟨ha, hc, plain_app (plain_all n ys) pl, hw.body.body, rfl, rfl⟩)
    have e (z : Nat) : at' z (applyF (allA n ys) u) = applyF (allA n ys) (applyF (topA n z) u) := by
      rw [open_all, all_top]
    rw [e, e] at g
    refine kitX.syl sup (((ta.inst _ hy)).disj (tc.inst _ hy)) (Fine.bind exist hw.body hw.use) h.exs g
      (exElim kitX sup hw.use fun z hz => ?_)
    rw [open_all]
    exact exsI kitX sup (n+1) (fun i => by simp only [upd]; split <;> first | exact hz | exact hy i) h

/-- **∗1·2 is derivable in `XTrace` at every formula ∀…∀∃…∃ over a
    quantifier-free matrix.** Generalized ∗9·11 is not used. The next case,
    ∃x∀y, is open. -/
theorem con_pi2 (sup : Supply G) (n : Nat) : ∀ (m : Nat) {u : F}, BN G (m + n) u → Plain u →
    Con G (alls m (exs n u)) := by
  intro m
  induction m with
  | zero => intro u h pl; exact con_exs sup n (by rwa [Nat.zero_add] at h) pl
  | succ m ih =>
    intro u h pl
    have hE : BN G (m+1) (exs n u) := BN.pre _ (m := m+1) (by rw [List.length_replicate]; exact h)
    obtain ⟨z, hz, fz⟩ := sup (alls m (exs n u))
    refine con_univ hz fz hE.alls1.use hE.alls1.body.body ?_
    show Con G (at' z (alls m (exs n u)))
    rw [at_alls, top_pre, List.length_replicate]
    have h' : BN G (m + n + 1) u := by have e : m + 1 + n = m + n + 1 := by omega
                                       rwa [e] at h
    exact ih (h'.top hz) (plain_app (plain_top _ z) pl)

/-- Steps that expand a definition carry ∗1·2 back. -/
theorem con_steps {p q : F} (s : ESteps p q) (h : Con G q) : Con G p := of_steps (ESteps.con s) h

/-- Two instances: ∃∃, and the negation of ∀∀. -/
theorem con_ee (sup : Supply G) {u : F} (h : BN G 2 u) (pl : Plain u) : Con G (ex (ex u)) :=
  con_exs sup 2 h pl

end M2.SectionB.Multi

#print axioms M2.SectionB.Multi.act_ext
#print axioms M2.SectionB.Multi.open_top
#print axioms M2.SectionB.Multi.under_top
#print axioms M2.SectionB.Multi.top_pre
#print axioms M2.SectionB.Multi.at_pre
#print axioms M2.SectionB.Multi.all_top
#print axioms M2.SectionB.Multi.open_all
#print axioms M2.SectionB.Multi.all_zero
#print axioms M2.SectionB.Multi.upd_self
#print axioms M2.SectionB.Multi.push_Bn
#print axioms M2.SectionB.Multi.Bn_zero
#print axioms M2.SectionB.Multi.BN.neg
#print axioms M2.SectionB.Multi.BN.disj
#print axioms M2.SectionB.Multi.BN.bind
#print axioms M2.SectionB.Multi.BN.pre
#print axioms M2.SectionB.Multi.BN.fine
#print axioms M2.SectionB.Multi.BN.body
#print axioms M2.SectionB.Multi.BN.use
#print axioms M2.SectionB.Multi.BN.finePre
#print axioms M2.SectionB.Multi.BN.top
#print axioms M2.SectionB.Multi.BN.inst
#print axioms M2.SectionB.Multi.plain_app
#print axioms M2.SectionB.Multi.plain_all
#print axioms M2.SectionB.Multi.plain_top
#print axioms M2.SectionB.Multi.monoPre
#print axioms M2.SectionB.Multi.congPre
#print axioms M2.SectionB.Multi.BN.exs
#print axioms M2.SectionB.Multi.BN.alls
#print axioms M2.SectionB.Multi.at_exs
#print axioms M2.SectionB.Multi.at_alls
#print axioms M2.SectionB.Multi.BN.exs1
#print axioms M2.SectionB.Multi.BN.alls1
#print axioms M2.SectionB.Multi.exsI
#print axioms M2.SectionB.Multi.exsE
#print axioms M2.SectionB.Multi.allsE
#print axioms M2.SectionB.Multi.allsI
#print axioms M2.SectionB.Multi.con_disj
#print axioms M2.SectionB.Multi.caseC
#print axioms M2.SectionB.Multi.compC
#print axioms M2.SectionB.Multi.con_exs
#print axioms M2.SectionB.Multi.con_pi2
#print axioms M2.SectionB.Multi.con_steps
#print axioms M2.SectionB.Multi.con_ee
