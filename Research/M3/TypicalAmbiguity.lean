import Research.M3.Star13
/-
CC-030 · Typical ambiguity in the ramified calculus.
Experimental, AI-drafted, pending review by Codex.

Five things are kept apart:

1. an expression at a type and an order    a formula `RF` typed in a context
2. a family indexed by types               a Lean function `Inst → RF`
3. a theorem schema                        a family with a derivation of each member
4. a primitive schema                      a family of axioms (`Red`, `Comp`, …)
5. quantification over functions           `bind q a p` inside one formula, at one
                                           fixed ramified type a

There is no variable for types or orders inside the language, so 2 to 4 are never
turned into 5.

Two mechanisms:

* `raise τ`  PM p. 172: "if we prove any proposition on the assumption that one
  of our variables is an individual, and another is a function of order n, the
  proof will still hold if, in place of an individual, we take a function of
  order m, and in place of our function of order n we take a function of order
  n + m, with corresponding changes for any other variables that may be
  involved." This is `ambiguity` below, for all theories at once.
* `STrace`   derivations written once with type and order variables; `instantiate`
  gives the derivation of every admissible instance.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop}

/-! ## 1. Replacing individuals by functions (PM p. 172) -/

mutual
/-- Put τ for individuals and add the order of τ to every order. -/
def raise (τ : RTy) : RTy → RTy
  | .ind => τ
  | .pred as n => .pred (raiseA τ as) (n + order τ)
def raiseA (τ : RTy) : Args → Args
  | .nil => .nil
  | .cons a r => .cons (raise τ a) (raiseA τ r)
end

theorem order_raise (τ : RTy) : ∀ a, order (raise τ a) = order a + order τ
  | .ind => (Nat.zero_add _).symm
  | .pred _ _ => rfl
theorem maxOrder_raise (τ : RTy) : ∀ as, maxOrder (raiseA τ as) ≤ maxOrder as + order τ
  | .nil => Nat.zero_le _
  | .cons a r => by
    have h := maxOrder_raise τ r
    show max (order (raise τ a)) (maxOrder (raiseA τ r)) ≤ max (order a) (maxOrder r) + order τ
    rw [order_raise]; omega
mutual
theorem wf_raise {τ : RTy} (h : WF τ) : ∀ a, WF a → WF (raise τ a)
  | .ind, _ => h
  | .pred as n, k => ⟨wfa_raise h as k.1, by
      have := maxOrder_raise τ as; have := k.2
      show maxOrder (raiseA τ as) < n + order τ; omega⟩
theorem wfa_raise {τ : RTy} (h : WF τ) : ∀ as, WFA as → WFA (raiseA τ as)
  | .nil, _ => trivial
  | .cons a r, k => ⟨wf_raise h a k.1, wfa_raise h r k.2⟩
end
/-- Raising by individuals changes nothing. -/
theorem raise_ind : (∀ a, raise .ind a = a) ∧ ∀ as, raiseA .ind as = as := by
  have : ∀ n : Nat, (∀ a, sizeOf a ≤ n → raise .ind a = a) ∧ ∀ as, sizeOf as ≤ n → raiseA .ind as = as := by
    intro n
    induction n with
    | zero => exact ⟨fun a h => by cases a <;> simp at h, fun a h => by cases a <;> simp at h⟩
    | succ n ih =>
      refine ⟨fun a h => ?_, fun as h => ?_⟩
      · cases a with
        | ind => rfl
        | pred as m => simp at h; show RTy.pred _ _ = _; rw [ih.2 as (by omega)]; rfl
      · cases as with
        | nil => rfl
        | cons a r => simp at h; show Args.cons _ _ = _; rw [ih.1 a (by omega), ih.2 r (by omega)]
  exact ⟨fun a => (this _).1 a (Nat.le_refl _), fun as => (this _).2 as (Nat.le_refl _)⟩

def raiseC (τ : RTy) (G : RCtx) : RCtx := fun i => (G i).map (raise τ)
def raiseF (τ : RTy) : RF → RF
  | .atom t => .atom t
  | .neg p => .neg (raiseF τ p)
  | .disj p r => .disj (raiseF τ p) (raiseF τ r)
  | .bind q a p => .bind q (raise τ a) (raiseF τ p)

theorem raiseC_push (τ a : RTy) (B : RCtx) : raiseC τ (rpush a B) = rpush (raise τ a) (raiseC τ B) :=
  funext fun i => by cases i <;> rfl
theorem raiseC_nil (τ : RTy) : raiseC τ rnil = rnil := rfl
theorem raiseC_some {τ : RTy} {B : RCtx} {i : Nat} {a : RTy} (e : B i = some a) : raiseC τ B i = some (raise τ a) := by
  simp [raiseC, e]
theorem wfc_raise {τ : RTy} (h : WF τ) (k : WFC G) : WFC (raiseC τ G) := fun i b e => by
  cases c : G i with
  | none => simp [raiseC, c] at e
  | some a => simp only [raiseC, c, Option.map_some, Option.some.injEq] at e; exact e ▸ wf_raise h a (k i a c)

theorem rhas_raise (τ : RTy) {B : RCtx} {t : T} {a : RTy} (h : RHas G B t a) : RHas (raiseC τ G) (raiseC τ B) t (raise τ a) := by
  induction h with
  | var e => exact .var (raiseC_some e)
  | idx e => exact .idx (raiseC_some e)
  | ap _ _ ih jh => exact .ap ih jh
theorem rtyped_raise {τ : RTy} (w : WF τ) {p : RF} : ∀ {B : RCtx}, RTyped G B p → RTyped (raiseC τ G) (raiseC τ B) (raiseF τ p) := by
  induction p with
  | atom t => rintro B ⟨n, h⟩; exact ⟨_, rhas_raise τ h⟩
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | bind q a p ih => intro B h; have := ih h.2; rw [raiseC_push] at this; exact ⟨wf_raise w a h.1, this⟩

theorem ordT_raise (τ : RTy) {B : RCtx} {t : T} {a : RTy} (h : RHas G B t a) :
    ordT (raiseC τ G) (raiseC τ B) t = ordT G B t + order τ := by
  induction h with
  | var e => simp [ordT, look, raiseC_some e, e, order_raise]
  | idx e => simp [ordT, look, raiseC_some e, e, order_raise]
  | ap _ _ ih jh => show max _ _ = max _ _ + _; rw [ih, jh]; omega
/-- **The order of every matrix goes up by exactly the order of τ.** -/
theorem ordF_raise (τ : RTy) {p : RF} : ∀ {B : RCtx}, RTyped G B p →
    ordF (raiseC τ G) (raiseC τ B) (raiseF τ p) = ordF G B p + order τ := by
  induction p with
  | atom t => rintro B ⟨n, h⟩; exact ordT_raise τ h
  | neg _ ih => exact fun h => ih h
  | disj _ _ ih jh => intro B h; show max _ _ = max _ _ + _; rw [ih h.1, jh h.2]; omega
  | bind q a p ih =>
    intro B h
    show max (order (raise τ a) + 1) (ordF _ (rpush (raise τ a) (raiseC τ B)) _) = max _ _ + _
    rw [← raiseC_push, ih h.2, order_raise]; omega

theorem raise_apply (τ : RTy) (p : RF) : ∀ s : Action, raiseF τ (rapply s p) = rapply s (raiseF τ p) := by
  induction p with
  | atom => exact fun _ => rfl
  | neg _ ih => exact fun s => congrArg RF.neg (ih s)
  | disj _ _ ih jh => intro s; show RF.disj _ _ = RF.disj _ _; rw [ih s, jh s]
  | bind q a _ ih => exact fun s => congrArg (RF.bind q (raise τ a)) (ih (under s))

/-- Comprehension is stable: an admissible matrix stays admissible. -/
theorem comp_raise {τ : RTy} (w : WF τ) {u : RF} (h : Comp G u) : Comp (raiseC τ G) (raiseF τ u) := by
  cases h with
  | @mk a n p h =>
    have t := rtyped_raise w h.ty; rw [raiseC_push] at t
    have o := ordF_raise τ h.ty; rw [raiseC_push] at o
    have := h.ord
    have e : raiseF τ (comp a n p) = comp (raise τ a) (n + order τ) (raiseF τ p) := by
      simp only [comp, raiseF, raise, raiseA, one, raise_apply]
    rw [e]
    exact .mk ⟨wf_raise w _ h.wf, t, by rw [raiseC_nil] at o; omega⟩
theorem comp2_raise {τ : RTy} (w : WF τ) {u : RF} (h : Comp2 G u) : Comp2 (raiseC τ G) (raiseF τ u) := by
  cases h with
  | @mk a b n p h =>
    have t := rtyped_raise w h.ty; rw [raiseC_push, raiseC_push] at t
    have o := ordF_raise τ h.ty; rw [raiseC_push, raiseC_push] at o
    have := h.ord
    have e : raiseF τ (comp2 a b n p) = comp2 (raise τ a) (raise τ b) (n + order τ) (raiseF τ p) := by
      simp only [comp2, raiseF, raise, raiseA, two, raise_apply]
    rw [e]
    exact .mk ⟨wf_raise w _ h.wf, t, by rw [raiseC_nil] at o; omega⟩
/-- ∗12·1 is stable, and its witness stays predicative. -/
theorem red_raise (τ a : RTy) (y : Nat) : raiseF τ (pm121 a y) = pm121 (raise τ a) y := by
  simp only [raiseF, raise, raiseA]
  rw [show order a + 1 + order τ = order (raise τ a) + 1 by rw [order_raise]; omega]
theorem red2_raise (τ a b : RTy) (y : Nat) : raiseF τ (pm1211 a b y) = pm1211 (raise τ a) (raise τ b) y := by
  simp only [pm1211, raiseF, raise, raiseA, order_raise]
  rw [show max (order a) (order b) + 1 + order τ = max (order a + order τ) (order b + order τ) + 1 by omega]

theorem theory_raise {τ : RTy} (w : WF τ) {u b : Bool} {p : RF} (h : Theory G u b p) : Theory (raiseC τ G) u b (raiseF τ p) := by
  rcases h with (h | h) | ⟨e, h⟩ | ⟨e, h⟩
  · exact .inl (.inl (comp_raise w h))
  · exact .inl (.inr (comp2_raise w h))
  · cases h with | mk hy => rw [red_raise]; exact .inr (.inl ⟨e, .mk (raiseC_some hy)⟩)
  · cases h with | mk hy => rw [red2_raise]; exact .inr (.inr ⟨e, .mk (raiseC_some hy)⟩)

theorem trace_raise {τ : RTy} (w : WF τ) {Bx : RF → Prop} (hAx : ∀ p, Ax p → Bx (raiseF τ p)) {p : RF} (d : RTrace G Ax p) :
    RTrace (raiseC τ G) Bx (raiseF τ p) := by
  have t1 : ∀ {a u}, RTyped G (rpush a rnil) u → RTyped (raiseC τ G) (rpush (raise τ a) rnil) (raiseF τ u) := fun h => by
    have := rtyped_raise w h; rwa [raiseC_push] at this
  induction d with
  | taut h => exact .taut (rtyped_raise w h)
  | add h k => exact .add (rtyped_raise w h) (rtyped_raise w k)
  | perm h k => exact .perm (rtyped_raise w h) (rtyped_raise w k)
  | assoc h k l => exact .assoc (rtyped_raise w h) (rtyped_raise w k) (rtyped_raise w l)
  | sum h k l => exact .sum (rtyped_raise w h) (rtyped_raise w k) (rtyped_raise w l)
  | mp _ _ ih jh => exact .mp ih jh
  | inst e k => simp only [raiseF, raise_apply]; exact .inst (raiseC_some e) (t1 k)
  | exI e k => simp only [raiseF, raise_apply]; exact .exI (raiseC_some e) (t1 k)
  | dist wa k l => simp only [raiseF, raise_apply]; exact .dist (wf_raise w _ wa) (rtyped_raise w k) (t1 l)
  | exDef wa k => exact .exDef (wf_raise w _ wa) (t1 k)
  | gen e _ ih => simp only [raiseF, raise_apply]; exact .gen (raiseC_some e) ih
  | ax h => exact .ax (hAx _ h)

/-- **PM p. 172, as a theorem about each of the four theories.** A theorem about
    individuals and functions of orders m, … stays a theorem when functions of
    type τ take the place of individuals and every m becomes m + order τ. -/
theorem ambiguity {τ : RTy} (w : WF τ) {u b : Bool} {p : RF} (d : RTrace G (Theory G u b) p) :
    RTrace (raiseC τ G) (Theory (raiseC τ G) u b) (raiseF τ p) := trace_raise w (fun _ => theory_raise w) d

/-! ## 2. Schemata with type and order variables -/

mutual
/-- Type expressions; `tv i` is a variable of the metatheory. -/
inductive STy where
  | ind
  | tv (i : Nat)
  | pred (as : SArgs) (l : SLv)
inductive SArgs where
  | nil
  | cons (a : STy) (r : SArgs)
/-- Order expressions. -/
inductive SLv where
  | lit (n : Nat)
  | lv (j : Nat)
  | succ (l : SLv)
  | join (l m : SLv)
  | ord (a : STy)
end

/-- An instantiation of the type and order variables. -/
structure Inst where
  ty : Nat → RTy
  lv : Nat → Nat
mutual
def STy.at (I : Inst) : STy → RTy
  | .ind => .ind
  | .tv i => I.ty i
  | .pred as l => .pred (as.at I) (l.at I)
def SArgs.at (I : Inst) : SArgs → Args
  | .nil => .nil
  | .cons a r => .cons (a.at I) (r.at I)
def SLv.at (I : Inst) : SLv → Nat
  | .lit n => n
  | .lv j => I.lv j
  | .succ l => l.at I + 1
  | .join l m => max (l.at I) (m.at I)
  | .ord a => order (a.at I)
end

inductive SF where
  | atom (t : T)
  | neg (p : SF)
  | disj (p r : SF)
  | bind (q : Q) (a : STy) (p : SF)
namespace SF
abbrev imp (p r : SF) : SF := .disj (.neg p) r
abbrev conj (p r : SF) : SF := .neg (.disj (.neg p) (.neg r))
abbrev iff (p r : SF) : SF := conj (imp p r) (imp r p)
def at' (I : Inst) : SF → RF
  | .atom t => .atom t
  | .neg p => .neg (p.at' I)
  | .disj p r => .disj (p.at' I) (r.at' I)
  | .bind q a p => .bind q (a.at I) (p.at' I)
def app (s : Action) : SF → SF
  | .atom t => .atom (act s t)
  | .neg p => .neg (p.app s)
  | .disj p r => .disj (p.app s) (r.app s)
  | .bind q a p => .bind q a (p.app (under s))
end SF

theorem SF.at_app (I : Inst) (p : SF) : ∀ s, (p.app s).at' I = rapply s (p.at' I) := by
  induction p with
  | atom => exact fun _ => rfl
  | neg _ ih => exact fun s => congrArg RF.neg (ih s)
  | disj _ _ ih jh => intro s; show RF.disj _ _ = RF.disj _ _; rw [ih s, jh s]
  | bind q a _ ih => exact fun s => congrArg (RF.bind q (a.at I)) (ih (under s))

abbrev SCtx := Nat → Option STy
def spush (a : STy) (B : SCtx) : SCtx
  | 0 => some a
  | i+1 => B i
def snil : SCtx := fun _ => none
def SCtx.at (I : Inst) (B : SCtx) : RCtx := fun i => (B i).map (STy.at I)
theorem at_push (I : Inst) (a : STy) (B : SCtx) : SCtx.at I (spush a B) = rpush (a.at I) (SCtx.at I B) := funext fun i => by cases i <;> rfl
theorem at_some {I : Inst} {B : SCtx} {i : Nat} {a : STy} (e : B i = some a) : SCtx.at I B i = some (a.at I) := by simp [SCtx.at, e]

/-- Typing with type and order variables: exact agreement of type expressions. -/
inductive SHas (Γ : SCtx) : SCtx → T → STy → Prop
  | var {B y a} : Γ y = some a → SHas Γ B (free y) a
  | idx {B i a} : B i = some a → SHas Γ B (bound i) a
  | ap {B f u a r l} : SHas Γ B f (.pred (.cons a r) l) → SHas Γ B u a → SHas Γ B (app f u) (.pred r l)
/-- `Good a` says that a is well formed under every admissible instantiation. -/
def STyped (Good : STy → Prop) (Γ : SCtx) : SCtx → SF → Prop
  | B, .atom t => ∃ l, SHas Γ B t (.pred .nil l)
  | B, .neg p => STyped Good Γ B p
  | B, .disj p r => STyped Good Γ B p ∧ STyped Good Γ B r
  | B, .bind _ a p => Good a ∧ STyped Good Γ (spush a B) p
/-- The admissible instantiations are given by a condition `Ok`. -/
abbrev GoodFor (Ok : Inst → Prop) (a : STy) : Prop := ∀ I, Ok I → WF (a.at I)

theorem shas_at (I : Inst) {Γ B : SCtx} {t : T} {a : STy} (h : SHas Γ B t a) : RHas (Γ.at I) (B.at I) t (a.at I) := by
  induction h with
  | var e => exact .var (at_some e)
  | idx e => exact .idx (at_some e)
  | ap _ _ ih jh => exact .ap ih jh
/-- **Instantiation preserves typing.** -/
theorem styped_at {Ok : Inst → Prop} {I : Inst} (h : Ok I) {Γ : SCtx} {p : SF} :
    ∀ {B : SCtx}, STyped (GoodFor Ok) Γ B p → RTyped (Γ.at I) (B.at I) (p.at' I) := by
  induction p with
  | atom t => rintro B ⟨l, k⟩; exact ⟨_, shas_at I k⟩
  | neg _ ih => exact fun k => ih k
  | disj _ _ ih jh => exact fun k => ⟨ih k.1, jh k.2⟩
  | bind q a p ih => intro B k; have := ih k.2; rw [at_push] at this; exact ⟨k.1 I h, this⟩

/-- Schematic derivations. `Sx` is a set of schemata taken as primitive. -/
inductive STrace (Ok : Inst → Prop) (Γ : SCtx) (Sx : SF → Prop) : SF → Prop
  | taut {p} : STyped (GoodFor Ok) Γ snil p → STrace Ok Γ Sx (.imp (.disj p p) p)
  | add {p q} : STyped (GoodFor Ok) Γ snil p → STyped (GoodFor Ok) Γ snil q → STrace Ok Γ Sx (.imp q (.disj p q))
  | perm {p q} : STyped (GoodFor Ok) Γ snil p → STyped (GoodFor Ok) Γ snil q → STrace Ok Γ Sx (.imp (.disj p q) (.disj q p))
  | assoc {p q r} : STyped (GoodFor Ok) Γ snil p → STyped (GoodFor Ok) Γ snil q → STyped (GoodFor Ok) Γ snil r →
      STrace Ok Γ Sx (.imp (.disj p (.disj q r)) (.disj q (.disj p r)))
  | sum {p q r} : STyped (GoodFor Ok) Γ snil p → STyped (GoodFor Ok) Γ snil q → STyped (GoodFor Ok) Γ snil r →
      STrace Ok Γ Sx (.imp (.imp q r) (.imp (.disj p q) (.disj p r)))
  | mp {p q} : STrace Ok Γ Sx p → STrace Ok Γ Sx (.imp p q) → STrace Ok Γ Sx q
  | inst {y a u} : Γ y = some a → STyped (GoodFor Ok) Γ (spush a snil) u →
      STrace Ok Γ Sx (.imp (.bind univ a u) (u.app (openA (free y))))
  | exI {y a u} : Γ y = some a → STyped (GoodFor Ok) Γ (spush a snil) u →
      STrace Ok Γ Sx (.imp (u.app (openA (free y))) (.bind exist a u))
  | dist {a p u} : GoodFor Ok a → STyped (GoodFor Ok) Γ snil p → STyped (GoodFor Ok) Γ (spush a snil) u →
      STrace Ok Γ Sx (.imp (.bind univ a (.disj (p.app weak) u)) (.disj p (.bind univ a u)))
  | exDef {a u} : GoodFor Ok a → STyped (GoodFor Ok) Γ (spush a snil) u →
      STrace Ok Γ Sx (.imp (.bind exist a u) (.neg (.bind univ a (.neg u))))
  | gen {y a u} : Γ y = some a → STrace Ok Γ Sx u → STrace Ok Γ Sx (.bind univ a (u.app (closeA y)))
  | ax {u} : Sx u → STrace Ok Γ Sx u

/-- **Instantiation.** One schematic derivation gives an object-language
    derivation of every admissible instance. -/
theorem instantiate {Ok : Inst → Prop} {Γ : SCtx} {Sx : SF → Prop} {I : Inst} (h : Ok I)
    (hAx : ∀ u, Sx u → RTrace (Γ.at I) Ax (u.at' I)) {p : SF} (d : STrace Ok Γ Sx p) : RTrace (Γ.at I) Ax (p.at' I) := by
  have t1 : ∀ {a u}, STyped (GoodFor Ok) Γ (spush a snil) u → RTyped (Γ.at I) (rpush (a.at I) rnil) (u.at' I) := fun k => by
    have := styped_at h k; rwa [at_push] at this
  induction d with
  | taut k => exact .taut (styped_at h k)
  | add k l => exact .add (styped_at h k) (styped_at h l)
  | perm k l => exact .perm (styped_at h k) (styped_at h l)
  | assoc k l m => exact .assoc (styped_at h k) (styped_at h l) (styped_at h m)
  | sum k l m => exact .sum (styped_at h k) (styped_at h l) (styped_at h m)
  | mp _ _ ih jh => exact .mp ih jh
  | inst e k => simp only [SF.at', SF.at_app]; exact .inst (at_some e) (t1 k)
  | exI e k => simp only [SF.at', SF.at_app]; exact .exI (at_some e) (t1 k)
  | dist w k l => simp only [SF.at', SF.at_app]; exact .dist (w I h) (styped_at h k) (t1 l)
  | exDef w k => exact .exDef (w I h) (t1 k)
  | gen e _ ih => simp only [SF.at', SF.at_app]; exact .gen (at_some e) ih
  | ax k => exact hAx _ k

/-! ## 3. The two axioms of reducibility as single schemata -/

/-- ∗12·1 with a type variable. The order of φ does not occur in the formula: it
    is in the type declared for the name y. -/
def S121 (y : Nat) : SF := .bind exist (.pred (.cons (.tv 0) .nil) (.succ (.ord (.tv 0))))
  (.bind univ (.tv 0) (.iff (.atom (app (free y) (bound 0))) (.atom (app (bound 1) (bound 0)))))
def S1211 (y : Nat) : SF := .bind exist (.pred (.cons (.tv 0) (.cons (.tv 1) .nil)) (.succ (.join (.ord (.tv 0)) (.ord (.tv 1)))))
  (.bind univ (.tv 0) (.bind univ (.tv 1)
    (.iff (.atom (app (app (free y) (bound 1)) (bound 0))) (.atom (app (app (bound 2) (bound 1)) (bound 0))))))

theorem s121_at (I : Inst) (y : Nat) : (S121 y).at' I = pm121 (I.ty 0) y := rfl
theorem s1211_at (I : Inst) (y : Nat) : (S1211 y).at' I = pm1211 (I.ty 0) (I.ty 1) y := rfl
/-- The instances of the schema are exactly the members of `Red`. -/
theorem s121_red {w : RF} : Red G w ↔ ∃ (I : Inst) (y : Nat), G y = some (one (I.ty 0) (I.lv 0)) ∧ w = (S121 y).at' I :=
  ⟨fun h => by cases h with | @mk a y n e => exact ⟨⟨fun _ => a, fun _ => n⟩, y, e, rfl⟩, fun ⟨_, _, e, k⟩ => k ▸ .mk e⟩
theorem s1211_red {w : RF} : Red2 G w ↔ ∃ (I : Inst) (y : Nat), G y = some (two (I.ty 0) (I.ty 1) (I.lv 0)) ∧ w = (S1211 y).at' I :=
  ⟨fun h => by cases h with | @mk a b y n e => exact ⟨⟨fun | 0 => a | _ => b, fun _ => n⟩, y, e, rfl⟩, fun ⟨_, _, e, k⟩ => k ▸ .mk e⟩

/-! ## 4. Schema and internal quantification -/

/-- A quantifier has one ramified type, so instances of ∗13·01 at different types
    are different formulas. -/
theorem ident_inj {a b : RTy} {x y : Nat} (h : ident' a x y = ident' b x y) : a = b :=
  (Args.cons.inj (RTy.pred.inj (RF.bind.inj h).2.1).1).1
/-- (φ) over functions of order n says nothing about functions of another order:
    the instance at a name of order m is not typed. -/
theorem no_quantifying_over_orders {a : RTy} {n m z : Nat} (hz : G z = some (one a m)) (ne : n ≠ m) {B : RCtx} :
    ¬ RHas G B (free z) (one a n) := fun h => by
  cases h with | var e => rw [hz] at e; exact ne (RTy.pred.inj (Option.some.inj e)).2.symm

/-! ## 5. ∗9·6 to ∗9·63, ∗10·121 and ∗10·13 with orders -/

/-- ∗9·6: (x).φx, ∼(x).φx, (∃x).φx, ∼(∃x).φx have one order. -/
theorem star9_6 (a : RTy) (u : RF) (B : RCtx) : ordF G B (.neg (.all a u)) = ordF G B (.all a u) ∧
    ordF G B (.ex a u) = ordF G B (.all a u) ∧ ordF G B (.neg (.ex a u)) = ordF G B (.all a u) := ⟨rfl, rfl, rfl⟩

theorem look_some {i : Nat} {a : RTy} (e : G i = some a) : look G i = order a := by simp [look, e]

/-- ∗9·61: φx̂ ∨ ψx̂ is a function, of the greater of the two orders. -/
theorem star9_61 {a : RTy} {f g n m : Nat} (hG : WFC G) (hf : G f = some (one a n)) (hg : G g = some (one a m)) :
    RTrace G (ThA G) (comp a (max n m) (.disj (.atom (app (free f) (bound 0))) (.atom (app (free g) (bound 0))))) := by
  have w := hG _ _ hf
  have lt := argument_below a .nil n w
  refine .ax (.inl (.inl (.mk ⟨⟨w.1, by have := w.2; show max (order a) 0 < _; omega⟩, ⟨⟨n, .ap (.var hf) (.idx rfl)⟩, ⟨m, .ap (.var hg) (.idx rfl)⟩⟩, ?_⟩)))
  show max (max (look G f) (order a)) (max (look G g) (order a)) ≤ _
  rw [look_some hf, look_some hg]; show max (max n (order a)) (max m (order a)) ≤ _; omega

/-- ∗9·62: (y).φ(x̂, y) .∨. ψx̂ is a function of the greater order. The bound y
    adds nothing, as its order is below that of φ. -/
theorem star9_62 (q : Q) {a b : RTy} {f g n m : Nat} (hG : WFC G) (hf : G f = some (two a b n)) (hg : G g = some (one a m)) :
    RTrace G (ThA G) (comp a (max n m) (.disj (.bind q b (.atom (app (app (free f) (bound 1)) (bound 0)))) (.atom (app (free g) (bound 0))))) := by
  have w := hG _ _ hf
  have lt : max (order a) (max (order b) 0) < n := w.2
  refine .ax (.inl (.inl (.mk ⟨⟨⟨w.1.1, trivial⟩, by show max (order a) 0 < _; omega⟩,
    ⟨⟨w.1.2.1, n, .ap (.ap (.var hf) (.idx rfl)) (.idx rfl)⟩, ⟨m, .ap (.var hg) (.idx rfl)⟩⟩, ?_⟩)))
  show max (max (order b + 1) (max (max (look G f) (order a)) (order b))) (max (look G g) (order a)) ≤ _
  rw [look_some hf, look_some hg]; show max (max (order b + 1) (max (max n (order a)) (order b))) (max m (order a)) ≤ _; omega

/-- ∗9·63: (y).φ(x̂, y) .∨. (z).ψ(x̂, z). -/
theorem star9_63 (q q' : Q) {a b c : RTy} {f g n m : Nat} (hG : WFC G) (hf : G f = some (two a b n)) (hg : G g = some (two a c m)) :
    RTrace G (ThA G) (comp a (max n m) (.disj (.bind q b (.atom (app (app (free f) (bound 1)) (bound 0))))
      (.bind q' c (.atom (app (app (free g) (bound 1)) (bound 0)))))) := by
  have w := hG _ _ hf; have v := hG _ _ hg
  have lt : max (order a) (max (order b) 0) < n := w.2
  have lt' : max (order a) (max (order c) 0) < m := v.2
  refine .ax (.inl (.inl (.mk ⟨⟨⟨w.1.1, trivial⟩, by show max (order a) 0 < _; omega⟩,
    ⟨⟨w.1.2.1, n, .ap (.ap (.var hf) (.idx rfl)) (.idx rfl)⟩, ⟨v.1.2.1, m, .ap (.ap (.var hg) (.idx rfl)) (.idx rfl)⟩⟩, ?_⟩)))
  show max (max (order b + 1) (max (max (look G f) (order a)) (order b))) (max (order c + 1) (max (max (look G g) (order a)) (order c))) ≤ _
  rw [look_some hf, look_some hg]
  show max (max (order b + 1) (max (max n (order a)) (order b))) (max (order c + 1) (max (max m (order a)) (order c))) ≤ _; omega

/-- A term has at most one type. -/
theorem rhas_unique {B : RCtx} {t : T} {a b : RTy} (h : RHas G B t a) (k : RHas G B t b) : a = b := by
  induction h generalizing b with
  | var e => cases k with | var e' => exact Option.some.inj (e.symm.trans e')
  | idx e => cases k with | idx e' => exact Option.some.inj (e.symm.trans e')
  | ap _ _ ih _ =>
    cases k with
    | ap k1 _ => have := RTy.pred.inj (ih k1); rw [(Args.cons.inj this.1).2, this.2]

/-- ∗10·121, first half: if φx is significant and a is of the type of x, so is φa. -/
theorem star10_121 {a : RTy} {x y : Nat} {u : RF} (hy : G y = some a) (h : RTyped G (rpush a rnil) u) : Ok G (rat y u) ∧
    (G x = some a → Ok G (rat x u)) := ⟨rat_ok hy h, fun hx => rat_ok hx h⟩
/-- ∗10·121, "and vice versa", for the argument of a function: both arguments have
    exactly one type, orders included. -/
theorem star10_121_converse {f x y : Nat} (h : Ok G (.atom (app (free f) (free x)))) (k : Ok G (.atom (app (free f) (free y)))) :
    G x = G y := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k
  cases h with
  | ap h1 h2 => cases k with
    | ap k1 k2 =>
      have e := (Args.cons.inj (RTy.pred.inj (rhas_unique h1 k1)).1).1
      subst e
      cases h2 with | var e1 => cases k2 with | var e2 => rw [e1, e2]
/-- **"And vice versa" fails in function position.** φ̂c is significant for φ of
    order 1 and for φ of order 2, which are not of the same type here. -/
theorem star10_121_converse_fails : ∃ (G : RCtx) (x y : Nat) (u : RF), WFC G ∧ Ok G (rat x u) ∧ Ok G (rat y u) ∧ G x ≠ G y := by
  let G : RCtx := fun | 0 => some .ind | 1 => some (one .ind 1) | 2 => some (one .ind 2) | _ => none
  refine ⟨G, 1, 2, .atom (app (bound 0) (free 0)), ?_, ⟨1, .ap (.var rfl) (.var rfl)⟩, ⟨2, .ap (.var rfl) (.var rfl)⟩, ?_⟩
  · intro i a e
    match i, e with
    | 0, e => cases e; trivial
    | 1, e => cases e; exact ⟨⟨trivial, trivial⟩, by decide⟩
    | 2, e => cases e; exact ⟨⟨trivial, trivial⟩, by decide⟩
  · intro e; cases e

/-- ∗10·13 at one name x: from ⊢ φx and ⊢ ψx infer ⊢ φx . ψx, with no axioms.
    The premise that φx̂ and ψx̂ take arguments of the same type is `hx`. -/
theorem star10_13 {a : RTy} {x : Nat} {u v : RF} (hx : G x = some a) (hu : RTyped G (rpush a rnil) u)
    (hv : RTyped G (rpush a rnil) v) (d : RTrace G Ax (rat x u)) (e : RTrace G Ax (rat x v)) :
    RTrace G Ax (.conj (rat x u) (rat x v)) := by
  have o1 := rat_ok hx hu; have o2 := rat_ok hx hv
  exact .mp e (.mp d (tautL [rat x u, rat x v] (.i (.v 0) (.i (.v 1) (.c (.v 0) (.v 1)))) (by oks) o1 (by table)))
/-- The same as a schema: for every type of the argument and every order of the
    functions the conclusion is an instance of one form. -/
theorem star10_13_functions {a : RTy} {x f g n m : Nat} (hx : G x = some a) (hf : G f = some (one a n)) (hg : G g = some (one a m))
    (d : RTrace G Ax (.atom (app (free f) (free x)))) (e : RTrace G Ax (.atom (app (free g) (free x)))) :
    RTrace G Ax (.conj (.atom (app (free f) (free x))) (.atom (app (free g) (free x)))) :=
  star10_13 (u := .atom (app (free f) (bound 0))) (v := .atom (app (free g) (bound 0))) hx ⟨n, .ap (.var hf) (.idx rfl)⟩
    ⟨m, .ap (.var hg) (.idx rfl)⟩ d e

/-! ## 6. Examples at several orders -/

/-- Functions of individuals of order 1. -/
abbrev F1 : RTy := one .ind 1
theorem F1_wf : WF F1 := ⟨⟨trivial, trivial⟩, by decide⟩

/-- ∗12·1 for individuals becomes, on raising by F1, ∗12·1 for functions of order
    1: source order n goes to n + 1 and the witness from order 1 to order 2. -/
theorem raise_example {y n : Nat} (hy : G y = some (one .ind n)) :
    RTrace (raiseC F1 G) (ThB (raiseC F1 G)) (pm121 F1 y) ∧ raiseC F1 G y = some (one F1 (n + 1)) ∧ order F1 + 1 = 2 := by
  have d := ambiguity F1_wf (.ax (.inr (.inl ⟨rfl, .mk hy⟩)) : RTrace G (ThB G) (pm121 .ind y))
  rw [red_raise] at d
  exact ⟨d, raiseC_some hy, rfl⟩

/-- A schematic derivation with a type variable: ∗13·101 for predicative ψ, once
    for all types. Its instance at a is the theorem at a. -/
def Γ0 : SCtx := fun | 0 => some (.tv 0) | 1 => some (.tv 0) | 2 => some (.pred (.cons (.tv 0) .nil) (.succ (.ord (.tv 0)))) | _ => none
def OkTy : Inst → Prop := fun I => WF (I.ty 0)
def Sbody : SF := .imp (.atom (app (bound 0) (free 0))) (.atom (app (bound 0) (free 1)))
def SPred : STy := .pred (.cons (.tv 0) .nil) (.succ (.ord (.tv 0)))
theorem schematic_leibniz : STrace OkTy Γ0 (fun _ => False)
    (.imp (.bind univ SPred Sbody) (.imp (.atom (app (free 2) (free 0))) (.atom (app (free 2) (free 1))))) :=
  .inst (y := 2) (a := SPred) (u := Sbody) rfl ⟨⟨_, .ap (.idx rfl) (.var rfl)⟩, ⟨_, .ap (.idx rfl) (.var rfl)⟩⟩
theorem schematic_leibniz_at {I : Inst} (h : OkTy I) : RTrace (Γ0.at I) None'
    (.imp (ident' (I.ty 0) 0 1) (.imp (.atom (app (free 2) (free 0))) (.atom (app (free 2) (free 1))))) :=
  instantiate h (fun _ k => k.elim) schematic_leibniz

end M3

#print axioms M3.order_raise
#print axioms M3.maxOrder_raise
#print axioms M3.wf_raise
#print axioms M3.wfa_raise
#print axioms M3.raise_ind
#print axioms M3.raiseC_push
#print axioms M3.raiseC_nil
#print axioms M3.raiseC_some
#print axioms M3.wfc_raise
#print axioms M3.rhas_raise
#print axioms M3.rtyped_raise
#print axioms M3.ordT_raise
#print axioms M3.ordF_raise
#print axioms M3.raise_apply
#print axioms M3.comp_raise
#print axioms M3.comp2_raise
#print axioms M3.red_raise
#print axioms M3.red2_raise
#print axioms M3.theory_raise
#print axioms M3.trace_raise
#print axioms M3.ambiguity
#print axioms M3.SF.at_app
#print axioms M3.at_push
#print axioms M3.at_some
#print axioms M3.shas_at
#print axioms M3.styped_at
#print axioms M3.instantiate
#print axioms M3.s121_at
#print axioms M3.s1211_at
#print axioms M3.s121_red
#print axioms M3.s1211_red
#print axioms M3.ident_inj
#print axioms M3.no_quantifying_over_orders
#print axioms M3.star9_6
#print axioms M3.look_some
#print axioms M3.star9_61
#print axioms M3.star9_62
#print axioms M3.star9_63
#print axioms M3.rhas_unique
#print axioms M3.star10_121
#print axioms M3.star10_121_converse
#print axioms M3.star10_121_converse_fails
#print axioms M3.star10_13
#print axioms M3.star10_13_functions
#print axioms M3.F1_wf
#print axioms M3.raise_example
#print axioms M3.schematic_leibniz
#print axioms M3.schematic_leibniz_at
