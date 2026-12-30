import Research.M3.Star13Models
/-
CC-053, CC-054, CC-055 · Comprehension and reducibility at every arity, and
models from symmetry.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

* `CompN`, `RedN` : comprehension and reducibility for a list of argument types
                    of any length. `Comp`, `Comp2`, `Red`, `Red2` are instances.
* `Supp`          : a value is *supported* by finitely many individuals if every
                    permutation (in a given group) that fixes them leaves it unchanged.
* `SymK K`        : individuals ℕ; functions of order at most K are supported,
                    those of higher order arbitrary.

`A_not_redN` : comprehension of every arity does not give reducibility at any
argument types that reach individuals, from any non-predicative order. The models
of `PartitionModels` are not used, so this is a second proof of `A_not_unary` and
`A_not_binary`.

All statements are about these calculi, not about PM's own system.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {α : Type} {G : RCtx} {S : RPart α}

/-! ## 1. Schemata for a list of arguments -/

def lenA : Args → Nat
  | .nil => 0
  | .cons _ r => lenA r + 1
/-- (x₁)(x₂)…, the last variable innermost. -/
def allN : Args → RF → RF
  | .nil, p => p
  | .cons a r, p => .all a (allN r p)
def pushN : Args → RCtx → RCtx
  | .nil, B => B
  | .cons a r, B => pushN r (rpush a B)
def undN : Nat → Action → Action
  | 0, s => s
  | k+1, s => undN k (under s)
/-- t(x₁, …, x_k) with x₁ = bound (k-1), …, x_k = bound 0. -/
def sp : Nat → T → T
  | 0, t => t
  | k+1, t => sp k (app t (bound k))

/-- (∃f)(x₁)…(x_k)(p ≡ f(x₁, …, x_k)), f of order n. -/
abbrev compN (as : Args) (n : Nat) (p : RF) : RF :=
  .ex (.pred as n) (allN as (.iff (rapply (undN (lenA as) weak) p) (.atom (sp (lenA as) (bound (lenA as))))))
structure AdmissibleN (G : RCtx) (as : Args) (n : Nat) (p : RF) : Prop where
  wf : WF (.pred as n)
  ty : RTyped G (pushN as rnil) p
  ord : ordF G (pushN as rnil) p ≤ n
/-- Restricted comprehension at every arity. -/
inductive CompN (G : RCtx) : RF → Prop
  | mk {as n p} : AdmissibleN G as n p → CompN G (compN as n p)

/-- Reducibility at the argument list as, for the function name y. -/
abbrev redN (as : Args) (y : Nat) : RF :=
  .ex (.pred as (maxOrder as + 1)) (allN as (.iff (.atom (sp (lenA as) (free y))) (.atom (sp (lenA as) (bound (lenA as))))))
inductive RedN (G : RCtx) : RF → Prop
  | mk {as y n} : G y = some (.pred as n) → RedN G (redN as y)
/-- Reducibility at the arities k only. -/
inductive RedK (G : RCtx) (k : Nat) : RF → Prop
  | mk {as y n} : lenA as = k → G y = some (.pred as n) → RedK G k (redN as y)

theorem redN_one (a : RTy) (y : Nat) : redN (.cons a .nil) y = pm121 a y := by
  show RF.ex (.pred _ (max (order a) 0 + 1)) _ = _
  rw [Nat.max_zero]; rfl
theorem redN_two (a b : RTy) (y : Nat) : redN (.cons a (.cons b .nil)) y = pm1211 a b y := by
  show RF.ex (.pred _ (max (order a) (max (order b) 0) + 1)) _ = _
  rw [Nat.max_zero]; rfl
theorem red_sub {u : RF} (h : Red G u) : RedK G 1 u := by
  cases h with | @mk a y n e => have := RedK.mk (G := G) (as := .cons a .nil) (n := n) rfl e; rwa [redN_one] at this
theorem red2_sub {u : RF} (h : Red2 G u) : RedK G 2 u := by
  cases h with | @mk a b y n e => exact redN_two a b y ▸ RedK.mk (as := .cons a (.cons b .nil)) (n := n) rfl e
/-- Theory A is part of comprehension at every arity. -/
theorem bc_sub {u : RF} (h : BC G u) : CompN G u := by
  rcases h with h | h
  · cases h with | @mk a n p h => exact .mk (as := .cons a .nil) ⟨h.wf, h.ty, h.ord⟩
  · cases h with | @mk a b n p h => exact .mk (as := .cons a (.cons b .nil)) ⟨h.wf, h.ty, h.ord⟩

/-! ## 2. What the schemata say in a model -/

def cur : (as : Args) → ((Nat → TV α) → Prop) → (Nat → TV α) → Dom α (eraseA as)
  | .nil, P, ρ => P ρ
  | .cons a r, P, ρ => fun v : Dom α (erase a) => cur r P (tcons (some ⟨erase a, v⟩) ρ)
/-- P, read as a relation of the pushed values, agrees with f on the domains. -/
def agr (S : RPart α) : (as : Args) → ((Nat → TV α) → Prop) → Dom α (eraseA as) → (Nat → TV α) → Prop
  | .nil, P, f, ρ => (P ρ ↔ f)
  | .cons a r, P, f, ρ => ∀ v : Dom α (erase a), S a v → agr S r P ((f : Dom α (erase a) → Dom α (eraseA r)) v) (tcons (some ⟨erase a, v⟩) ρ)
/-- Two functions agree on the domains of their arguments. -/
def coF (S : RPart α) : (as : Args) → Dom α (eraseA as) → Dom α (eraseA as) → Prop
  | .nil, f, g => (f ↔ g)
  | .cons a r, f, g => ∀ v : Dom α (erase a), S a v →
      coF S r ((f : Dom α (erase a) → Dom α (eraseA r)) v) ((g : Dom α (erase a) → Dom α (eraseA r)) v)

theorem agr_cur : ∀ (as : Args) (P : (Nat → TV α) → Prop) (ρ : Nat → TV α), agr S as P (cur as P ρ) ρ
  | .nil, _, _ => Iff.rfl
  | .cons _ r, P, _ => fun _ _ => agr_cur r P _
theorem coF_refl : ∀ (as : Args) (f : Dom α (eraseA as)), coF S as f f
  | .nil, _ => Iff.rfl
  | .cons _ r, _ => fun _ _ => coF_refl r _

/-- After k further values have been pushed on ρ, t still denotes f. -/
def Ev (σ : Nat → TV α) (t : T) (k : Nat) (as : Args) (f : Dom α (eraseA as)) (ρ : Nat → TV α) : Prop :=
  ∀ E : Nat → TV α, (∀ j, E (j + k) = ρ j) → tev σ t E = some ⟨eraseA as, f⟩
theorem ev_step {σ : Nat → TV α} {t : T} {a : RTy} {r : Args} {f : Dom α (eraseA (.cons a r))} {ρ : Nat → TV α}
    (h : Ev σ t (lenA r + 1) (.cons a r) f ρ) (v : Dom α (erase a)) :
    Ev σ (app t (bound (lenA r))) (lenA r) r ((f : Dom α (erase a) → Dom α (eraseA r)) v) (tcons (some ⟨erase a, v⟩) ρ) := fun E e => by
  have h1 := h E fun j => by have := e (j+1); rw [show j + 1 + lenA r = j + (lenA r + 1) by omega] at this; exact this
  have h2 : E (lenA r) = some ⟨erase a, v⟩ := by have := e 0; rw [Nat.zero_add] at this; exact this
  show tapp (tev σ t E) (E (lenA r)) = _
  rw [h1, h2]; exact tapp_same (a := erase a) (b := eraseA r) f v

theorem agr_sat {σ : Nat → TV α} {p : RF} : ∀ (as : Args) {s : Action} {t : T} {ρ' ρ : Nat → TV α} {f : Dom α (eraseA as)},
    TRep s σ ρ' σ ρ → Ev σ t (lenA as) as f ρ' →
    (sat S σ (allN as (.iff (rapply (undN (lenA as) s) p) (.atom (sp (lenA as) t)))) ρ' ↔ agr S as (sat S σ p) f ρ)
  | .nil, s, t, ρ', ρ, f, h, e => by
    refine (iff_sat σ _ _ _).trans (iff_congr (sat_apply p h) ?_)
    show taccepts (tev σ t ρ') ↔ _
    rw [e ρ' fun _ => rfl]; exact .rfl
  | .cons a r, s, t, ρ', ρ, f, h, e =>
    forall_congr' fun v => imp_congr .rfl (agr_sat r (h.under _) (ev_step e v))
theorem coF_sat {σ : Nat → TV α} : ∀ (as : Args) {t u : T} {ρ : Nat → TV α} {f g : Dom α (eraseA as)},
    Ev σ t (lenA as) as f ρ → Ev σ u (lenA as) as g ρ →
    (sat S σ (allN as (.iff (.atom (sp (lenA as) t)) (.atom (sp (lenA as) u)))) ρ ↔ coF S as f g)
  | .nil, t, u, ρ, f, g, h, e => by
    refine (iff_sat σ _ _ _).trans ?_
    show (taccepts (tev σ t ρ) ↔ taccepts (tev σ u ρ)) ↔ _
    rw [e ρ fun _ => rfl, h ρ fun _ => rfl]; exact .rfl
  | .cons a r, t, u, ρ, f, g, h, e => forall_congr' fun v => imp_congr .rfl (coF_sat r (ev_step h v) (ev_step e v))

theorem ev_bound {σ : Nat → TV α} {as : Args} {f : Dom α (eraseA as)} {ρ : Nat → TV α} :
    Ev σ (bound (lenA as)) (lenA as) as f (tcons (some ⟨eraseA as, f⟩) ρ) := fun E e => by
  have := e 0; rw [Nat.zero_add] at this; exact this

theorem compN_sat {as : Args} {n : Nat} {p : RF} (σ ρ : Nat → TV α) :
    sat S σ (compN as n p) ρ ↔ ∃ f : Dom α (eraseA as), S (.pred as n) f ∧ agr S as (sat S σ p) f ρ :=
  exists_congr fun _ => and_congr .rfl (agr_sat as ⟨fun _ => rfl, fun _ => rfl⟩ ev_bound)
theorem redN_sat {as : Args} {y : Nat} {σ : Nat → TV α} {φ : Dom α (eraseA as)} (e : σ y = some ⟨eraseA as, φ⟩) (ρ : Nat → TV α) :
    sat S σ (redN as y) ρ ↔ ∃ f : Dom α (eraseA as), S (.pred as (maxOrder as + 1)) f ∧ coF S as φ f :=
  exists_congr fun _ => and_congr .rfl (coF_sat as (fun _ _ => e) ev_bound)

/-- Full domains validate comprehension and reducibility at every arity. -/
theorem full_compN : ∀ u, CompN G u → Holds (Full (α := α)) G u := by
  rintro _ ⟨_⟩ σ _ ρ; exact (compN_sat σ ρ).mpr ⟨cur _ _ ρ, trivial, agr_cur _ _ _⟩
theorem full_redN : ∀ u, RedN G u → Holds (Full (α := α)) G u := by
  rintro _ ⟨hy⟩ σ m ρ
  obtain ⟨φ, _, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, trivial, coF_refl _ _⟩

/-! ## 3. Permutations acting on every type -/

/-- A map with its inverse. -/
structure Pm (α : Type) where
  f : α → α
  b : α → α
namespace Pm
def symm (p : Pm α) : Pm α := ⟨p.b, p.f⟩
def mul (p q : Pm α) : Pm α := ⟨fun x => p.f (q.f x), fun x => q.b (p.b x)⟩
structure Ok (p : Pm α) : Prop where
  fb : ∀ x, p.f (p.b x) = x
  bf : ∀ x, p.b (p.f x) = x
theorem Ok.symm {p : Pm α} (h : Ok p) : Ok p.symm := ⟨h.bf, h.fb⟩
theorem Ok.fix {p : Pm α} (h : Ok p) {x : α} (e : p.f x = x) : p.symm.f x = x := by
  have := h.bf x; rw [e] at this; exact this
end Pm

def mv : (k : Ty) → Pm α → Dom α k → Dom α k
  | .ind, p => p.f
  | .prop, _ => id
  | .arr a b, p => fun (f : Dom α a → Dom α b) (x : Dom α a) => mv b p (f (mv a p.symm x))
theorem mv_symm : ∀ (k : Ty) {p : Pm α}, p.Ok → ∀ v : Dom α k, mv k p (mv k p.symm v) = v
  | .ind, _, h, v => h.fb v
  | .prop, _, _, _ => rfl
  | .arr a b, p, h, f => funext fun x => by
    show mv b p (mv b p.symm ((f : Dom α a → Dom α b) (mv a p (mv a p.symm x)))) = _
    rw [mv_symm b h, mv_symm a h]
theorem symm_mv (k : Ty) {p : Pm α} (h : p.Ok) (v : Dom α k) : mv k p.symm (mv k p v) = v := mv_symm k h.symm v
theorem mv_mul : ∀ (k : Ty) (p q : Pm α) (v : Dom α k), mv k (p.mul q) v = mv k p (mv k q v)
  | .ind, _, _, _ => rfl
  | .prop, _, _, _ => rfl
  | .arr a b, p, q, f => funext fun x => by
    show mv b (p.mul q) ((f : Dom α a → Dom α b) (mv a (q.symm.mul p.symm) x)) = _
    rw [mv_mul b, mv_mul a]; rfl

/-- A group of permutations. -/
structure Grp (H : Pm α → Prop) : Prop where
  ok : ∀ p, H p → p.Ok
  symm : ∀ p, H p → H p.symm
  mul : ∀ p q, H p → H q → H (p.mul q)
/-- v is unchanged by every member of H that fixes the individuals in A. -/
def SuppBy (H : Pm α → Prop) (A : List α) (k : Ty) (v : Dom α k) : Prop := ∀ i, H i → (∀ x ∈ A, i.f x = x) → mv k i v = v
abbrev Supp (H : Pm α → Prop) (k : Ty) (v : Dom α k) : Prop := ∃ A, SuppBy H A k v

variable {H : Pm α → Prop}

theorem supp_mv (g : Grp H) {p : Pm α} (hp : H p) {k : Ty} {v : Dom α k} (s : Supp H k v) : Supp H k (mv k p v) := by
  obtain ⟨A, s⟩ := s
  refine ⟨A.map p.f, fun q hq f => ?_⟩
  have := s _ (g.mul _ _ (g.symm p hp) (g.mul q p hq hp)) fun x hx => by
    show p.b (q.f (p.f x)) = x
    rw [f _ (List.mem_map.mpr ⟨x, hx, rfl⟩), (g.ok p hp).bf]
  rw [mv_mul, mv_mul] at this
  have := congrArg (mv k p) this
  rwa [mv_symm k (g.ok p hp)] at this
theorem mv_default (x : α) : ∀ (k : Ty) (p : Pm α), p.f x = x → p.b x = x → mv k p (dom_default x k) = dom_default x k
  | .ind, _, h, _ => h
  | .prop, _, _, _ => rfl
  | .arr _ b, p, h, h' => funext fun _ => mv_default x b p h h'
theorem supp_default (g : Grp H) (x : α) (k : Ty) : SuppBy H [x] k (dom_default x k) := fun i hi f =>
  mv_default x k i (f x (.head _)) ((g.ok i hi).fix (f x (.head _)))

/-! ## 4. Invariance of matrices -/

def Moved (i : Pm α) (B : RCtx) (ρ ρ' : Nat → TV α) : Prop := ∀ j a, B j = some a →
  ∃ v, ρ j = some ⟨erase a, v⟩ ∧ ρ' j = some ⟨erase a, mv (erase a) i v⟩
/-- The names below N of order at most K denote values that i leaves unchanged. -/
def Fixed (i : Pm α) (G : RCtx) (σ : Nat → TV α) (N K : Nat) : Prop := ∀ y < N, ∀ a, G y = some a → order a ≤ K →
  ∃ v, σ y = some ⟨erase a, v⟩ ∧ mv (erase a) i v = v

theorem moved_push {i : Pm α} {B : RCtx} {ρ ρ' : Nat → TV α} (h : Moved i B ρ ρ') {a : RTy} (v : Dom α (erase a)) :
    Moved i (rpush a B) (tcons (some ⟨erase a, v⟩) ρ) (tcons (some ⟨erase a, mv (erase a) i v⟩) ρ') := fun j b e => by
  cases j with
  | zero => cases e; exact ⟨v, rfl, rfl⟩
  | succ j => exact h j b e

theorem mv_term {i : Pm α} (inv : i.Ok) {B : RCtx} {σ ρ ρ' : Nat → TV α} {N K : Nat} (c : Fixed i G σ N K) (r : Moved i B ρ ρ')
    {t : T} {a : RTy} (h : RHas G B t a) (n : topT t ≤ N) (o : ordT G B t ≤ K) :
    ∃ v, tev σ t ρ = some ⟨erase a, v⟩ ∧ tev σ t ρ' = some ⟨erase a, mv (erase a) i v⟩ := by
  induction h with
  | @var y a e =>
    obtain ⟨v, hv, s⟩ := c y (by simp [topT] at n; omega) a e (by simpa [ordT, look, e] using o)
    exact ⟨v, hv, by rw [s]; exact hv⟩
  | @idx j a e => exact r j a e
  | @ap f u a s l hf hu ih jh =>
    obtain ⟨v, h1, h2⟩ := ih (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o)
    obtain ⟨x, k1, k2⟩ := jh (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o)
    refine ⟨(v : Dom α (erase a) → Dom α (eraseA s)) x, ?_, ?_⟩
    · show tapp (tev σ f ρ) (tev σ u ρ) = _
      rw [h1, k1]; exact tapp_same (a := erase a) (b := eraseA s) v x
    · show tapp (tev σ f ρ') (tev σ u ρ') = _
      rw [h2, k2]
      refine (tapp_same (a := erase a) (b := eraseA s) (mv (.arr (erase a) (eraseA s)) i v) (mv (erase a) i x)).trans ?_
      show some (⟨eraseA s, mv (eraseA s) i ((v : Dom α (erase a) → Dom α (eraseA s)) (mv (erase a) i.symm (mv (erase a) i x)))⟩ : (k : Ty) × Dom α k) = _
      rw [symm_mv _ inv]; rfl

/-- **A matrix cannot tell a tuple from its image** under a permutation that
    fixes its parameters, if the domains it quantifies over are closed under it. -/
theorem mv_form {i : Pm α} (inv : i.Ok) {σ : Nat → TV α} {N K : Nat} (c : Fixed i G σ N K)
    (cl : ∀ a, order a < K → ∀ v, S a v → S a (mv (erase a) i v) ∧ S a (mv (erase a) i.symm v)) (p : RF) :
    ∀ {B : RCtx} {ρ ρ' : Nat → TV α}, Moved i B ρ ρ' → RTyped G B p → top p ≤ N → ordF G B p ≤ K → (sat S σ p ρ ↔ sat S σ p ρ') := by
  induction p with
  | atom t =>
    rintro B ρ ρ' r ⟨l, h⟩ n o
    obtain ⟨v, h1, h2⟩ := mv_term inv c r h n o
    show taccepts (tev σ t ρ) ↔ taccepts (tev σ t ρ')
    rw [h1, h2]; exact .rfl
  | neg _ ih => exact fun r h n o => not_congr (ih r h n o)
  | disj _ _ ih jh =>
    exact fun r h n o => or_congr (ih r h.1 (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o))
      (jh r h.2 (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o))
  | bind q a p ih =>
    intro B ρ ρ' r h n o
    have o1 : order a < K := Nat.le_trans (Nat.le_max_left _ _) o
    have step := fun v => ih (moved_push r (a := a) v) h.2 n (Nat.le_trans (Nat.le_max_right _ _) o)
    cases q with
    | univ =>
      refine ⟨fun k v s => ?_, fun k v s => (step v).mpr (k _ (cl a o1 v s).1)⟩
      have := (step (mv _ i.symm v)).mp (k _ (cl a o1 v s).2)
      rwa [mv_symm _ inv] at this
    | exist =>
      refine ⟨fun ⟨v, s, k⟩ => ⟨_, (cl a o1 v s).1, (step v).mp k⟩, fun ⟨v, s, k⟩ => ⟨_, (cl a o1 v s).2, (step _).mpr ?_⟩⟩
      rwa [mv_symm _ inv]

theorem mv_cur {i : Pm α} (inv : i.Ok) {P : (Nat → TV α) → Prop} : ∀ (as : Args) {B : RCtx} {ρ ρ' : Nat → TV α},
    (∀ {E E'}, Moved i (pushN as B) E E' → (P E ↔ P E')) → Moved i B ρ ρ' → mv (eraseA as) i (cur as P ρ) = cur as P ρ'
  | .nil, _, _, _, h, r => propext (h r)
  | .cons a s, B, ρ, ρ', h, r => funext fun x => by
    show mv (eraseA s) i (cur s P (tcons (some ⟨erase a, mv (erase a) i.symm x⟩) ρ)) = cur s P (tcons (some ⟨erase a, x⟩) ρ')
    have := moved_push r (a := a) (mv (erase a) i.symm x)
    rw [mv_symm _ inv] at this
    exact mv_cur inv s h this

/-- One finite list of individuals serves all names below a bound. -/
theorem coverH {σ : Nat → TV α} (m : RMod S G σ) {K : Nat} (hs : ∀ as n, n ≤ K → ∀ v, S (.pred as n) v → Supp H (eraseA as) v) :
    ∀ N, ∃ A : List α, ∀ i, H i → (∀ x ∈ A, i.f x = x) → Fixed i G σ N K
  | 0 => ⟨[], fun _ _ _ y h => absurd h (Nat.not_lt_zero y)⟩
  | N+1 => by
    obtain ⟨A, k⟩ := coverH m hs N
    have grow : (∃ M : List α, ∀ i, H i → (∀ x ∈ M, i.f x = x) → ∀ a, G N = some a → order a ≤ K →
        ∃ v, σ N = some ⟨erase a, v⟩ ∧ mv (erase a) i v = v) → ∃ A : List α, ∀ i, H i → (∀ x ∈ A, i.f x = x) → Fixed i G σ (N+1) K := by
      rintro ⟨M, new⟩
      refine ⟨A ++ M, fun i hi f y hy a e o => ?_⟩
      by_cases c : y = N
      · subst c; exact new i hi (fun x hx => f x (List.mem_append_right _ hx)) a e o
      · exact k i hi (fun x hx => f x (List.mem_append_left _ hx)) y (by omega) a e o
    apply grow
    cases e : G N with
    | none => exact ⟨[], fun _ _ _ a h => by cases h⟩
    | some a =>
      obtain ⟨v, s, hv⟩ := m N a e
      cases a with
      | ind => exact ⟨[v], fun i _ f b h _ => by cases h; exact ⟨v, hv, f v (.head _)⟩⟩
      | pred as n =>
        by_cases o : n ≤ K
        · obtain ⟨M, s⟩ := hs as n o v s
          exact ⟨M, fun i hi f b h _ => by cases h; exact ⟨v, hv, s i hi f⟩⟩
        · exact ⟨[], fun _ _ _ b h k => by cases h; exact absurd k o⟩

/-- **The function defined by an admissible matrix is supported.** -/
theorem cur_supp (g : Grp H) {σ : Nat → TV α} (m : RMod S G σ) {K : Nat} (hs : ∀ as n, n ≤ K → ∀ v, S (.pred as n) v → Supp H (eraseA as) v)
    (cl : ∀ i, H i → ∀ a, order a < K → ∀ v, S a v → S a (mv (erase a) i v)) {as : Args} {n : Nat} {p : RF} (h : AdmissibleN G as n p)
    (hn : n ≤ K) (ρ : Nat → TV α) : Supp H (eraseA as) (cur as (sat S σ p) ρ) := by
  obtain ⟨A, c⟩ := coverH m hs (top p)
  refine ⟨A, fun i hi f => mv_cur (g.ok i hi) as (B := rnil) (fun r => ?_) (fun _ _ e => by cases e)⟩
  exact mv_form (g.ok i hi) (c i hi f) (fun a o v s => ⟨cl i hi a o v s, cl _ (g.symm i hi) a o v s⟩) p r h.ty (Nat.le_refl _) (Nat.le_trans h.ord hn)

/-! ## 5. Functions of order at most K supported, the others arbitrary -/

theorem ok_grp : Grp (Pm.Ok (α := α)) where
  ok _ h := h
  symm _ h := h.symm
  mul p q hp hq := ⟨fun x => by show p.f (q.f (q.b (p.b x))) = x; rw [hq.fb, hp.fb], fun x => by show q.b (p.b (p.f (q.f x))) = x; rw [hp.bf, hq.bf]⟩

def SymK (K : Nat) : RPart Nat
  | .ind, _ => True
  | .pred as n, v => n ≤ K → Supp Pm.Ok (eraseA as) v

theorem symK_default (K : Nat) (a : RTy) : SymK K a (dom_default 0 (erase a)) := by
  cases a with
  | ind => trivial
  | pred as n => exact fun _ => ⟨[0], supp_default ok_grp 0 _⟩
/-- Any value of the type of y is taken by y in some model-compatible assignment. -/
theorem sym_assign {S : RPart Nat} (hd : ∀ a b, G b = some a → S a (dom_default 0 (erase a))) {y : Nat} {a : RTy} (hy : G y = some a) {v : Dom Nat (erase a)} (hv : S a v) :
    ∃ σ : Nat → TV Nat, RMod S G σ ∧ σ y = some ⟨erase a, v⟩ := by
  have base : RMod S G fun i => match G i with | some a => some ⟨erase a, dom_default 0 _⟩ | none => none :=
    fun i b e => ⟨dom_default 0 _, hd b i e, by simp [e]⟩
  exact ⟨_, rmod_update hv base hy, by simp [tupdate]⟩
theorem symK_closed (K : Nat) (i : Pm Nat) (hi : i.Ok) (a : RTy) (v : Dom Nat (erase a)) (h : SymK K a v) : SymK K a (mv (erase a) i v) := by
  cases a with
  | ind => trivial
  | pred as n => exact fun k => supp_mv ok_grp hi (h k)

/-- **Comprehension of every arity and order holds in every `SymK K`.** -/
theorem symK_comp (K : Nat) : ∀ u, CompN G u → Holds (SymK K) G u := by
  rintro _ ⟨h⟩ σ m ρ
  exact (compN_sat σ ρ).mpr ⟨_, fun hn => cur_supp ok_grp m (fun _ _ k _ s => s k) (fun i hi a _ => symK_closed K i hi a) h hn ρ, agr_cur _ _ _⟩

/-! ## 6. Individuals inside every type that reaches them -/

mutual
/-- Some argument, or argument of an argument, …, is an individual. -/
def Reach : RTy → Prop
  | .ind => True
  | .pred as _ => ReachA as
def ReachA : Args → Prop
  | .nil => False
  | .cons a r => Reach a ∨ ReachA r
end

def cst : (r : Args) → Prop → Dom α (eraseA r)
  | .nil, p => p
  | .cons _ r, p => fun _ => cst r p
theorem mv_cst (i : Pm α) (p : Prop) : ∀ r, mv (eraseA r) i (cst r p) = cst r p
  | .nil => rfl
  | .cons _ r => funext fun _ => mv_cst i p r
/-- Fill every place with the default. -/
def fill (x : α) : (r : Args) → Dom α (eraseA r) → Prop
  | .nil, p => p
  | .cons a r, f => fill x r ((f : Dom α (erase a) → Dom α (eraseA r)) (dom_default x (erase a)))
theorem fill_cst (x : α) (p : Prop) : ∀ r, fill x r (cst r p) = p
  | .nil => rfl
  | .cons _ r => fill_cst x p r
theorem fill_mv (x : α) {i : Pm α} (h : i.Ok) (f : i.f x = x) : ∀ (r : Args) (v : Dom α (eraseA r)), fill x r (mv (eraseA r) i v) = fill x r v
  | .nil, _ => rfl
  | .cons a r, v => by
    show fill x r (mv (eraseA r) i ((v : Dom α (erase a) → Dom α (eraseA r)) (mv (erase a) i.symm (dom_default x (erase a))))) = _
    rw [mv_default x (erase a) i.symm (h.fix f) f]
    exact fill_mv x h f r _

/-- An equivariant copy of the individuals in a type. -/
def Copy (H : Pm α → Prop) (k : Ty) : Prop := ∃ e : α → Dom α k, (∀ i, H i → ∀ x, mv k i (e x) = e (i.f x)) ∧ ∀ x y, e x = e y → x = y
mutual
theorem copy_all (g : Grp H) (d : α) : (a : RTy) → Reach a → Copy H (erase a)
  | .ind, _ => ⟨id, fun _ _ _ => rfl, fun _ _ h => h⟩
  | .pred as _, h => copy_args g d as h
theorem copy_args (g : Grp H) (d : α) : (as : Args) → ReachA as → Copy H (eraseA as)
  | .nil, h => h.elim
  | .cons a r, .inl h => by
    obtain ⟨e, eq, inj⟩ := copy_all g d a h
    refine ⟨fun x => fun v : Dom α (erase a) => cst r (v = e x), fun i hi x => funext fun v => ?_, fun x y h => ?_⟩
    · show mv (eraseA r) i (cst r (mv (erase a) i.symm v = e x)) = cst r (v = e (i.f x))
      rw [mv_cst]
      refine congrArg (cst r) (propext ⟨fun h => ?_, fun h => ?_⟩)
      · rw [← eq i hi, ← h, mv_symm _ (g.ok i hi)]
      · rw [h, ← eq i hi, symm_mv _ (g.ok i hi)]
    · have := congrArg (fun f : Dom α (erase a) → Dom α (eraseA r) => fill d r (f (e x))) h
      simp only [fill_cst] at this
      exact inj x y (cast this trivial)
  | .cons a r, .inr h => by
    obtain ⟨e, eq, inj⟩ := copy_args g d r h
    exact ⟨fun x => fun _ : Dom α (erase a) => e x, fun i hi x => funext fun _ => eq i hi x,
      fun x y h => inj x y (congrArg (fun f : Dom α (erase a) → Dom α (eraseA r) => f (dom_default d (erase a))) h)⟩
end

/-! ## 7. A function that no supported function is coextensive with -/

def swapF (s t : Nat) : Nat → Nat := fun x => if x = s then t else if x = t then s else x
def swap (s t : Nat) : Pm Nat := ⟨swapF s t, swapF s t⟩
theorem swap_ok (s t : Nat) : (swap s t).Ok := by
  have : ∀ x, swapF s t (swapF s t x) = x := fun x => by
    unfold swapF; by_cases h : x = s <;> by_cases k : x = t <;> by_cases l : t = s <;> simp_all
  exact ⟨this, this⟩
theorem list_bound : ∀ A : List Nat, ∃ N, ∀ x ∈ A, x < N
  | [] => ⟨0, fun _ h => (nomatch h)⟩
  | a :: A => by
    obtain ⟨N, h⟩ := list_bound A
    refine ⟨max N (a+1), fun x k => ?_⟩
    rcases List.mem_cons.mp k with k | k
    · omega
    · have := h x k; omega

theorem coF_fill {K : Nat} : ∀ (r : Args) (f g : Dom Nat (eraseA r)), coF (SymK K) r f g → (fill 0 r f ↔ fill 0 r g)
  | .nil, _, _, h => h
  | .cons a r, _, _, h => coF_fill r _ _ (h _ (symK_default K a))

theorem wild (K : Nat) : ∀ as, ReachA as → ∃ φ : Dom Nat (eraseA as), ∀ f, Supp Pm.Ok (eraseA as) f → ¬ coF (SymK K) as φ f
  | .nil, h => h.elim
  | .cons a r, .inr h => by
    obtain ⟨φ, k⟩ := wild K r h
    refine ⟨fun _ : Dom Nat (erase a) => φ, fun f ⟨A, s⟩ c => k _ ⟨0 :: A, fun i hi fx => ?_⟩ (c _ (symK_default K a))⟩
    have := congrArg (fun f : Dom Nat (erase a) → Dom Nat (eraseA r) => f (dom_default 0 (erase a))) (s i hi fun x hx => fx x (.tail _ hx))
    replace this : mv (eraseA r) i ((f : Dom Nat (erase a) → Dom Nat (eraseA r)) (mv (erase a) i.symm (dom_default 0 (erase a)))) = _ := this
    rwa [mv_default 0 (erase a) i.symm (hi.fix (fx 0 (.head _))) (fx 0 (.head _))] at this
  | .cons a r, .inl h => by
    obtain ⟨e, eq, inj⟩ := copy_all ok_grp 0 a h
    refine ⟨fun v : Dom Nat (erase a) => cst r (∃ k, v = e (2*k)), fun f ⟨A, s⟩ c => ?_⟩
    obtain ⟨N, hN⟩ := list_bound (0 :: A)
    have mem : ∀ x, SymK K a (e x) := fun x => by
      cases a with
      | ind => trivial
      | pred as n => exact fun _ => ⟨[x], fun i hi fx => (eq i hi x).trans (congrArg e (fx x (.head _)))⟩
    have at' : ∀ x, ((∃ k, e x = e (2*k)) ↔ fill 0 r ((f : Dom Nat (erase a) → Dom Nat (eraseA r)) (e x))) := fun x => by
      have := coF_fill r _ _ (c (e x) (mem x)); rwa [fill_cst] at this
    let i := swap (2*N) (2*N+1)
    have fx : ∀ x ∈ 0 :: A, i.f x = x := fun x hx => by
      have := hN x hx; show swapF _ _ x = x; unfold swapF; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have inv := congrArg (fun f : Dom Nat (erase a) → Dom Nat (eraseA r) => f (e (2*N))) (s i (swap_ok _ _) fun x hx => fx x (.tail _ hx))
    replace inv : mv (eraseA r) i ((f : Dom Nat (erase a) → Dom Nat (eraseA r)) (mv (erase a) i.symm (e (2*N)))) = f (e (2*N)) := inv
    rw [eq i.symm (swap_ok _ _).symm, show i.symm.f (2*N) = 2*N+1 by simp [i, swap, Pm.symm, swapF]] at inv
    have h1 := (at' (2*N)).mp ⟨N, rfl⟩
    rw [← inv, fill_mv 0 (swap_ok _ _) (fx 0 (.head _))] at h1
    obtain ⟨k, hk⟩ := (at' (2*N+1)).mpr h1
    have := inj _ _ hk; omega

/-- **CC-053.** Comprehension at every arity does not prove reducibility at the
    argument types as, from any order above the predicative one, whenever as
    reaches individuals. The arguments may be functions, functions of functions, … -/
theorem A_not_redN {as : Args} {y n : Nat} (hy : G y = some (.pred as n)) (hr : ReachA as) (hn : maxOrder as + 1 < n) :
    ¬ RTrace G (CompN G) (redN as y) := fun d => by
  obtain ⟨φ, k⟩ := wild (n-1) as hr
  obtain ⟨σ, m, e⟩ := sym_assign (S := SymK (n-1)) (fun a _ _ => symK_default _ a) hy (v := φ) fun h => absurd h (by omega)
  obtain ⟨f, hf, c⟩ := (redN_sat e _).mp (r_sound (S := SymK (n-1)) (symK_comp _) d σ m fun _ => none)
  exact k f (hf (by omega)) c
/-- ∗12·1 for functions of any type that reaches individuals. -/
theorem A_not_unary_high {a : RTy} {y n : Nat} (hy : G y = some (one a n)) (hr : Reach a) (hn : order a + 1 < n) :
    ¬ RTrace G (ThA G) (pm121 a y) := fun d => by
  refine A_not_redN (as := .cons a .nil) hy (.inl hr) (by show max (order a) 0 + 1 < n; omega) ?_
  rw [redN_one]; exact d.mono fun _ h => bc_sub (thA_iff.mp h)
theorem A_not_binary_high {a b : RTy} {y n : Nat} (hy : G y = some (two a b n)) (hr : Reach a ∨ Reach b) (hn : max (order a) (order b) + 1 < n) :
    ¬ RTrace G (ThA G) (pm1211 a b y) := fun d => by
  refine A_not_redN (as := .cons a (.cons b .nil)) hy (hr.imp id .inl) (by show max (order a) (max (order b) 0) + 1 < n; omega) ?_
  rw [redN_two]; exact d.mono fun _ h => bc_sub (thA_iff.mp h)

end M3

#print axioms M3.redN_one
#print axioms M3.redN_two
#print axioms M3.red_sub
#print axioms M3.red2_sub
#print axioms M3.bc_sub
#print axioms M3.agr_cur
#print axioms M3.coF_refl
#print axioms M3.ev_step
#print axioms M3.agr_sat
#print axioms M3.coF_sat
#print axioms M3.ev_bound
#print axioms M3.compN_sat
#print axioms M3.redN_sat
#print axioms M3.full_compN
#print axioms M3.full_redN
#print axioms M3.Pm.Ok.symm
#print axioms M3.Pm.Ok.fix
#print axioms M3.mv_symm
#print axioms M3.symm_mv
#print axioms M3.mv_mul
#print axioms M3.supp_mv
#print axioms M3.mv_default
#print axioms M3.supp_default
#print axioms M3.moved_push
#print axioms M3.mv_term
#print axioms M3.mv_form
#print axioms M3.mv_cur
#print axioms M3.coverH
#print axioms M3.cur_supp
#print axioms M3.ok_grp
#print axioms M3.symK_default
#print axioms M3.sym_assign
#print axioms M3.symK_closed
#print axioms M3.symK_comp
#print axioms M3.mv_cst
#print axioms M3.fill_cst
#print axioms M3.fill_mv
#print axioms M3.copy_all
#print axioms M3.copy_args
#print axioms M3.swap_ok
#print axioms M3.list_bound
#print axioms M3.coF_fill
#print axioms M3.wild
#print axioms M3.A_not_redN
#print axioms M3.A_not_unary_high
#print axioms M3.A_not_binary_high
