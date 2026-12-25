import Research.M3.DescriptionMeta
/-
CC-105 · Scope and uniqueness: a suite of cases, for and against.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

Each `pos_…` is a theorem of the historical calculus and each `neg_…` says that a formula
is *not* one, whatever comprehension and reducibility are taken (`c`, `r`, `ks` are free).
The negative cases are read off the structure `Tagged`, with two individuals, in which
all of them hold. If a change of ∗14·01 made one of the statements false, this file would
no longer compile. `Descriptions` has three more: `nonexistence`, `nonuniqueness`,
`no_excluded_middle`.

  case                      for                              against
  primary, secondary        pos_primary                      nonexistence, nonuniqueness
  failed existence          pos_false_of_nothing             neg_exists, neg_reflexive
  two things have φ         pos_unique                       neg_existence_only
  ∨, ⊃, (y)                 pos_or, pos_all                  neg_imp
  nested descriptions       pos_nested                       neg_nested
  negation twice            pos_not_not                      neg_not_not
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}

abbrev atm (f : Nat) : RF := .atom (app (free f) (bound 0))

section Positive
variable (rich : Rich G) (cl : Closed Predicative G Ax) (pa : Predicative a) {φ ψ χ : RF} (hφ : QTyped Predicative G (rpush a rnil) φ) (hχ : QTyped Predicative G (rpush a rnil) χ)
include rich cl pa hφ hχ
/-- [(ιx)(φx)] . ∼χ(ιx)(φx) .⊃. ∼{[(ιx)(φx)] . χ(ιx)(φx)}, ∗13·16 and ∗13·101 being given. -/
theorem pos_primary (s : HSymm G Ax a) (sχ : HSubs G Ax a χ) : DThm G Ax (.imp (primNeg a φ χ) (secNeg a φ χ)) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  rw [d_imp]
  rintro ⟨b, hb, k, n⟩ ⟨c, hc, l, t⟩
  have e : M.same a c b := (k c hc).mp ((l c hc).mpr (same_refl c))
  exact n (R hc hb e t)
/-- Nothing is true of (ιx)(φx) if nothing has φ. -/
theorem pos_false_of_nothing : DThm G Ax (.imp (.base (.all a (.neg φ))) (.neg (.scope a (.base φ) (.base χ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  rw [d_imp]
  rintro h ⟨b, hb, k, _⟩
  exact h b hb ((k b hb).mpr (same_refl b))
/-- If two different things have φ, nothing is true of (ιx)(φx). -/
theorem pos_unique (s : HSymm G Ax a) {x y : Nat} (hx : G x = some a) (hy : G y = some a) : DThm G Ax (.imp (.base (.conj (.conj (rat x φ) (rat y φ)) (.neg (ident' a x y)))) (.neg (.scope a (.base φ) (.base χ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  rw [d_imp, d_base, tru_conj, tru_conj, tru_open, tru_open]
  rintro ⟨⟨p, q⟩, n⟩ ⟨b, hb, k, _⟩
  have x' := m x _ hx; have y' := m y _ hy
  exact n ((tru_identT _ _ _ _).mpr (same_trans ((k _ x').mp p) (S y' hb ((k _ y').mp q))))
/-- ∨ and the scope of a description. -/
theorem pos_or (hψ : QTyped Predicative G (rpush a rnil) ψ) : DThm G Ax (.iff (.scope a (.base φ) (.disj (.base χ) (.base ψ))) (.disj (.scope a (.base φ) (.base χ)) (.scope a (.base φ) (.base ψ)))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  rw [d_iff]
  exact ⟨fun ⟨b, hb, k, t⟩ => t.imp (fun t => ⟨b, hb, k, t⟩) fun t => ⟨b, hb, k, t⟩, fun h => h.elim (fun ⟨b, hb, k, t⟩ => ⟨b, hb, k, .inl t⟩) fun ⟨b, hb, k, t⟩ => ⟨b, hb, k, .inr t⟩⟩
omit hχ in
/-- [(ιx)(φx)] : (y) . θ(x,y) :⊃: (y) : [(ιx)(φx)] . θ(x,y), φ not containing y. -/
theorem pos_all (pb : Predicative b) {θ : RF} (hθ : QTyped Predicative G (rpush b (rpush a rnil)) θ) :
    DThm G Ax (.imp (.scope a (.base φ) (.bind .univ b (.base θ))) (.bind .univ b (.scope a (.base (lift1 φ)) (.base (exch θ))))) := by
  have t1 : DTyped G rnil (.scope a (.base φ) (.bind .univ b (.base θ))) := ⟨pa, hφ, pb, hθ⟩
  have t2 : DTyped G rnil (.bind .univ b (.scope a (.base (lift1 φ)) (.base (exch θ)))) := ⟨pb, pa, q_lift hφ b, q_swap hθ⟩
  refine d_valid rich cl ⟨t1, t2⟩ fun M v σ m ρ => ?_
  rw [d_imp]
  rintro ⟨u, hu, k, t⟩ y hy
  exact ⟨u, hu, fun x hx => (tru_lift1 _ _ _ _ _).trans (k x hx), (tru_swap _ _ _ _ _).mpr (t y hy)⟩
omit hχ in
/-- A description in the condition of another: E!(ιx){x = (ιy)(φy)} gives E!(ιy)(φy), the
    inner one having the smallest scope. -/
theorem pos_nested : DThm G Ax (.imp (.E a (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0))))) (.E a (.base φ))) := by
  have t1 : DTyped G rnil (.E a (.scope a (.base (lift1 φ)) (.base (identT a (bound 1) (bound 0))))) := ⟨pa, pa, q_lift hφ a, q_ident pa (.idx rfl) (.idx rfl)⟩
  have t2 : DTyped G rnil (.E a (.base φ)) := ⟨pa, hφ⟩
  refine d_valid rich cl ⟨t1, t2⟩ fun M v σ m ρ => ?_
  rw [d_imp]
  rintro ⟨u, hu, k⟩
  obtain ⟨c, hc, l, _⟩ := (k u hu).mpr (same_refl u)
  exact ⟨c, hc, fun x hx => (tru_lift1 _ _ _ _ _).symm.trans (l x hx)⟩
/-- ∼{[(ιx)(φx)] . ∼χ(ιx)(φx)} follows from [(ιx)(φx)] . χ(ιx)(φx). -/
theorem pos_not_not (s : HSymm G Ax a) (sχ : HSubs G Ax a χ) : DThm G Ax (.imp (.scope a (.base φ) (.base χ)) (.neg (primNeg a φ χ))) := by
  refine d_valid rich cl (by typ) fun M v σ m ρ => ?_
  have S := fun {u w} => @symm_sem G Ax a M rich pa s v σ m ρ u w
  have R := fun {u w} => @subs_sem G Ax a M rich pa _ sχ v σ m ρ u w
  rw [d_imp]
  rintro ⟨c, hc, l, t⟩ ⟨b, hb, k, n⟩
  exact n (R hc hb ((k c hc).mp ((l c hc).mpr (same_refl c))) t)
end Positive

section Negative
variable {f g : Nat} (hf : G f = some (one .ind 1)) (hg : G g = some (one .ind 1)) (ne : f ≠ g) (c : CompMode) (r : RedMode) (ks : List Nat)
include hf hg ne
/-- What a derivable formula says in `Tagged`, f and g having the extensions P and R. -/
theorem read (P R : Bool → Prop) {d : DF} (h : DThm G (Hist G c r ks) d) : ∃ σ : Nat → TObj, (∀ ρ, dtru Tagged σ d ρ) ∧
    ∀ ρ : Nat → TObj, (∀ b, Tagged.the .ind (fun x => dtru Tagged σ (.base (atm f)) (scons x ρ)) ⟨.ind, b⟩ ↔ ∀ x, P x ↔ x = b) ∧ ∀ b, dtru Tagged σ (.base (atm g)) (scons ⟨.ind, b⟩ ρ) ↔ R b := by
  obtain ⟨σ, m, k⟩ := tagged_assign hf hg ne P R
  refine ⟨σ, d_sound h (tagged_all c r ks) m, fun ρ => ⟨fun b => ?_, fun b => (k ρ b).2⟩⟩
  have same : ∀ x, Tagged.same .ind ⟨.ind, x⟩ ⟨.ind, b⟩ ↔ x = b := fun x => (tagged_same (a := .ind) ⟨x, rfl⟩ ⟨b, rfl⟩).trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => e ▸ rfl⟩
  constructor
  · intro h x
    exact (k ρ x).1.symm.trans ((h ⟨.ind, x⟩ ⟨x, rfl⟩).trans (same x))
  · rintro h _ ⟨x, rfl⟩
    exact ((k ρ x).1.trans (h x)).trans (same x).symm
def ρ0 : Nat → TObj := fun _ => ⟨.ind, true⟩
/-- E!(ιx)(φx) is not a theorem. -/
theorem neg_exists : ¬ DThm G (Hist G c r ks) (.E .ind (.base (atm f))) := fun h => by
  obtain ⟨σ, t, k⟩ := read hf hg ne c r ks (fun _ => False) (fun _ => True) h
  obtain ⟨_, ⟨b, rfl⟩, e⟩ := t ρ0
  exact (((k ρ0).1 b).mp e b).mpr rfl
/-- (ιx)(φx) = (ιx)(φx) is not a theorem: PM, after ∗14·28. -/
theorem neg_reflexive : ¬ DThm G (Hist G c r ks) (.scope .ind (.base (atm f)) (.base (identT .ind (bound 0) (bound 0)))) := fun h => by
  obtain ⟨σ, t, k⟩ := read hf hg ne c r ks (fun _ => False) (fun _ => True) h
  obtain ⟨_, ⟨b, rfl⟩, e, _⟩ := t ρ0
  exact (((k ρ0).1 b).mp e b).mpr rfl
/-- (∃x) . φx does not give E!(ιx)(φx): two things may have φ. -/
theorem neg_existence_only : ¬ DThm G (Hist G c r ks) (.imp (.base (.ex .ind (atm f))) (.E .ind (.base (atm f)))) := fun h => by
  obtain ⟨σ, m, k⟩ := tagged_assign hf hg ne (fun _ => True) (fun _ => True)
  have t := (d_imp _ _ _ _).mp (d_sound h (tagged_all c r ks) m ρ0) ⟨⟨.ind, true⟩, ⟨true, rfl⟩, (k _ _).1.mpr trivial⟩
  obtain ⟨_, ⟨b, rfl⟩, e⟩ := t
  have e1 := (tagged_same (a := .ind) ⟨_, rfl⟩ ⟨b, rfl⟩).mp ((e ⟨.ind, true⟩ ⟨_, rfl⟩).mp ((k _ _).1.mpr trivial))
  have e2 := (tagged_same (a := .ind) ⟨_, rfl⟩ ⟨b, rfl⟩).mp ((e ⟨.ind, false⟩ ⟨_, rfl⟩).mp ((k _ _).1.mpr trivial))
  exact tagged_inds.2.2 (e1.trans e2.symm)
/-- χ(ιx)(φx) .⊃. χ(ιx)(φx) with the two scopes separate does not give the one with a
    single, larger scope. -/
theorem neg_imp : ¬ DThm G (Hist G c r ks) (.imp (.imp (.scope .ind (.base (atm f)) (.base (atm g))) (.scope .ind (.base (atm f)) (.base (atm g)))) (.scope .ind (.base (atm f)) (.imp (.base (atm g)) (.base (atm g))))) := fun h => by
  obtain ⟨σ, t, k⟩ := read hf hg ne c r ks (fun _ => False) (fun _ => True) h
  obtain ⟨_, ⟨b, rfl⟩, e, _⟩ := (d_imp _ _ _ _).mp (t ρ0) ((d_imp _ _ _ _).mpr id)
  exact (((k ρ0).1 b).mp e b).mpr rfl
/-- ∼{[(ιx)(φx)] . ∼χ(ιx)(φx)} does not give [(ιx)(φx)] . χ(ιx)(φx). -/
theorem neg_not_not : ¬ DThm G (Hist G c r ks) (.imp (.neg (primNeg .ind (atm f) (atm g))) (.scope .ind (.base (atm f)) (.base (atm g)))) := fun h => by
  obtain ⟨σ, t, k⟩ := read hf hg ne c r ks (fun _ => False) (fun _ => True) h
  obtain ⟨_, ⟨b, rfl⟩, e, _⟩ := (d_imp _ _ _ _).mp (t ρ0) fun ⟨b, hb, e, _⟩ => by obtain ⟨b, rfl⟩ := hb; exact (((k ρ0).1 b).mp e b).mpr rfl
  exact (((k ρ0).1 b).mp e b).mpr rfl
/-- A description under a negation in the condition of a proposition: "nothing is the φ",
    (x) . ∼{x = (ιy)(φy)}, does not give E!(ιy)(φy). An empty description does not make
    the proposition containing it false. -/
theorem neg_nested : ¬ DThm G (Hist G c r ks) (.imp (.bind .univ .ind (.neg (.scope .ind (.base (lift1 (atm f))) (.base (identT .ind (bound 1) (bound 0)))))) (.E .ind (.base (atm f)))) := fun h => by
  obtain ⟨σ, t, k⟩ := read hf hg ne c r ks (fun _ => False) (fun _ => True) h
  obtain ⟨_, ⟨b, rfl⟩, e⟩ := (d_imp _ _ _ _).mp (t ρ0) fun u _ => fun ⟨b, hb, e, _⟩ => by
    obtain ⟨b, rfl⟩ := hb
    have e' : Tagged.the .ind (fun x => dtru Tagged σ (.base (atm f)) (scons x ρ0)) ⟨.ind, b⟩ := fun x hx => (tru_lift1 _ _ _ _ _).symm.trans (e x hx)
    exact (((k ρ0).1 b).mp e' b).mpr rfl
  exact (((k ρ0).1 b).mp e b).mpr rfl
end Negative
end M3

#print axioms M3.pos_primary
#print axioms M3.pos_false_of_nothing
#print axioms M3.pos_unique
#print axioms M3.pos_or
#print axioms M3.pos_all
#print axioms M3.pos_nested
#print axioms M3.pos_not_not
#print axioms M3.read
#print axioms M3.neg_exists
#print axioms M3.neg_reflexive
#print axioms M3.neg_existence_only
#print axioms M3.neg_imp
#print axioms M3.neg_not_not
#print axioms M3.neg_nested
