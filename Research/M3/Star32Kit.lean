import Research.M3.Star31
/-
∗32 · Tools: relations of which one argument is itself a class or a relation, by ∗21·08·081.
Experimental, AI-drafted, provisional. Codex's review of 30 December 2026 read this file and the records of ∗32, without running Lean; nothing here is independently verified.

In "αR⃗y" the first argument is a class, and in "A sg R" the first is a relation of classes to terms and the second a relation. ∗21·08 defines

  f{R̂Ŝψ(R,S)} .=:. (∃φ) :. ψ(R,S) .≡_{R,S}. φ!(R,S) :. f{φ!(R̂,Ŝ)},

and "ψ(R,S)" and "φ!(R,S)" are there propositions about relations, that is by ∗21·01 of the form f{x̂ŷχ!(x,y)}. What this asks for depends only on which
of the arguments are classes. So an operator `S` on functions says it: `S p` is p with each argument that is a class put in by ∗20·01 (∗21·01).

  `id`          no argument is a class: ∗20·01, ∗21·01 themselves
  `S1 as`       a class (relation) and a term:       [α] p(α,y)
  `S2 S cs ds`  a relation of the kind of `S` and a relation:   [A] : [R] . p(A,R)

  `ClS S cs p f`   f{K},  K being the relation determined by p: ∗20·01, ∗21·01, ∗21·08
  `CoS S cs p q`   ψ(R,S) .≡_{R,S}. χ(R,S)          `EqS S cs p q`  K = L
  `IotaS S cs u h` [(ιK)(uK)] . h(ιK)(uK), ∗20·072, ∗21·072
  `memVV as p`     αKy as a function of α and y, by ∗21·08·081

§3 is ∗20·15 ·43 (∗21·15 ·43), §4 is ∗14 and ∗30 for descriptions of such things, §5 is ∗21·3 for them. PM quote all these by the
numbers of the originals (p. 206).
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx} {Ax : RF → Prop} {a b : RTy}
local notation "Pr" => QTrace Predicative
local notation "OK" => QOk Predicative
local notation "TY" => QTyped Predicative

/-! ## 1. Definitions -/

/-- α takes the place of the first variable, and is next within. -/
def rotA : Action := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+3)⟩
def keep2 : Action := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+4)⟩
/-- "ψ(R,S) .≡_{R,S}. χ(R,S)". -/
abbrev CoS (S : RF → RF) (cs : Args) (p q : RF) : RF := allN cs (.iff (S p) (S q))
/-- "ψ(R,S) .≡_{R,S}. φ!(R,S)", φ being the loose variable. -/
abbrev fitS (S : RF → RF) (cs : Args) (p : RF) : RF := allN cs (.iff (S (cv cs)) (S (lN cs p)))
/-- **∗21·08**: f{R̂Ŝψ(R,S)}. -/
abbrev ClS (S : RF → RF) (cs : Args) (p f : RF) : RF := .ex (cl cs) (.conj (fitS S cs p) f)
/-- K = L, by ∗21·08 and ∗13·01. -/
abbrev EqS (S : RF → RF) (cs : Args) (p q : RF) : RF := ClS S cs p (ClS S cs (lN cs q) (identT (cl cs) (bound 1) (bound 0)))
/-- [α] . p(α,y), α and y being the loose variables: ∗20·01. -/
def S1 (as : Args) (p : RF) : RF := Cl0 as (lN as (cv as)) (rapply rotA p)
/-- [A] : [R] . p(A,R). -/
def S2 (S : RF → RF) (cs ds : Args) (p : RF) : RF := ClS S cs (lN cs (cv cs)) (Cl0 ds (lN ds (cv ds)) (rapply keep2 p))
theorem ClS_id (cs : Args) (p f : RF) : ClS id cs p f = Cl0 cs p f := rfl

/-! ## 2. Substitution and types -/

/-- What is asked of the operator. -/
structure Law (S : RF → RF) (cs : Args) : Prop where
  sub : ∀ (s : Action) (p : RF), rapply (undN (lenA cs) s) (S p) = S (rapply (undN (lenA cs) s) p)
  ty : ∀ {G : RCtx} {B : RCtx} {p : RF}, QTyped Predicative G (pushN cs B) p → QTyped Predicative G (pushN cs B) (S p)
/-- And that it goes with equivalence: ∗20·111. -/
structure Lawful (G : RCtx) (Ax : RF → Prop) (S : RF → RF) (cs : Args) : Prop extends Law S cs where
  cong : ∀ {p q : RF}, QTyped Predicative G (pushN cs rnil) p → QTyped Predicative G (pushN cs rnil) q → QTrace Predicative G Ax (.imp (allN cs (.iff p q)) (CoS S cs p q))

section Sub
variable {S : RF → RF} {cs : Args} (L : Law S cs)
include L
theorem fitS_under (s : Action) (p : RF) : rapply (under s) (fitS S cs p) = fitS S cs (rapply (undN (lenA cs) s) p) := by
  show rapply _ (allN cs _) = _
  rw [apply_allN]
  show allN cs (.iff (rapply _ (S _)) (rapply _ (S _))) = _
  rw [L.sub, L.sub, under_cv', apply_lN]
theorem apply_ClS (s : Action) (p f : RF) : rapply s (ClS S cs p f) = ClS S cs (rapply (undN (lenA cs) s) p) (rapply (under s) f) := by
  show RF.ex _ (.conj (rapply (under _) (fitS S cs p)) _) = _
  rw [fitS_under L]
theorem open_fitS (g : Nat) (p : RF) : rat g (fitS S cs p) = CoS S cs (lett cs g) p := by
  show rapply _ (allN cs _) = _
  rw [apply_allN]
  show allN cs (.iff (rapply _ (S _)) (rapply _ (S _))) = _
  rw [L.sub, L.sub, open_cv, open_lN]
theorem q_CoS {B : RCtx} {p q : RF} (pa : PredicativeA cs) (h : TY G (pushN cs B) p) (k : TY G (pushN cs B) q) : TY G B (CoS S cs p q) := q_co pa (L.ty h) (L.ty k)
theorem q_fitS {B : RCtx} {p : RF} (pa : PredicativeA cs) (h : TY G (pushN cs B) p) : TY G (rpush (cl cs) B) (fitS S cs p) := q_co pa (L.ty (cv_typed cs B)) (L.ty (q_lN h _))
theorem q_ClS {B : RCtx} {p f : RF} (pa : PredicativeA cs) (h : TY G (pushN cs B) p) (k : TY G (rpush (cl cs) B) f) : TY G B (ClS S cs p f) := ⟨cl_pred pa, q_fitS L pa h, k⟩
theorem q_EqS {B : RCtx} {p q : RF} (pa : PredicativeA cs) (h : TY G (pushN cs B) p) (k : TY G (pushN cs B) q) : TY G B (EqS S cs p q) :=
  q_ClS L pa h (q_ClS L pa (q_lN k _) (q_ident (cl_pred pa) (.idx rfl) (.idx rfl)))
theorem apply_EqS (s : Action) (p q : RF) : rapply s (EqS S cs p q) = EqS S cs (rapply (undN (lenA cs) s) p) (rapply (undN (lenA cs) s) q) := by
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS L, apply_ClS L, apply_lN, r_ident]; rfl
end Sub

theorem law_id (cs : Args) : Law id cs := ⟨fun _ _ => rfl, fun h => h⟩
theorem lawful_id (G : RCtx) (Ax : RF → Prop) {cs : Args} (pa : PredicativeA cs) : Lawful G Ax id cs :=
  ⟨law_id cs, fun h k => by have o := q_co (G := G) (B := rnil) pa h k; exact lin0 ⟨o, o⟩ (by prop)⟩

theorem act_rot (t : T) : act rotA (liftT (liftT t)) = liftT (liftT (liftT t)) := by
  have w2 : liftT (liftT t) = act ⟨free, fun i => bound (i+2)⟩ t := by
    rw [← act_weak' t, ← act_weak' (act weak t)]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
  have w3 : liftT (liftT (liftT t)) = act ⟨free, fun i => bound (i+3)⟩ t := by
    rw [w2, ← act_weak']; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
  rw [w3, w2]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
theorem act_keep (t : T) : act keep2 (liftT (liftT t)) = liftT (liftT (liftT (liftT t))) := by
  have w2 : ∀ t : T, liftT (liftT t) = act ⟨free, fun i => bound (i+2)⟩ t := fun t => by
    rw [← act_weak' t, ← act_weak' (act weak t)]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
  have w4 : liftT (liftT (liftT (liftT t))) = act ⟨free, fun i => bound (i+4)⟩ t := by
    rw [w2 (liftT (liftT t)), w2 t]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
  rw [w4, w2]; exact act_then ⟨fun _ => rfl, fun _ => rfl⟩
theorem rot_under (s : Action) (p : RF) : rapply (under (under (under s))) (rapply rotA p) = rapply rotA (rapply (under (under s)) p) := by
  let e : Action := ⟨fun z => liftT (liftT (liftT (s.name z))), fun | 0 => bound 1 | 1 => bound 0 | i+2 => liftT (liftT (liftT (s.idx i)))⟩
  exact (rapply_then (e := e) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
    (rapply_then ⟨fun _ => act_rot _, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => exact act_rot _⟩).symm
theorem keep_under (s : Action) (p : RF) : rapply (under (under (under (under s)))) (rapply keep2 p) = rapply keep2 (rapply (under (under s)) p) := by
  let e : Action := ⟨fun z => liftT (liftT (liftT (liftT (s.name z)))), fun | 0 => bound 0 | 1 => bound 1 | i+2 => liftT (liftT (liftT (liftT (s.idx i))))⟩
  exact (rapply_then (e := e) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩).trans
    (rapply_then ⟨fun _ => act_keep _, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => exact act_keep _⟩).symm
theorem q_rot {B : RCtx} {c d : RTy} {p : RF} (h : TY G (rpush d (rpush c B)) p) (e : RTy) : TY G (rpush c (rpush d (rpush e B))) (rapply rotA p) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ h
theorem q_keep {B : RCtx} {c d : RTy} {p : RF} (h : TY G (rpush d (rpush c B)) p) (e f : RTy) : TY G (rpush d (rpush c (rpush e (rpush f B)))) (rapply keep2 p) :=
  qtyped_apply ⟨fun _ _ e => .var e, fun i _ e => by match i, e with | 0, e => exact .idx e | 1, e => exact .idx e | i+2, e => exact .idx e⟩ h
theorem law_S1 {as : Args} (pa : PredicativeA as) (b : RTy) : Law (S1 as) (A2 (cl as) b) where
  sub s p := by
    show rapply (under (under s)) (Cl0 _ _ _) = _
    rw [apply_Cl0, apply_lN, under_cv', rot_under]; rfl
  ty h := q_Cl0 pa (q_lN (cv_typed as _) _) (q_rot h _)
theorem law_S2 {S : RF → RF} {cs ds : Args} (L : Law S cs) (pc : PredicativeA cs) (pd : PredicativeA ds) : Law (S2 S cs ds) (A2 (cl cs) (cl ds)) where
  sub s p := by
    show rapply (under (under s)) (ClS _ _ _ _) = _
    rw [apply_ClS L, apply_Cl0, apply_lN, under_cv', apply_lN, under_cv', keep_under]; rfl
  ty h := q_ClS L pc (q_lN (cv_typed cs _) _) (q_Cl0 pd (q_lN (cv_typed ds _) _) (q_keep h _ _))

/-! ## 3. K = L -/

section Rel
variable {S : RF → RF} {cs : Args} [P : PrA cs] [E : Cal G Ax cs] (L : Lawful G Ax S cs) {p q r f : RF}
include L
/-- For any K there is a predicative function: ∗12·1·11, and ∗20·701 ·702 ·703 where an argument is a class. -/
theorem some_S (hp : TY G (pushN cs rnil) p) (d : RedAt G Ax cs p) {C : RF} (hC : OK G C) (k : ∀ g, G g = some (cl cs) → Pr G Ax (.imp (CoS S cs (lett cs g) p) C)) : Pr G Ax C :=
  red_some E.rich E.cc P.pa hp d hC fun g hg => by
    have i := L.cong (q_lett hg) hp
    exact lin1 E.cc i fun _ => lin1 E.cc (k g hg) fun _ => lin0 (by sig) (by prop)
variable (hp : TY G (pushN cs rnil) p) (hq : TY G (pushN cs rnil) q) (hr : TY G (pushN cs rnil) r)
include hp hq
theorem coS_sym : Pr G Ax (.imp (CoS S cs p q) (CoS S cs q p)) := by
  have t := L.ty hp; have t' := L.ty hq
  exact lines_imp E.rich E.cc P.pa f0 (p := .iff (S p) (S q)) (q := .iff (S q) (S p)) (by oks) (by oks) (by tauto5)
include hr in
theorem coS_tr : Pr G Ax (.imp (.conj (CoS S cs p q) (CoS S cs q r)) (CoS S cs p r)) := by
  have t := L.ty hp; have t' := L.ty hq; have t'' := L.ty hr
  exact lines_two E.rich E.cc P.pa f0 (p := .iff (S p) (S q)) (q := .iff (S q) (S r)) (r := .iff (S p) (S r)) (by oks) (by oks) (by oks) (by tauto5)
omit hq in
theorem coS_refl : Pr G Ax (CoS S cs p p) := by
  have t := L.ty hp
  exact necN E.rich P.pa (p := .iff (S p) (S p)) (by oks) (by prop)
/-- ∗20·11: ψ .≡. χ :⊃: f{K} .≡. f{L}. -/
theorem extS (hf : TY G (rpush (cl cs) rnil) f) : Pr G Ax (.imp (CoS S cs p q) (.iff (ClS S cs p f) (ClS S cs q f))) := by
  refine ex_iffC E.rich E.cc (cl_pred P.pa) (q_CoS L.toLaw P.pa hp hq) (u := .conj (fitS S cs p) f) (w := .conj (fitS S cs q) f) ⟨q_fitS L.toLaw P.pa hp, hf⟩ ⟨q_fitS L.toLaw P.pa hq, hf⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (.conj (rat g (fitS S cs p)) (rat g f)) (.conj (rat g (fitS S cs q)) (rat g f))))
  rw [open_fitS L.toLaw, open_fitS L.toLaw]
  have o := qrat_ok hg hf
  exact lin1 E.cc (coS_tr L (q_lett hg) hp hq) fun _ => lin1 E.cc (coS_tr L (q_lett hg) hq hp) fun _ => lin1 E.cc (coS_sym L hp hq) fun _ => lin0 (by sig) (by prop)
omit hq in
/-- f{K} at a K that has a function: what is the same of all its functions. -/
theorem scopeS (d : RedAt G Ax cs p) (hf : TY G (rpush (cl cs) rnil) f) {w : RF} (hw : OK G w)
    (k : ∀ g, G g = some (cl cs) → Pr G Ax (.imp (CoS S cs (lett cs g) p) (.iff (rat g f) w))) : Pr G Ax (.iff (ClS S cs p f) w) := by
  have o := q_ClS (G := G) (B := rnil) L.toLaw P.pa hp hf
  have k1 : Pr G Ax (.imp (ClS S cs p f) w) := exE E.rich (cl_pred P.pa) hw (u := .conj (fitS S cs p) f) ⟨q_fitS L.toLaw P.pa hp, hf⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (fitS S cs p)) (rat g f)) _)
    rw [open_fitS L.toLaw]
    exact lin1 E.cc (k g hg) fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (.imp w (ClS S cs p f)) := some_S L hp d ⟨hw, o⟩ fun g hg => by
    have i := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs p) f) ⟨q_fitS L.toLaw P.pa hp, hf⟩ (cl_pred P.pa)
    have i : Pr G Ax (.imp (.conj (rat g (fitS S cs p)) (rat g f)) (ClS S cs p f)) := i
    rw [open_fitS L.toLaw] at i
    exact lin1 E.cc (k g hg) fun _ => lin1 E.cc i fun _ => lin0 (by sig) (by prop)
  exact iff_intro E.cc k1 k2
omit hp hq in
/-- ∗13·101 for the function of a relation. -/
theorem ident_co {g h : Nat} (hg : G g = some (cl cs)) (hh : G h = some (cl cs)) : Pr G Ax (.imp (ident' (cl cs) g h) (CoS S cs (lett cs g) (lett cs h))) := by
  have k := qtrace_predicative.mpr (leib_subs E.rich E.cc P.pa (q_lett hg) E.mm hg hh)
  change Pr G Ax (.imp _ (.imp (rat g (fitF cs (lett cs g))) (rat h (fitF cs (lett cs g))))) at k
  rw [open_fit, open_fit] at k
  have k0 : Pr G Ax (Coex cs (lett cs g) (lett cs g)) := by
    have t := q_lett (G := G) hg
    exact necN E.rich P.pa (p := .iff (lett cs g) (lett cs g)) (by oks) (by prop)
  have k1 := L.cong (q_lett hh) (q_lett hg)
  have k2 := coS_sym L (q_lett hh) (q_lett hg)
  exact lin1 E.cc k fun _ => lin1 E.cc k0 fun _ => lin1 E.cc k1 fun _ => lin1 E.cc k2 fun _ => lin0 (by sig) (by prop)
/-- **∗20·15, ∗21·15** (∗20·43, ∗21·43): ψ .≡. χ :≡: K = L. -/
theorem eqS_co (d : RedAt G Ax cs p) : Pr G Ax (.iff (EqS S cs p q) (CoS S cs p q)) := by
  have rich := E.rich; have cc := E.cc
  have pc := cl_pred P.pa
  have oE := q_EqS (G := G) (B := rnil) L.toLaw P.pa hp hq; have oC := q_CoS (G := G) (B := rnil) L.toLaw P.pa hp hq
  have ti : TY G (rpush (cl cs) (rpush (cl cs) rnil)) (identT (cl cs) (bound 1) (bound 0)) := q_ident pc (.idx rfl) (.idx rfl)
  have tq := q_ClS (G := G) L.toLaw P.pa (q_lN hq (cl cs)) ti
  have eg : ∀ g, rat g (ClS S cs (lN cs q) (identT (cl cs) (bound 1) (bound 0))) = ClS S cs q (identT (cl cs) (free g) (bound 0)) := fun g => by
    show rapply _ _ = _
    rw [apply_ClS L.toLaw, open_lN, r_ident]; rfl
  have eh : ∀ g h, rat h (identT (cl cs) (free g) (bound 0)) = ident' (cl cs) g h := fun g h => by show rapply _ _ = _; rw [r_ident]; rfl
  have ts : ∀ {g}, G g = some (cl cs) → TY G (rpush (cl cs) rnil) (identT (cl cs) (free g) (bound 0)) := fun hg => q_ident pc (.var hg) (.idx rfl)
  have k1 : Pr G Ax (.imp (EqS S cs p q) (CoS S cs p q)) := exE rich pc oC (u := .conj (fitS S cs p) _) ⟨q_fitS L.toLaw P.pa hp, tq⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (fitS S cs p)) (rat g (ClS S cs (lN cs q) _))) _)
    rw [open_fitS L.toLaw, eg]
    have o1 := q_CoS (G := G) (B := rnil) L.toLaw P.pa (q_lett hg) hp
    have k : Pr G Ax (.imp (ClS S cs q (identT (cl cs) (free g) (bound 0))) (.imp (CoS S cs (lett cs g) p) (CoS S cs p q))) := exE rich pc ⟨o1, oC⟩ (u := .conj (fitS S cs q) _) ⟨q_fitS L.toLaw P.pa hq, ts hg⟩ fun h hh => by
      show Pr G Ax (.imp (.conj (rat h (fitS S cs q)) (rat h _)) _)
      rw [open_fitS L.toLaw, eh]
      exact lin1 cc (ident_co L hg hh) fun _ => lin1 cc (coS_sym L (q_lett hg) hp) fun _ => lin1 cc (coS_tr L hp (q_lett hg) (q_lett hh)) fun _ => lin1 cc (coS_tr L hp (q_lett hh) hq) fun _ => lin0 (by sig) (by prop)
    exact lin1 cc k fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (.imp (CoS S cs p q) (EqS S cs p q)) := some_S L hp d ⟨oC, oE⟩ fun g hg => by
    have i := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs p) (ClS S cs (lN cs q) (identT (cl cs) (bound 1) (bound 0)))) ⟨q_fitS L.toLaw P.pa hp, tq⟩ pc
    have i : Pr G Ax (.imp (.conj (rat g (fitS S cs p)) (rat g (ClS S cs (lN cs q) _))) (EqS S cs p q)) := i
    rw [open_fitS L.toLaw, eg] at i
    have j := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs q) (identT (cl cs) (free g) (bound 0))) ⟨q_fitS L.toLaw P.pa hq, ts hg⟩ pc
    have j : Pr G Ax (.imp (.conj (rat g (fitS S cs q)) (rat g _)) (ClS S cs q (identT (cl cs) (free g) (bound 0)))) := j
    rw [open_fitS L.toLaw, eh] at j
    exact lin1 cc i fun _ => lin1 cc j fun _ => lin1 cc (coS_tr L (q_lett hg) hp hq) fun _ => lin1 cc (q_refl (Ax := Ax) rich pc hg) fun _ => lin0 (by sig) (by prop)
  exact iff_intro cc k1 k2
/-- ∗20·21, ∗21·21. -/
theorem eqS_turn (d : RedAt G Ax cs p) (d' : RedAt G Ax cs q) : Pr G Ax (.iff (EqS S cs p q) (EqS S cs q p)) :=
  lin1 E.cc (eqS_co L hp hq d) fun _ => lin1 E.cc (eqS_co L hq hp d') fun _ => lin1 E.cc (coS_sym L hp hq) fun _ => lin1 E.cc (coS_sym L hq hp) fun _ => lin0 (by sig) (by prop)
omit hq in
/-- ∗20·2, ∗21·2. -/
theorem eqS_refl (d : RedAt G Ax cs p) : Pr G Ax (EqS S cs p p) := iff_mp' E.cc (coS_refl L hp) (eqS_co L hp hp d)
include hr
/-- One for an equal one, before and after "=". -/
theorem eqS_1 (d : RedAt G Ax cs p) (d' : RedAt G Ax cs q) : Pr G Ax (.imp (CoS S cs p q) (.iff (EqS S cs p r) (EqS S cs q r))) :=
  lin1 E.cc (eqS_co L hp hr d) fun _ => lin1 E.cc (eqS_co L hq hr d') fun _ => lin1 E.cc (coS_sym L hp hq) fun _ => lin1 E.cc (coS_tr L hp hq hr) fun _ => lin1 E.cc (coS_tr L hq hp hr) fun _ => lin0 (by sig) (by prop)
theorem eqS_2 (d : RedAt G Ax cs r) : Pr G Ax (.imp (CoS S cs p q) (.iff (EqS S cs r p) (EqS S cs r q))) :=
  lin1 E.cc (eqS_co L hr hp d) fun _ => lin1 E.cc (eqS_co L hr hq d) fun _ => lin1 E.cc (coS_sym L hp hq) fun _ => lin1 E.cc (coS_tr L hr hp hq) fun _ => lin1 E.cc (coS_tr L hr hq hp) fun _ => lin0 (by sig) (by prop)
end Rel

/-! ## 4. Descriptions: ∗14 and ∗30 for (ιK)(uK) -/

/-- "K = L" with K, or L, the loose variable. -/
abbrev isV (S : RF → RF) (cs : Args) (q : RF) : RF := EqS S cs (cv cs) (lN cs q)
abbrev visV (S : RF → RF) (cs : Args) (q : RF) : RF := EqS S cs (lN cs q) (cv cs)
/-- "uK .≡_K. K = L". -/
abbrev IsCS (S : RF → RF) (cs : Args) (u q : RF) : RF := .all (cl cs) (.iff u (isV S cs q))
abbrev IsVS (S : RF → RF) (cs : Args) (u : RF) : RF := .all (cl cs) (.iff (lift1 u) (isV S cs (cv cs)))
/-- **∗20·072, ∗21·072**: [(ιK)(uK)] . h(ιK)(uK). -/
abbrev IotaS (S : RF → RF) (cs : Args) (u h : RF) : RF := .ex (cl cs) (.conj (IsVS S cs u) h)
/-- E!(ιK)(uK), ∗14·02. -/
abbrev ES (S : RF → RF) (cs : Args) (u : RF) : RF := .ex (cl cs) (IsVS S cs u)

section Desc
variable {S : RF → RF} {cs : Args} [P : PrA cs] (L : Law S cs) {u h q : RF}
include L
omit P in
theorem open_isV (g : Nat) (q : RF) : rat g (isV S cs q) = EqS S cs (lett cs g) q := by
  show rapply _ (EqS _ _ _ _) = _
  rw [apply_EqS L, open_cv, open_lN]
omit P in
theorem open_visV (g : Nat) (q : RF) : rat g (visV S cs q) = EqS S cs q (lett cs g) := by
  show rapply _ (EqS _ _ _ _) = _
  rw [apply_EqS L, open_cv, open_lN]
omit P in
theorem open_IsVS (g : Nat) (u : RF) : rat g (IsVS S cs u) = IsCS S cs u (lett cs g) := by
  show RF.all _ (.iff (rapply (under (openA (free g))) (lift1 u)) (rapply (under (openA (free g))) (EqS _ _ _ _))) = _
  rw [open_lift1, apply_EqS L, under_cv', apply_lN, open_cv]
theorem q_isV {B : RCtx} (hq : TY G (pushN cs B) q) : TY G (rpush (cl cs) B) (isV S cs q) := q_EqS L P.pa (cv_typed cs B) (q_lN hq _)
theorem q_visV {B : RCtx} (hq : TY G (pushN cs B) q) : TY G (rpush (cl cs) B) (visV S cs q) := q_EqS L P.pa (q_lN hq _) (cv_typed cs B)
variable (hu : TY G (rpush (cl cs) rnil) u)
include hu
theorem q_IsCS (hq : TY G (pushN cs rnil) q) : OK G (IsCS S cs u q) := have t := q_isV L hq; ⟨cl_pred P.pa, ⟨hu, t⟩, t, hu⟩
theorem q_IsVS : TY G (rpush (cl cs) rnil) (IsVS S cs u) := have t := q_isV L (cv_typed cs rnil); ⟨cl_pred P.pa, ⟨q_lift hu _, t⟩, t, q_lift hu _⟩
theorem ok_IotaS (hh : TY G (rpush (cl cs) rnil) h) : OK G (IotaS S cs u h) := ⟨cl_pred P.pa, q_IsVS L hu, hh⟩
theorem ok_ES : OK G (ES S cs u) := ⟨cl_pred P.pa, q_IsVS L hu⟩
end Desc

section Desc
variable {S : RF → RF} {cs : Args} [P : PrA cs] [E : Cal G Ax cs] (L : Lawful G Ax S cs) {u h q r : RF} (hu : TY G (rpush (cl cs) rnil) u) (hq : TY G (pushN cs rnil) q)
include L hu hq
theorem IsCS_at {g : Nat} (hg : G g = some (cl cs)) : Pr G Ax (.imp (IsCS S cs u q) (.iff (rat g u) (CoS S cs (lett cs g) q))) := by
  have t := q_isV (G := G) L.toLaw hq
  have i := QTrace.inst (Ax := Ax) hg (u := .iff u (isV S cs q)) ⟨⟨hu, t⟩, t, hu⟩ (cl_pred P.pa)
  have i : Pr G Ax (.imp _ (.iff (rat g u) (rat g (isV S cs q)))) := i
  rw [open_isV L.toLaw] at i
  exact lin1 E.cc i fun _ => lin1 E.cc (eqS_co L (q_lett hg) hq (red_predicative P.pa E.rich E.cc hg)) fun _ => lin0 (by sig) (by prop)
/-- ∗14·272: with an equal relation. -/
theorem IsCS_ext {p : RF} (hp : TY G (pushN cs rnil) p) : Pr G Ax (.imp (CoS S cs p q) (.iff (IsCS S cs u p) (IsCS S cs u q))) := by
  have t := q_isV (G := G) L.toLaw hq; have t' := q_isV (G := G) L.toLaw hp
  refine all_iffC E.rich E.cc (cl_pred P.pa) (q_CoS L.toLaw P.pa hp hq) (u := .iff u (isV S cs p)) (w := .iff u (isV S cs q)) ⟨⟨hu, t'⟩, t', hu⟩ ⟨⟨hu, t⟩, t, hu⟩ fun g hg => ?_
  show Pr G Ax (.imp _ (.iff (.iff (rat g u) (rat g (isV S cs p))) (.iff (rat g u) (rat g (isV S cs q)))))
  rw [open_isV L.toLaw, open_isV L.toLaw]
  have o := qrat_ok hg hu
  exact lin1 E.cc (eqS_2 L hp hq (q_lett hg) (red_predicative P.pa E.rich E.cc hg)) fun _ => lin0 (by sig) (by prop)
/-- **∗20·57, ∗21·57**, for any h that is the same of equal relations: uK .≡_K. K = L :⊃: h(ιK)(uK) .≡. hL. `hL` is "hL", and `ext` says so. -/
theorem iotaS_put (d : RedAt G Ax cs q) {hL : RF} (hh : TY G (rpush (cl cs) rnil) h) (oL : OK G hL)
    (ext : ∀ g, G g = some (cl cs) → Pr G Ax (.imp (CoS S cs (lett cs g) q) (.iff (rat g h) hL))) : Pr G Ax (.imp (IsCS S cs u q) (.iff (IotaS S cs u h) hL)) := by
  have rich := E.rich; have cc := E.cc
  have pc := cl_pred P.pa
  have tV := q_IsVS (G := G) L.toLaw hu
  have oC := q_IsCS (G := G) L.toLaw hu hq
  have oI := ok_IotaS (G := G) L.toLaw hu hh
  have k1 : Pr G Ax (.imp (IotaS S cs u h) (.imp (IsCS S cs u q) hL)) := exE rich pc ⟨oC, oL⟩ (u := .conj (IsVS S cs u) h) ⟨tV, hh⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (IsVS S cs u)) (rat g h)) _)
    rw [open_IsVS L.toLaw]
    exact lin1 cc (IsCS_at L hu (q_lett hg) hg) fun _ => lin1 cc (IsCS_at L hu hq hg) fun _ => lin1 cc (coS_refl L (q_lett hg)) fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (.imp (IsCS S cs u q) (.imp hL (IotaS S cs u h))) := some_S L hq d ⟨oC, oL, oI⟩ fun g hg => by
    have i := QTrace.exI (Ax := Ax) hg (u := .conj (IsVS S cs u) h) ⟨tV, hh⟩ pc
    have i : Pr G Ax (.imp (.conj (rat g (IsVS S cs u)) (rat g h)) (IotaS S cs u h)) := i
    rw [open_IsVS L.toLaw] at i
    exact lin1 cc i fun _ => lin1 cc (IsCS_ext L hu hq (q_lett hg)) fun _ => lin1 cc (ext g hg) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k1 fun _ => lin1 cc k2 fun _ => lin0 (by sig) (by prop)
/-- **∗30·3** (∗14·202): L = (ιK)(uK) .≡: uK .≡_K. K = L. -/
theorem g30_3 (d : RedAt G Ax cs q) : Pr G Ax (.iff (IotaS S cs u (visV S cs q)) (IsCS S cs u q)) := by
  have rich := E.rich; have cc := E.cc
  have pc := cl_pred P.pa
  have tV := q_IsVS (G := G) L.toLaw hu; have hh := q_visV (G := G) L.toLaw hq
  have oC := q_IsCS (G := G) L.toLaw hu hq
  have oI := ok_IotaS (G := G) L.toLaw hu hh
  have k1 : Pr G Ax (.imp (IotaS S cs u (visV S cs q)) (IsCS S cs u q)) := exE rich pc oC (u := .conj (IsVS S cs u) (visV S cs q)) ⟨tV, hh⟩ fun g hg => by
    show Pr G Ax (.imp (.conj (rat g (IsVS S cs u)) (rat g (visV S cs q))) _)
    rw [open_IsVS L.toLaw, open_visV L.toLaw]
    exact lin1 cc (eqS_co L hq (q_lett hg) d) fun _ => lin1 cc (coS_sym L hq (q_lett hg)) fun _ => lin1 cc (IsCS_ext L hu hq (q_lett hg)) fun _ => lin0 (by sig) (by prop)
  have k2 : Pr G Ax (.imp (IsCS S cs u q) (IotaS S cs u (visV S cs q))) := some_S L hq d ⟨oC, oI⟩ fun g hg => by
    have i := QTrace.exI (Ax := Ax) hg (u := .conj (IsVS S cs u) (visV S cs q)) ⟨tV, hh⟩ pc
    have i : Pr G Ax (.imp (.conj (rat g (IsVS S cs u)) (rat g (visV S cs q))) (IotaS S cs u (visV S cs q))) := i
    rw [open_IsVS L.toLaw, open_visV L.toLaw] at i
    exact lin1 cc i fun _ => lin1 cc (eqS_co L hq (q_lett hg) d) fun _ => lin1 cc (coS_sym L (q_lett hg) hq) fun _ => lin1 cc (IsCS_ext L hu hq (q_lett hg)) fun _ => lin0 (by sig) (by prop)
  exact iff_intro cc k1 k2
/-- **∗20·59** (∗14·13): L = (ιK)(uK) .≡. (ιK)(uK) = L. -/
theorem g20_59 (d : RedAt G Ax cs q) : Pr G Ax (.iff (IotaS S cs u (visV S cs q)) (IotaS S cs u (isV S cs q))) := by
  have tV := q_IsVS (G := G) L.toLaw hu; have h1 := q_visV (G := G) L.toLaw hq; have h2 := q_isV (G := G) L.toLaw hq
  refine ex_iff E.rich E.cc (cl_pred P.pa) (u := .conj (IsVS S cs u) (visV S cs q)) (w := .conj (IsVS S cs u) (isV S cs q)) ⟨tV, h1⟩ ⟨tV, h2⟩ fun g hg => ?_
  have o := qrat_ok hg tV
  show Pr G Ax (.iff (.conj (rat g (IsVS S cs u)) (rat g (visV S cs q))) (.conj (rat g (IsVS S cs u)) (rat g (isV S cs q))))
  rw [open_visV L.toLaw, open_isV L.toLaw]
  exact lin1 E.cc (eqS_turn L hq (q_lett hg) d (red_predicative P.pa E.rich E.cc hg)) fun _ => lin0 (by sig) (by prop)
/-- **∗30·4** (∗14·241 . ∗10·1): E!(ιK)(uK) .⊃: L = (ιK)(uK) .≡. uL. -/
theorem g30_4 (d : RedAt G Ax cs q) {uL : RF} (oL : OK G uL) (ext : ∀ g, G g = some (cl cs) → Pr G Ax (.imp (CoS S cs (lett cs g) q) (.iff (rat g u) uL))) :
    Pr G Ax (.imp (ES S cs u) (.iff (IotaS S cs u (visV S cs q)) uL)) := by
  have rich := E.rich; have cc := E.cc
  have oI := ok_IotaS (G := G) L.toLaw hu (q_visV (G := G) L.toLaw hq)
  have oC := q_IsCS (G := G) L.toLaw hu hq
  refine exE rich (cl_pred P.pa) ⟨⟨oI, oL⟩, oL, oI⟩ (q_IsVS L.toLaw hu) fun g hg => ?_
  rw [open_IsVS L.toLaw]
  have og := q_IsCS (G := G) L.toLaw hu (q_lett hg)
  have k : Pr G Ax (.imp (IsCS S cs u (lett cs g)) (.iff (IsCS S cs u q) uL)) := some_S L hq d ⟨og, ⟨oC, oL⟩, oL, oC⟩ fun h hh =>
    lin1 cc (ext h hh) fun _ => lin1 cc (IsCS_at L hu (q_lett hg) hh) fun _ => lin1 cc (IsCS_at L hu hq hh) fun _ => lin1 cc (IsCS_ext L hu hq (q_lett hg)) fun _ =>
      lin1 cc (coS_sym L (q_lett hh) (q_lett hg)) fun _ => lin1 cc (coS_tr L (q_lett hg) (q_lett hh) hq) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin1 cc (g30_3 L hu hq d) fun _ => lin0 (by sig) (by prop)
omit hq in
/-- **∗14·21**: h(ιK)(uK) .⊃. E!(ιK)(uK). -/
theorem g14_21 (hh : TY G (rpush (cl cs) rnil) h) : Pr G Ax (.imp (IotaS S cs u h) (ES S cs u)) := by
  have tV := q_IsVS (G := G) L.toLaw hu
  refine ex_imp E.rich E.cc (cl_pred P.pa) (u := .conj (IsVS S cs u) h) ⟨tV, hh⟩ tV fun g hg => ?_
  have o1 := qrat_ok hg tV; have o2 := qrat_ok hg hh
  show Pr G Ax (.imp (.conj (rat g (IsVS S cs u)) (rat g h)) (rat g (IsVS S cs u)))
  exact lin0 (by sig) (by prop)
omit hq in
/-- ∗14·27, for the description in any h: uK .≡_K. wK :⊃: h(ιK)(uK) .≡. h(ιK)(wK), detached. -/
theorem iotaS_eqv {w : RF} (hw : TY G (rpush (cl cs) rnil) w) (hh : TY G (rpush (cl cs) rnil) h) (k : ∀ g, G g = some (cl cs) → Pr G Ax (.iff (rat g u) (rat g w))) :
    Pr G Ax (.iff (IotaS S cs u h) (IotaS S cs w h)) := by
  have t1 := q_IsVS (G := G) L.toLaw hu; have t2 := q_IsVS (G := G) L.toLaw hw
  refine ex_iff E.rich E.cc (cl_pred P.pa) (u := .conj (IsVS S cs u) h) (w := .conj (IsVS S cs w) h) ⟨t1, hh⟩ ⟨t2, hh⟩ fun g hg => ?_
  show Pr G Ax (.iff (.conj (rat g (IsVS S cs u)) (rat g h)) (.conj (rat g (IsVS S cs w)) (rat g h)))
  rw [open_IsVS L.toLaw, open_IsVS L.toLaw]
  have t := q_isV (G := G) L.toLaw (q_lett hg); have o := qrat_ok hg hh
  have j : Pr G Ax (.iff (IsCS S cs u (lett cs g)) (IsCS S cs w (lett cs g))) := all_iff E.rich E.cc (cl_pred P.pa) (u := .iff u (isV S cs (lett cs g))) (w := .iff w (isV S cs (lett cs g))) ⟨⟨hu, t⟩, t, hu⟩ ⟨⟨hw, t⟩, t, hw⟩ fun f hf => by
    have o' := qrat_ok hf t
    show Pr G Ax (.iff (.iff (rat f u) (rat f _)) (.iff (rat f w) (rat f _)))
    exact lin1 E.cc (k f hf) fun _ => lin0 (by sig) (by prop)
  exact lin1 E.cc j fun _ => lin0 (by sig) (by prop)
variable (d : RedAt G Ax cs q) (k : Pr G Ax (IsCS S cs u q)) (hr : TY G (pushN cs rnil) r)
include d k hr
/-- (ιK)(uK) = M .≡. L = M, and M = (ιK)(uK) .≡. M = L, if (ιK)(uK) is L. -/
theorem putS_eq : Pr G Ax (.iff (IotaS S cs u (isV S cs r)) (EqS S cs q r)) :=
  .mp k (iotaS_put L hu hq d (q_isV L.toLaw hr) (q_EqS (B := rnil) L.toLaw P.pa hq hr) fun g hg => by
    rw [open_isV L.toLaw]; exact eqS_1 L (q_lett hg) hq hr (red_predicative P.pa E.rich E.cc hg) d)
theorem putS_eq' (d' : RedAt G Ax cs r) : Pr G Ax (.iff (IotaS S cs u (visV S cs r)) (EqS S cs r q)) :=
  .mp k (iotaS_put L hu hq d (q_visV L.toLaw hr) (q_EqS (B := rnil) L.toLaw P.pa hr hq) fun g hg => by
    rw [open_visV L.toLaw]; exact eqS_2 L (q_lett hg) hq hr d')
end Desc

/-- (ιK)(uK) = (ιK)(wK), each with the scope of the whole, the first the larger: ∗14·01 twice, as in ∗14·142. -/
def IotaEq (S : RF → RF) (cs : Args) (u w : RF) : RF := IotaS S cs u (.ex (cl cs) (.conj (lift1 (IsVS S cs w)) (EqS S cs (lN cs (cv cs)) (cv cs))))
section DD
variable {S : RF → RF} {cs : Args} [P : PrA cs]
theorem ty_IotaEq1 (L : Law S cs) {w : RF} (hw : TY G (rpush (cl cs) rnil) w) : TY G (rpush (cl cs) rnil) (.ex (cl cs) (.conj (lift1 (IsVS S cs w)) (EqS S cs (lN cs (cv cs)) (cv cs)))) :=
  ⟨cl_pred P.pa, q_lift (q_IsVS L hw) _, q_EqS L P.pa (q_lN (cv_typed cs _) _) (cv_typed cs _)⟩
omit P in
theorem open_IotaEq1 (L : Law S cs) (w : RF) (g : Nat) : rat g (.ex (cl cs) (.conj (lift1 (IsVS S cs w)) (EqS S cs (lN cs (cv cs)) (cv cs)))) = IotaS S cs w (visV S cs (lett cs g)) := by
  show RF.ex _ (.conj (rapply (under (openA (free g))) (lift1 (IsVS S cs w))) (rapply (under (openA (free g))) (EqS S cs (lN cs (cv cs)) (cv cs)))) = _
  rw [open_lift1, apply_EqS L, under_cv', apply_lN, open_cv]
theorem ok_IotaEq (L : Law S cs) {u w : RF} (hu : TY G (rpush (cl cs) rnil) u) (hw : TY G (rpush (cl cs) rnil) w) : OK G (IotaEq S cs u w) := ok_IotaS L hu (ty_IotaEq1 L hw)
variable [E : Cal G Ax cs] (L : Lawful G Ax S cs) {u w q r : RF} (hu : TY G (rpush (cl cs) rnil) u) (hw : TY G (rpush (cl cs) rnil) w) (hq : TY G (pushN cs rnil) q) (hr : TY G (pushN cs rnil) r)
  (d : RedAt G Ax cs q) (d' : RedAt G Ax cs r) (k : Pr G Ax (IsCS S cs u q)) (k' : Pr G Ax (IsCS S cs w r))
include L hu hw hq hr d d' k k'
/-- (ιK)(uK) = (ιK)(wK) .≡. L = M: ∗20·57 (∗21·57) twice. -/
theorem putS_two : Pr G Ax (.iff (IotaEq S cs u w) (EqS S cs q r)) :=
  .mp k (iotaS_put L hu hq d (ty_IotaEq1 L.toLaw hw) (q_EqS (B := rnil) L.toLaw P.pa hq hr) fun g hg => by
    rw [open_IotaEq1 L.toLaw]
    have rg := red_predicative (Ax := Ax) P.pa E.rich E.cc hg
    exact lin1 E.cc (putS_eq' L hw hr d' k' (q_lett hg) rg) fun _ => lin1 E.cc (eqS_1 L (q_lett hg) hq hr rg d) fun _ => lin0 (by sig) (by prop))
end DD

/-! ## 5. ∗21·3 where an argument is a class or a relation -/

/-- αKy, α and y the loose variables, K the relation determined by p: ∗21·08·081, (∃F) :. p(α,y) .≡_{α,y}. F!(α,y) :. F!(α,y). -/
def memVV (as : Args) (b : RTy) (p : RF) : RF :=
  ClS (S1 as) (A2 (cl as) b) (lN (A2 (cl as) b) (lN (A2 (cl as) b) p)) (Cl0 as (lN as (lN as (cv as))) (.atom (app (app (bound 1) (bound 0)) (bound 2))))
/-- αKy for a class α given by ψ, and y a name. -/
def MemK (as : Args) (b : RTy) (p ψ : RF) (y : Nat) : RF := ClS (S1 as) (A2 (cl as) b) p (Cl0 as (lN as ψ) (.atom (app (app (bound 1) (bound 0)) (free y))))
/-- αKy as a function of α. -/
def memKV (as : Args) (b : RTy) (p : RF) (y : Nat) : RF := rat y (memVV as b p)

/-- What has no loose variable beyond is unchanged by substitution for one. -/
theorem undN_fix : ∀ (as : Args) (B : RCtx) (s : Action), (∀ z, s.name z = free z) → (∀ j c, B j = some c → s.idx j = bound j) →
    (∀ z, (undN (lenA as) s).name z = free z) ∧ (∀ j c, pushN as B j = some c → (undN (lenA as) s).idx j = bound j)
  | .nil, _, _, n, i => ⟨n, i⟩
  | .cons a r, B, s, n, i => undN_fix r (rpush a B) (under s) (fun z => by show liftT _ = _; rw [n]; rfl) fun j c e => by
      cases j with
      | zero => rfl
      | succ j => show liftT _ = _; rw [i j c e]; rfl
theorem lN_fix {as : Args} {p : RF} (h : TY G (pushN as rnil) p) (s : Action) (n : ∀ z, s.name z = free z) : rapply (undN (lenA as) s) p = p :=
  have k := undN_fix as rnil s n fun _ _ e => by cases e
  q_fix k.1 k.2 h

section Mem
variable {as : Args} [P0 : PrA as] {b : RTy} [P : PrA (A2 (cl as) b)] {p : RF}
theorem ty_memVV {B : RCtx} (h : TY G (pushN (A2 (cl as) b) B) p) : TY G (pushN (A2 (cl as) b) B) (memVV as b p) :=
  q_ClS (law_S1 P0.pa b) P.pa (q_lN (as := A2 (cl as) b) (q_lN h _) _) (q_Cl0 P0.pa (q_lN (q_lN (cv_typed as _) _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)
omit P in
theorem apply_memVV (s : Action) (p : RF) : rapply (undN 2 s) (memVV as b p) = memVV as b (rapply (undN 2 s) p) := by
  show rapply (under (under s)) (ClS _ _ _ _) = _
  rw [apply_ClS (law_S1 P0.pa b), apply_lN, apply_lN, apply_Cl0, apply_lN, apply_lN, under_cv']; rfl
omit P in
theorem open_memVV (_h : TY G (pushN (A2 (cl as) b) rnil) p) (g y : Nat) : rat2 g y (memVV as b p) = MemK as b p (lett as g) y := by
  show rat y (rapply (under (openA (free g))) (ClS _ _ _ _)) = _
  have e : ∀ q, rapply (undN (lenA (A2 (cl as) b)) (under (openA (free g)))) (lN (A2 (cl as) b) q) = lN (A2 (cl as) b) (rapply (undN (lenA (A2 (cl as) b)) (openA (free g))) q) := fun q => apply_lN _ _ _
  rw [apply_ClS (law_S1 P0.pa b), e, open_lN]
  show rapply _ (ClS _ _ _ _) = _
  rw [apply_ClS (law_S1 P0.pa b), open_lN, apply_Cl0, apply_lN, apply_lN, open_cv]
  show ClS _ _ _ (rapply (under (openA (free y))) (Cl0 _ _ _)) = _
  rw [apply_Cl0, apply_lN, open_lN]; rfl
omit P0 P in
theorem open_memKV (p : RF) (g y : Nat) : rat g (memKV as b p y) = rat2 g y (memVV as b p) := open_swap g y _
theorem ty_memKV (h : TY G (pushN (A2 (cl as) b) rnil) p) {y : Nat} (hy : G y = some b) : TY G (rpush (cl as) rnil) (memKV as b p y) := qtyped_apply (open_maps hy) (ty_memVV h)
theorem ok_MemK (h : TY G (pushN (A2 (cl as) b) rnil) p) {ψ : RF} (hψ : TY G (pushN as rnil) ψ) {y : Nat} (hy : G y = some b) : OK G (MemK as b p ψ y) :=
  q_ClS (law_S1 P0.pa b) P.pa h (q_Cl0 P0.pa (q_lN hψ _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.var hy)⟩)
omit P0 P in
/-- [α] . p(α,y) at names. -/
theorem open_S1 (g y : Nat) (p : RF) : rat2 g y (S1 as p) = Cl0 as (lett as g) (rat y p) := by
  show rapply (openA (free y)) (rapply (under (openA (free g))) (Cl0 _ _ _)) = _
  rw [apply_Cl0, apply_lN, open_cv, apply_Cl0, open_lN]
  refine congrArg (Cl0 as (lett as g)) ?_
  rw [rapply_then (e := ⟨free, fun | 0 => bound 1 | 1 => bound 0 | i+2 => bound (i+2)⟩) (s := rotA) (d := under (under (openA (free g)))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  exact rapply_then ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩
end Mem
theorem cong_S1 (rich : Rich G) (cc : Closed Predicative G Ax) {as : Args} (pa : PredicativeA as) {b : RTy} (pb : Predicative b) : Lawful G Ax (S1 as) (A2 (cl as) b) where
  toLaw := law_S1 pa b
  cong {p q} hp hq := by
    have pc := cl_pred pa
    have L := law_S1 pa b
    have t : TY G (rpush b (rpush (cl as) rnil)) (.iff p q) := ⟨⟨hp, hq⟩, hq, hp⟩
    refine genC2 rich pc pb (u := .iff (S1 as p) (S1 as q)) ⟨⟨L.ty hp, L.ty hq⟩, L.ty hq, L.ty hp⟩ ⟨pc, pb, t⟩ fun g y hg hy => ?_
    show Pr G Ax (.imp _ (.iff (rat2 g y (S1 as p)) (rat2 g y (S1 as q))))
    rw [open_S1, open_S1]
    have t1 : TY G (rpush (cl as) rnil) (rat y p) := qtyped_apply (open_maps hy) hp
    have t2 : TY G (rpush (cl as) rnil) (rat y q) := qtyped_apply (open_maps hy) hq
    have f := q_fit (G := G) (B := rnil) pa (q_lett hg)
    refine ex_iffC rich cc pc ⟨pc, pb, t⟩ (u := .conj (fitF as (lett as g)) (rat y p)) (w := .conj (fitF as (lett as g)) (rat y q)) ⟨f, t1⟩ ⟨f, t2⟩ fun h hh => ?_
    have o := qrat_ok hh f
    have i := at_two (Ax := Ax) cc pc pb t hh hy
    have i : Pr G Ax (.imp (allN (A2 (cl as) b) (.iff p q)) (.iff (rat2 h y p) (rat2 h y q))) := i
    show Pr G Ax (.imp _ (.iff (.conj (rat h (fitF as (lett as g))) (rat h (rat y p))) (.conj (rat h (fitF as (lett as g))) (rat h (rat y q)))))
    rw [open_swap, open_swap]
    exact lin1 cc i fun _ => lin0 (by sig) (by prop)

section Three
variable {as : Args} [P0 : PrA as] [E0 : Cal G Ax as] {b : RTy} [P : PrA (A2 (cl as) b)] [E : Cal G Ax (A2 (cl as) b)] {p : RF} (hp : TY G (pushN (A2 (cl as) b) rnil) p)
include hp
omit E in
/-- f(α,y) .≡. g(α,y), α any class, if it is so for the classes ẑ(θ!z). -/
theorem coS1_at {q ψ : RF} (hq : TY G (pushN (A2 (cl as) b) rnil) q) (hψ : TY G (pushN as rnil) ψ) {y : Nat} (hy : G y = some b) :
    Pr G Ax (.imp (CoS (S1 as) (A2 (cl as) b) p q) (.imp (Cl0 as ψ (rat y p)) (Cl0 as ψ (rat y q)))) := by
  have rich := E0.rich; have cc := E0.cc
  have pc := cl_pred P0.pa
  have L := law_S1 (as := as) P0.pa b
  have t1 : TY G (rpush (cl as) rnil) (rat y p) := qtyped_apply (open_maps hy) hp
  have t2 : TY G (rpush (cl as) rnil) (rat y q) := qtyped_apply (open_maps hy) hq
  have oH := q_CoS (G := G) (B := rnil) L P.pa hp hq
  have o2 := q_Cl0 (G := G) (B := rnil) P0.pa hψ t2
  have k : Pr G Ax (.imp (Cl0 as ψ (rat y p)) (.imp (CoS (S1 as) (A2 (cl as) b) p q) (Cl0 as ψ (rat y q)))) := cl_E rich P0.pa ⟨oH, o2⟩ hψ t1 fun g hg => by
    have l := q_lett (G := G) hg
    have tt : TY G (rpush b (rpush (cl as) rnil)) (.iff (S1 as p) (S1 as q)) := ⟨⟨L.ty hp, L.ty hq⟩, L.ty hq, L.ty hp⟩
    have i := at_two (Ax := Ax) cc pc P.pa.2.1 tt hg hy
    have i : Pr G Ax (.imp (CoS (S1 as) (A2 (cl as) b) p q) (.iff (rat2 g y (S1 as p)) (rat2 g y (S1 as q)))) := i
    rw [open_S1, open_S1] at i
    have j := cl_I (Ax := Ax) P0.pa l t1 hg
    have k0 : Pr G Ax (Coex as (lett as g) (lett as g)) := necN rich P0.pa (p := .iff (lett as g) (lett as g)) (by oks) (by prop)
    have m := p20_11 (Ax := Ax) rich cc P0.pa l hψ t2
    exact lin1 cc i fun _ => lin1 cc j fun _ => lin1 cc k0 fun _ => lin1 cc m fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- **∗21·3** for a class and a term: αKy .≡. p(α,y), K being α̂ŷp(α,y). -/
theorem g21_3 (d : RedAt G Ax (A2 (cl as) b) p) {ψ : RF} (hψ : TY G (pushN as rnil) ψ) {y : Nat} (hy : G y = some b) : Pr G Ax (.iff (MemK as b p ψ y) (Cl0 as ψ (rat y p))) := by
  have L : Lawful G Ax (S1 as) (A2 (cl as) b) := cong_S1 E0.rich E0.cc P0.pa P.pa.2.1
  have t1 : TY G (rpush (cl as) rnil) (rat y p) := qtyped_apply (open_maps hy) hp
  refine scopeS L hp d (f := Cl0 as (lN as ψ) (.atom (app (app (bound 1) (bound 0)) (free y)))) (q_Cl0 P0.pa (q_lN hψ _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.var hy)⟩) (q_Cl0 (B := rnil) P0.pa hψ t1) fun F hF => ?_
  have l : TY G (pushN (A2 (cl as) b) rnil) (lett (A2 (cl as) b) F) := q_lett hF
  have e : rat F (Cl0 as (lN as ψ) (.atom (app (app (bound 1) (bound 0)) (free y)))) = Cl0 as ψ (rat y (lett (A2 (cl as) b) F)) := by
    show rapply _ _ = _
    rw [open_Cl0, open_lN]; rfl
  rw [e]
  have k1 := coS1_at (Ax := Ax) l hp hψ hy
  have k2 := coS1_at (Ax := Ax) hp l hψ hy
  exact lin1 E.cc k1 fun _ => lin1 E.cc k2 fun _ => lin1 E.cc (coS_sym L l hp) fun _ => lin0 (by sig) (by prop)
/-- The same for every α and y. -/
theorem f21_3 (d : RedAt G Ax (A2 (cl as) b) p) : TY G (pushN (A2 (cl as) b) rnil) (.iff (memVV as b p) (S1 as p)) ∧ Pr G Ax (allN (A2 (cl as) b) (.iff (memVV as b p) (S1 as p))) := by
  have t1 := ty_memVV (as := as) (b := b) hp; have t2 := (law_S1 (as := as) P0.pa b).ty hp
  have t : TY G (rpush b (rpush (cl as) rnil)) (.iff (memVV as b p) (S1 as p)) := ⟨⟨t1, t2⟩, t2, t1⟩
  refine ⟨t, gen0 E0.rich P.pa.1 (u := .all b (.iff (memVV as b p) (S1 as p))) fun g hg => gen0 E0.rich P.pa.2.1 (u := rapply (under (openA (free g))) (.iff (memVV as b p) (S1 as p))) fun y hy => ?_⟩
  show Pr G Ax (.iff (rat2 g y (memVV as b p)) (rat2 g y (S1 as p)))
  rw [open_memVV hp, open_S1]
  exact g21_3 hp d (q_lett hg) hy
end Three

/-! ## 6. ∗21·3 where both arguments are -/

/-- [A] : [R] . p(A,R), A and R being given by ψ and χ. -/
abbrev B2 (S : RF → RF) (cs ds : Args) (ψ χ p : RF) : RF := ClS S cs ψ (Cl0 ds (lN ds χ) p)
/-- A K R, K being the relation determined by p: ∗21·08·081. -/
def MemK2 (S : RF → RF) (cs ds : Args) (p ψ χ : RF) : RF :=
  ClS (S2 S cs ds) (A2 (cl cs) (cl ds)) p (ClS S cs (lN cs ψ) (Cl0 ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0)))))
section Both
variable {S : RF → RF} {cs ds : Args} [Pc : PrA cs] [Pd : PrA ds] {p q ψ χ ψ' χ' : RF}
omit Pc Pd in
theorem open_S2 (L : Law S cs) (g h : Nat) (p : RF) : rat2 g h (S2 S cs ds p) = B2 S cs ds (lett cs g) (lett ds h) p := by
  show rapply (openA (free h)) (rapply (under (openA (free g))) (ClS _ _ _ _)) = _
  rw [apply_ClS L, apply_lN, open_cv, apply_ClS L, open_lN, apply_Cl0, apply_lN, under_cv', apply_Cl0, apply_lN, open_cv]
  refine congrArg (fun w => ClS S cs (lett cs g) (Cl0 ds (lN ds (lett ds h)) w)) ?_
  rw [rapply_then (e := ⟨free, fun | 0 => bound 0 | 1 => bound 1 | i+2 => bound (i+3)⟩) (s := keep2) (d := under (under (under (openA (free g))))) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  rw [rapply_then (e := ⟨free, bound⟩) ⟨fun _ => rfl, fun i => by match i with | 0 => rfl | 1 => rfl | _+2 => rfl⟩]
  exact rapply_same _ _ (fun _ => rfl) fun _ => rfl
section Ty
variable (L : Law S cs) (hψ : TY G (pushN cs rnil) ψ) (hχ : TY G (pushN ds rnil) χ) (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p)
include L hψ hχ hp
theorem ok_B2 : OK G (B2 S cs ds ψ χ p) := q_ClS L Pc.pa hψ (q_Cl0 Pd.pa (q_lN hχ _) hp)
theorem ok_MemK2 : OK G (MemK2 S cs ds p ψ χ) :=
  q_ClS (law_S2 L Pc.pa Pd.pa) (pa2 (cl_pred Pc.pa) (cl_pred Pd.pa)) hp (q_ClS L Pc.pa (q_lN hψ _) (q_Cl0 Pd.pa (q_lN (q_lN hχ _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩))
end Ty
variable [Ec : Cal G Ax cs] (L : Lawful G Ax S cs) (hψ : TY G (pushN cs rnil) ψ) (hψ' : TY G (pushN cs rnil) ψ') (hχ : TY G (pushN ds rnil) χ) (hχ' : TY G (pushN ds rnil) χ')
  (hp : TY G (pushN (A2 (cl cs) (cl ds)) rnil) p) (hq : TY G (pushN (A2 (cl cs) (cl ds)) rnil) q)
include L hψ hχ hp
include hψ' hχ' in
theorem B2_ext : Pr G Ax (.imp (.conj (CoS S cs ψ ψ') (Coex ds χ χ')) (.iff (B2 S cs ds ψ χ p) (B2 S cs ds ψ' χ' p))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have t1 : TY G (rpush (cl cs) rnil) (Cl0 ds (lN ds χ) p) := q_Cl0 Pd.pa (q_lN hχ _) hp
  have t2 : TY G (rpush (cl cs) rnil) (Cl0 ds (lN ds χ') p) := q_Cl0 Pd.pa (q_lN hχ' _) hp
  have oB := ok_same (G := G) Pd.pa hχ hχ'
  have i1 := extS (Ax := Ax) L hψ hψ' t1
  have i2 : Pr G Ax (.imp (Coex ds χ χ') (.iff (B2 S cs ds ψ' χ p) (B2 S cs ds ψ' χ' p))) :=
    ex_iffC rich cc (cl_pred Pc.pa) oB (u := .conj (fitS S cs ψ') (Cl0 ds (lN ds χ) p)) (w := .conj (fitS S cs ψ') (Cl0 ds (lN ds χ') p)) ⟨q_fitS L.toLaw Pc.pa hψ', t1⟩ ⟨q_fitS L.toLaw Pc.pa hψ', t2⟩ fun h hh => by
      show Pr G Ax (.imp _ (.iff (.conj (rat h (fitS S cs ψ')) (rat h (Cl0 ds (lN ds χ) p))) (.conj (rat h (fitS S cs ψ')) (rat h (Cl0 ds (lN ds χ') p)))))
      rw [open_Cl2, open_Cl2]
      have o := qrat_ok hh (q_fitS (G := G) (B := rnil) L.toLaw Pc.pa hψ')
      exact lin1 cc (p20_11 (Ax := Ax) rich cc Pd.pa hχ hχ' (q_at hp hh)) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc i1 fun _ => lin1 cc i2 fun _ => lin0 (by sig) (by prop)
/-- [A] : [R] . p(A,R), if p holds of functions that determine A and R. -/
theorem B2_I {g h : Nat} (hg : G g = some (cl cs)) (hh : G h = some (cl ds)) : Pr G Ax (.imp (.conj (CoS S cs (lett cs g) ψ) (.conj (Coex ds (lett ds h) χ) (rat2 g h p))) (B2 S cs ds ψ χ p)) := by
  have t1 : TY G (rpush (cl cs) rnil) (Cl0 ds (lN ds χ) p) := q_Cl0 Pd.pa (q_lN hχ _) hp
  have i := QTrace.exI (Ax := Ax) hg (u := .conj (fitS S cs ψ) (Cl0 ds (lN ds χ) p)) ⟨q_fitS L.toLaw Pc.pa hψ, t1⟩ (cl_pred Pc.pa)
  have i : Pr G Ax (.imp (.conj (rat g (fitS S cs ψ)) (rat g (Cl0 ds (lN ds χ) p))) (B2 S cs ds ψ χ p)) := i
  rw [open_fitS L.toLaw, open_Cl2] at i
  have j := cl_I (Ax := Ax) Pd.pa hχ (q_at hp hg) hh
  exact lin1 Ec.cc i fun _ => lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
theorem B2_E {C : RF} (oC : OK G C) (k : ∀ g h, G g = some (cl cs) → G h = some (cl ds) → Pr G Ax (.imp (.conj (CoS S cs (lett cs g) ψ) (.conj (Coex ds (lett ds h) χ) (rat2 g h p))) C)) :
    Pr G Ax (.imp (B2 S cs ds ψ χ p) C) := by
  have t1 : TY G (rpush (cl cs) rnil) (Cl0 ds (lN ds χ) p) := q_Cl0 Pd.pa (q_lN hχ _) hp
  refine exE Ec.rich (cl_pred Pc.pa) oC (u := .conj (fitS S cs ψ) (Cl0 ds (lN ds χ) p)) ⟨q_fitS L.toLaw Pc.pa hψ, t1⟩ fun g hg => ?_
  show Pr G Ax (.imp (.conj (rat g (fitS S cs ψ)) (rat g (Cl0 ds (lN ds χ) p))) _)
  rw [open_fitS L.toLaw, open_Cl2]
  have o := q_CoS (G := G) (B := rnil) L.toLaw Pc.pa (q_lett hg) hψ
  have j : Pr G Ax (.imp (Cl0 ds χ (rapply (under (openA (free g))) p)) (.imp (CoS S cs (lett cs g) ψ) C)) := cl_E Ec.rich Pd.pa ⟨o, oC⟩ hχ (q_at hp hg) fun h hh => lin1 Ec.cc (k g h hg hh) fun _ => lin0 (by sig) (by prop)
  exact lin1 Ec.cc j fun _ => lin0 (by sig) (by prop)
omit hψ hχ in
include hq in
theorem cong_S2' : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (CoS (S2 S cs ds) (A2 (cl cs) (cl ds)) p q)) := by
  have rich := Ec.rich; have cc := Ec.cc
  have pc := cl_pred Pc.pa; have pd := cl_pred Pd.pa
  have L2 := law_S2 L.toLaw Pc.pa Pd.pa
  have t : TY G (rpush (cl ds) (rpush (cl cs) rnil)) (.iff p q) := ⟨⟨hp, hq⟩, hq, hp⟩
  have oH : OK G (allN (A2 (cl cs) (cl ds)) (.iff p q)) := ⟨pc, pd, t⟩
  refine genC2 rich pc pd (u := .iff (S2 S cs ds p) (S2 S cs ds q)) ⟨⟨L2.ty hp, L2.ty hq⟩, L2.ty hq, L2.ty hp⟩ oH fun g h hg hh => ?_
  show Pr G Ax (.imp _ (.iff (rat2 g h (S2 S cs ds p)) (rat2 g h (S2 S cs ds q))))
  rw [open_S2 L.toLaw, open_S2 L.toLaw]
  have lg := q_lett (G := G) hg; have lh := q_lett (G := G) hh
  have one : ∀ {p q : RF}, TY G (pushN (A2 (cl cs) (cl ds)) rnil) p → TY G (pushN (A2 (cl cs) (cl ds)) rnil) q → (∀ k f, G k = some (cl cs) → G f = some (cl ds) → Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.imp (rat2 k f p) (rat2 k f q)))) →
      OK G (allN (A2 (cl cs) (cl ds)) (.iff p q)) → Pr G Ax (.imp (B2 S cs ds (lett cs g) (lett ds h) p) (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (B2 S cs ds (lett cs g) (lett ds h) q))) := fun hp hq m o =>
    B2_E L lg lh hp ⟨o, ok_B2 L.toLaw lg lh hq⟩ fun k f hk hf => lin1 cc (m k f hk hf) fun _ => lin1 cc (B2_I L lg lh hq hk hf) fun _ => lin0 (by sig) (by prop)
  have m1 := one hp hq (fun k f hk hf => by
    have i := at_two (Ax := Ax) cc pc pd t hk hf
    have i : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.iff (rat2 k f p) (rat2 k f q))) := i
    exact lin1 cc i fun _ => lin0 (by sig) (by prop)) oH
  have oB1 := ok_B2 L.toLaw lg lh hp; have oB2 := ok_B2 L.toLaw lg lh hq
  have m2 : Pr G Ax (.imp (B2 S cs ds (lett cs g) (lett ds h) q) (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (B2 S cs ds (lett cs g) (lett ds h) p))) :=
    B2_E L lg lh hq ⟨oH, oB1⟩ fun k f hk hf => by
      have i := at_two (Ax := Ax) cc pc pd t hk hf
      have i : Pr G Ax (.imp (allN (A2 (cl cs) (cl ds)) (.iff p q)) (.iff (rat2 k f p) (rat2 k f q))) := i
      exact lin1 cc i fun _ => lin1 cc (B2_I L lg lh hp hk hf) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc m1 fun _ => lin1 cc m2 fun _ => lin0 (by sig) (by prop)
omit hψ hχ hp in
theorem cong_S2 : Lawful G Ax (S2 S cs ds) (A2 (cl cs) (cl ds)) := ⟨law_S2 L.toLaw Pc.pa Pd.pa, fun h k => cong_S2' L h k⟩
include hq in
theorem coS2_at : Pr G Ax (.imp (CoS (S2 S cs ds) (A2 (cl cs) (cl ds)) p q) (.imp (B2 S cs ds ψ χ p) (B2 S cs ds ψ χ q))) := by
  have rich := Ec.rich; have cc := Ec.cc
  have pc := cl_pred Pc.pa; have pd := cl_pred Pd.pa
  have L2 := law_S2 L.toLaw Pc.pa Pd.pa
  have oH := q_CoS (G := G) (B := rnil) L2 (pa2 pc pd) hp hq
  have o2 := ok_B2 L.toLaw hψ hχ hq
  have k : Pr G Ax (.imp (B2 S cs ds ψ χ p) (.imp (CoS (S2 S cs ds) (A2 (cl cs) (cl ds)) p q) (B2 S cs ds ψ χ q))) := B2_E L hψ hχ hp ⟨oH, o2⟩ fun g h hg hh => by
    have lg := q_lett (G := G) hg; have lh := q_lett (G := G) hh
    have tt : TY G (rpush (cl ds) (rpush (cl cs) rnil)) (.iff (S2 S cs ds p) (S2 S cs ds q)) := ⟨⟨L2.ty hp, L2.ty hq⟩, L2.ty hq, L2.ty hp⟩
    have i := at_two (Ax := Ax) cc pc pd tt hg hh
    have i : Pr G Ax (.imp (CoS (S2 S cs ds) (A2 (cl cs) (cl ds)) p q) (.iff (rat2 g h (S2 S cs ds p)) (rat2 g h (S2 S cs ds q)))) := i
    rw [open_S2 L.toLaw, open_S2 L.toLaw] at i
    have k0 : Pr G Ax (Coex ds (lett ds h) (lett ds h)) := necN rich Pd.pa (p := .iff (lett ds h) (lett ds h)) ⟨⟨lh, lh⟩, lh, lh⟩ (by prop)
    exact lin1 cc i fun _ => lin1 cc (B2_I L lg lh hp hg hh) fun _ => lin1 cc (coS_refl L lg) fun _ => lin1 cc k0 fun _ => lin1 cc (B2_ext L lg hψ lh hχ hq) fun _ => lin0 (by sig) (by prop)
  exact lin1 cc k fun _ => lin0 (by sig) (by prop)
/-- **∗21·3** for two relations: A K R .≡. p(A,R), A and R being taken with the scope of the whole. -/
theorem g21_3b [P2 : PrA (A2 (cl cs) (cl ds))] [E2 : Cal G Ax (A2 (cl cs) (cl ds))] (d : RedAt G Ax (A2 (cl cs) (cl ds)) p) : Pr G Ax (.iff (MemK2 S cs ds p ψ χ) (B2 S cs ds ψ χ p)) := by
  have L2 : Lawful G Ax (S2 S cs ds) (A2 (cl cs) (cl ds)) := cong_S2 L
  refine scopeS L2 hp d (f := ClS S cs (lN cs ψ) (Cl0 ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0))))) (q_ClS L.toLaw Pc.pa (q_lN hψ _) (q_Cl0 Pd.pa (q_lN (q_lN hχ _) _) ⟨_, .ap (.ap (.idx rfl) (.idx rfl)) (.idx rfl)⟩)) (ok_B2 L.toLaw hψ hχ hp) fun F hF => ?_
  have l : TY G (pushN (A2 (cl cs) (cl ds)) rnil) (lett (A2 (cl cs) (cl ds)) F) := q_lett hF
  have e : rat F (ClS S cs (lN cs ψ) (Cl0 ds (lN ds (lN ds χ)) (.atom (app (app (bound 2) (bound 1)) (bound 0))))) = B2 S cs ds ψ χ (lett (A2 (cl cs) (cl ds)) F) := by
    show rapply _ _ = _
    rw [apply_ClS L.toLaw, open_lN, apply_Cl0, apply_lN, open_lN]; rfl
  rw [e]
  exact lin1 Ec.cc (coS2_at L hψ hχ l hp) fun _ => lin1 Ec.cc (coS2_at L hψ hχ hp l) fun _ => lin1 Ec.cc (coS_sym L2 l hp) fun _ => lin0 (by sig) (by prop)
end Both
end M3

#print axioms M3.ClS_id
#print axioms M3.fitS_under
#print axioms M3.apply_ClS
#print axioms M3.open_fitS
#print axioms M3.q_CoS
#print axioms M3.q_fitS
#print axioms M3.q_ClS
#print axioms M3.q_EqS
#print axioms M3.apply_EqS
#print axioms M3.law_id
#print axioms M3.lawful_id
#print axioms M3.act_rot
#print axioms M3.act_keep
#print axioms M3.rot_under
#print axioms M3.keep_under
#print axioms M3.q_rot
#print axioms M3.q_keep
#print axioms M3.law_S1
#print axioms M3.law_S2
#print axioms M3.some_S
#print axioms M3.coS_sym
#print axioms M3.coS_tr
#print axioms M3.coS_refl
#print axioms M3.extS
#print axioms M3.scopeS
#print axioms M3.ident_co
#print axioms M3.eqS_co
#print axioms M3.eqS_turn
#print axioms M3.eqS_refl
#print axioms M3.eqS_1
#print axioms M3.eqS_2
#print axioms M3.open_isV
#print axioms M3.open_visV
#print axioms M3.open_IsVS
#print axioms M3.q_isV
#print axioms M3.q_visV
#print axioms M3.q_IsCS
#print axioms M3.q_IsVS
#print axioms M3.ok_IotaS
#print axioms M3.ok_ES
#print axioms M3.IsCS_at
#print axioms M3.IsCS_ext
#print axioms M3.iotaS_put
#print axioms M3.g30_3
#print axioms M3.g20_59
#print axioms M3.g30_4
#print axioms M3.g14_21
#print axioms M3.iotaS_eqv
#print axioms M3.putS_eq
#print axioms M3.putS_eq'
#print axioms M3.ty_IotaEq1
#print axioms M3.open_IotaEq1
#print axioms M3.ok_IotaEq
#print axioms M3.putS_two
#print axioms M3.undN_fix
#print axioms M3.lN_fix
#print axioms M3.ty_memVV
#print axioms M3.apply_memVV
#print axioms M3.open_memVV
#print axioms M3.open_memKV
#print axioms M3.ty_memKV
#print axioms M3.ok_MemK
#print axioms M3.open_S1
#print axioms M3.cong_S1
#print axioms M3.coS1_at
#print axioms M3.g21_3
#print axioms M3.f21_3
#print axioms M3.open_S2
#print axioms M3.ok_B2
#print axioms M3.ok_MemK2
#print axioms M3.B2_ext
#print axioms M3.B2_I
#print axioms M3.B2_E
#print axioms M3.cong_S2'
#print axioms M3.cong_S2
#print axioms M3.coS2_at
#print axioms M3.g21_3b
