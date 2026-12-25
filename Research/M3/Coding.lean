import Research.M3.Hierarchy
import Research.M3.OrderConservative
/-
CC-093, CC-094, CC-095 · Functions of every type, coded by predicative ones.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

`OrderConservative` read "(∃g) … g …", for g of a high order over predicative
arguments, as "(∃F, ζ) … F(x̂, ζ) …". Here every type is so treated. A function Ψ of
a function g that is itself coded by F, ζ becomes a function of F and ζ; and so on
through all types. Two things need care.

* A *name* g of a non-predicative type has no code: nothing is known of what a
  given Ξ does to it. So the finitely many names are kept beside the codes, and a
  function of such an argument has one code for each name and one for the codes.
* The code of g does not say which other codes stand for "the same" g. It need not:
  no axiom compares functions. A code is an object by itself.

`cT a` lists the predicative types that code the type a. `Ob X` are the objects:
those already there (`old`), the names kept (`nam`), and codes (`st`), filled with
the arguments so far. `tl` turns a formula with apparent variables of all types into
one with predicative apparent variables: `tl_typed` (it does not raise the order),
`tl_matrix` (a matrix stays one) and `tl_tru` (it says the same in the structure of
objects). The use is in `Unrestricted`.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

/-! ## 1. Lists of types and of objects -/

def ofL : List RTy → Args
  | [] => .nil
  | a :: l => .cons a (ofL l)
def All2 {X : Type} (P : RTy → X → Prop) : List RTy → List X → Prop
  | [], [] => True
  | a :: l, x :: c => P a x ∧ All2 P l c
  | _, _ => False

section Lists
variable {X Y : Type} {P : RTy → X → Prop}
theorem all2_append {l l' : List RTy} {c c' : List X} (h : All2 P l c) (k : All2 P l' c') : All2 P (l ++ l') (c ++ c') := by
  induction l generalizing c with
  | nil => cases c with | nil => exact k | cons => exact h.elim
  | cons a l ih => cases c with | nil => exact h.elim | cons x c => exact ⟨h.1, ih h.2⟩
theorem all2_split {l l' : List RTy} {c : List X} (h : All2 P (l ++ l') c) : All2 P l (c.take l.length) ∧ All2 P l' (c.drop l.length) := by
  induction l generalizing c with
  | nil => exact ⟨trivial, h⟩
  | cons a l ih => cases c with | nil => exact h.elim | cons x c => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
theorem all2_length {l : List RTy} {c : List X} (h : All2 P l c) : c.length = l.length := by
  induction l generalizing c with
  | nil => cases c with | nil => rfl | cons => exact h.elim
  | cons a l ih => cases c with | nil => exact h.elim | cons x c => exact congrArg Nat.succ (ih h.2)
theorem all2_map {R : RTy → Y → Prop} {f : X → Y} (h : ∀ a x, P a x → R a (f x)) {l : List RTy} {c : List X} (k : All2 P l c) : All2 R l (c.map f) := by
  induction l generalizing c with
  | nil => cases c with | nil => trivial | cons => exact k.elim
  | cons a l ih => cases c with | nil => exact k.elim | cons x c => exact ⟨h _ _ k.1, ih k.2⟩
theorem all2_nil {l : List RTy} (h : All2 P l []) : l = [] := by cases l with | nil => rfl | cons => exact h.elim
end Lists

theorem pushN_snoc (l : List RTy) (a : RTy) (B : RCtx) : pushN (ofL (l ++ [a])) B = rpush a (pushN (ofL l) B) := by
  induction l generalizing B with
  | nil => rfl
  | cons b l ih => exact ih _
theorem pushN_append (l l' : List RTy) (B : RCtx) : pushN (ofL (l ++ l')) B = pushN (ofL l') (pushN (ofL l) B) := by
  induction l generalizing B with
  | nil => rfl
  | cons b l ih => exact ih _
theorem lenA_ofL (l : List RTy) : lenA (ofL l) = l.length := by
  induction l with | nil => rfl | cons a l ih => exact congrArg Nat.succ ih

/-- Predicative types of order below n. -/
def Lo (n : Nat) (l : List RTy) : Prop := ∀ a ∈ l, Predicative a ∧ order a < n
theorem lo_append {n : Nat} {l l' : List RTy} (h : Lo n l) (k : Lo n l') : Lo n (l ++ l') := fun a m => (List.mem_append.mp m).elim (h a) (k a)
theorem lo_mono {n m : Nat} (e : n ≤ m) {l : List RTy} (h : Lo n l) : Lo m l := fun a k => ⟨(h a k).1, by have := (h a k).2; omega⟩
theorem lo_one {n : Nat} {a : RTy} (p : Predicative a) (o : order a < n) : Lo n [a] := fun b m => by
  rcases List.mem_singleton.mp m with rfl; exact ⟨p, o⟩
theorem lo_args {n : Nat} {l : List RTy} (h : Lo n l) : PredicativeA (ofL l) ∧ (0 < n → maxOrder (ofL l) < n) := by
  induction l with
  | nil => exact ⟨trivial, id⟩
  | cons a l ih =>
    have a1 := h a (.head _)
    have a2 := ih fun b m => h b (.tail _ m)
    exact ⟨⟨a1.1, a2.1⟩, fun p => Nat.max_lt.mpr ⟨a1.2, a2.2 p⟩⟩
theorem max_snoc (l : List RTy) (a : RTy) : maxOrder (ofL (l ++ [a])) = max (maxOrder (ofL l)) (order a) := by
  induction l with
  | nil => show max _ 0 = max 0 _; omega
  | cons b l ih => show max _ (maxOrder (ofL (l ++ [a]))) = max (max _ _) _; rw [ih]; omega
/-- The type of the function that codes one of order n of arguments l. -/
abbrev fT (l : List RTy) (n : Nat) : RTy := .pred (ofL (l ++ [padT (n-1)])) n
theorem fT_max {l : List RTy} {n : Nat} (h : Lo n l) (p : 0 < n) : maxOrder (ofL (l ++ [padT (n-1)])) + 1 = n := by
  rw [max_snoc, order_pad]; have := (lo_args h).2 p; omega
theorem fT_predicative {l : List RTy} {n : Nat} (h : Lo n l) (p : 0 < n) : Predicative (fT l n) :=
  ⟨(lo_args (lo_append h (lo_one (pad_predicative (n-1)) (by rw [order_pad]; omega)))).1, (fT_max h p).symm⟩

/-! ## 2. The types that code a type -/

section Types
variable (K : RTy → List Nat)
open Classical in
mutual
/-- The types coding a. K a are the names of type a that are kept. -/
noncomputable def cT : RTy → List RTy
  | .ind => []
  | .pred as n => lv as n []
/-- The same with arguments of the types `acc` already put in. -/
noncomputable def lv : Args → Nat → List RTy → List RTy
  | .nil, n, acc => [fT acc n, padT (n-1)]
  | .cons a r, n, acc => if Predicative a then lv r n (acc ++ [a]) else ((K a).flatMap fun _ => lv r n acc) ++ lv r n (acc ++ cT a)
end
open Classical in
noncomputable def ln : Args → Nat
  | .nil => 2
  | .cons a r => if Predicative a then ln r else (K a).length * ln r + ln r

variable {K}
theorem sum_const (m : Nat) : ∀ l : List Nat, (l.map fun _ => m).sum = l.length * m
  | [] => (Nat.zero_mul m).symm
  | _ :: l => by simp [sum_const m l, Nat.succ_mul, Nat.add_comm]
theorem lv_length : ∀ (as : Args) (n : Nat) (acc : List RTy), (lv K as n acc).length = ln K as
  | .nil, _, _ => by simp [lv, ln]
  | .cons a r, n, acc => by
    by_cases h : Predicative a
    · simp only [lv, ln, h, ite_true]; exact lv_length r n _
    · simp only [lv, ln, h, ite_false, List.length_append, List.length_flatMap]
      rw [lv_length r n (acc ++ cT K a), show (fun _ : Nat => (lv K r n acc).length) = fun _ => ln K r from funext fun _ => lv_length r n acc]
      rw [sum_const]
mutual
theorem cT_lo : (a : RTy) → WF a → ¬ Predicative a → Lo (order a + 1) (cT K a)
  | .ind, _, h => (h trivial).elim
  | .pred as n, w, _ => by simp only [cT]; exact lv_lo as w.1 w.2 fun _ m => by cases m
theorem lv_lo : (as : Args) → WFA as → ∀ {n : Nat} {acc : List RTy}, maxOrder as < n → Lo n acc → Lo (n+1) (lv K as n acc)
  | .nil, _, n, acc, o, h => by
    have p : 0 < n := o
    simp only [lv]
    exact fun a m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨fT_predicative h p, Nat.lt_succ_self _⟩
      · rcases List.mem_singleton.mp m with rfl; exact ⟨pad_predicative _, by rw [order_pad]; omega⟩
  | .cons a r, w, n, acc, o, h => by
    have oa : order a < n := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) o
    have or : maxOrder r < n := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) o
    by_cases p : Predicative a
    · simp only [lv, p, ite_true]; exact lv_lo r w.2 or (lo_append h (lo_one p oa))
    · simp only [lv, p, ite_false]
      refine lo_append (fun b m => ?_) (lv_lo r w.2 or (lo_append h (lo_mono (by omega) (cT_lo a w.1 p))))
      obtain ⟨_, _, m⟩ := List.mem_flatMap.mp m
      exact lv_lo r w.2 or h b m
end
end Types

/-! ## 3. Objects -/

/-- An object: an old one, a name kept, or a code: a function of order n with the
    arguments `as` still to come, the arguments `ws` put in, and codes c. -/
inductive Ob (X : Type) where
  | old (x : X)
  | nam (y : Nat)
  | st (as : Args) (n : Nat) (ws c : List X)
  | dead

section Objects
variable {X Y : Type} (K : RTy → List Nat)
def Ob.map (f : X → Y) : Ob X → Ob Y
  | .old x => .old (f x)
  | .nam y => .nam y
  | .st as n ws c => .st as n (ws.map f) (c.map f)
  | .dead => .dead
/-- The part of c for the name y, and the part for codes. -/
def seg (l y : Nat) : List Nat → List X → List X
  | [], _ => []
  | z :: zs, c => if z = y then c.take l else seg l y zs (c.drop l)
def aft (l : Nat) : List Nat → List X → List X
  | [], c => c
  | _ :: zs, c => aft l zs (c.drop l)
def oldOf (nm : Nat → X) : Ob X → Option X
  | .old x => some x
  | .nam y => some (nm y)
  | _ => none
open Classical in
/-- One more argument for a code. -/
noncomputable def step (a : RTy) (r : Args) (n : Nat) (ws c : List X) (v : Ob X) : Ob X :=
  if Predicative a then match v with
    | .old x => .st r n (ws ++ [x]) c
    | _ => .dead
  else match v with
    | .nam y => if y ∈ K a then .st r n ws (seg (ln K r) y (K a) c) else .dead
    | .st as m [] d => if a = .pred as m then .st r n (ws ++ d) (aft (ln K r) (K a) c) else .dead
    | _ => .dead
def joinO (ap : X → X → X) : Option X → Option X → Ob X
  | some x, some z => .old (ap x z)
  | _, _ => .dead
noncomputable def apO (ap : X → X → X) (nm : Nat → X) (f v : Ob X) : Ob X :=
  match f with
  | .st (.cons a r) n ws c => step K a r n ws c v
  | f => joinO ap (oldOf nm f) (oldOf nm v)
def apL (ap : X → X → X) (f : X) : List X → X
  | [] => f
  | w :: ws => apL ap (ap f w) ws

theorem seg_map (f : X → Y) (l y : Nat) : ∀ (zs : List Nat) (c : List X), (seg l y zs c).map f = seg l y zs (c.map f)
  | [], _ => rfl
  | z :: zs, c => by
    by_cases h : z = y
    · simp [seg, h, List.map_take]
    · simp only [seg, h, ite_false]; rw [seg_map f l y zs, List.map_drop]
theorem aft_map (f : X → Y) (l : Nat) : ∀ (zs : List Nat) (c : List X), (aft l zs c).map f = aft l zs (c.map f)
  | [], _ => rfl
  | z :: zs, c => by simp only [aft]; rw [aft_map f l zs, List.map_drop]
theorem oldOf_map {f : X → Y} {nm : Nat → X} {nm' : Nat → Y} (h : ∀ y, f (nm y) = nm' y) (o : Ob X) : oldOf nm' (o.map f) = (oldOf nm o).map f := by
  cases o <;> simp [oldOf, Ob.map, h]
theorem step_map (f : X → Y) (a : RTy) (r : Args) (n : Nat) (ws c : List X) (v : Ob X) : (step K a r n ws c v).map f = step K a r n (ws.map f) (c.map f) (v.map f) := by
  by_cases p : Predicative a
  · cases v <;> simp [step, p, Ob.map]
  · cases v with
    | old => simp [step, p, Ob.map]
    | dead => simp [step, p, Ob.map]
    | nam y => by_cases h : y ∈ K a <;> simp [step, p, Ob.map, h, seg_map]
    | st as m us d =>
      cases us with
      | cons => simp [step, p, Ob.map]
      | nil =>
        by_cases h : a = .pred as m
        · subst h; simp [step, p, Ob.map, aft_map]
        · simp [step, p, Ob.map, h]
/-- A map that respects application of old objects respects application. -/
theorem apO_map {f : X → Y} {ap : X → X → X} {ap' : Y → Y → Y} {nm : Nat → X} {nm' : Nat → Y} (h : ∀ x z, f (ap x z) = ap' (f x) (f z)) (k : ∀ y, f (nm y) = nm' y) (o v : Ob X) :
    (apO K ap nm o v).map f = apO K ap' nm' (o.map f) (v.map f) := by
  have old : ∀ o : Ob X, (joinO ap (oldOf nm o) (oldOf nm v)).map f = joinO ap' (oldOf nm' (o.map f)) (oldOf nm' (v.map f)) := fun o => by
    rw [oldOf_map k, oldOf_map k]
    cases oldOf nm o <;> cases oldOf nm v <;> simp [Ob.map, h, joinO]
  cases o with
  | old x => exact old (.old x)
  | nam y => exact old (.nam y)
  | dead => exact old .dead
  | st as n ws c =>
    cases as with
    | nil => exact old (.st .nil n ws c)
    | cons a r => exact step_map K f a r n ws c v
theorem map_map {Z : Type} (f : X → Y) (g : Y → Z) (o : Ob X) : (o.map f).map g = o.map (g ∘ f) := by cases o <;> simp [Ob.map]
theorem map_congr {f g : X → Y} (h : ∀ x, f x = g x) (o : Ob X) : o.map f = o.map g := by rw [show f = g from funext h]
theorem map_apL {f : X → Y} {ap : X → X → X} {ap' : Y → Y → Y} (h : ∀ x z, f (ap x z) = ap' (f x) (f z)) (ws : List X) : ∀ F : X, f (apL ap F ws) = apL ap' (f F) (ws.map f) := by
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih => intro F; show f (apL ap (ap F w) ws) = apL ap' (ap' (f F) (f w)) _; rw [ih, h]
end Objects

/-- The segments of a list of codes have the right types. -/
theorem all2_seg {X : Type} {P : RTy → X → Prop} {L : List RTy} {l y : Nat} (e : L.length = l) : ∀ {zs : List Nat} {c : List X} {L' : List RTy}, All2 P ((zs.flatMap fun _ => L) ++ L') c →
    (y ∈ zs → All2 P L (seg l y zs c)) ∧ All2 P L' (aft l zs c)
  | [], _, _, h => ⟨fun m => (nomatch m), h⟩
  | z :: zs, c, L', h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have k := all2_split h
    rw [e] at k
    have ih := all2_seg (y := y) e k.2
    refine ⟨fun m => ?_, ih.2⟩
    by_cases q : z = y
    · simp only [seg, q, ite_true]; exact k.1
    · simp only [seg, q, ite_false]
      exact ih.1 ((List.mem_cons.mp m).resolve_left fun h => q h.symm)
/-- One list of codes from the parts. -/
theorem all2_assemble {X : Type} {P : RTy → X → Prop} {L L' : List RTy} {l : Nat} (e : L.length = l) (R : Nat → List X → Prop) (R' : List X → Prop) (h' : ∃ c, All2 P L' c ∧ R' c) :
    ∀ zs : List Nat, (∀ y ∈ zs, ∃ c, All2 P L c ∧ R y c) → ∃ c, All2 P ((zs.flatMap fun _ => L) ++ L') c ∧ (∀ y ∈ zs, R y (seg l y zs c)) ∧ R' (aft l zs c)
  | [], _ => by obtain ⟨c, h, k⟩ := h'; exact ⟨c, h, fun _ m => (nomatch m), k⟩
  | z :: zs, h => by
    obtain ⟨d, d1, d2⟩ := h z (.head _)
    obtain ⟨c, c1, c2, c3⟩ := all2_assemble e R R' h' zs fun y m => h y (.tail _ m)
    have ld : d.length = l := (all2_length d1).trans e
    refine ⟨d ++ c, by rw [List.flatMap_cons, List.append_assoc]; exact all2_append d1 c1, fun y m => ?_, ?_⟩
    · by_cases q : z = y
      · subst q; simp only [seg, ite_true]; rw [← ld, List.take_left]; exact d2
      · simp only [seg, q, ite_false]; rw [← ld, List.drop_left, ld]; exact c2 y ((List.mem_cons.mp m).resolve_left fun h => q h.symm)
    · show R' (aft l zs ((d ++ c).drop l)); rw [← ld, List.drop_left, ld]; exact c3

end M3

#print axioms M3.all2_append
#print axioms M3.all2_split
#print axioms M3.all2_length
#print axioms M3.all2_map
#print axioms M3.all2_nil
#print axioms M3.pushN_snoc
#print axioms M3.pushN_append
#print axioms M3.lenA_ofL
#print axioms M3.lo_append
#print axioms M3.lo_mono
#print axioms M3.lo_one
#print axioms M3.lo_args
#print axioms M3.max_snoc
#print axioms M3.fT_max
#print axioms M3.fT_predicative
#print axioms M3.sum_const
#print axioms M3.lv_length
#print axioms M3.cT_lo
#print axioms M3.lv_lo
#print axioms M3.seg_map
#print axioms M3.aft_map
#print axioms M3.oldOf_map
#print axioms M3.step_map
#print axioms M3.apO_map
#print axioms M3.map_map
#print axioms M3.map_congr
#print axioms M3.map_apL
#print axioms M3.all2_seg
#print axioms M3.all2_assemble
