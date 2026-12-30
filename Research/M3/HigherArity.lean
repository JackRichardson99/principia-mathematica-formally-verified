import Research.M3.Symmetry
/-
CC-054 · Reducibility at more than two arguments: the higher does not follow
from the lower.
Experimental, AI-drafted, pending review by Codex. No existing file is changed.

PM p. 174: "In dealing with relations between more than two terms, similar
assumptions would be needed for three, four, ... variables."

For every k there is a model of comprehension at all arities and of reducibility
at every arity up to k, for all argument types, in which reducibility fails for
k+1 individuals. The model:

* `Inc`     : a relation of k+1 individuals with the extension property (the bits
              of the largest term decide), so that finite partial isomorphisms
              extend to automorphisms (`homogeneous`);
* order > 1 : the functions with finite support under the automorphisms;
* order 1   : those among them that depend, over some finite list A, only on
              instances of `Inc` with at least one term in A (`Wk`).

A function of at most k individuals with finite support depends only on such
instances, since k+1 distinct terms must include one of A. `Inc` itself does not.
-/
namespace M3
open M2 M2.SectionB M2.SectionB.RouteA M2.SectionB.Typed M2.SectionB.TermSpec
open T F Q

variable {G : RCtx}

/-! ## 1. A relation with the extension property -/

def codeL : List Nat → Nat
  | [] => 0
  | x :: l => 2^x * (2 * codeL l + 1)
theorem pow_odd : ∀ {x y m n : Nat}, 2^x * (2*m+1) = 2^y * (2*n+1) → x = y ∧ m = n
  | 0, 0, _, _, h => ⟨rfl, by omega⟩
  | 0, y+1, m, n, h => by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] at h; omega
  | x+1, 0, m, n, h => by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm] at h; omega
  | x+1, y+1, m, n, h => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_left_comm (2^y)] at h
    have := pow_odd (Nat.eq_of_mul_eq_mul_left (by decide) h)
    exact ⟨by omega, this.2⟩
theorem codeL_inj : ∀ {l m : List Nat}, codeL l = codeL m → l = m
  | [], [], _ => rfl
  | [], x :: l, h => absurd h (Nat.ne_of_lt (Nat.mul_pos (Nat.two_pow_pos x) (Nat.succ_pos (2 * codeL l))))
  | x :: l, [], h => absurd h.symm (Nat.ne_of_lt (Nat.mul_pos (Nat.two_pow_pos x) (Nat.succ_pos (2 * codeL l))))
  | _ :: _, _ :: _, h => by have := pow_odd h; rw [this.1, codeL_inj this.2]
theorem codeL_bound (N : Nat) : ∀ m, ∃ B, ∀ l : List Nat, l.length = m → (∀ x ∈ l, x ≤ N) → codeL l < B
  | 0 => ⟨1, fun l h _ => by cases l with | nil => exact Nat.one_pos | cons => cases h⟩
  | m+1 => by
    obtain ⟨B, h⟩ := codeL_bound N m
    refine ⟨2^N * (2*B+1), fun l e k => ?_⟩
    cases l with
    | nil => cases e
    | cons x l =>
      have := h l (by simpa using e) fun y hy => k y (.tail _ hy)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (k x (.head _))))
        (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _))

/-- A number with prescribed bits below B, as large as we please. -/
theorem bits (P : Nat → Prop) : ∀ B, ∃ y : Nat, ∀ c < B, (y.testBit c = true ↔ P c)
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | B+1 => by
    obtain ⟨y, h⟩ := bits P B
    by_cases hP : P B <;> by_cases hB : y.testBit B = true
    · exact ⟨y, fun c hc => by by_cases e : c = B; (subst e; simp [hP, hB]); exact h c (by omega)⟩
    · refine ⟨y ||| 2^B, fun c hc => ?_⟩
      by_cases e : c = B
      · subst e; simp [hP, Nat.testBit_or]
      · rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [Ne.symm e, h c (by omega)]
    · refine ⟨y ^^^ 2^B, fun c hc => ?_⟩
      by_cases e : c = B
      · subst e; simp [hP, hB, Nat.testBit_xor]
      · rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp [Ne.symm e, h c (by omega)]
    · exact ⟨y, fun c hc => by by_cases e : c = B; (subst e; simp [hP, hB]); exact h c (by omega)⟩
theorem bits_big (P : Nat → Prop) (B N : Nat) : ∃ y : Nat, N < y ∧ ∀ c < B, (y.testBit c = true ↔ P c) := by
  obtain ⟨y, h⟩ := bits P B
  refine ⟨y ||| 2^(max B N), ?_, fun c hc => ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_right B N) Nat.lt_two_pow_self) Nat.right_le_or
  · rw [Nat.testBit_or, Nat.testBit_two_pow]
    simp [show ¬ max B N = c by omega, h c hc]

def maxL : List Nat → Nat
  | [] => 0
  | x :: l => max x (maxL l)
theorem maxL_eq {y : Nat} : ∀ {T : List Nat}, (∀ z ∈ T, z ≤ y) → y ∈ T → maxL T = y := by
  have le : ∀ {T : List Nat}, (∀ z ∈ T, z ≤ y) → maxL T ≤ y := by
    intro T; induction T with
    | nil => exact fun _ => Nat.zero_le _
    | cons a T ih => exact fun h => Nat.max_le.mpr ⟨h a (.head _), ih fun z hz => h z (.tail _ hz)⟩
  have ge : ∀ {T : List Nat}, y ∈ T → y ≤ maxL T := by
    intro T; induction T with
    | nil => exact fun h => (nomatch h)
    | cons a T ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact fun {T} h k => Nat.le_antisymm (le h) (ge k)
def pat (y z : Nat) : Nat := if z = y then 0 else z + 1
/-- The largest term decides, by the bit that codes the pattern. -/
def Inc (T : List Nat) : Prop := (maxL T).testBit (codeL (T.map (pat (maxL T)))) = true

/-- **Extension property**: the instances of `Inc` with the new term y are prescribed. -/
theorem rel_ext (F : List Nat) (m : Nat) (P : Nat → Prop) : ∃ y, (∀ z ∈ F, z < y) ∧
    ∀ T, (∀ z ∈ T, z = y ∨ z ∈ F) → y ∈ T → T.length = m → (Inc T ↔ P (codeL (T.map (pat y)))) := by
  obtain ⟨N, hN⟩ := list_bound F
  obtain ⟨B, hB⟩ := codeL_bound N m
  obtain ⟨y, hy, h⟩ := bits_big P B N
  refine ⟨y, fun z hz => Nat.lt_trans (hN z hz) hy, fun T hT k e => ?_⟩
  have hm : maxL T = y := maxL_eq (fun z hz => by rcases hT z hz with c | c; exact Nat.le_of_eq c; have := hN z c; omega) k
  show (maxL T).testBit _ = true ↔ _
  rw [hm]
  refine h _ (hB _ (by simpa using e) fun x hx => ?_)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  unfold pat; split
  · exact Nat.zero_le _
  · rcases hT z hz with c | c; contradiction; exact hN z c

/-! ## 2. Partial isomorphisms -/

abbrev PL := List (Nat × Nat)
abbrev fsts (T : PL) : List Nat := T.map Prod.fst
abbrev snds (T : PL) : List Nat := T.map Prod.snd
/-- L is one-one and preserves those instances of `Inc` that satisfy Q. -/
structure PI (k : Nat) (Q : PL → Prop) (L : PL) : Prop where
  inj : ∀ p ∈ L, ∀ q ∈ L, (p.1 = q.1 ↔ p.2 = q.2)
  rel : ∀ T : PL, (∀ p ∈ T, p ∈ L) → T.length = k+1 → (fsts T).Nodup → Q T → (Inc (fsts T) ↔ Inc (snds T))

theorem PI.sub {k : Nat} {Q Q' : PL → Prop} {L L' : PL} (h : PI k Q' L') (s : ∀ p ∈ L, p ∈ L') (q : ∀ T, Q T → Q' T) : PI k Q L :=
  ⟨fun a ha b hb => h.inj a (s a ha) b (s b hb), fun T t e n w => h.rel T (fun p hp => s p (t p hp)) e n (q T w)⟩
theorem nodup_iff {T : PL} (h : ∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 ↔ p.2 = q.2)) : (fsts T).Nodup ↔ (snds T).Nodup := by
  induction T with
  | nil => exact .rfl
  | cons a T ih =>
    have ih := ih fun p hp q hq => h p (.tail _ hp) q (.tail _ hq)
    show (a.1 :: fsts T).Nodup ↔ (a.2 :: snds T).Nodup
    rw [List.nodup_cons, List.nodup_cons, ih]
    refine and_congr (not_congr ⟨fun m => ?_, fun m => ?_⟩) .rfl
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨p, hp, (h p (.tail _ hp) a (.head _)).mp e⟩
    · obtain ⟨p, hp, e⟩ := List.mem_map.mp m
      exact List.mem_map.mpr ⟨p, hp, (h p (.tail _ hp) a (.head _)).mpr e⟩
theorem map_two {α β γ : Type} {g : α → β} {f : α → γ} : ∀ {l m : List α}, (∀ p ∈ l, ∀ q ∈ m, g p = g q → f p = f q) → l.map g = m.map g → l.map f = m.map f
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: m, k, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨k a (.head _) b (.head _) h.1, map_two (fun p hp q hq => k p (.tail _ hp) q (.tail _ hq)) h.2⟩

/-- One further term can always be added. -/
theorem PI.ext {k : Nat} {Q : PL → Prop} {L : PL} (h : PI k Q L) (x : Nat) : ∃ y, PI k Q ((x, y) :: L) := by
  by_cases c : ∃ p ∈ L, p.1 = x
  · obtain ⟨p, hp, rfl⟩ := c
    exact ⟨p.2, h.sub (fun q hq => by rcases List.mem_cons.mp hq with e | e; exact e ▸ hp; exact e) fun _ => id⟩
  have fr : ∀ p ∈ L, p.1 ≠ x := fun p hp e => c ⟨p, hp, e⟩
  let g : Nat × Nat → Nat := fun p => if p.1 = x then 0 else p.2 + 1
  obtain ⟨y, big, hy⟩ := rel_ext (snds L) (k+1) fun c => ∃ T : PL, (∀ p ∈ T, p.1 = x ∨ p ∈ L) ∧ c = codeL (T.map g) ∧ Inc (fsts T)
  have ny : ∀ p ∈ L, p.2 ≠ y := fun p hp e => by have := big _ (List.mem_map.mpr ⟨p, hp, rfl⟩); omega
  refine ⟨y, fun p hp q hq => ?_, fun T t e n w => ?_⟩
  · rcases List.mem_cons.mp hp with a | a <;> rcases List.mem_cons.mp hq with b | b
    · subst a; subst b; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · subst a; exact ⟨fun e => absurd e.symm (fr q b), fun e => absurd e.symm (ny q b)⟩
    · subst b; exact ⟨fun e => absurd e (fr p a), fun e => absurd e (ny p a)⟩
    · exact h.inj p a q b
  · by_cases m : (x, y) ∈ T
    · have pg : (snds T).map (pat y) = T.map g := by
        rw [List.map_map]
        refine List.map_congr_left fun p hp => ?_
        show (if p.2 = y then 0 else p.2 + 1) = if p.1 = x then 0 else p.2 + 1
        rcases List.mem_cons.mp (t p hp) with a | a
        · subst a; simp
        · simp [fr p a, ny p a]
      refine Iff.trans ?_ (hy (snds T) (fun z hz => ?_) (List.mem_map.mpr ⟨_, m, rfl⟩) (by simpa using e)).symm
      · rw [pg]
        refine ⟨fun r => ⟨T, fun p hp => ?_, rfl, r⟩, fun ⟨T', h', ec, r⟩ => ?_⟩
        · rcases List.mem_cons.mp (t p hp) with a | a; exact .inl (a ▸ rfl); exact .inr a
        · have : fsts T = fsts T' := map_two (g := g) (fun p hp q hq e => ?_) (codeL_inj ec)
          · rw [this]; exact r
          · have hp' : p.1 = x ∨ p ∈ L := by rcases List.mem_cons.mp (t p hp) with a | a; exact .inl (a ▸ rfl); exact .inr a
            by_cases a : p.1 = x <;> by_cases b : q.1 = x
            · rw [a, b]
            · simp [g, a, b] at e
            · simp [g, a, b] at e
            · simp only [g, a, b, ite_false, Nat.add_right_cancel_iff] at e
              exact (h.inj p (hp'.resolve_left a) q ((h' q hq).resolve_left b)).mpr e
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
        rcases List.mem_cons.mp (t p hp) with a | a; exact .inl (a ▸ rfl); exact .inr (List.mem_map.mpr ⟨p, a, rfl⟩)
    · exact h.rel T (fun p hp => (List.mem_cons.mp (t p hp)).resolve_left fun e => m (e ▸ hp)) e n w

abbrev flip (L : PL) : PL := L.map Prod.swap
theorem flip_flip (L : PL) : flip (flip L) = L := by
  show (L.map Prod.swap).map Prod.swap = L
  rw [List.map_map]; exact (List.map_congr_left fun p _ => rfl).trans (List.map_id L)
theorem fst_flip (L : PL) : fsts (flip L) = snds L := by show (L.map _).map _ = _; rw [List.map_map]; rfl
theorem snd_flip (L : PL) : snds (flip L) = fsts L := by show (L.map _).map _ = _; rw [List.map_map]; rfl
theorem mem_flip {L : PL} {p : Nat × Nat} (h : p ∈ flip L) : p.swap ∈ L := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact hq
theorem PI.flip {k : Nat} {Q : PL → Prop} {L : PL} (h : PI k Q L) (hQ : ∀ T, Q T → Q (flip T)) : PI k Q (flip L) where
  inj p hp q hq := (h.inj _ (mem_flip hp) _ (mem_flip hq)).symm
  rel T t e n w := by
    have t' : ∀ p ∈ M3.flip T, p ∈ L := fun p hp => mem_flip (t _ (mem_flip hp))
    have n' : (fsts (M3.flip T)).Nodup := by
      rw [nodup_iff fun p hp q hq => h.inj p (t' p hp) q (t' q hq), snd_flip]; exact n
    have := h.rel (M3.flip T) t' (by simpa using e) n' (hQ T w)
    rw [fst_flip, snd_flip] at this; exact this.symm
theorem PI.ext' {k : Nat} {Q : PL → Prop} {L : PL} (h : PI k Q L) (hQ : ∀ T, Q T → Q (M3.flip T)) (y : Nat) : ∃ x, PI k Q ((x, y) :: L) := by
  obtain ⟨x, hx⟩ := (h.flip hQ).ext y
  have := hx.flip hQ
  exact ⟨x, by rw [show M3.flip ((y, x) :: M3.flip L) = (x, y) :: M3.flip (M3.flip L) from rfl, flip_flip] at this; exact this⟩

/-! ## 3. Homogeneity -/

/-- The automorphisms of `Inc` on k+1 distinct terms. -/
def Aut (k : Nat) (p : Pm Nat) : Prop := p.Ok ∧ ∀ T : List Nat, T.length = k+1 → T.Nodup → (Inc (T.map p.f) ↔ Inc T)
theorem ok_inj {p : Pm Nat} (h : p.Ok) {x y : Nat} (e : p.f x = p.f y) : x = y := by rw [← h.bf x, e, h.bf]
theorem nodup_map {p : Pm Nat} (h : p.Ok) {T : List Nat} : (T.map p.f).Nodup ↔ T.Nodup := by
  induction T with
  | nil => exact .rfl
  | cons a T ih =>
    rw [List.map_cons, List.nodup_cons, List.nodup_cons, ih]
    refine and_congr (not_congr ⟨fun m => ?_, fun m => List.mem_map.mpr ⟨a, m, rfl⟩⟩) .rfl
    obtain ⟨b, hb, e⟩ := List.mem_map.mp m; exact ok_inj h e ▸ hb
theorem map_cancel {p : Pm Nat} (h : p.Ok) (T : List Nat) : (T.map p.b).map p.f = T := by
  rw [List.map_map]; exact (List.map_congr_left fun x _ => h.fb x).trans (List.map_id T)
theorem aut_grp (k : Nat) : Grp (Aut k) where
  ok _ h := h.1
  symm p h := ⟨h.1.symm, fun T e n => by
    have := h.2 (T.map p.b) (by simpa using e) ((nodup_map h.1.symm).mpr n)
    rw [map_cancel h.1] at this; exact this.symm⟩
  mul p q hp hq := ⟨ok_grp.mul p q hp.1 hq.1, fun T e n => by
    have := hp.2 (T.map q.f) (by simpa using e) ((nodup_map hq.1).mpr n)
    rw [List.map_map] at this; exact this.trans (hq.2 T e n)⟩

abbrev All : PL → Prop := fun _ => True
/-- **Every finite partial isomorphism extends to an automorphism.** -/
theorem homogeneous {k : Nat} {L : PL} (h : PI k All L) : ∃ p, Aut k p ∧ ∀ q ∈ L, p.f q.1 = q.2 := by
  have step : ∀ (L : {L // PI k All L}) (n : Nat), ∃ L' : {L // PI k All L}, (∀ p ∈ L.1, p ∈ L'.1) ∧ (∃ y, (n, y) ∈ L'.1) ∧ ∃ x, (x, n) ∈ L'.1 := fun L n => by
    obtain ⟨y, h1⟩ := L.2.ext n
    obtain ⟨x, h2⟩ := h1.ext' (fun _ => id) n
    exact ⟨⟨_, h2⟩, fun p hp => .tail _ (.tail _ hp), ⟨y, .tail _ (.head _)⟩, x, .head _⟩
  let s : Nat → {L // PI k All L} := fun n => Nat.rec ⟨L, h⟩ (fun n L => Classical.choose (step L n)) n
  have hs : ∀ n, (∀ p ∈ (s n).1, p ∈ (s (n+1)).1) ∧ (∃ y, (n, y) ∈ (s (n+1)).1) ∧ ∃ x, (x, n) ∈ (s (n+1)).1 := fun n => Classical.choose_spec (step (s n) n)
  have up : ∀ n d, ∀ p ∈ (s n).1, p ∈ (s (n+d)).1 := fun n d => by
    induction d with
    | zero => exact fun _ => id
    | succ d ih => exact fun p hp => (hs (n+d)).1 p (ih p hp)
  have up' : ∀ {n m}, n ≤ m → ∀ p ∈ (s n).1, p ∈ (s m).1 := fun {n m} l p hp => by
    have := up n (m-n) p hp; rwa [show n + (m-n) = m by omega] at this
  let f : Nat → Nat := fun n => Classical.choose (hs n).2.1
  let b : Nat → Nat := fun n => Classical.choose (hs n).2.2
  have hf : ∀ n, (n, f n) ∈ (s (n+1)).1 := fun n => Classical.choose_spec (hs n).2.1
  have hb : ∀ n, (b n, n) ∈ (s (n+1)).1 := fun n => Classical.choose_spec (hs n).2.2
  have join : ∀ {n m p q}, p ∈ (s n).1 → q ∈ (s m).1 → (p.1 = q.1 ↔ p.2 = q.2) := fun {n m p q} hp hq =>
    (s (max n m)).2.inj p (up' (Nat.le_max_left _ _) p hp) q (up' (Nat.le_max_right _ _) q hq)
  refine ⟨⟨f, b⟩, ⟨⟨fun x => show f (b x) = x from (join (n := b x + 1) (m := x + 1) (p := (b x, f (b x))) (q := (b x, x)) (hf (b x)) (hb x)).mp rfl, fun x => show b (f x) = x from (join (n := f x + 1) (m := x + 1) (p := (b (f x), f x)) (q := (x, f x)) (hb (f x)) (hf x)).mpr rfl⟩, fun T e n => ?_⟩,
    fun q hq => (join (hf q.1) (n := q.1+1) (m := 0) hq).mp rfl⟩
  obtain ⟨N, hN⟩ := list_bound T
  let U : PL := T.map fun x => (x, f x)
  have e1 : fsts U = T := by show (T.map _).map _ = _; rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id T)
  have e2 : snds U = T.map f := by show (T.map _).map _ = _; rw [List.map_map]; rfl
  have := (s N).2.rel U (fun p hp => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact up' (hN x hx) _ (hf x)) (by simpa [U] using e) (by rw [e1]; exact n) trivial
  rw [e1, e2] at this; exact this.symm

/-! ## 4. Dependence on instances with a term in A -/

/-- Some term of T is a member of A, matched with itself. -/
def Tch (A : List Nat) (T : PL) : Prop := ∃ a ∈ A, (a, a) ∈ T
theorem tch_flip {A : List Nat} (T : PL) (h : Tch A T) : Tch A (flip T) := by
  obtain ⟨a, ha, h⟩ := h; exact ⟨a, ha, List.mem_map.mpr ⟨_, h, rfl⟩⟩
def dg (A : List Nat) : PL := A.map fun a => (a, a)
theorem mem_dg {A : List Nat} {p : Nat × Nat} : p ∈ dg A ↔ p.1 ∈ A ∧ p.1 = p.2 := by
  constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; exact ⟨ha, rfl⟩
  · intro ⟨h, e⟩; exact List.mem_map.mpr ⟨p.1, h, by rw [Prod.ext_iff]; exact ⟨rfl, e⟩⟩
theorem pi_diag {k : Nat} {Q : PL → Prop} {L : PL} (h : ∀ p ∈ L, p.1 = p.2) : PI k Q L where
  inj p hp q hq := by rw [h p hp, h q hq]
  rel T t _ _ _ := by rw [show fsts T = snds T from List.map_congr_left fun p hp => h p (t p hp)]

def AllInd : Args → Prop
  | .nil => True
  | .cons .ind r => AllInd r
  | .cons (.pred _ _) _ => False
/-- f and g correspond, over A, along L. -/
def wr (k : Nat) (A : List Nat) : (as : Args) → PL → Dom Nat (eraseA as) → Dom Nat (eraseA as) → Prop
  | .nil, _, p, q => (p ↔ q)
  | .cons .ind r, L, f, g => ∀ x y : Nat, PI k (Tch A) ((x, y) :: L) →
      wr k A r ((x, y) :: L) ((f : Nat → Dom Nat (eraseA r)) x) ((g : Nat → Dom Nat (eraseA r)) y)
  | .cons (.pred _ _) _, _, _, _ => True
/-- v depends, over A, only on instances of `Inc` with a term in A. -/
abbrev Wk (k : Nat) (A : List Nat) (as : Args) (v : Dom Nat (eraseA as)) : Prop := wr k A as (dg A) v v

theorem cons_sub {L L' : PL} (s : ∀ p ∈ L, p ∈ L') (q : Nat × Nat) : ∀ p ∈ q :: L, p ∈ q :: L' := fun p hp => by
  rcases List.mem_cons.mp hp with e | e; exact e ▸ .head _; exact .tail _ (s p e)
theorem wr_mono {k : Nat} {A A' : List Nat} (hA : ∀ a ∈ A, a ∈ A') : ∀ (as : Args) {L L' : PL} {f g : Dom Nat (eraseA as)},
    (∀ p ∈ L, p ∈ L') → wr k A as L f g → wr k A' as L' f g
  | .nil, _, _, _, _, _, h => h
  | .cons .ind r, _, _, _, _, s, h => fun x y p => wr_mono hA r (cons_sub s _)
      (h x y (p.sub (cons_sub s _) fun _ ⟨a, ha, m⟩ => ⟨a, hA a ha, m⟩))
  | .cons (.pred _ _) _, _, _, _, _, _, _ => trivial
theorem wk_mono {k : Nat} {A A' : List Nat} (hA : ∀ a ∈ A, a ∈ A') {as : Args} {v : Dom Nat (eraseA as)} (h : Wk k A as v) : Wk k A' as v :=
  wr_mono hA as (fun _ hp => mem_dg.mpr ⟨hA _ (mem_dg.mp hp).1, (mem_dg.mp hp).2⟩) h
theorem wr_default (k : Nat) (A : List Nat) : ∀ (as : Args) (L : PL), wr k A as L (dom_default 0 (eraseA as)) (dom_default 0 (eraseA as))
  | .nil, _ => Iff.rfl
  | .cons .ind r, _ => fun _ _ _ => wr_default k A r _
  | .cons (.pred _ _) _, _ => trivial

/-- Transport along an automorphism. -/
abbrev mp2 (g : Pm Nat) (L : PL) : PL := L.map fun p => (g.f p.1, g.f p.2)
theorem pi_mv {k : Nat} {g : Pm Nat} (hg : Aut k g) {A : List Nat} {L : PL} (h : PI k (Tch (A.map g.f)) (mp2 g L)) : PI k (Tch A) L where
  inj p hp q hq := by
    have := h.inj _ (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨fun e => ok_inj hg.1 (this.mp (congrArg g.f e)), fun e => ok_inj hg.1 (this.mpr (congrArg g.f e))⟩
  rel T t e n w := by
    have inj : ∀ p ∈ T, ∀ q ∈ T, (p.1 = q.1 ↔ p.2 = q.2) := fun p hp q hq => by
      have := h.inj _ (List.mem_map.mpr ⟨p, t p hp, rfl⟩) _ (List.mem_map.mpr ⟨q, t q hq, rfl⟩)
      exact ⟨fun e => ok_inj hg.1 (this.mp (congrArg g.f e)), fun e => ok_inj hg.1 (this.mpr (congrArg g.f e))⟩
    have e1 : fsts (mp2 g T) = (fsts T).map g.f := by simp [fsts, mp2, List.map_map, Function.comp_def]
    have e2 : snds (mp2 g T) = (snds T).map g.f := by simp [snds, mp2, List.map_map, Function.comp_def]
    have := h.rel (mp2 g T) (fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact List.mem_map.mpr ⟨q, t q hq, rfl⟩)
      (by simpa [mp2] using e) (by rw [e1]; exact (nodup_map hg.1).mpr n)
      (by obtain ⟨a, ha, m⟩ := w; exact ⟨g.f a, List.mem_map.mpr ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨_, m, rfl⟩⟩)
    rw [e1, e2] at this
    exact (hg.2 _ (by simpa using e) n).symm.trans (this.trans (hg.2 _ (by simpa using e) ((nodup_iff inj).mp n)))
theorem wr_mv {k : Nat} {g : Pm Nat} (hg : Aut k g) {A : List Nat} : ∀ (as : Args) {L : PL} {f f' : Dom Nat (eraseA as)},
    wr k A as L f f' → wr k (A.map g.f) as (mp2 g L) (mv (eraseA as) g f) (mv (eraseA as) g f')
  | .nil, _, _, _, h => h
  | .cons .ind r, L, _, _, h => fun x y p => by
    have e : (x, y) :: mp2 g L = mp2 g ((g.b x, g.b y) :: L) := by
      show _ = (g.f (g.b x), g.f (g.b y)) :: mp2 g L; rw [hg.1.fb, hg.1.fb]
    rw [e] at p ⊢
    exact wr_mv hg r (h _ _ (pi_mv hg p))
  | .cons (.pred _ _) _, _, _, _, _ => trivial
theorem wk_mv {k : Nat} {g : Pm Nat} (hg : Aut k g) {A : List Nat} {as : Args} {v : Dom Nat (eraseA as)} (h : Wk k A as v) :
    Wk k (A.map g.f) as (mv (eraseA as) g v) := by
  have := wr_mv hg as h
  have e : mp2 g (dg A) = dg (A.map g.f) := by simp [mp2, dg, List.map_map, Function.comp_def]
  rwa [e] at this

/-! ## 5. The model -/

def HypK (k : Nat) : RPart Nat
  | .ind, _ => True
  | .pred as n, v => Supp (Aut k) (eraseA as) v ∧ (n ≤ 1 → AllInd as → ∃ A, Wk k A as v)
theorem hyp_default (k : Nat) (a : RTy) : HypK k a (dom_default 0 (erase a)) := by
  cases a with
  | ind => trivial
  | pred as n => exact ⟨⟨[0], supp_default (aut_grp k) 0 _⟩, fun _ _ => ⟨[], wr_default k _ as _⟩⟩
theorem hyp_closed {k : Nat} (i : Pm Nat) (hi : Aut k i) (a : RTy) (v : Dom Nat (erase a)) (h : HypK k a v) : HypK k a (mv (erase a) i v) := by
  cases a with
  | ind => trivial
  | pred as n => exact ⟨supp_mv (aut_grp k) hi h.1, fun o w => by obtain ⟨A, s⟩ := h.2 o w; exact ⟨_, wk_mv hi s⟩⟩

theorem ind_of_order {a : RTy} (w : WF a) (h : order a < 1) : a = .ind := by
  cases a with
  | ind => rfl
  | pred as n => have := w.2; have : order (.pred as n) = n := rfl; omega
theorem all_ind : ∀ {as : Args}, WFA as → maxOrder as < 1 → AllInd as
  | .nil, _, _ => trivial
  | .cons .ind r, w, h => all_ind (as := r) w.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)
  | .cons (.pred _ _) _, w, h => by have := ind_of_order w.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h); cases this

/-- Loose variables are individuals, matched by L. -/
def WMoved (L : PL) (B : RCtx) (ρ ρ' : Nat → TV Nat) : Prop := ∀ j a, B j = some a →
  a = .ind ∧ ∃ x y : Nat, (x, y) ∈ L ∧ ρ j = some ⟨.ind, x⟩ ∧ ρ' j = some ⟨.ind, y⟩
def WFixed (k : Nat) (A : List Nat) (G : RCtx) (σ : Nat → TV Nat) (N : Nat) : Prop := ∀ y < N, ∀ a, G y = some a → order a ≤ 1 →
  (a = .ind ∧ ∃ x : Nat, x ∈ A ∧ σ y = some ⟨.ind, x⟩) ∨
  ∃ as n v, a = .pred as n ∧ AllInd as ∧ σ y = some ⟨eraseA as, v⟩ ∧ Wk k A as v

theorem wmoved_push {L : PL} {B : RCtx} {ρ ρ' : Nat → TV Nat} (h : WMoved L B ρ ρ') (x y : Nat) :
    WMoved ((x, y) :: L) (rpush .ind B) (tcons (some ⟨.ind, x⟩) ρ) (tcons (some ⟨.ind, y⟩) ρ') := fun j a e => by
  cases j with
  | zero => cases e; exact ⟨rfl, x, y, .head _, rfl, rfl⟩
  | succ j => obtain ⟨c, x, y, m, r⟩ := h j a e; exact ⟨c, x, y, .tail _ m, r⟩

theorem w_term {k N : Nat} {A : List Nat} {L : PL} {B : RCtx} {σ ρ ρ' : Nat → TV Nat} (hL : PI k (Tch A) L) (hA : ∀ p ∈ dg A, p ∈ L)
    (c : WFixed k A G σ N) (r : WMoved L B ρ ρ') {t : T} {a : RTy} (h : RHas G B t a) (n : topT t ≤ N) (o : ordT G B t ≤ 1) :
    (a = .ind ∧ ∃ x y : Nat, (x, y) ∈ L ∧ tev σ t ρ = some ⟨.ind, x⟩ ∧ tev σ t ρ' = some ⟨.ind, y⟩) ∨
    ∃ as n f g L0, a = .pred as n ∧ AllInd as ∧ (∀ p ∈ L0, p ∈ L) ∧ tev σ t ρ = some ⟨eraseA as, f⟩ ∧ tev σ t ρ' = some ⟨eraseA as, g⟩ ∧ wr k A as L0 f g := by
  induction h with
  | @var y a e =>
    rcases c y (by simp [topT] at n; omega) a e (by simpa [ordT, look, e] using o) with ⟨q, x, hx, s⟩ | ⟨as, n, v, q, i, s, w⟩
    · exact .inl ⟨q, x, x, hA _ (mem_dg.mpr ⟨hx, rfl⟩), s, s⟩
    · exact .inr ⟨as, n, v, v, dg A, q, i, hA, s, s, w⟩
  | @idx j a e => exact .inl (r j a e)
  | @ap f u a s l hf hu ih jh =>
    rcases ih (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o) with ⟨q, _⟩ | ⟨as, m, v, w, L0, q, i, sL, h1, h2, h3⟩
    · cases q
    cases q
    cases a with
    | pred _ _ => exact i.elim
    | ind =>
      rcases jh (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o) with ⟨_, x, y, m, k1, k2⟩ | ⟨_, _, _, _, _, q, _⟩
      · refine .inr ⟨s, l, (v : Nat → Dom Nat (eraseA s)) x, (w : Nat → Dom Nat (eraseA s)) y, (x, y) :: L0, rfl, i, fun p hp => ?_, ?_, ?_, h3 x y (hL.sub (fun p hp => ?_) fun _ => id)⟩
        · rcases List.mem_cons.mp hp with e | e; exact e ▸ m; exact sL p e
        · show tapp (tev σ f ρ) (tev σ u ρ) = _
          rw [h1, k1]; exact tapp_same (a := .ind) (b := eraseA s) v x
        · show tapp (tev σ f ρ') (tev σ u ρ') = _
          rw [h2, k2]; exact tapp_same (a := .ind) (b := eraseA s) w y
        · rcases List.mem_cons.mp hp with e | e; exact e ▸ m; exact sL p e
      · cases q

/-- **A matrix of order 1 depends, over its parameters, only on instances of
    `Inc` with a term among them.** -/
theorem w_form {k N : Nat} {A : List Nat} {σ : Nat → TV Nat} (c : WFixed k A G σ N) (p : RF) :
    ∀ {L : PL} {B : RCtx} {ρ ρ' : Nat → TV Nat}, PI k (Tch A) L → (∀ p ∈ dg A, p ∈ L) → WMoved L B ρ ρ' → RTyped G B p → top p ≤ N →
      ordF G B p ≤ 1 → (sat (HypK k) σ p ρ ↔ sat (HypK k) σ p ρ') := by
  induction p with
  | atom t =>
    rintro L B ρ ρ' hL hA r ⟨l, h⟩ n o
    rcases w_term hL hA c r h n o with ⟨q, _⟩ | ⟨as, m, f, g, L0, q, _, _, h1, h2, h3⟩
    · cases q
    cases q
    show taccepts (tev σ t ρ) ↔ taccepts (tev σ t ρ')
    rw [h1, h2]; exact h3
  | neg _ ih => exact fun hL hA r h n o => not_congr (ih hL hA r h n o)
  | disj _ _ ih jh =>
    exact fun hL hA r h n o => or_congr (ih hL hA r h.1 (Nat.le_trans (Nat.le_max_left _ _) n) (Nat.le_trans (Nat.le_max_left _ _) o))
      (jh hL hA r h.2 (Nat.le_trans (Nat.le_max_right _ _) n) (Nat.le_trans (Nat.le_max_right _ _) o))
  | bind q a p ih =>
    intro L B ρ ρ' hL hA r h n o
    have e : a = .ind := ind_of_order h.1 (Nat.le_trans (Nat.le_max_left _ _) o)
    subst e
    have step := fun x y (hx : PI k (Tch A) ((x, y) :: L)) =>
      ih hx (fun p hp => .tail _ (hA p hp)) (wmoved_push r x y) h.2 n (Nat.le_trans (Nat.le_max_right _ _) o)
    cases q with
    | univ =>
      refine ⟨fun k y _ => ?_, fun k x _ => ?_⟩
      · obtain ⟨x, hx⟩ := hL.ext' tch_flip y; exact (step x y hx).mp (k x trivial)
      · obtain ⟨y, hx⟩ := hL.ext x; exact (step x y hx).mpr (k y trivial)
    | exist =>
      refine ⟨fun ⟨x, _, k⟩ => ?_, fun ⟨y, _, k⟩ => ?_⟩
      · obtain ⟨y, hx⟩ := hL.ext x; exact ⟨y, trivial, (step x y hx).mp k⟩
      · obtain ⟨x, hx⟩ := hL.ext' tch_flip y; exact ⟨x, trivial, (step x y hx).mpr k⟩

theorem w_cur {k : Nat} {A : List Nat} {P : (Nat → TV Nat) → Prop} : ∀ (as : Args) {L : PL} {B : RCtx} {ρ ρ' : Nat → TV Nat},
    (∀ {L' E E'}, PI k (Tch A) L' → (∀ p ∈ dg A, p ∈ L') → WMoved L' (pushN as B) E E' → (P E ↔ P E')) →
    PI k (Tch A) L → (∀ p ∈ dg A, p ∈ L) → WMoved L B ρ ρ' → wr k A as L (cur as P ρ) (cur as P ρ')
  | .nil, _, _, _, _, h, hL, hA, r => h hL hA r
  | .cons .ind s, _, _, _, _, h, _, hA, r => fun x y hx => w_cur s h hx (fun p hp => .tail _ (hA p hp)) (wmoved_push r x y)
  | .cons (.pred _ _) _, _, _, _, _, _, _, _, _ => trivial

theorem coverW {k : Nat} {σ : Nat → TV Nat} (hG : WFC G) (m : RMod (HypK k) G σ) : ∀ N, ∃ A, WFixed k A G σ N
  | 0 => ⟨[], fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N+1 => by
    obtain ⟨A, h⟩ := coverW hG m N
    have grow : (∃ M, ∀ a, G N = some a → order a ≤ 1 → (a = .ind ∧ ∃ x : Nat, x ∈ M ∧ σ N = some ⟨.ind, x⟩) ∨
        ∃ as n v, a = .pred as n ∧ AllInd as ∧ σ N = some ⟨eraseA as, v⟩ ∧ Wk k M as v) → ∃ A, WFixed k A G σ (N+1) := by
      rintro ⟨M, new⟩
      have up : ∀ {M' : List Nat} {y : Nat} {a : RTy}, (∀ x ∈ M', x ∈ A ++ M) → ((a = .ind ∧ ∃ x : Nat, x ∈ M' ∧ σ y = some ⟨.ind, x⟩) ∨
          ∃ as n v, a = .pred as n ∧ AllInd as ∧ σ y = some ⟨eraseA as, v⟩ ∧ Wk k M' as v) →
          ((a = .ind ∧ ∃ x : Nat, x ∈ A ++ M ∧ σ y = some ⟨.ind, x⟩) ∨
          ∃ as n v, a = .pred as n ∧ AllInd as ∧ σ y = some ⟨eraseA as, v⟩ ∧ Wk k (A ++ M) as v) := by
        intro M' y a s h'
        rcases h' with ⟨q, x, hx, e⟩ | ⟨as, n, v, q, i, e, w⟩
        · exact .inl ⟨q, x, s x hx, e⟩
        · exact .inr ⟨as, n, v, q, i, e, wk_mono s w⟩
      refine ⟨A ++ M, fun y hy a e o => ?_⟩
      by_cases c : y = N
      · subst c; exact up (fun x hx => List.mem_append_right _ hx) (new a e o)
      · exact up (fun x hx => List.mem_append_left _ hx) (h y (by omega) a e o)
    apply grow
    cases e : G N with
    | none => exact ⟨[], fun a h => by cases h⟩
    | some a =>
      obtain ⟨v, s, hv⟩ := m N a e
      cases a with
      | ind => exact ⟨[v], fun b h _ => by cases h; exact .inl ⟨rfl, v, .head _, hv⟩⟩
      | pred as n =>
        by_cases o : n ≤ 1
        · have w := hG N _ e
          have i : AllInd as := all_ind w.1 (Nat.lt_of_lt_of_le w.2 o)
          obtain ⟨M, s⟩ := s.2 o i
          exact ⟨M, fun b h _ => by cases h; exact .inr ⟨as, n, v, rfl, i, hv, s⟩⟩
        · exact ⟨[], fun b h k => by cases h; exact absurd k o⟩

/-- **Comprehension holds at every arity and order.** -/
theorem hyp_comp (k : Nat) (hG : WFC G) : ∀ u, CompN G u → Holds (HypK k) G u := by
  rintro _ ⟨h⟩ σ m ρ
  refine (compN_sat σ ρ).mpr ⟨_, ⟨?_, fun o _ => ?_⟩, agr_cur _ _ _⟩
  · exact cur_supp (aut_grp k) m (fun _ _ _ _ s => s.1) (fun i hi a _ => hyp_closed i hi a) h (Nat.le_refl _) ρ
  · obtain ⟨A, c⟩ := coverW hG m (top _)
    exact ⟨A, w_cur _ (B := rnil) (fun hL hA r => w_form c _ hL hA r h.ty (Nat.le_refl _) (Nat.le_trans h.ord o))
      (pi_diag fun p hp => (mem_dg.mp hp).2) (fun _ => id) fun _ _ e => by cases e⟩

/-! ## 6. Reducibility up to arity k -/

theorem nodup_len {α : Type} [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, n, s => by
    have n := List.nodup_cons.mp n
    have := nodup_len (l := l) (m := m.erase a) n.2 fun x hx =>
      (List.mem_erase_of_ne fun e => n.1 (by rw [← e]; exact hx)).mpr (s x (.tail _ hx))
    have ha := s a (.head _)
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega
theorem nodup_of_map {T : PL} (h : (fsts T).Nodup) : T.Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons a T ih =>
    have := List.nodup_cons.mp (show (a.1 :: fsts T).Nodup from h)
    exact List.nodup_cons.mpr ⟨fun m => this.1 (List.mem_map.mpr ⟨a, m, rfl⟩), ih this.2⟩

theorem wr_of_supp {k : Nat} {A : List Nat} : ∀ (as : Args) (P : PL) {f f' : Dom Nat (eraseA as)}, P.length + lenA as ≤ k → PI k (Tch A) (P ++ dg A) →
    (∀ g, Aut k g → (∀ q ∈ P ++ dg A, g.f q.1 = q.2) → mv (eraseA as) g f = f') → wr k A as (P ++ dg A) f f'
  | .nil, P, f, f', l, hL, h => by
    have : PI k All (P ++ dg A) := ⟨hL.inj, fun T t e n _ => by
      by_cases w : Tch A T
      · exact hL.rel T t e n w
      · have := nodup_len (nodup_of_map n) fun p hp => by
          rcases List.mem_append.mp (t p hp) with a | a
          · exact a
          · have b := mem_dg.mp a
            exact absurd ⟨p.1, b.1, by have := b.2; rw [show (p.1, p.1) = p from Prod.ext rfl this]; exact hp⟩ w
        have l : P.length + 0 ≤ k := l
        omega⟩
    obtain ⟨g, hg, e⟩ := homogeneous this
    have := h g hg e
    show f ↔ f'
    rw [← this]; exact .rfl
  | .cons .ind r, P, f, f', l, _, h => fun x y p => by
    refine wr_of_supp r ((x, y) :: P) (by have l : P.length + (lenA r + 1) ≤ k := l; simp only [List.length_cons]; omega) p fun g hg e => ?_
    have := congrArg (fun f : Nat → Dom Nat (eraseA r) => f y) (h g hg fun q hq => e q (.tail _ hq))
    replace this : mv (eraseA r) g ((f : Nat → Dom Nat (eraseA r)) (g.b y)) = _ := this
    have q : g.f x = y := e (x, y) (.head _)
    rwa [← q, hg.1.bf, q] at this
  | .cons (.pred _ _) _, _, _, _, _, _, _ => trivial
/-- A function of at most k individuals with finite support is of order 1. -/
theorem wk_of_supp {k : Nat} {as : Args} {v : Dom Nat (eraseA as)} (l : lenA as ≤ k) (h : Supp (Aut k) (eraseA as) v) : ∃ A, Wk k A as v := by
  obtain ⟨A, s⟩ := h
  exact ⟨A, wr_of_supp as [] (by simpa using l) (pi_diag fun p hp => (mem_dg.mp hp).2)
    fun g hg e => s g hg fun x hx => e (x, x) (mem_dg.mpr ⟨hx, rfl⟩)⟩

theorem hyp_red {j k : Nat} (l : j ≤ k) : ∀ u, RedK G j u → Holds (HypK k) G u := by
  rintro _ ⟨rfl, hy⟩ σ m ρ
  obtain ⟨φ, s, e⟩ := m _ _ hy
  exact (redN_sat e ρ).mpr ⟨φ, ⟨s.1, fun _ _ => wk_of_supp l s.1⟩, coF_refl _ _⟩

/-! ## 7. Its failure at arity k+1 -/

def inds : Nat → Args
  | 0 => .nil
  | m+1 => .cons .ind (inds m)
/-- The arguments, collected in reverse order, satisfy P. -/
def rel : (m : Nat) → (List Nat → Prop) → List Nat → Dom Nat (eraseA (inds m))
  | 0, P, l => P l
  | m+1, P, l => fun x : Nat => rel m P (x :: l)
theorem rel_mv {k : Nat} {g : Pm Nat} (hg : Aut k g) {P : List Nat → Prop} (hP : ∀ T, T.length = k+1 → (P (T.map g.f) ↔ P T)) :
    ∀ m l, m + l.length = k+1 → mv (eraseA (inds m)) g (rel m P l) = rel m P (l.map g.f)
  | 0, l, e => propext (hP l (by omega)).symm
  | m+1, l, e => funext fun x : Nat => by
    show mv (eraseA (inds m)) g (rel m P (g.b x :: l)) = rel m P (x :: l.map g.f)
    rw [rel_mv hg hP m _ (by simp only [List.length_cons]; omega), List.map_cons, hg.1.fb]
theorem coF_rel {S : RPart Nat} (hS : ∀ x : Nat, S .ind x) : ∀ m (f g : Dom Nat (eraseA (inds m))), coF S (inds m) f g → f = g
  | 0, _, _, h => propext h
  | m+1, _, _, h => funext fun x : Nat => coF_rel hS m _ _ (h x (hS x))

/-- k+1 distinct individuals, standing in the relation. -/
abbrev Edge (T : List Nat) : Prop := T.Nodup ∧ Inc T

theorem wr_step {k : Nat} {A : List Nat} {P : List Nat → Prop} : ∀ (m : Nat) (X : List Nat) (L : PL) (l : List Nat), X.length = m →
    (∀ p ∈ L, p.1 = p.2) → wr k A (inds (m+1)) L (rel (m+1) P l) (rel (m+1) P l) →
    ∀ x y, PI k (Tch A) ((x, y) :: ((X.map fun a => (a, a)) ++ L)) → (P (x :: (X ++ l)) ↔ P (y :: (X ++ l)))
  | 0, [], _, _, _, _, h => fun x y p => h x y p
  | m+1, X, L, l, e, d, h => fun x y p => by
    have ne : X ≠ [] := fun c => by rw [c] at e; cases e
    obtain ⟨Y, a, rfl⟩ : ∃ Y a, X = Y ++ [a] := ⟨X.dropLast, X.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    have := wr_step m Y ((a, a) :: L) (a :: l) (by simpa using e)
      (fun p hp => by rcases List.mem_cons.mp hp with c | c; exact c ▸ rfl; exact d p c)
      (h a a (pi_diag fun p hp => by rcases List.mem_cons.mp hp with c | c; exact c ▸ rfl; exact d p c)) x y (by simpa using p)
    simpa using this
  | 0, _ :: _, _, _, e, _, _ => by cases e

theorem range_list (N : Nat) : ∀ k, ∃ X : List Nat, X.length = k ∧ X.Nodup ∧ ∀ x ∈ X, N ≤ x
  | 0 => ⟨[], rfl, List.nodup_nil, fun _ h => (nomatch h)⟩
  | k+1 => by
    obtain ⟨X, e, n, h⟩ := range_list N k
    obtain ⟨M, hM⟩ := list_bound X
    exact ⟨max M N :: X, by simp [e], List.nodup_cons.mpr ⟨fun m => by have := hM _ m; omega, n⟩,
      fun x hx => by rcases List.mem_cons.mp hx with c | c; (rw [c]; exact Nat.le_max_right _ _); exact h x c⟩

/-- `Inc` is not of order 1. -/
theorem edge_not_weak (k : Nat) (A : List Nat) : ¬ Wk k A (inds (k+1)) (rel (k+1) Edge []) := fun h => by
  obtain ⟨N, hN⟩ := list_bound A
  obtain ⟨X, eX, nX, bX⟩ := range_list N k
  have off : ∀ x ∈ X, x ∉ A := fun x hx c => by have := hN x c; have := bX x hx; omega
  let c0 := codeL (0 :: X.map (· + 1))
  obtain ⟨x, bx, hx⟩ := rel_ext (X ++ A) (k+1) fun _ => True
  obtain ⟨y, by', hy⟩ := rel_ext (X ++ A) (k+1) fun c => c ≠ c0
  have nx : ∀ z ∈ X ++ A, z ≠ x := fun z hz e => by have := bx z hz; omega
  have ny : ∀ z ∈ X ++ A, z ≠ y := fun z hz e => by have := by' z hz; omega
  let L : PL := (X.map fun a => (a, a)) ++ dg A
  have mL : ∀ p ∈ L, p.1 ∈ X ++ A ∧ p.1 = p.2 := fun p hp => by
    rcases List.mem_append.mp hp with c | c
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp c; exact ⟨List.mem_append_left _ ha, rfl⟩
    · exact ⟨List.mem_append_right _ (mem_dg.mp c).1, (mem_dg.mp c).2⟩
  have pi : PI k (Tch A) ((x, y) :: L) := by
    refine ⟨fun p hp q hq => ?_, fun T t e _ w => ?_⟩
    · rcases List.mem_cons.mp hp with a | a <;> rcases List.mem_cons.mp hq with b | b
      · subst a; subst b; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · subst a; have := mL q b; exact ⟨fun e => absurd e.symm (nx _ this.1), fun e => absurd (this.2 ▸ e.symm) (ny _ this.1)⟩
      · subst b; have := mL p a; exact ⟨fun e => absurd e (nx _ this.1), fun e => absurd (this.2 ▸ e) (ny _ this.1)⟩
      · rw [(mL p a).2, (mL q b).2]
    · by_cases m : (x, y) ∈ T
      · have r1 := hx (fsts T) (fun z hz => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          rcases List.mem_cons.mp (t p hp) with a | a; exact .inl (a ▸ rfl); exact .inr (mL p a).1) (List.mem_map.mpr ⟨_, m, rfl⟩) (by simpa using e)
        have r2 := hy (snds T) (fun z hz => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          rcases List.mem_cons.mp (t p hp) with a | a; exact .inl (a ▸ rfl); exact .inr ((mL p a).2 ▸ (mL p a).1)) (List.mem_map.mpr ⟨_, m, rfl⟩) (by simpa using e)
        refine ⟨fun _ => r2.mpr fun c => ?_, fun _ => r1.mpr trivial⟩
        obtain ⟨a, ha, w⟩ := w
        have : pat y a ∈ (0 :: X.map (· + 1)) := codeL_inj c ▸ List.mem_map.mpr ⟨a, List.mem_map.mpr ⟨_, w, rfl⟩, rfl⟩
        have na := ny a (List.mem_append_right _ ha)
        rw [show pat y a = a + 1 by simp [pat, na]] at this
        rcases List.mem_cons.mp this with q | q
        · omega
        · obtain ⟨b, hb, q⟩ := List.mem_map.mp q
          exact off b hb ((show b = a by omega) ▸ ha)
      · have t' : ∀ p ∈ T, p ∈ L := fun p hp => (List.mem_cons.mp (t p hp)).resolve_left fun e => m (e ▸ hp)
        rw [show fsts T = snds T from List.map_congr_left fun p hp => (mL p (t' p hp)).2]
  have key := wr_step (P := Edge) k X (dg A) [] eX (fun p hp => (mem_dg.mp hp).2) h x y pi
  rw [List.append_nil] at key
  have sX : ∀ {w}, ∀ z ∈ w :: X, z = w ∨ z ∈ X ++ A := fun z hz => (List.mem_cons.mp hz).imp id (List.mem_append_left _)
  have h1 : Edge (x :: X) := ⟨List.nodup_cons.mpr ⟨fun c => nx x (List.mem_append_left _ c) rfl, nX⟩, (hx _ sX (.head _) (by simp [eX])).mpr trivial⟩
  refine (hy (y :: X) sX (.head _) (by simp [eX])).mp (key.mp h1).2 ?_
  show codeL _ = codeL _
  rw [List.map_cons, show pat y y = 0 by simp [pat], List.map_congr_left (g := (· + 1)) fun z hz => by simp [pat, ny z (List.mem_append_left _ hz)]]

/-- Comprehension at every arity, and reducibility at the arities up to k. -/
abbrev UpTo (G : RCtx) (k : Nat) : RF → Prop := fun u => CompN G u ∨ ∃ j ≤ k, RedK G j u

/-- **CC-054.** Reducibility at all arities up to k, for all argument types and
    with comprehension at every arity, does not prove reducibility for functions
    of k+1 individuals of any order above the first. -/
theorem arity_strict (k : Nat) {y n : Nat} (hG : WFC G) (hy : G y = some (.pred (inds (k+1)) n)) (hn : 2 ≤ n) :
    ¬ RTrace G (UpTo G k) (redN (inds (k+1)) y) := fun d => by
  have s : HypK k (.pred (inds (k+1)) n) (rel (k+1) Edge []) := by
    refine ⟨⟨[], fun g hg _ => ?_⟩, fun o => absurd o (by omega)⟩
    exact rel_mv hg (fun T e => ⟨fun h => ⟨(nodup_map hg.1).mp h.1, (hg.2 T e ((nodup_map hg.1).mp h.1)).mp h.2⟩,
      fun h => ⟨(nodup_map hg.1).mpr h.1, (hg.2 T e h.1).mpr h.2⟩⟩) (k+1) [] (by simp)
  obtain ⟨σ, m, e⟩ := sym_assign (S := HypK k) (fun a _ _ => hyp_default k a) hy s
  obtain ⟨f, hf, c⟩ := (redN_sat e _).mp (r_sound (S := HypK k) (fun u h => h.elim (hyp_comp k hG u) fun ⟨_, l, h⟩ => hyp_red l u h) d σ m fun _ => none)
  have mo : ∀ m, maxOrder (inds m) = 0 ∧ AllInd (inds m) := fun m => by
    induction m with
    | zero => exact ⟨rfl, trivial⟩
    | succ m ih => exact ⟨by show max 0 (maxOrder (inds m)) = 0; rw [ih.1]; rfl, ih.2⟩
  obtain ⟨A, w⟩ := hf.2 (by rw [(mo _).1]; exact Nat.le_refl _) (mo _).2
  have := coF_rel (S := HypK k) (fun _ => trivial) _ _ _ c
  exact edge_not_weak k A (this ▸ w)

/-- Theory D, that is ∗12·1 and ∗12·11 for all types, does not prove
    reducibility for three individuals. -/
theorem D_not_ternary {y n : Nat} (hG : WFC G) (hy : G y = some (.pred (inds 3) n)) (hn : 2 ≤ n) :
    ¬ RTrace G (ThD G) (redN (inds 3) y) := fun d => arity_strict 2 hG hy hn <| d.mono fun u h => by
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact .inl (bc_sub h)
  · exact .inr ⟨1, by decide, red_sub h⟩
  · exact .inr ⟨2, by decide, red2_sub h⟩
/-- A second proof that ∗12·1 does not give ∗12·11, from another model. -/
theorem B_not_binary' {y n : Nat} (hG : WFC G) (hy : G y = some (two .ind .ind n)) (hn : 2 ≤ n) :
    ¬ RTrace G (ThB G) (pm1211 .ind .ind y) := fun d => arity_strict 1 hG hy hn <| by
  rw [show inds 2 = .cons .ind (.cons .ind .nil) from rfl, redN_two]
  refine d.mono fun u h => ?_
  rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact .inl (bc_sub h)
  · exact .inr ⟨1, by decide, red_sub h⟩
  · cases h

end M3

#print axioms M3.pow_odd
#print axioms M3.codeL_inj
#print axioms M3.codeL_bound
#print axioms M3.bits
#print axioms M3.bits_big
#print axioms M3.maxL_eq
#print axioms M3.rel_ext
#print axioms M3.PI.sub
#print axioms M3.nodup_iff
#print axioms M3.map_two
#print axioms M3.PI.ext
#print axioms M3.flip_flip
#print axioms M3.fst_flip
#print axioms M3.snd_flip
#print axioms M3.mem_flip
#print axioms M3.PI.flip
#print axioms M3.PI.ext'
#print axioms M3.ok_inj
#print axioms M3.nodup_map
#print axioms M3.map_cancel
#print axioms M3.aut_grp
#print axioms M3.homogeneous
#print axioms M3.tch_flip
#print axioms M3.mem_dg
#print axioms M3.pi_diag
#print axioms M3.cons_sub
#print axioms M3.wr_mono
#print axioms M3.wk_mono
#print axioms M3.wr_default
#print axioms M3.pi_mv
#print axioms M3.wr_mv
#print axioms M3.wk_mv
#print axioms M3.hyp_default
#print axioms M3.hyp_closed
#print axioms M3.ind_of_order
#print axioms M3.all_ind
#print axioms M3.wmoved_push
#print axioms M3.w_term
#print axioms M3.w_form
#print axioms M3.w_cur
#print axioms M3.coverW
#print axioms M3.hyp_comp
#print axioms M3.nodup_len
#print axioms M3.nodup_of_map
#print axioms M3.wr_of_supp
#print axioms M3.wk_of_supp
#print axioms M3.hyp_red
#print axioms M3.rel_mv
#print axioms M3.coF_rel
#print axioms M3.wr_step
#print axioms M3.range_list
#print axioms M3.edge_not_weak
#print axioms M3.arity_strict
#print axioms M3.D_not_ternary
#print axioms M3.B_not_binary'
