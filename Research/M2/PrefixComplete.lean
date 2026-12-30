import Research.M2.HistStage

/-
CC-137 · `Trace` is complete for the prefixes ∀…∀∃…∃, of any length.
Experimental, AI-drafted, pending review by Codex. No calculus is changed.

`trace_complete` : a valid admissible formula whose prefix, in the order that `Trace` forces, is
                   ∀…∀∃…∃ is a theorem of `Trace`.
`trace_ae_iff`   : for such formulas `Trace`, `XTrace` and `GTrace` prove the same.
`xtrace_ae`      : if *some* order of the scope definitions of `XTrace` gives such a prefix, then
                   `GTrace` proves the formula only if `XTrace` does.
So a formula that separates `XTrace` from `GTrace` has a ∀ after an ∃ in every order.

`Stage` in `HistStage.lean` stops at two ∃. Here ∗9·1 is used at every matrix, as `Trace` allows.
The proof is by induction. For a new name z a valid (∃y)…(∃t).φ(z, y, …, t) is weighed against
the disjunction of its instances at finitely many names, an elementary formula ω(z). Then
(∃x).ωx is a theorem by ∗9·11, and ωz ⊃ (∃y)…(∃t).φ(z, y, …, t) by the induction hypothesis.
-/
namespace M2.SectionB.Hist
open T F Q Scope921 XScope GenX GenC GenP Quant S10E Star10 TRules G911X

variable {G : Ctx} {p q r u v w a b : F} {x y z d : Nat} {V : T → Prop}

/-- No ∀ after an ∃. -/
def ae : List Q → Bool
  | [] => true
  | .univ :: l => ae l
  | .exist :: l => l.all fun | .exist => true | .univ => false
theorem ae_ex {l : List Q} (h : ae (exist :: l) = true) : l = List.replicate l.length exist := by
  refine List.eq_replicate_of_mem fun q m => ?_
  have := List.all_eq_true.mp h q m
  cases q with
  | exist => rfl
  | univ => cases this
theorem ae_rep : ∀ n, ae (List.replicate n exist) = true
  | 0 => rfl
  | n+1 => List.all_eq_true.mpr fun q m => by rw [List.eq_of_mem_replicate m]

/-- **A formula (∃y)…(∃t).elementary has an elementary formula that implies it, and is equal to it in
    the finite structure of the names d, L.** -/
theorem expand_ex (hd : G d = some .ind) {L : List Nat} (hL : ∀ c ∈ L, G c = some .ind) : ∀ n (p : F), Fine G p → pre p = List.replicate n exist →
    ∃ q, PF G q ∧ (∀ y, Occurs y p → Occurs y q) ∧ Valid G (q ⇒ p) ∧ ∀ V : T → Prop, ev V (rng d L) ⟨free, bound⟩ p → pv V q := by
  intro n
  induction n with
  | zero =>
    intro p hp e
    have l : Plain p := plain_of ((pre_length p).symm.trans (by rw [e]; rfl)) hp.good.adm
    exact ⟨p, ⟨hp, l⟩, fun _ => id, fun V D _ s _ => (Classical.em (ev V D s p)).elim .inr .inl, fun V h => (ev_pv (fun _ => rfl) l fun _ _ => rfl).mp h⟩
  | succ n ih =>
    intro p hp e
    obtain ⟨k, v, s, fv, _⟩ := fine_first hp (by rw [← pre_length, e]; exact Nat.succ_pos _)
    have ⟨hv, _⟩ := body_of fv
    obtain ⟨s1, s2, s3⟩ := asteps_keep s
    have s1 : k :: pre v = exist :: List.replicate n exist := s1.symm.trans e
    injection s1 with k1 k2
    subst k1
    have one : ∀ c, G c = some .ind → ∃ q, PF G q ∧ (∀ y, Occurs y (at' c v) → Occurs y q) ∧ Valid G (q ⇒ at' c v) ∧
        ∀ V : T → Prop, ev V (rng d L) ⟨free, bound⟩ (at' c v) → pv V q := fun c hc => ih _ (hv.at' hc) (by rw [pre_apply]; exact k2)
    have all : ∀ M : List Nat, (∀ c ∈ M, G c = some .ind) → ∃ q, PF G q ∧ (∀ y, Occurs y v → Occurs y q) ∧ Valid G (q ⇒ ex v) ∧
        ∀ V : T → Prop, (∃ c, (c = d ∨ c ∈ M) ∧ ev V (rng d L) ⟨free, bound⟩ (at' c v)) → pv V q := by
      intro M
      have up : ∀ {c q}, G c = some .ind → Valid G (q ⇒ at' c v) → Valid G (q ⇒ ex v) := fun hc h V D ne s g =>
        (h V D ne s g).imp id fun h => ⟨_, g _ _ hc, (ev_at _).mp h⟩
      induction M with
      | nil =>
        intro _
        obtain ⟨q, a1, a2, a3, a4⟩ := one d hd
        exact ⟨q, a1, fun y o => a2 y (occ_at d o), up hd a3, fun V ⟨c, m, h⟩ => by
          rcases m with rfl | m
          · exact a4 V h
          · exact absurd m List.not_mem_nil⟩
      | cons b M jh =>
        intro hM
        obtain ⟨q, a1, a2, a3, a4⟩ := one b (hM b (.head _))
        obtain ⟨r, b1, b2, b3, b4⟩ := jh fun c m => hM c (.tail _ m)
        refine ⟨disj q r, a1.disj b1, fun y o => .inr (b2 y o), fun V D ne s g => ?_, fun V ⟨c, m, h⟩ => ?_⟩
        · by_cases k : ev V D s (ex v)
          · exact .inr k
          · exact .inl fun o => o.elim ((up (hM b (.head _)) a3 V D ne s g).resolve_right k) ((b3 V D ne s g).resolve_right k)
        · rcases m with m | m
          · exact .inr (b4 V ⟨c, .inl m, h⟩)
          · cases m with
            | head => exact .inl (a4 V h)
            | tail _ m => exact .inr (b4 V ⟨c, .inr m, h⟩)
    obtain ⟨q, a1, a2, a3, a4⟩ := all L hL
    refine ⟨q, a1, fun y o => a2 y ((s2 y).mpr o), fun V D ne s g => (a3 V D ne s g).imp id (s3 V D ne s).mpr, fun V h => ?_⟩
    obtain ⟨t, ht, h⟩ := (s3 V _ (rng_ne d L) _).mp h
    obtain ⟨c, m, rfl⟩ := ht rfl
    exact a4 V ⟨c, m, (ev_at c).mpr h⟩

/-- One more ∃, given completeness for the shorter prefix. -/
theorem ex_complete (sup : GenX.Supply G) {n : Nat} (ih : ∀ p, Fine G p → pre p = List.replicate n exist → Valid G p → Tr G p)
    (hw : Body G w) (ow : GenX.Uses 0 w) (e : pre w = List.replicate n exist) (h : Valid G (ex w)) : Tr G (ex w) := by
  classical
  obtain ⟨L, hL, nL⟩ := names_of G w
  obtain ⟨d, hd, _⟩ := sup w
  obtain ⟨z, hz, fL, fw⟩ := fresh_list sup (d :: L) w
  have fd : z ≠ d := fun k => fL (k ▸ .head _)
  have fL : z ∉ L := fun k => fL (.tail _ k)
  obtain ⟨q, pq, nq, iq, tq⟩ := expand_ex hd hL n (at' z w) (hw.at' hz) (by rw [pre_apply]; exact e)
  let W := abstractF z q
  have eW : at' z W = q := open_close z q
  have fW : ¬ Occurs z W := fun o => ((close_names z z q).mp o).2 rfl
  have bW : Body G W := ⟨⟨close_ty hz pq.1.ready.1, close_scope z pq.1.ready.2⟩, ⟨adm_apply pq.1.good.adm (plainAct_close z), nonvac_apply pq.1.good.nonvac _, ind_apply pq.1.good.ind _⟩⟩
  have lW : Plain W := plain_sh (plainAct_close z) pq.2
  have oW : GenX.Uses 0 W := TermSpec.uses_close (y := z) (k := 0) (ite_eq_left rfl) (nq z (occurs_open ow z))
  have t : ∀ V, pv V (big W d L) := fun V => by
    obtain ⟨t, ht, h⟩ := at_model h d L V
    obtain ⟨c, m, rfl⟩ := ht rfl
    let ρ : Action := ⟨fun x => if x = z then free c else free x, bound⟩
    have eρ : applyF ρ q = at' c W := (comp_formula (s := closeA z) (d := openA (free c)) (c := ρ) ⟨fun y => by
      show act _ (if y = z then bound 0 else free y) = if y = z then free c else free y
      split <;> rfl, fun _ => rfl⟩ q).symm
    refine (pv_big d L).mpr ⟨c, m, ?_⟩
    rw [← eρ]
    refine (pv_ren pq.2).mp (tq _ ((ev_at z).mpr ?_))
    refine (ev_ren (s' := cons (free c) ⟨fun x => if x = z then free c else free x, bound⟩) ?_ hw.good.ind ⟨fun _ => rfl, fun i => ?_⟩).mpr ?_
    · intro t ht
      obtain ⟨b, m, rfl⟩ := ht rfl
      show (if b = z then free c else free b) = free b
      split
      · next k => subst k; exact absurd m fun m => m.elim fd fL
      · rfl
    · cases i with
      | zero => show (if z = z then free c else free z) = _; rw [ite_eq_left rfl]; rfl
      | succ i => rfl
    · refine (ev_same (fun y o => ?_) fun i => by cases i <;> rfl).mp h
      have ne : y ≠ z := fun k => fw (k ▸ o)
      show (asg G d L).name y = if y = z then free c else free y
      rw [ite_eq_right ne]; exact asg_fix d (.inr (nL y o))
  have h1 : Tr G (ex W) := hist_trace (collapse sup id hd L hL W bW lW oW t)
  refine .detach h1 (mono_ex hz fW fw bW hw oW ?_)
  rw [eW]
  refine ih _ (pq.1.neg.disj (hw.at' hz)) ?_ iq
  show mix ((pre q).map flipQ) (pre (at' z w)) = _
  rw [pre_plain pq.2, pre_apply, e]; rfl

/-- **Completeness of `Trace` for the prefixes ∀…∀∃…∃.** -/
theorem trace_complete (sup : GenX.Supply G) : ∀ n p, GenX.qc p ≤ n → Fine G p → ae (pre p) = true → Valid G p → Tr G p := by
  intro n
  induction n with
  | zero => exact fun p h o _ t => hist_trace (hist_complete sup id 0 p h o (by rw [List.length_eq_zero_iff.mp ((pre_length p).trans (Nat.le_zero.mp h))]; rfl) t)
  | succ n ih =>
    intro p h o g t
    rcases Nat.eq_zero_or_pos (GenX.qc p) with e | e
    · exact ih p (by omega) o g t
    obtain ⟨q, w, s, fw, c⟩ := fine_first o e
    have ⟨hw, ow⟩ := body_of fw
    obtain ⟨k1, _, k3⟩ := asteps_keep s
    have k1 : pre p = q :: pre w := k1
    have t' : Valid G (.bind q .ind w) := fun V D ne s g => (k3 V D ne s).mp (t V D ne s g)
    rw [k1] at g
    refine s.fold ?_
    cases q with
    | univ =>
      obtain ⟨z, hz, f⟩ := sup w
      refine gen hz f ow (ih _ (by rw [GenX.qc_apply]; omega) (hw.at' hz) (by rw [pre_apply]; exact g) fun V D ne s k => ?_)
      exact (ev_at z).mpr (t' V D ne s k _ (k z _ hz))
    | exist =>
      refine ex_complete sup (n := (pre w).length) (fun p o e t => ih p ?_ o (by rw [e]; exact ae_rep _) t) hw ow (ae_ex g) t'
      rw [← pre_length, e, List.length_replicate, pre_length]; omega

/-- **`Trace`, `XTrace` and `GTrace` prove the same formulas of prefix ∀…∀∃…∃.** -/
theorem trace_ae_iff (sup : GenX.Supply G) (h : Fine G p) (g : ae (pre p) = true) : (Tr G p ↔ Valid G p) ∧ (XTrace G p ↔ Valid G p) ∧ (GTrace G p ↔ Valid G p) := by
  have t : Valid G p → Tr G p := trace_complete sup _ p (Nat.le_refl _) h g
  exact ⟨⟨fun d => gtrace_valid (.base d), t⟩, ⟨fun d => gtrace_valid (.ofX d), fun v => .base (t v)⟩, ⟨gtrace_valid, fun v => .base (t v)⟩⟩

/-- **If some order of the scope definitions gives the prefix ∀…∀∃…∃, `XTrace` proves the formula as soon
    as it is valid**, hence as soon as `GTrace` proves it. -/
theorem xtrace_ae (sup : GenX.Supply G) (h : Fine G p) (s : ESteps p w) (g : ae (pre w) = true) : (XTrace G p ↔ Valid G p) ∧ (GTrace G p ↔ XTrace G p) := by
  obtain ⟨r, gd, _⟩ := esteps_all s h.ready h.good
  have back : Valid G p → XTrace G p := fun v => by
    have : ∀ {u w}, XSteps u w → (Valid G u → Valid G w) ∧ (XTrace G w → XTrace G u) := fun s => by
      induction s with
      | refl => exact ⟨id, id⟩
      | step e _ ih => exact ⟨fun v => ih.1 ((Valid.step e).mp v), fun d => .context e (ih.2 d)⟩
    have k := this s.toX
    exact k.2 (.base (trace_complete sup _ w (Nat.le_refl _) ⟨r, gd⟩ g (k.1 v)))
  exact ⟨⟨fun d => gtrace_valid (.ofX d), back⟩, fun d => back (gtrace_valid d), .ofX⟩

/-- **What a separating formula must look like**: a ∀ after an ∃ in every order. -/
theorem separating (sup : GenX.Supply G) (h : Fine G p) (g : GTrace G p) (n : ¬ XTrace G p) : ∀ w, ESteps p w → ae (pre w) = false := fun w s => by
  cases e : ae (pre w) with
  | false => rfl
  | true => exact absurd ((xtrace_ae sup h s e).2.mp g) n

/-- Three ∃, more than `Stage` can reach: (∃x):(∃y):(∃z). A(x, y) ∨ ∼A(y, z). -/
abbrev three : F := ex (ex (ex (disj (Obs.A (bound 2) (bound 1)) (.neg (Obs.A (bound 1) (bound 0))))))
theorem three_fine : Fine Obs.ctxO three := ⟨by rd, goodB_ok rfl⟩
theorem three_example : Tr Obs.ctxO three ∧ ¬ Stage Obs.ctxO three := by
  refine ⟨trace_complete supplyO _ _ (Nat.le_refl _) three_fine rfl fun V D ne s g => ?_, fun h => absurd (stage_low h) (by decide)⟩
  obtain ⟨d, hd⟩ := ne .ind
  exact ⟨d, hd, d, hd, d, hd, Classical.em _⟩
end M2.SectionB.Hist

#print axioms M2.SectionB.Hist.ae_ex
#print axioms M2.SectionB.Hist.ae_rep
#print axioms M2.SectionB.Hist.expand_ex
#print axioms M2.SectionB.Hist.ex_complete
#print axioms M2.SectionB.Hist.trace_complete
#print axioms M2.SectionB.Hist.trace_ae_iff
#print axioms M2.SectionB.Hist.xtrace_ae
#print axioms M2.SectionB.Hist.separating
#print axioms M2.SectionB.Hist.three_fine
#print axioms M2.SectionB.Hist.three_example
