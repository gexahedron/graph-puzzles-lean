module

public import GraphPuzzles.BergeFulkersonPermutation.ExtPair

@[expose] public section

/-!
# From a colouring of the edges of `H` to a successful trial

A colouring of the edges of `H` which satisfies the conditions at the paths of doubled edges
extends to four perfect matchings with the multiplicities of the trial; the complement in the
doubled graph is a sum of two perfect matchings when the circuits of `H` are even.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Ext

open LoopMultigraph RemovableCircuits

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} (hm : TrialLike π m)

include hm in
/-- At a vertex with two edges of multiplicity one the third edge is doubled. -/
theorem third {v : Bool × Fin n} {e e' : PEdge n} (he : At π e v) (he' : At π e' v)
    (hne : e ≠ e') (h1 : m e = 1) (h1' : m e' = 1) :
    ∃ t, m t = 2 ∧ ((t = es π v ∧ m (es π v) = 2) ∨
        ((t = er v ∨ t = el v) ∧ m (es π v) = 1)) ∧
      (∀ f, At π f v → f = e ∨ f = e' ∨ f = t) ∧
      ∀ M : Finset (PEdge n), (permGraph π).degreeIn M v =
        (if e ∈ M then 1 else 0) + (if e' ∈ M then 1 else 0) + (if t ∈ M then 1 else 0) := by
  have hs := (local_sum hm v).1
  unfold At at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · exact absurd rfl hne
  · refine ⟨es π v, by omega, Or.inl ⟨rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]
  · refine ⟨el v, by omega, Or.inr ⟨Or.inr rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]; omega
  · refine ⟨es π v, by omega, Or.inl ⟨rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]; omega
  · exact absurd rfl hne
  · refine ⟨er v, by omega, Or.inr ⟨Or.inl rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]; omega
  · refine ⟨el v, by omega, Or.inr ⟨Or.inr rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]; omega
  · refine ⟨er v, by omega, Or.inr ⟨Or.inl rfl, by omega⟩, fun f hf ↦ ?_, fun M ↦ ?_⟩
    · unfold At at hf; tauto
    · rw [degreeIn_eq]; omega
  · exact absurd rfl hne

variable {W : Type} (T : Traversal π m W)

theorem hedge_at (w : W) : At π (T.hedge w) (T.vert w) := by
  rw [at_iff]
  rcases T.hedge_joins w with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem hedge_at' (w : W) : At π (T.hedge (T.next.symm w)) (T.vert w) := by
  rw [at_iff]
  have h := T.hedge_joins (T.next.symm w)
  rw [Equiv.apply_symm_apply] at h
  rcases h with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

theorem hedge_ne (hn : 3 ≤ n) (w : W) : T.hedge w ≠ T.hedge (T.next.symm w) := by
  intro h
  have h1 := T.hedge_joins w
  have h2 : T.next w = w := (Equiv.eq_symm_apply _).1 (T.hedge_inj h)
  rw [h2] at h1
  rcases h1 with h1 | h1 <;> exact no_loop π hn _ (h1.1.trans h1.2.symm)

include hm in
/-- The three edges at a vertex of `H`. -/
theorem at_vert (hn : 3 ≤ n) (w : W) :
    ∃ t, m t = 2 ∧ ((t = es π (T.vert w) ∧ m (es π (T.vert w)) = 2) ∨
        ((t = er (T.vert w) ∨ t = el (T.vert w)) ∧ m (es π (T.vert w)) = 1)) ∧
      (∀ f, At π f (T.vert w) → f = T.hedge w ∨ f = T.hedge (T.next.symm w) ∨ f = t) ∧
      ∀ M : Finset (PEdge n), (permGraph π).degreeIn M (T.vert w) =
        (if T.hedge w ∈ M then 1 else 0) + (if T.hedge (T.next.symm w) ∈ M then 1 else 0) +
          (if t ∈ M then 1 else 0) :=
  third hm (hedge_at T w) (hedge_at' T w) (hedge_ne T hn w) (T.hedge_one _) (T.hedge_one _)

include hm in
theorem hedge_surj (hn : 3 ≤ n) {e : PEdge n} (he : m e = 1) : ∃ w, T.hedge w = e := by
  obtain ⟨w, hw⟩ := T.vert_surj ((permGraph π).endAt e 0) ⟨e, he, Or.inl rfl⟩
  obtain ⟨t, ht, -, h, -⟩ := at_vert hm T hn w
  rcases h e ((at_iff π _ _).2 (Or.inl hw.symm)) with h | h | h
  · exact ⟨_, h.symm⟩
  · exact ⟨_, h.symm⟩
  · rw [← h] at ht; omega

include hm in
/-- The complement is a sum of two perfect matchings. -/
theorem complement (hn : 3 ≤ n) (b : W → Bool) (hb : ∀ w, b (T.next w) ≠ b w) :
    IsMatchingSum (permGraph π) 2 fun e ↦ 2 - m e := by
  classical
  let f : Fin 2 → Bool := ![false, true]
  have hf0 : f 0 = false := rfl
  have hf1 : f 1 = true := rfl
  refine ⟨fun k ↦ Finset.univ.filter fun e ↦ m e = 0 ∨ ∃ w, T.hedge w = e ∧ b w = f k, ?_, ?_⟩
  · intro k v
    by_cases hv : IsH π m v
    · obtain ⟨w, rfl⟩ := T.vert_surj v hv
      obtain ⟨t, ht, -, -, h⟩ := at_vert hm T hn w
      have hb' := hb (T.next.symm w)
      rw [Equiv.apply_symm_apply] at hb'
      have nt : ¬ ∃ w, T.hedge w = t ∧ b w = f k := by
        rintro ⟨w', h, -⟩
        have := T.hedge_one w'
        rw [h] at this; omega
      rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.hedge_one, ht, nt,
        T.hedge_inj.eq_iff, exists_eq_left, one_ne_zero, OfNat.ofNat_ne_zero, false_or, or_false,
        ↓reduceIte]
      clear nt
      generalize f k = z at *
      generalize b w = x at *
      generalize b (T.next.symm w) = y at *
      revert x y z; decide
    · have hs := local_sum hm v
      rw [isH_iff] at hv
      have nt : ∀ e, m e ≠ 1 → ¬ ∃ w, T.hedge w = e ∧ b w = f k := by
        rintro e he ⟨w', rfl, -⟩
        exact he (T.hedge_one w')
      rw [degreeIn_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nt (er v) (by tauto),
        nt (el v) (by tauto), nt (es π v) (by tauto), or_false]
      split_ifs <;> omega
  · intro e
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf0, hf1]
    have h2 := hm.le_two e
    rcases Nat.lt_or_ge (m e) 1 with h | h
    · have h0 : m e = 0 := by omega
      simp [h0]
    · rcases Nat.lt_or_ge 1 (m e) with h' | h'
      · have h0 : m e = 2 := by omega
        have nt : ∀ x, ¬ ∃ w, T.hedge w = e ∧ b w = x := by
          rintro x ⟨w', rfl, -⟩
          have := T.hedge_one w'
          omega
        simp [h0, nt]
      · obtain ⟨w, rfl⟩ := hedge_surj hm T hn (show m e = 1 by omega)
        simp only [T.hedge_one, T.hedge_inj.eq_iff, exists_eq_left, one_ne_zero, false_or]
        cases b w <;> simp

/-- The pair of colours at a vertex of `H`. -/
def pair (c : W → Fin 4) (w : W) : Finset (Fin 4) := {c (T.next.symm w), c w}

theorem pair_card {x y : Fin 4} (h : x ≠ y) : ({x, y} : Finset (Fin 4)).card = 2 :=
  Finset.card_pair h

theorem compl_of_disjoint {P Q : Finset (Fin 4)} (hP : P.card = 2) (hQ : Q.card = 2)
    (h : Disjoint P Q) : Pᶜ = Q := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_compl.2 fun hx' ↦ Finset.disjoint_left.1 h hx' hx
  · rw [Finset.card_compl, hP, hQ]; simp

variable [Fintype W] [DecidableEq W]

/-- The pairs of colours of the doubled rim edges, constant on the classes. -/
theorem exists_pairs (S : MarkSystem W) (hS : S.next = T.next)
    (hu : ∀ w w', w' ≠ w → DJoin π m (T.vert w) (T.vert w') → w' = S.partner w)
    (heven : ∀ w, S.even w = true ↔
      ¬ (Active π m (T.vert w) ↔ Active π m (T.vert (S.partner w))))
    {c : W → Fin 4} (hc : S.IsColouring c) :
    ∃ Q : Bool × Fin n → Finset (Fin 4), (∀ v, (Q v).card = 2) ∧
      (∀ v v', DJoin π m v v' → Q v = Q v') ∧
      (∀ w, Active π m (T.vert w) → Q (T.vert w) = (pair T c w)ᶜ) ∧
      ∀ w, ¬ Active π m (T.vert w) → Q (T.vert w) = pair T c w := by
  classical
  obtain ⟨h1, h2, h3⟩ := hc
  rw [hS] at h1 h2 h3
  have cp : ∀ w, (pair T c w).card = 2 := fun w ↦ pair_card (h1 w)
  let R : W → Finset (Fin 4) := fun w ↦
    if Active π m (T.vert w) then (pair T c w)ᶜ else pair T c w
  have Rc : ∀ w, (R w).card = 2 := by
    intro w
    simp only [R]
    split_ifs
    · rw [Finset.card_compl, cp]; simp
    · exact cp w
  have Rj : ∀ w w', DJoin π m (T.vert w) (T.vert w') → R w = R w' := by
    intro w w' h
    by_cases hw : w' = w
    · rw [hw]
    · obtain rfl := hu w w' hw h
      have he := heven w
      simp only [R]
      cases hev : S.even w with
      | false =>
        have hp : pair T c w = pair T c (S.partner w) := h2 w hev
        have : Active π m (T.vert w) ↔ Active π m (T.vert (S.partner w)) := by
          by_contra hcon
          exact absurd (he.2 hcon) (by simp [hev])
        simp only [this, hp]
      | true =>
        have hp : (pair T c w)ᶜ = pair T c (S.partner w) :=
          compl_of_disjoint (cp _) (cp _) (h3 w hev)
        have := he.1 hev
        by_cases ha : Active π m (T.vert w)
        · have hb : ¬ Active π m (T.vert (S.partner w)) := by tauto
          simp only [ha, hb, ↓reduceIte, hp]
        · have hb : Active π m (T.vert (S.partner w)) := by tauto
          simp only [ha, hb, ↓reduceIte, ← hp, compl_compl]
  let Q : Bool × Fin n → Finset (Fin 4) := fun v ↦
    if h : ∃ w, DJoin π m (T.vert w) v then R h.choose else {0, 1}
  have QR : ∀ w v, DJoin π m (T.vert w) v → Q v = R w := by
    intro w v h
    have hex : ∃ w, DJoin π m (T.vert w) v := ⟨w, h⟩
    simp only [Q, hex, ↓reduceDIte]
    exact Rj _ _ (hex.choose_spec.trans (djoin_symm h))
  refine ⟨Q, fun v ↦ ?_, fun v v' h ↦ ?_, fun w ha ↦ ?_, fun w ha ↦ ?_⟩
  · by_cases h : ∃ w, DJoin π m (T.vert w) v
    · obtain ⟨w, h⟩ := h
      rw [QR w v h, Rc]
    · simp only [Q, h, ↓reduceDIte]; rfl
  · by_cases hv : ∃ w, DJoin π m (T.vert w) v
    · obtain ⟨w, hw⟩ := hv
      rw [QR w v hw, QR w v' (hw.trans h)]
    · have hv' : ¬ ∃ w, DJoin π m (T.vert w) v' :=
        fun ⟨w, hw⟩ ↦ hv ⟨w, hw.trans (djoin_symm h)⟩
      simp only [Q, hv, hv', ↓reduceDIte]
  · rw [QR w _ .refl]; simp only [R, ha, ↓reduceIte]
  · rw [QR w _ .refl]; simp only [R, ha, ↓reduceIte]

/-- The colours of a doubled edge. -/
def dcol (Q : Bool × Fin n → Finset (Fin 4)) : PEdge n → Finset (Fin 4)
  | .inl v => Q v
  | .inr i => (Q (false, i))ᶜ

omit [Fintype W] [DecidableEq W] in
include hm in
/-- The extension of the colouring to four perfect matchings. -/
theorem extension (hn : 3 ≤ n) {c : W → Fin 4} (hc : ∀ w, c (T.next.symm w) ≠ c w)
    {Q : Bool × Fin n → Finset (Fin 4)} (Qc : ∀ v, (Q v).card = 2)
    (Qj : ∀ v v', DJoin π m v v' → Q v = Q v')
    (Qa : ∀ w, Active π m (T.vert w) → Q (T.vert w) = (pair T c w)ᶜ)
    (Qn : ∀ w, ¬ Active π m (T.vert w) → Q (T.vert w) = pair T c w) :
    IsMatchingSum (permGraph π) 4 m := by
  classical
  let K : PEdge n → Finset (Fin 4) := fun e ↦
    if m e = 1 then Finset.univ.filter fun k ↦ ∃ w, T.hedge w = e ∧ c w = k
    else if m e = 2 then dcol Q e else ∅
  have K1 : ∀ w, K (T.hedge w) = {c w} := by
    intro w
    ext k
    simp only [K, T.hedge_one, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      T.hedge_inj.eq_iff, exists_eq_left, Finset.mem_singleton]
    exact eq_comm
  have K2 : ∀ e, m e = 2 → K e = dcol Q e := by
    intro e he
    simp [K, he]
  have K0 : ∀ e, m e = 0 → K e = ∅ := by
    intro e he
    simp [K, he]
  have Kl : ∀ v, m (el v) = 2 → K (el v) = Q v := fun v h ↦ by
    rw [K2 _ h]; exact (Qj _ _ (.single (dadj_pv h))).symm
  have Kr : ∀ v, m (er v) = 2 → K (er v) = Q v := fun v h ↦ K2 _ h
  have Ks : ∀ v, m (es π v) = 2 → K (es π v) = (Q v)ᶜ := fun v h ↦ by
    rw [K2 _ h]
    obtain ⟨_ | _, i⟩ := v
    · rfl
    · change (Q (sp π (true, i)))ᶜ = _
      rw [← Qj _ _ (.single (dadj_sp h))]
  refine ⟨fun k ↦ Finset.univ.filter fun e ↦ k ∈ K e, ?_, ?_⟩
  · intro k v
    by_cases hv : IsH π m v
    · obtain ⟨w, rfl⟩ := T.vert_surj v hv
      obtain ⟨t, ht, hcase, -, h⟩ := at_vert hm T hn w
      have Kt : K t = (pair T c w)ᶜ := by
        rcases hcase with ⟨rfl, h2⟩ | ⟨rfl | rfl, h1⟩
        · rw [Ks _ h2, Qn w (fun h ↦ by have h' : m (es π (T.vert w)) = 1 := h; omega)]
        · rw [Kr _ ht, Qa w h1]
        · rw [Kl _ ht, Qa w h1]
      have hcw := hc w
      rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, K1, Kt, pair,
        Finset.mem_singleton, Finset.mem_compl, Finset.mem_insert]
      generalize c w = x at *
      generalize c (T.next.symm w) = y at *
      by_cases hx : k = x
      · have hy : k ≠ y := fun h ↦ hcw (h.symm.trans hx)
        simp [hx, hcw.symm]
      · by_cases hy : k = y <;> simp [hx, hy, hcw]
    · have hs := local_sum hm v
      rw [isH_iff] at hv
      push Not at hv
      have h2 : m (es π v) = 2 := by omega
      rw [degreeIn_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ks v h2, Finset.mem_compl]
      rcases (show (m (er v) = 2 ∧ m (el v) = 0) ∨ (m (er v) = 0 ∧ m (el v) = 2) by omega) with
        ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [Kr v h3, K0 _ h4]
        by_cases hk : k ∈ Q v <;> simp [hk]
      · rw [Kl v h4, K0 _ h3]
        by_cases hk : k ∈ Q v <;> simp [hk]
  · intro e
    have hK : (Finset.univ.filter fun k ↦ e ∈ Finset.univ.filter fun e ↦ k ∈ K e) = K e := by
      ext k; simp
    rw [hK]
    have h2 := hm.le_two e
    rcases (show m e = 0 ∨ m e = 1 ∨ m e = 2 by omega) with h | h | h
    · rw [K0 e h, h]; rfl
    · obtain ⟨w, rfl⟩ := hedge_surj hm T hn h
      rw [K1, h]; rfl
    · rw [K2 e h, h]
      rcases e with v | i
      · exact Qc v
      · change ((Q (false, i))ᶜ).card = 2
        rw [Finset.card_compl, Qc]; simp

/-- **From the parity test to a trial.** -/
theorem genRealStatement (hP : ParityStatement) : GenRealStatement := by
  intro n π m hn hm W _ _ T
  obtain ⟨S, hS, hj, hu, he⟩ := exists_marks hm hn T
  refine ⟨S, hS, hj, hu, he, ?_⟩
  rintro ⟨b, hb⟩ ht
  obtain ⟨c, hc⟩ := hP W S ⟨b, by rw [hS]; exact hb⟩ ht
  obtain ⟨Q, h1, h2, h3, h4⟩ := exists_pairs T S hS hu he hc
  have hc1 := hc.1
  rw [hS] at hc1
  exact ⟨extension hm T hn hc1 h1 h2 h3 h4, complement hm T hn b hb⟩

end GraphPuzzles.BergeFulkersonPermutation.Ext
