module

public import GraphPuzzles.FrankNonStrong.OcAssign

@[expose] public section

/-! # Section 4, proof of Lemma 4.4: the two assignments -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E}

/-- The values at the vertex of rank `j`. -/
theorem rank_values (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {σ : V → Bool} {F U : E → ℤ} (hA : IsContactAssignment G w Φ R T₀ r σ F U)
    {j : ℕ} (hj : j < R.card) :
    ∃ o a b, Star G Φ (r j) o a b ∧ G.Joins a (r j) (r (j + 1)) ∧
      G.Joins b (r j) (r (j + (R.card - 1))) ∧
      valueAt G F o (r j) = 0 ∧ valueAt G F a (r j) = 1 ∧
      valueAt G F b (r j) = -1 ∧ valueAt G U o (r j) = signOf σ (r j) ∧
      valueAt G U a (r j) = (if j % 2 = 1 then -signOf σ (r j) else 0) ∧
      valueAt G U b (r j) = if j % 2 = 0 ∧ j ≠ 0 then -signOf σ (r j) else 0 := by
  obtain ⟨o, a, b, hst, hja, hjb, h1, h2⟩ := star_rank hG hc h0 hr hy hj
  have hne := ne_of_mem hc (reading_mem hr (by omega) j)
  have hFo : valueAt G F o (r j) = 0 := valueAt_zero (hA.signsF.1 o hst.o_not)
  have hFa := hA.along j a hst.a_mem hja
  have hd := hst.div hG F
  rw [hA.divF, hFo, hFa] at hd
  have hz : ∀ e ∈ Φ, e ∉ T₀ ∪ markMatching G Φ R r → valueAt G U e (r j) = 0 := fun e he hT ↦
    valueAt_zero (hA.signsU.1 e (by simp only [Finset.mem_sdiff]; tauto))
  refine ⟨o, a, b, hst, hja, hjb, hFo, hFa, by omega, hA.outer o hst.o_not _ hne hst.ato, ?_, ?_⟩
  · split_ifs with h
    · exact hA.inner a (h1.2 h) _ hst.ata
    · exact hz a hst.a_mem fun h' ↦ h (h1.1 h')
  · split_ifs with h
    · exact hA.inner b (h2.2 h) _ hst.atb
    · exact hz b hst.b_mem fun h' ↦ h (h2.1 h')

theorem mark_sub {r : ℕ → V} (h0 : IsEvenMatching G w Φ R T₀) :
    T₀ ∪ markMatching G Φ R r ⊆ Φ := by
  intro e he
  rcases Finset.mem_union.1 he with h | h
  · exact h0.sub h
  · exact (mem_mark.1 h).1

/-- The directions `F` and `U` exist. -/
theorem exists_assignment (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {σ : V → Bool} (hσ : IsSignFunction G w Φ R T₀ r σ) :
    ∃ F U : E → ℤ, IsContactAssignment G w Φ R T₀ r σ F U := by
  have hs := hG.simple
  have h3 := hy.three
  have hdeg : ∀ x, G.degreeIn Φ x % 2 = 0 := fun x ↦ by
    by_cases hx : x = w
    · rw [hx, hc.zero]
    · rw [hc.two x hx]
  obtain ⟨F₀, hF₀, -, hd₀⟩ := FColour.directionStatement V E G Φ
  -- choose the direction on the first edge of the reading
  obtain ⟨F, hF, hd, e₀, he₀, hj₀, hv₀⟩ : ∃ F : E → ℤ, IsSigns Φ F ∧ (∀ x, divergence G F x = 0) ∧
      ∃ e ∈ Φ, G.Joins e (r 0) (r 1) ∧ valueAt G F e (r 0) = 1 := by
    obtain ⟨e, he, hj⟩ := hr.step 0
    have h1 := abs_valueAt (h := F₀) (joins_at hj).1
    have h2 : valueAt G F₀ e (r 0) = 1 ∨ valueAt G F₀ e (r 0) = -1 := by
      rcases hF₀.2 e he with h2 | h2 <;> rw [h2] at h1 <;> exact eq_or_eq_neg_of_abs_eq h1
    rcases h2 with h2 | h2
    · exact ⟨F₀, hF₀, fun x ↦ hd₀ x (hdeg x), e, he, hj, h2⟩
    · refine ⟨fun e ↦ -F₀ e, ⟨fun e he ↦ by simp [hF₀.1 e he], fun e he ↦ ?_⟩, fun x ↦ ?_, e, he,
        hj, ?_⟩
      · rcases hF₀.2 e he with h | h <;> simp [h]
      · rw [div_neg hs (k := F₀) fun _ _ ↦ rfl, hd₀ x (hdeg x), neg_zero]
      · rw [valueAt_neg (k := F₀) rfl, h2, neg_neg]
  have halong : ∀ i, ∀ e ∈ Φ, G.Joins e (r i) (r (i + 1)) → valueAt G F e (r i) = 1 := by
    intro i
    induction i with
    | zero =>
      intro e _ hj
      rw [joins_edge_eq hs hj hj₀]
      exact hv₀
    | succ i ih =>
      intro e he hj
      obtain ⟨f, hf, hjf⟩ := hr.step i
      have h1 := ih f hf hjf
      have h2 := valueAt_joins hs F hjf
      have hne : e ≠ f := by
        rintro rfl
        have h := (hy.eq_iff _ _).1 (joins_other hj (joins_symm hjf))
        have h5 := succ_mod i (n := R.card) (by omega)
        have h6 := succ_mod (i + 1) (n := R.card) (by omega)
        omega
      have hmem := ne_of_mem hc (reading_mem hr (by omega) (i + 1))
      obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two _ hmem)
      have hst' : Star G Φ (r (i + 1)) o e f :=
        ⟨hst.ato, (joins_at hj).1, (joins_at hjf).2, hst.o_not, he, hf, hne⟩
      have h4 := hst'.div hG F
      rw [hd, valueAt_zero (hF.1 o hst.o_not)] at h4
      omega
  have hsub := mark_sub (r := r) h0
  let U : E → ℤ := fun e ↦ if e ∈ Φ then
    (if e ∈ T₀ ∪ markMatching G Φ R r then -signOf σ (G.endAt e 0) else 0)
    else if G.endAt e 0 = w then -signOf σ (G.endAt e 1) else signOf σ (G.endAt e 0)
  have hsign : ∀ e, (e ∈ T₀ ∪ markMatching G Φ R r ∨
      (e ∉ Φ ∧ G.endAt e 0 ≠ w ∧ G.endAt e 1 ≠ w)) →
      signOf σ (G.endAt e 1) = -signOf σ (G.endAt e 0) := by
    intro e he
    refine signOf_ne (hσ e ?_)
    simp only [Finset.mem_union, chordSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    tauto
  refine ⟨F, U, hF, hd, halong, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at he
    simp only [U, he.1, he.2, ↓reduceIte]
  · intro e he
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not] at he
    simp only [U]
    have h1 := signOf_cases σ (G.endAt e 0)
    have h2 := signOf_cases σ (G.endAt e 1)
    by_cases h : e ∈ Φ
    · simp only [h, he h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]
      split_ifs <;> omega
  · intro e he x hx hxe
    have hl := hs.loopless e
    simp only [U, valueAt, he, ↓reduceIte]
    rcases at_iff.1 hxe with h | h
    · have h' : G.endAt e 0 ≠ w := h ▸ hx
      simp only [h, hx, ↓reduceIte]
    · have h1 : G.endAt e 0 ≠ x := fun h' ↦ hl (h'.trans h.symm)
      by_cases h2 : G.endAt e 0 = w
      · simp only [h, h2, hx.symm, ↓reduceIte, neg_neg]
      · have := hsign e (.inr ⟨he, h2, h ▸ hx⟩)
        rw [h] at this
        simp only [h, h1, h2, ↓reduceIte, this]
  · intro e he x hxe
    have hl := hs.loopless e
    simp only [U, valueAt, hsub he, he, ↓reduceIte]
    rcases at_iff.1 hxe with h | h
    · simp only [h, ↓reduceIte]
    · have h1 : G.endAt e 0 ≠ x := fun h' ↦ hl (h'.trans h.symm)
      have := hsign e (.inl he)
      rw [h] at this
      simp only [h, h1, ↓reduceIte, this]

/-- The divergence of `U`. -/
theorem div_U (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {σ : V → Bool} {F U : E → ℤ} (hA : IsContactAssignment G w Φ R T₀ r σ F U)
    (hm : σ (r 0) = true) (x : V) :
    divergence G U x = if x = r 0 then 1 else if x = w then -1 else 0 := by
  have hmw := ne_of_mem hc (reading_mem hr (by have := hy.three; omega) 0)
  have hne : ∀ x, x ≠ w → divergence G U x = if x = r 0 then 1 else 0 := by
    intro x hx
    obtain ⟨o, a, b, hst, -, -, -, h1, h2, h3, h4, h5⟩ := star_values hG hc hA hx
    have hT := star_T hG hc h0 hr hy hx hst
    rw [hst.div hG, h1]
    split_ifs with h
    · have := hT.1 h
      rw [h3 this.1, h5 this.2, h]
      simp [signOf, hm]
    · rcases hT.2 h with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · rw [h2 h6, h5 h7]; ring
      · rw [h3 h6, h4 h7]; ring
  by_cases hx : x = w
  · have h := sum_divergence G U
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
      Finset.sum_congr rfl fun y hy ↦ hne y (Finset.ne_of_mem_erase hy), Finset.sum_ite_eq'] at h
    simp only [Finset.mem_erase, hmw, ne_eq, not_false_eq_true, Finset.mem_univ, and_self,
      ↓reduceIte] at h
    rw [hx]
    simp only [hmw.symm, ↓reduceIte]
    omega
  · rw [hne x hx]
    simp only [hx, ↓reduceIte]

omit [DecidableEq E] in
/-- Reversing an edge changes the sign of its value. -/
theorem valueAt_flip [DecidableEq E] (h : E → ℤ) (s : E) (x : V) :
    valueAt G (flipAt h s) s x = -valueAt G h s x :=
  valueAt_neg (by simp [flipAt]) x

/-- **Proof of Lemma 4.4, "The assignments"**, with the divergences (1). -/
theorem contactAssign (hstrong : StrongStatement.{u, v}) (hread : ReadingStatement.{u, v}) :
    ContactAssignStatement.{u, v} := by
  intro V E _ _ _ _ G hG w Φ R T₀ r σ i₁ i₂ a₃ hC s₁ hs₁
  have hs := hG.simple
  have hc := hC.pair
  have hr := hC.reading
  have hy := cyc_of hread hs hc hr
  have h3 := hy.three
  obtain ⟨F, U, hA⟩ := exists_assignment hG hc hC.even hr hy hC.sign
  have hdU := div_U hG hc hC.even hr hy hA hC.mark
  have hsub := mark_sub (r := r) hC.even
  have hmw : r 0 ≠ w := ne_of_mem hc (reading_mem hr (by omega) 0)
  have haw : r i₁ ≠ w := ne_of_mem hc (reading_mem hr (by omega) i₁)
  have ham : r i₁ ≠ r 0 := fun h ↦ by
    have := hy.inj hC.lt₁ (by omega) h
    have := hC.odd₁
    simp_all
  have hnz : ∀ e, fOf F U e ≠ 0 ∧ gOf F U e ≠ 0 := by
    intro e
    have h1 := hA.signsF.1 e
    have h2 := hA.signsF.2 e
    have h3 := hA.signsU.1 e
    have h4 := hA.signsU.2 e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h3 h4
    unfold fOf gOf
    by_cases h5 : e ∈ Φ
    · have h6 : U e = 0 ∨ U e = 1 ∨ U e = -1 := by
        by_cases h7 : e ∈ T₀ ∪ markMatching G Φ R r
        · exact .inr (h4 (by tauto))
        · exact .inl (h3 (by tauto))
      have := h2 h5
      omega
    · have := h1 h5
      have := h4 (by tauto)
      omega
  have hdf : ∀ x, divergence G (fOf F U) x = if x = r 0 then 2 else if x = w then -2 else 0 := by
    intro x
    rw [div_f, hA.divF, hdU]
    split_ifs <;> rfl
  have hs₁n : s₁ ∉ Φ := not_mem_of_at hs hc (joins_at hs₁).1
  have hsa : valueAt G U s₁ (r i₁) = 1 := by
    rw [hA.outer s₁ hs₁n _ haw (joins_at hs₁).2]
    simp [signOf, hC.pos₁]
  have hsw : valueAt G U s₁ w = -1 := by rw [valueAt_joins hs U (joins_symm hs₁), hsa]
  have hdg : ∀ x, divergence G (flipAt (gOf F U) s₁) x =
      if x = r i₁ then 2 else if x = r 0 ∨ x = w then -1 else 0 := by
    intro x
    rw [div_update hs (k := gOf F U) (s := s₁) (fun e he ↦ by simp [flipAt, he]), div_g, hA.divF,
      hdU, valueAt_flip, valueAt_g, valueAt_zero (hA.signsF.1 s₁ hs₁n)]
    by_cases h1 : x = r i₁
    · subst h1
      simp only [ham, haw, hsa, ↓reduceIte]; norm_num
    · by_cases h2 : x = w
      · subst h2
        simp only [h1, hmw.symm, hsw, or_true, ↓reduceIte]; norm_num
      · have h4 : valueAt G U s₁ x = 0 := valueAt_not fun h ↦ by
          rcases joins_at_cases hs₁ h with h | h
          · exact h2 h
          · exact h1 h
        rw [h4]
        by_cases h5 : x = r 0
        · simp only [h5, ham.symm, true_or, ↓reduceIte]; norm_num
        · simp only [h1, h2, h5, or_self, ↓reduceIte]; norm_num
  have hgnz : ∀ e, flipAt (gOf F U) s₁ e ≠ 0 := by
    intro e
    have := (hnz e).2
    unfold flipAt
    split_ifs
    · exact neg_ne_zero.2 this
    · exact this
  refine ⟨F, U, hA, fun e ↦ (hnz e).1, hgnz, hdf, hdg, ?_, ?_⟩
  · refine (hstrong V E G (fOf F U)).2.2 hG (fun e ↦ (hnz e).1) fun S ↦ ?_
    have : ∀ x, divergence G (fOf F U) x = (if x = r 0 then 2 else 0) + if x = w then -2 else 0 :=
      fun x ↦ by
        rw [hdf]
        by_cases h1 : x = r 0
        · simp only [h1, hmw, ↓reduceIte]; norm_num
        · simp only [h1, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    split_ifs <;> norm_num
  · refine (hstrong V E G _).2.2 hG hgnz fun S ↦ ?_
    have : ∀ x, divergence G (flipAt (gOf F U) s₁) x = (if x = r i₁ then 2 else 0) +
        ((if x = r 0 then -1 else 0) + if x = w then -1 else 0) := fun x ↦ by
      rw [hdg]
      by_cases h1 : x = r i₁
      · simp only [h1, ham, haw, ↓reduceIte]; norm_num
      · by_cases h2 : x = r 0
        · simp only [h2, ham.symm, hmw, true_or, ↓reduceIte]; norm_num
        · simp only [h1, h2, false_or, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    split_ifs <;> norm_num

end Oc
end FrankNonStrong
end GraphPuzzles
