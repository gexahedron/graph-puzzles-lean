module

public import GraphPuzzles.EvenCycles.AlgoStepCut9

@[expose] public section

/-!
# Lemma 3.1 step, part 10: correctness of the gluing; the sub-instances

* `glue1_good`, `glue2_good`: the output is an even-cycle decomposition of `H` when the
  recursive outputs are correct (Case 1 and Case 2 of the proof of Lemma 3.1);
* `subs_valid`, `subs_sum`, `subs_len`: the sub-instances are valid, smaller, with measures
  adding up to at most `μ`, and names below `nm + 1`;
* `glue_good`: the output of the step is correct.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres

open scoped BigOperators

theorem getD_map_lt {α β : Type*} (f : α → β) {L : List α} {k : ℕ} (hk : k < L.length) (d : α)
    (d' : β) : (L.map f).getD k d' = f (L.getD k d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]

section Glue

variable {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) (h3 : ¬ (frameI I).ThreeEC)

include hI hcub h3 in
theorem HHI_eq_sum :
    HHI I = ∑ k ∈ Finset.range (cutParts I).length,
      pieceR (frameI I) (presI I) (pX I (cutParts I)) (pA (cutParts I)) (pB (cutParts I)) k :=
  HH_eq_sum_R (inv_cutParts hI hcub h3) hcub hI.2.2.1 hI.2.2.2.1

include hI hcub h3 in
/-- **Case 1**: the union of the decompositions of the graphs `H_k`. -/
theorem glue1_good (h1 : isCase1 I (cutParts I) = true) (outs : List Out)
    (hgood : ∀ k < (cutParts I).length,
      GoodI (openI I ((cutParts I).getD k dfltP)) (outs.getD k [])) :
    GoodI I (glue1 (cutParts I) outs) := by
  set L := cutParts I
  set m := L.length
  have hall : ∀ k < m, sgnPart I (L.getD k dfltP) = 0 ∧ mkI I (L.getD k dfltP).2.2 = false := by
    intro k hk
    have := List.all_eq_true.mp h1 _ (mem_of_getD (d := dfltP) hk)
    simpa using this
  have hc : ∀ k, ∃ cs : List (SCycle ℕ), k < m → (cs.map SCycle.steps = outs.getD k [] ∧
      IsECD (pieceR (frameI I) (presI I) (pX I L) (pA L) (pB L) k) cs) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨cs, h1', h2'⟩ := hgood k hk
      refine ⟨cs, fun _ => ⟨h1', ?_⟩⟩
      rw [HHI_openI hI (partHyp_k hI hcub h3 hk)] at h2'
      have hmk : (frameI I).mkd (L.getD k dfltP).2.2 = false := by
        rw [frameI_mkd hI.1]; exact (hall k hk).2
      have hL : edgeChain (frameI I) (presI I) (L.getD k dfltP).2.2 = [] := by
        simp only [edgeChain, hmk, Bool.false_eq_true, ite_false]
      have : pieceR (frameI I) (presI I) (pX I L) (pA L) (pB L) k =
          partH (frameI I) (presI I) (pXp I (L.getD k dfltP)) (L.getD k dfltP).2.1
            (L.getD k dfltP).2.2 := by
        show _ + chainFrom _ (edgeChain (frameI I) (presI I) (L.getD k dfltP).2.2) = _
        rw [hL, chainFrom_nil, add_zero]; rfl
      rw [this]; exact h2'
    · exact ⟨[], fun h => absurd h hk⟩
  choose cs hcs using hc
  refine ⟨(List.range m).flatMap cs, ?_, ?_, ?_⟩
  · rw [List.map_flatMap]
    exact List.flatMap_congr fun k hk => (hcs k (List.mem_range.mp hk)).1
  · unfold IsDecomp
    rw [edges_flat, HHI_eq_sum hI hcub h3]
    exact Finset.sum_congr rfl fun k hk => (hcs k (Finset.mem_range.mp hk)).2.1
  · intro c hc
    obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
    exact (hcs k (List.mem_range.mp hk)).2.2 c hc

include hI hcub h3 in
/-- **Case 2**: the ring. -/
theorem glue2_good (h1 : isCase1 I (cutParts I) = false) (outs : List Out)
    (hgood : ∀ k < (cutParts I).length, GoodI (closedI I ((cutParts I).getD k dfltP)
      (sgnPart I ((cutParts I).getD k dfltP)) (nmI I)) (outs.getD k [])) :
    GoodI I (glue2 I (cutParts I) outs) := by
  have hD := inv_cutParts hI hcub h3
  have hP := hI.2.2.2.1
  set L := cutParts I
  set m := L.length
  set F := frameI I
  -- the first flexible part
  have hex : ∃ p ∈ L, (sgnPart I p == 1 || mkI I p.2.2) = true := by
    have : ¬ ∀ p ∈ L, (sgnPart I p == 0 && !mkI I p.2.2) = true := by
      intro h'
      have h'' : isCase1 I L = true := List.all_eq_true.mpr h'
      rw [h''] at h1; exact Bool.noConfusion h1
    push Not at this
    obtain ⟨p, hp, hn⟩ := this
    refine ⟨p, hp, ?_⟩
    have h01 : ∀ x : F₂, x ≠ 0 → x = 1 := by decide
    by_cases hs : sgnPart I p = 0
    · simp only [hs, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', ne_eq,
        Bool.not_eq_false] at hn
      simp [hn]
    · simp [h01 _ hs]
  have hk₀ : flexIdx I L < m := List.findIdx_lt_length_of_exists hex
  have hflex : sgnPart I (L.getD (flexIdx I L) dfltP) = 1 ∨
      mkI I (L.getD (flexIdx I L) dfltP).2.2 = true := by
    have hk₀' : L.findIdx (fun p => sgnPart I p == 1 || mkI I p.2.2) < L.length := hk₀
    have := List.findIdx_getElem (w := hk₀')
    unfold flexIdx
    rw [List.getD_eq_getElem _ dfltP hk₀']
    simpa using this
  -- the pieces
  have hfl : ∀ k < m, flipAt I L outs k = true →
      (sgnPart I (L.getD k dfltP) = 1 ∨ mkI I (L.getD k dfltP).2.2 = true) := by
    intro k _ hk'
    simp only [flipAt, Bool.and_eq_true, decide_eq_true_eq] at hk'
    rw [hk'.2]; exact hflex
  have hT : ∀ k < m, Track (pieceR F (presI I) (pX I L) (pA L) (pB L) k)
      (ringA (presI I) m (pA L) k) (ringA (presI I) m (pA L) (k + 1))
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).1
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).2.1
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).2.2 := by
    intro k hk
    rw [ringA_lt hk, ringA_succ hD hk]
    exact track_piece hI (partHyp_k hI hcub h3 hk) (hgood k hk) _ (hfl k hk)
  -- parities
  set t : ℕ → F₂ := fun k =>
    ((pieceOf I (L.getD k dfltP) (outs.getD k []) false).1.map Prod.snd).sum with htdef
  have hfp : firstPar I L outs = ∑ k ∈ Finset.range m, t k := sum_map_range _ m
  have ht : ∑ k ∈ Finset.range m,
      ((pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).1.map Prod.snd).sum = 0 := by
    by_cases hz : firstPar I L outs = 1
    · have : ∀ k ∈ Finset.range m,
          ((pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).1.map Prod.snd).sum =
            t k + if k = flexIdx I L then 1 else 0 := by
        intro k hk
        by_cases hkk : k = flexIdx I L
        · have hf : flipAt I L outs k = true := by simp [flipAt, hz, hkk]
          rw [hf, ite_eq_left hkk]
          rw [hkk] at hf ⊢
          exact par_flip hI (partHyp_k hI hcub h3 hk₀) (hgood _ hk₀) hflex
        · have hf : flipAt I L outs k = false := by simp [flipAt, hkk]
          rw [hf, ite_eq_right hkk, add_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr hk₀), ← hfp, hz]
      decide
    · have h01 : ∀ x : F₂, x ≠ 1 → x = 0 := by decide
      have : ∀ k ∈ Finset.range m,
          ((pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).1.map Prod.snd).sum =
            t k := by
        intro k _
        have hf : flipAt I L outs k = false := by simp [flipAt, hz]
        rw [hf]
      rw [Finset.sum_congr rfl this, ← hfp]
      exact h01 _ hz
  have ht' : ∑ k ∈ Finset.range m,
      ((pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).2.1.map Prod.snd).sum = 0 := by
    have hs := sgn_sum_R hD hcub hI.2.2.1 hP
    have hs0 : sgn (HH F (presI I)) = 0 := hI.2.2.2.2
    rw [hs0] at hs
    rw [Finset.sum_congr rfl fun k hk => (hT k (Finset.mem_range.mp hk)).sgn,
      Finset.sum_add_distrib, ht, zero_add] at hs
    exact hs
  obtain ⟨cs, hcs, hE⟩ := ring_track hD.two_le (ringA (presI I) m (pA L))
    (pieceR F (presI I) (pX I L) (pA L) (pB L)) _ _ _ hT
    (ringA_inj hD hcub hI.2.2.1 hP) ringA_wrap (ring_site hD hcub hI.2.2.1 hP) ht ht'
  refine ⟨cs, hcs, ?_⟩
  rw [HHI_eq_sum hI hcub h3]
  exact hE

end Glue

/-! ### The sub-instances -/

section Subs

variable {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) (h3 : ¬ (frameI I).ThreeEC)

include hI hcub h3 in
theorem part_lt {k : ℕ} (hk : k < (cutParts I).length) :
    (pXp I ((cutParts I).getD k dfltP)).card < (frameI I).vs.card :=
  card_part_lt (inv_cutParts hI hcub h3) hk

include hI hcub h3 in
theorem sum_parts :
    ∑ k ∈ Finset.range (cutParts I).length, (pXp I ((cutParts I).getD k dfltP)).card =
      (frameI I).vs.card :=
  sum_card_parts (inv_cutParts hI hcub h3)

include hI hcub h3 in
theorem subs_valid : ∀ y ∈ subsOf I (cutParts I), ValidI y ∧ μI y < μI I ∧ nmI y ≤ nmI I + 4 := by
  intro y hy
  have hμ := μI_cubic hcub
  unfold subsOf at hy
  split_ifs at hy with h1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, hk, rfl⟩ := exists_getD (d := dfltP) hp
    have h := partHyp_k hI hcub h3 hk
    have hs : sgnPart I ((cutParts I).getD k dfltP) = 0 := by
      have := List.all_eq_true.mp h1 _ (mem_of_getD (d := dfltP) hk)
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    refine ⟨valid_openI hI h (con_k hI hcub h3 hk) (br_k hI hcub h3 hk)
      (by rw [← sgnPart_eq hI.1]; exact hs), ?_, ?_⟩
    · have := μI_openI hI h
      have := part_lt hI hcub h3 hk
      omega
    · have := nmI_openI I ((cutParts I).getD k dfltP); omega
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k, hk, rfl⟩ := exists_getD (d := dfltP) hp
    have h := partHyp_k hI hcub h3 hk
    refine ⟨valid_closedI hI h (con_k hI hcub h3 hk) (br_k hI hcub h3 hk) (sgnPart_eq hI.1 _),
      ?_, ?_⟩
    · rw [μI_closedI hI h]
      have := part_lt hI hcub h3 hk
      omega
    · have ha : ((cutParts I).getD k dfltP).2.1.1 ∈ vsI I := by
        rw [← frameI_vs hI.1]; exact h.sub h.a_mem
      have hb : ((cutParts I).getD k dfltP).2.2.1 ∈ vsI I := by
        rw [← frameI_vs hI.1]; exact h.sub h.b_mem
      have := nmI_closedI ha hb (sgnPart I ((cutParts I).getD k dfltP)); omega

include hI hcub h3 in
theorem subs_sum : ((subsOf I (cutParts I)).map μI).sum ≤ μI I := by
  rw [μI_cubic hcub, ← sum_parts hI hcub h3, Finset.mul_sum]
  unfold subsOf
  split_ifs
  · rw [List.map_map, sum_map_getD _ dfltP]
    refine Finset.sum_le_sum fun k hk => ?_
    have := μI_openI hI (partHyp_k hI hcub h3 (Finset.mem_range.mp hk))
    simp only [Function.comp]
    omega
  · rw [List.map_map, sum_map_getD _ dfltP]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Function.comp]
    rw [μI_closedI hI (partHyp_k hI hcub h3 (Finset.mem_range.mp hk))]

include hI hcub h3 in
theorem subs_len : (subsOf I (cutParts I)).length ≤ μI I := by
  have hm := (inv_cutParts hI hcub h3).m_le
  have := vs_card_le_μI I
  have hl : (subsOf I (cutParts I)).length = (cutParts I).length := by
    unfold subsOf; split_ifs <;> simp
  omega

include hI hcub h3 in
/-- **The output of the step is correct** when the recursive outputs are. -/
theorem glue_good (rec : Inst → Timed Out)
    (hrec : ∀ y ∈ subsOf I (cutParts I), GoodI y (rec y).val) :
    GoodI I (glue I (cutParts I) ((subsOf I (cutParts I)).map fun y => (rec y).val)) := by
  unfold glue
  split_ifs with h1
  · refine glue1_good hI hcub h3 h1 _ fun k hk => ?_
    have hsub : subsOf I (cutParts I) = (cutParts I).map (openI I) := by simp [subsOf, h1]
    rw [hsub, List.map_map, getD_map_lt _ hk dfltP]
    exact hrec _ (by rw [hsub]; exact List.mem_map.mpr ⟨_, mem_of_getD (d := dfltP) hk, rfl⟩)
  · have h1' : isCase1 I (cutParts I) = false := by simpa using h1
    refine glue2_good hI hcub h3 h1' _ fun k hk => ?_
    have hsub : subsOf I (cutParts I) =
        (cutParts I).map fun p => closedI I p (sgnPart I p) (nmI I) := by simp [subsOf, h1']
    rw [hsub, List.map_map, getD_map_lt _ hk dfltP]
    exact hrec _ (by rw [hsub]; exact List.mem_map.mpr ⟨_, mem_of_getD (d := dfltP) hk, rfl⟩)

end Subs

end GraphPuzzles.EvenCycles.Algo.StepCut
