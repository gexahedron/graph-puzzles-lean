module

public import GraphPuzzles.ComplexFlow.CycleLemma

@[expose] public section

/-!
# Lemma 2.1: assembly

The sign pattern of a normalised flow passes Step 1 on all twelve pentagons, so the finite check
`signCheck_all_bools` supplies an automorphism making the thirty standard turns positive; the
vertex sums then force each of the five cycle sums to be `2π`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

variable {F : Fin 10 → Fin 10 → ℂ}

/-! ### Lemma 2.1 -/

theorem sigma_eq_vec (σ : Fin 10 → Bool) :
    σ = ![σ 0, σ 1, σ 2, σ 3, σ 4, σ 5, σ 6, σ 7, σ 8, σ 9] := by
  funext k; fin_cases k <;> rfl

theorem noSplit_of_flow (hF : DartFlow F) (hN : Normed F) : noSplit (sigmaOf F) = true := by
  unfold noSplit
  rw [List.all_eq_true]
  intro P hP
  have hok := pentF_ok P hP
  unfold pentOK
  have : (fun k => turnPos (sigmaOf F) (P (k - 1)) (P k) (P (k + 1))) =
      fun k => decide (0 < turn F (P (k - 1)) (P k) (P (k + 1))) := by
    funext k
    have h1 : adjB (P k) (P (k - 1)) = true := by
      have := (hok (k - 1)).1; rwa [sub_add_cancel, adjB_symm] at this
    exact turnPos_eq' hF hN h1 (hok k).1 (hok k).2
  rw [this]
  exact step1 hF hN P (fun k => (hok k).1) (fun k => (hok k).2)

theorem exists_good_aut (hF : DartFlow F) (hN : Normed F) :
    ∃ φ ∈ auts, goodAut (sigmaOf F) φ = true := by
  have h := signCheck_all_bools (sigmaOf F 0) (sigmaOf F 1) (sigmaOf F 2) (sigmaOf F 3)
    (sigmaOf F 4) (sigmaOf F 5) (sigmaOf F 6) (sigmaOf F 7) (sigmaOf F 8) (sigmaOf F 9)
  rw [← sigma_eq_vec] at h
  simp only [signCheck, noSplit_of_flow hF hN, Bool.not_true, Bool.false_or,
    List.any_eq_true] at h
  exact h

theorem std_pos (hF : DartFlow F) (hN : Normed F) {φ : Fin 10 → Fin 10} (hφ : φ ∈ auts)
    (hg : goodAut (sigmaOf F) φ = true) :
    ∀ t ∈ stdTriples, 0 < turn (pullF F φ) t.1 t.2.1 t.2.2 := by
  intro t ht
  have h := List.all_eq_true.1 hg t ht
  obtain ⟨h1, h2, h3⟩ := stdTriples_ok t ht
  have hA := auts_isAut hφ
  rw [turnPos_eq' hF hN (by rw [hA.2]; exact h1) (by rw [hA.2]; exact h2)
    (fun e => h3 (hA.1 e))] at h
  simpa [turn_pull] using h

theorem mem_std_nine (k : Fin 9) : (nineC (k - 1), nineC k, nineC (k + 1)) ∈ stdTriples :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (mem_triplesOf nineC k))))
theorem mem_std_pentA (k : Fin 5) : (pentA (k - 1), pentA k, pentA (k + 1)) ∈ stdTriples :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (mem_triplesOf pentA k))))
theorem mem_std_pentB (k : Fin 5) : (pentB (k - 1), pentB k, pentB (k + 1)) ∈ stdTriples :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (mem_triplesOf pentB k)))
theorem mem_std_pentC (k : Fin 5) : (pentC (k - 1), pentC k, pentC (k + 1)) ∈ stdTriples :=
  List.mem_append_left _ (List.mem_append_right _ (mem_triplesOf pentC k))
theorem mem_std_hex (k : Fin 6) : (hexC (k - 1), hexC k, hexC (k + 1)) ∈ stdTriples :=
  List.mem_append_right _ (mem_triplesOf hexC k)

/-- **Lemma 2.1.** After relabelling by an automorphism `φ`, the turns along the nine-cycle,
the three pentagons and the hexagon are positive, and each of these five cycles has turn sum
`2π`.  The thirty triples of `stdTriples` are the thirty positive turns of the flow. -/
theorem cycle_lemma (hF : DartFlow F) (hN : Normed F) : ∃ φ ∈ auts,
    (∀ t ∈ stdTriples, 0 < turn (pullF F φ) t.1 t.2.1 t.2.2) ∧
    cycSum (pullF F φ) nineC = 2 * π ∧ cycSum (pullF F φ) pentA = 2 * π ∧
    cycSum (pullF F φ) pentB = 2 * π ∧ cycSum (pullF F φ) pentC = 2 * π ∧
    cycSum (pullF F φ) hexC = 2 * π := by
  obtain ⟨φ, hφ, hg⟩ := exists_good_aut hF hN
  have hA := auts_isAut hφ
  set G := pullF F φ with hGdef
  have hG : DartFlow G := hF.pull hA
  have hNG : Normed G := hN.pull hA
  have hpos := std_pos hF hN hφ hg
  refine ⟨φ, hφ, hpos, ?_⟩
  obtain ⟨m1, e1⟩ := cycSum_mem (F := G) nineC (fun k => hNG.ne_zero (cyc_adj_nine k))
  obtain ⟨m2, e2⟩ := cycSum_mem (F := G) pentA (fun k => hNG.ne_zero (cyc_adj_pentA k))
  obtain ⟨m3, e3⟩ := cycSum_mem (F := G) pentB (fun k => hNG.ne_zero (cyc_adj_pentB k))
  obtain ⟨m4, e4⟩ := cycSum_mem (F := G) pentC (fun k => hNG.ne_zero (cyc_adj_pentC k))
  obtain ⟨m5, e5⟩ := cycSum_mem (F := G) hexC (fun k => hNG.ne_zero (cyc_adj_hex k))
  have p1 := cycSum_pos (F := G) nineC (fun k => hpos _ (mem_std_nine k))
  have p2 := cycSum_pos (F := G) pentA (fun k => hpos _ (mem_std_pentA k))
  have p3 := cycSum_pos (F := G) pentB (fun k => hpos _ (mem_std_pentB k))
  have p4 := cycSum_pos (F := G) pentC (fun k => hpos _ (mem_std_pentC k))
  have p5 := cycSum_pos (F := G) hexC (fun k => hpos _ (mem_std_hex k))
  have q1 := int_eq_one_of (e1 ▸ p1)
  have q2 := int_eq_one_of (e2 ▸ p2)
  have q3 := int_eq_one_of (e3 ▸ p3)
  have q4 := int_eq_one_of (e4 ▸ p4)
  have q5 := int_eq_one_of (e5 ▸ p5)
  have v0 := vertex_sum' hG hNG 0 4 1 5 1 0 (by decide) rfl rfl rfl
    (hpos (4, 0, 1) (by decide +kernel)) (hpos (1, 0, 5) (by decide +kernel))
    (hpos (5, 0, 4) (by decide +kernel))
  have v1 := vertex_sum' hG hNG 1 6 2 0 2 1 (by decide) rfl rfl rfl
    (hpos (6, 1, 2) (by decide +kernel)) (hpos (2, 1, 0) (by decide +kernel))
    (hpos (0, 1, 6) (by decide +kernel))
  have v2 := vertex_sum' hG hNG 2 1 3 7 0 1 (by decide) rfl rfl rfl
    (hpos (1, 2, 3) (by decide +kernel)) (hpos (3, 2, 7) (by decide +kernel))
    (hpos (7, 2, 1) (by decide +kernel))
  have v3 := vertex_sum' hG hNG 3 2 4 8 0 1 (by decide) rfl rfl rfl
    (hpos (2, 3, 4) (by decide +kernel)) (hpos (4, 3, 8) (by decide +kernel))
    (hpos (8, 3, 2) (by decide +kernel))
  have v4 := vertex_sum' hG hNG 4 3 9 0 1 2 (by decide) rfl rfl rfl
    (hpos (3, 4, 9) (by decide +kernel)) (hpos (9, 4, 0) (by decide +kernel))
    (hpos (0, 4, 3) (by decide +kernel))
  have v5 := vertex_sum' hG hNG 5 7 8 0 1 2 (by decide) rfl rfl rfl
    (hpos (7, 5, 8) (by decide +kernel)) (hpos (8, 5, 0) (by decide +kernel))
    (hpos (0, 5, 7) (by decide +kernel))
  have v6 := vertex_sum' hG hNG 6 8 1 9 1 0 (by decide) rfl rfl rfl
    (hpos (8, 6, 1) (by decide +kernel)) (hpos (1, 6, 9) (by decide +kernel))
    (hpos (9, 6, 8) (by decide +kernel))
  have v7 := vertex_sum' hG hNG 7 9 5 2 2 1 (by decide) rfl rfl rfl
    (hpos (9, 7, 5) (by decide +kernel)) (hpos (5, 7, 2) (by decide +kernel))
    (hpos (2, 7, 9) (by decide +kernel))
  have v8 := vertex_sum' hG hNG 8 5 6 3 1 2 (by decide) rfl rfl rfl
    (hpos (5, 8, 6) (by decide +kernel)) (hpos (6, 8, 3) (by decide +kernel))
    (hpos (3, 8, 5) (by decide +kernel))
  have v9 := vertex_sum' hG hNG 9 4 7 6 0 2 (by decide) rfl rfl rfl
    (hpos (4, 9, 7) (by decide +kernel)) (hpos (7, 9, 6) (by decide +kernel))
    (hpos (6, 9, 4) (by decide +kernel))
  have htot : cycSum G nineC + cycSum G pentA + cycSum G pentB + cycSum G pentC +
      cycSum G hexC = 10 * π := by
    simp only [cycSum, Fin.sum_univ_succ, Fin.sum_univ_zero, nineC, pentA, pentB, pentC, hexC]
    simp
    linarith
  rw [e1, e2, e3, e4, e5] at htot
  have hp := pi_pos
  have hsum : ((m1 + m2 + m3 + m4 + m5 : ℤ) : ℝ) = 5 := by
    push_cast
    nlinarith
  have hsum' : m1 + m2 + m3 + m4 + m5 = 5 := by exact_mod_cast hsum
  have r1 : m1 = 1 := by omega
  have r2 : m2 = 1 := by omega
  have r3 : m3 = 1 := by omega
  have r4 : m4 = 1 := by omega
  have r5 : m5 = 1 := by omega
  rw [e1, e2, e3, e4, e5, r1, r2, r3, r4, r5]
  norm_num

end GraphPuzzles.ComplexFlow
