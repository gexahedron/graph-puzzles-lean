module

public import GraphPuzzles.FrankPermutation.FColourDirection
public import GraphPuzzles.PfaffianPermutation.BridgeMain
public import GraphPuzzles.RemovableCircuits.BridgePentagon
public import GraphPuzzles.RemovableCircuits.TaitMain

@[expose] public section

/-!
# Three-edge-colourable graphs

* `directionStatement` (in `FColourDirection.lean`): directions with divergence at most one;
* `colourStatement`: Lemma 2.8, the Frank pair of a colouring by three colours;
* `snarkModelStatement`: Lemma 2.9 for the model.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FColour

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow

universe u v

section Degrees

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The number of ends of `e` at `v`. -/
def ends (G : LoopMultigraph V E) (v : V) (e : E) : ℕ :=
  (if G.endAt e 0 = v then 1 else 0) + (if G.endAt e 1 = v then 1 else 0)

omit [DecidableEq E] in
theorem degree_eq_ends (G : LoopMultigraph V E) (v : V) : G.degree v = ∑ e, ends G v e :=
  Forest.degree_eq_sum G v

omit [DecidableEq E] in
theorem degreeIn_eq_ends (G : LoopMultigraph V E) (S : Finset E) (v : V) :
    G.degreeIn S v = ∑ e ∈ S, ends G v e := by
  unfold degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

/-- A 3-edge-connected cubic graph has no loop. -/
theorem ends_le_one (G : LoopMultigraph V E) (h3 : ∀ v, G.degree v = 3)
    (hc : IsThreeEdgeConnected G) (v : V) (e : E) : ends G v e ≤ 1 := by
  by_contra hlt
  have hle : ∀ f, ends G v f ≤ 2 := fun f ↦ by unfold ends; split_ifs <;> omega
  have he : ends G v e = 2 := by have := hle e; omega
  have hdeg := h3 v
  rw [degree_eq_ends] at hdeg
  by_cases hu : ∃ u, u ∉ ({v} : Finset V)
  · have h := hc {v} (Finset.singleton_nonempty v) hu
    have hcross : ∀ f, (if Crosses G {v} f then 1 else 0) + (if f = e then 2 else 0) ≤
        ends G v f := by
      intro f
      by_cases hf : f = e
      · subst hf
        have h01 : G.endAt f 0 = v ∧ G.endAt f 1 = v := by
          unfold ends at he
          split_ifs at he <;> simp_all
        simp [Crosses, h01.1, h01.2, he]
      · unfold Crosses ends
        simp only [Finset.mem_singleton, hf, ↓reduceIte]
        split_ifs <;> simp_all
    have hs := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ hcross f
    have hcc : cutCard G {v} = ∑ f, if Crosses G {v} f then 1 else 0 := Finset.card_filter _ _
    rw [Finset.sum_add_distrib, ← hcc, hdeg] at hs
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    omega
  · have hall : ∀ u, u = v := fun u ↦ by
      by_contra h
      exact hu ⟨u, by simpa using h⟩
    have h2 : ∀ f, ends G v f = 2 := fun f ↦ by
      unfold ends
      rw [hall (G.endAt f 0), hall (G.endAt f 1)]
      simp
    have hdvd : 2 ∣ ∑ f, ends G v f := Finset.dvd_sum fun f _ ↦ by rw [h2 f]
    omega

/-- Every colour class of a proper colouring has degree one. -/
theorem class_degree (G : LoopMultigraph V E) (h3 : ∀ v, G.degree v = 3)
    (hc : IsThreeEdgeConnected G) (c : E → Fin 3) (hcol : IsEdgeColouring G c) (v : V)
    (k : Fin 3) : ∑ e ∈ Finset.univ.filter (fun e ↦ c e = k), ends G v e = 1 := by
  have hle : ∀ k, ∑ e ∈ Finset.univ.filter (fun e ↦ c e = k), ends G v e ≤ 1 := by
    intro k
    by_cases h : ∃ e, c e = k ∧ ends G v e ≠ 0
    · obtain ⟨e, hek, he⟩ := h
      rw [Finset.sum_eq_single e]
      · exact ends_le_one G h3 hc v e
      · intro f hf hfe
        by_contra hf0
        have hend : ∀ e, ends G v e ≠ 0 → ∃ i, G.endAt e i = v := by
          intro e he
          unfold ends at he
          by_cases h0 : G.endAt e 0 = v
          · exact ⟨0, h0⟩
          · by_cases h1 : G.endAt e 1 = v
            · exact ⟨1, h1⟩
            · simp [h0, h1] at he
        obtain ⟨i, hi⟩ := hend e he
        obtain ⟨j, hj⟩ := hend f hf0
        exact hcol f e hfe j i (hj.trans hi.symm) ((Finset.mem_filter.mp hf).2.trans hek.symm)
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hek⟩) h
    · push Not at h
      rw [Finset.sum_eq_zero fun e he ↦ h e (Finset.mem_filter.mp he).2]
      exact Nat.zero_le _
  have hsum := h3 v
  rw [degree_eq_ends, ← Finset.sum_fiberwise Finset.univ c, Fin.sum_univ_three] at hsum
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  all_goals omega

/-- Two colour classes together have degree two. -/
theorem two_classes (G : LoopMultigraph V E) (h3 : ∀ v, G.degree v = 3)
    (hc : IsThreeEdgeConnected G) (c : E → Fin 3) (hcol : IsEdgeColouring G c) (v : V)
    (k : Fin 3) : G.degreeIn (Finset.univ.filter fun e ↦ c e ≠ k) v = 2 := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ c e = k) (ends G v)
  rw [class_degree G h3 hc c hcol v k, ← degree_eq_ends, h3 v] at h
  rw [degreeIn_eq_ends]
  exact Nat.add_left_cancel (h.trans rfl : 1 + _ = 1 + 2)

omit [DecidableEq E] in
theorem divergence_comb (G : LoopMultigraph V E) (F U : E → ℤ) (a b : ℤ) (v : V)
    (hF : divergence G F v = 0) (hU : divergence G U v = 0) :
    divergence G (fun e ↦ a * F e + b * U e) v = 0 := by
  rw [divergence_eq_div] at *
  have h : (fun e ↦ a * F e + b * U e) = a • F + b • U := rfl
  rw [h, div_add, div_zsmul, div_zsmul, hF, hU, smul_zero, smul_zero, add_zero]

/-- A conservative assignment without zero values on a 3-edge-connected graph has weight at least
two in each direction across every cut. -/
theorem cutCondition_of_conservative (hO : OutWeightStatement.{u, v}) (G : LoopMultigraph V E)
    (hc : IsThreeEdgeConnected G) (w : E → ℤ) (hw : ∀ e, w e ≠ 0)
    (hd : ∀ v, divergence G w v = 0) : Frank.CutCondition G w := by
  intro X hX hX'
  obtain ⟨-, h1, h2, -⟩ := hO V E G w X
  have h3 : 3 ≤ cutCard G X := hc X hX (by
    by_contra h
    push Not at h
    exact hX' (Finset.eq_univ_iff_forall.mpr h))
  rw [Finset.sum_eq_zero fun v _ ↦ hd v] at h1
  have h4 := h2 hw
  omega

end Degrees

/-- **Lemma 2.8.** -/
theorem colourStatement (hO : OutWeightStatement.{u, v}) (hFl : FlowStatement.{u, v})
    (hW : WeightsStatement) : ColourStatement.{u, v} := by
  intro V E _ _ _ _ G h3 hc c hcol
  refine ⟨?_, fun F U hF hU hdF hdU ↦ ?_⟩
  · obtain ⟨F, hF, -, hF0⟩ := directionStatement V E G (Finset.univ.filter fun e ↦ c e ≠ 2)
    obtain ⟨U, hU, -, hU0⟩ := directionStatement V E G (Finset.univ.filter fun e ↦ c e ≠ 0)
    exact ⟨F, U, hF, hU, fun v ↦ hF0 v (by rw [two_classes G h3 hc c hcol v 2]),
      fun v ↦ hU0 v (by rw [two_classes G h3 hc c hcol v 0])⟩
  · have hF2 : ∀ e, c e = 2 → F e = 0 := fun e he ↦ hF.1 e (by simp [he])
    have hF1 : ∀ e, c e ≠ 2 → F e = 1 ∨ F e = -1 := fun e he ↦ hF.2 e (by simp [he])
    have hU2 : ∀ e, c e = 0 → U e = 0 := fun e he ↦ hU.1 e (by simp [he])
    have hU1 : ∀ e, c e ≠ 0 → U e = 1 ∨ U e = -1 := fun e he ↦ hU.2 e (by simp [he])
    have key : ∀ e, (F e + 2 * U e ≠ 0 ∧ 2 * F e - U e ≠ 0) ∧
        (|F e + 2 * U e| = 1 ∨ |2 * F e - U e| = 1) := by
      intro e
      have hFt : F e = 0 ∨ F e = 1 ∨ F e = -1 := by
        by_cases h : c e = 2
        · exact .inl (hF2 e h)
        · exact .inr (hF1 e h)
      have hUt : U e = 0 ∨ U e = 1 ∨ U e = -1 := by
        by_cases h : c e = 0
        · exact .inl (hU2 e h)
        · exact .inr (hU1 e h)
      have hne : F e ≠ 0 ∨ U e ≠ 0 := by
        by_cases h : c e = 2
        · have h0 : c e ≠ 0 := by rw [h]; decide
          right; rcases hU1 e h0 with h | h <;> rw [h] <;> norm_num
        · left; rcases hF1 e h with h | h <;> rw [h] <;> norm_num
      obtain ⟨h0, h1, h2, h4, h5, -⟩ := hW (F e) (U e) hFt hUt hne
      refine ⟨h0, ?_⟩
      by_cases hF0 : F e = 0
      · exact .inr (h2 hF0 (hne.resolve_left (not_not.mpr hF0))).2
      · by_cases hU0 : U e = 0
        · exact .inl (h1 hF0 hU0).1
        · by_cases h : F e = U e
          · exact .inr (h4 hF0 h).2
          · exact .inl (h5 hF0 (by omega)).1
    have hdf : ∀ v, divergence G (fOf F U) v = 0 := fun v ↦ by
      have h := divergence_comb G F U 1 2 v (hdF v) (hdU v)
      have h' : fOf F U = fun e ↦ 1 * F e + 2 * U e := funext fun e ↦ by unfold fOf; ring
      rw [h']; exact h
    have hdg : ∀ v, divergence G (gOf F U) v = 0 := fun v ↦ by
      have h := divergence_comb G F U 2 (-1) v (hdF v) (hdU v)
      have h' : gOf F U = fun e ↦ 2 * F e + -1 * U e := funext fun e ↦ by unfold gOf; ring
      rw [h']; exact h
    have hf0 : ∀ e, fOf F U e ≠ 0 := fun e ↦ (key e).1.1
    have hg0 : ∀ e, gOf F U e ≠ 0 := fun e ↦ (key e).1.2
    obtain ⟨hfs, hfd⟩ := (hFl V E G (fOf F U) hc hf0).2 hdf
    obtain ⟨hgs, hgd⟩ := (hFl V E G (gOf F U) hc hg0).2 hdg
    exact ⟨⟨hfs, hgs, fun e ↦ (key e).2.imp (hfd e) (hgd e)⟩,
      cutCondition_of_conservative hO G hc _ hf0 hdf,
      cutCondition_of_conservative hO G hc _ hg0 hdg⟩

/-- **Lemma 2.9** for the model. -/
theorem snarkModelStatement : SnarkModelStatement := by
  intro n π h3 hcol
  have hno : ¬ ∃ col, Tait.IsColouring π col := fun h ↦
    hcol (PfaffianPermutation.Bridge.taitOfColourableStatement n π (by omega) h)
  have hodd : n % 2 = 1 := by
    by_contra h
    exact hno ⟨_, Tait.even_colouring (by omega) π⟩
  have hN : NoCommonAdjacency π := by
    by_contra h
    exact hno (Tait.ham_colouring hodd h3 π h)
  refine ⟨hodd, hN, ?_⟩
  by_cases h7 : 7 ≤ n
  · exact .inl h7
  · right
    obtain rfl | rfl : n = 3 ∨ n = 5 := by omega
    · exact absurd hN (Tait.three_adjacency π)
    · obtain ⟨f, -⟩ := Bridge.exists_petersen_iso π hN
      exact fun h ↦ h ⟨f⟩

end FColour
end FrankPermutation
end GraphPuzzles
