module

public import GraphPuzzles.PrimitiveSnark.AssemblyBasics
public import GraphPuzzles.PrimitiveSnark.JunctionMain
public import GraphPuzzles.PrimitiveSnark.IsoMain
public import GraphPuzzles.PrimitiveSnark.SmallMain

@[expose] public section

/-!
# Primitive snarks: decompositions from explicit data

* `exists_decomposition_of_data`: a partition `{X, Y}` of a cubic graph with colourable poles,
  together with colourable complements whose explicit junctions (`attachPole`) are snarks with
  fewer vertices, gives a proper decomposition at `δ(X)`;
* `conclusion_of_iso_blanusa`: the conclusion of Theorem 1.1 for a graph isomorphic to a Blanuša
  snark (the case of fewer than `20` vertices in the paper's proof);
* `bridgesStatement_proof`: **Proposition 1.3**;
* `dumbbell_primitive`: the dumbbell graph is primitive (proof of Corollary 1.2).
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

section
variable {G : FinGraph}

theorem exists_decomposition_of_data (hG : IsCubicGraph G) {X : Finset ℕ}
    (hX : X ⊆ G.Vs) (hcM : (G.pole X).Colourable) (hcN : (G.pole (G.Vs \ X)).Colourable)
    {M' N' : FinGraph} (σ₁ : freeEnds (G.pole X) ≃ freeEnds M')
    (σ₂ : freeEnds (G.pole (G.Vs \ X)) ≃ freeEnds N')
    (hM' : IsKPole M' (G.bd X).card) (hN' : IsKPole N' (G.bd X).card)
    (hcM' : M'.Colourable) (hcN' : N'.Colourable)
    (hs₁ : IsSnark (attachPole (G.pole X) M' σ₁))
    (hs₂ : IsSnark (attachPole (G.pole (G.Vs \ X)) N' σ₂))
    (hc₁ : X.card + M'.Vs.card < G.Vs.card) (hc₂ : (G.Vs \ X).card + N'.Vs.card < G.Vs.card) :
    ∃ D : Decomposition G, D.IsAt X ∧ D.IsProper ∧ D.k = (G.bd X).card ∧ D.M' = M' ∧ D.N' = N' ∧
      Nonempty (Iso (attachPole (G.pole X) M' σ₁) D.factor₁) ∧
      Nonempty (Iso (attachPole (G.pole (G.Vs \ X)) N' σ₂) D.factor₂) := by
  have hPM : IsKPole (G.pole X) (G.bd X).card := pole_isKPole hG hX
  have hPN : IsKPole (G.pole (G.Vs \ X)) (G.bd X).card := by
    have := pole_isKPole hG (Finset.sdiff_subset (s := G.Vs) (t := X))
    rwa [bd_compl hG.1] at this
  obtain ⟨σ, hσ⟩ := exists_iso_junction_pole hG hX
  obtain ⟨i₁⟩ := attachPole_iso hPM (pole_isPoleLike hG.1 hX) hM' σ₁
  obtain ⟨i₂⟩ := attachPole_iso hPN (pole_isPoleLike hG.1 Finset.sdiff_subset) hN' σ₂
  have hj₁ := junction_card hPM hM' σ₁
  have hj₂ := junction_card hPN hN' σ₂
  simp only [pole_Vs] at hj₁ hj₂
  let D : Decomposition G :=
    { k := (G.bd X).card
      M := G.pole X
      N := G.pole (G.Vs \ X)
      M' := M'
      N' := N'
      σ := σ
      σ₁ := σ₁
      σ₂ := σ₂
      pole_M := hPM
      pole_N := hPN
      pole_M' := hM'
      pole_N' := hN'
      iso := hσ
      col_M := hcM
      col_N := hcN
      col_M' := hcM'
      col_N' := hcN'
      snark₁ := (Iso.isSnark_iff i₁).mp hs₁
      snark₂ := (Iso.isSnark_iff i₂).mp hs₂
      card₁ := by rw [hj₁]; omega
      card₂ := by rw [hj₂]; omega }
  refine ⟨D, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, rfl, rfl, rfl, ⟨i₁⟩, ⟨i₂⟩⟩
  · show (junction _ _ σ₁).Vs.card < _
    rw [hj₁]; exact hc₁
  · show (junction _ _ σ₂).Vs.card < _
    rw [hj₂]; exact hc₂

theorem conclusion_of_iso_blanusa {B : FinGraph} (hB : B = blanusa₁ ∨ B = blanusa₂)
    (f : Iso G B) :
    ∃ X ⊆ G.Vs, InducedConnected G X ∧ G.HasCycle X ∧
      InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧
      ∃ D : Decomposition G, D.IsAt X ∧ D.IsProper ∧
        IsSimple D.factor₁ ∧ TwoConnected D.factor₁ ∧
        IsSimple D.factor₂ ∧ TwoConnected D.factor₂ ∧
        D.M'.Vs.card ≤ 9 ∧ D.N'.Vs.card ≤ 9 := by
  have hBs : IsSnark B := by
    rcases hB with rfl | rfl
    exacts [blanusa₁_isSnark, blanusa₂_isSnark]
  obtain ⟨X, hX, hcX, hcyX, hcY, hcyY, hcM, hcN, M', N', σ₁, σ₂, hM', hN', hcM', hcN', h9M,
    h9N, hc₁, hc₂, ⟨j₁⟩, ⟨j₂⟩⟩ := blanusa_data hB
  have hPs := petersen_isSnark
  obtain ⟨D, hDX, hDp, -, hDM', hDN', ⟨i₁⟩, ⟨i₂⟩⟩ := exists_decomposition_of_data hBs.1 hX hcM
    hcN σ₁ σ₂ hM' hN' hcM' hcN' ((Iso.isSnark_iff j₁).mpr hPs) ((Iso.isSnark_iff j₂).mpr hPs)
    hc₁ hc₂
  have k₁ : Iso D.factor₁ petersen := i₁.symm.trans j₁
  have k₂ : Iso D.factor₂ petersen := i₂.symm.trans j₂
  obtain ⟨D', hD'X, hD'M', hD'N', ⟨l₁⟩, ⟨l₂⟩⟩ := Decomposition.transportAt hBs.1 f.symm D hX hDX
  have hsd := Iso.image_sdiff f.symm hX
  have hGB := Iso.card_Vs f
  refine ⟨X.image f.symm.fv, ?_, (Iso.inducedConnected_image hBs.1 f.symm hX).mp hcX,
    (Iso.hasCycle_image hBs.1 f.symm hX).mp hcyX, ?_, ?_, D', hD'X, ⟨?_, ?_⟩,
    (Iso.isSimple_iff_of_isClosed D'.snark₁.1.1 (l₁.trans k₁)).mpr petersen_isSimple,
    (Iso.twoConnected_iff (l₁.trans k₁)).mpr petersen_twoConnected,
    (Iso.isSimple_iff_of_isClosed D'.snark₂.1.1 (l₂.trans k₂)).mpr petersen_isSimple,
    (Iso.twoConnected_iff (l₂.trans k₂)).mpr petersen_twoConnected, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact f.symm.fv_mem w (hX hw)
  · rw [← hsd]; exact (Iso.inducedConnected_image hBs.1 f.symm Finset.sdiff_subset).mp hcY
  · rw [← hsd]; exact (Iso.hasCycle_image hBs.1 f.symm Finset.sdiff_subset).mp hcyY
  · rw [Iso.card_Vs l₁, hGB]; exact hDp.1
  · rw [Iso.card_Vs l₂, hGB]; exact hDp.2
  · rw [hD'M', hDM']; exact h9M
  · rw [hD'N', hDN']; exact h9N

theorem petersen_card_Vs : petersen.Vs.card = 10 := rfl
theorem dumbbell_card_Vs : dumbbell.Vs.card = 2 := rfl
theorem graphQ_card_Vs : graphQ.Vs.card = 6 := rfl

theorem dumbbell_primitive : Primitive dumbbell := by
  refine ⟨(irreducible_iff_bicritical dumbbell_isSnark).mpr dumbbell_isBicritical,
    fun D hD ↦ ?_⟩
  have h : (junction D.M D.M' D.σ₁).Vs.card < dumbbell.Vs.card := hD.1.1
  rw [dumbbell_card_Vs] at h
  exact D.snark₁.2 (colourable_of_card_le_one D.snark₁.1 (by omega))

theorem bridgesStatement_proof : BridgesStatement := by
  obtain ⟨X, hX, h7, hcM, hcN, M', N', σ₁, σ₂, hM', hN', hcM', hcN', hc₁, hc₂, ⟨j₁⟩, ⟨j₂⟩⟩ :=
    bridges_data
  have hQ := graphQ_isSnark
  obtain ⟨D, hDX, hDp, hDk, -, -, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_decomposition_of_data petersen_isSnark.1
    hX hcM hcN σ₁ σ₂ (by rw [h7]; exact hM') (by rw [h7]; exact hN') hcM' hcN'
    ((Iso.isSnark_iff j₁).mpr hQ) ((Iso.isSnark_iff j₂).mpr hQ)
    (by rw [petersen_card_Vs]; exact hc₁) (by rw [petersen_card_Vs]; exact hc₂)
  exact ⟨X, hX, h7, D, hDX, hDk.trans h7, hDp, ⟨i₁.symm.trans j₁⟩, ⟨i₂.symm.trans j₂⟩⟩

/-- `Q` has no loops (its doubled edges are parallel edges, not loops). -/
theorem graphQ_loopless : Loopless graphQ := by unfold Loopless; decide

end

end PrimitiveSnark
end GraphPuzzles
