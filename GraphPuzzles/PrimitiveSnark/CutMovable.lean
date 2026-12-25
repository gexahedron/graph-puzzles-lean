module

public import GraphPuzzles.PrimitiveSnark.CutPartition

@[expose] public section

/-!
# Lemma 4.5 of *Graph Puzzles IV.5*: movable vertices

If `G[X]` is connected and has no leaf, then at least three vertices are movable in `X`.

The paper takes a component `C` of `G[X]` minus its bridges that is a leaf of the bridge tree
(or `C = G[X]` if there is no bridge).  We take instead a nonempty set `Z ⊆ X` of minimum size
joined to `X \ Z` by at most one edge (`X` itself is such a set).  Such a `Z` is
`2`-edge-connected (`TEC`), which is the property of `C` that the paper uses: every vertex of
`Z` has at least two neighbours in `Z`, and removing a vertex of `Z` with exactly two neighbours
in `X` leaves `G[X]` connected (`ic_erase_tec`).  As in the paper, at least `4 - 1 = 3` edges
join `Z` to `V(G) \ X`, at distinct vertices, and these vertices are movable.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- A minimum nonempty subset of a connected leafless `G[X]` joined to the rest of `X` by at most
one edge is `2`-edge-connected. -/
theorem exists_tec_end (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) (hc : InducedConnected G X)
    (h2 : 2 ≤ X.card) (hnl : ∀ z, ¬ IsLeafIn G X z) :
    ∃ Z ⊆ X, TEC G Z ∧ (G.between Z (X \ Z)).card ≤ 1 := by
  classical
  obtain ⟨Z, hZ, hmin⟩ := Finset.exists_min_image
    (X.powerset.filter fun Z ↦ Z.Nonempty ∧ (G.between Z (X \ Z)).card ≤ 1) Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, hc.1, by
      rw [Finset.sdiff_self, between_empty_right, Finset.card_empty]; omega⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hZ
  obtain ⟨hZX, hZne, hZ1⟩ := hZ
  have hmin' : ∀ W ⊆ X, W.Nonempty → (G.between W (X \ W)).card ≤ 1 → Z.card ≤ W.card :=
    fun W hW hne h ↦ hmin W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW, hne, h⟩)
  refine ⟨Z, hZX, ⟨?_, fun W hW hWne hWZ ↦ ?_⟩, hZ1⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (show Z.card = 1 by
      have := Finset.card_pos.mpr hZne; omega)
    have hw : w ∈ X := hZX (Finset.mem_singleton_self w)
    rw [Finset.sdiff_singleton_eq_erase] at hZ1
    apply hnl w
    refine ⟨hw, ?_⟩
    have := one_le_degIn H hX hc h2 hw
    rw [degIn_eq_nb H hX hw] at this ⊢
    unfold nb at this ⊢
    omega
  · by_contra hlt
    push Not at hlt
    have hWX : W ⊆ X := hW.trans hZX
    have d1 : Disjoint W (Z \ W) := Finset.disjoint_sdiff
    have d2 : Disjoint W (X \ Z) := Finset.disjoint_of_subset_left hW Finset.disjoint_sdiff
    have d3 : Disjoint (Z \ W) (X \ Z) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
    have e1 : X \ W = (Z \ W) ∪ (X \ Z) := by
      ext x
      have := @hW x
      have := @hZX x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have e2 : X \ (Z \ W) = W ∪ (X \ Z) := by
      ext x
      have := @hW x
      have := @hZX x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have c1 : (G.between W (X \ W)).card =
        (G.between W (Z \ W)).card + (G.between W (X \ Z)).card := by
      rw [e1, card_between_union_right d1 d2 d3]
    have c2 : (G.between (Z \ W) (X \ (Z \ W))).card =
        (G.between W (Z \ W)).card + (G.between (Z \ W) (X \ Z)).card := by
      rw [e2, card_between_union_right d1.symm d3 d2, between_comm (Z \ W) W]
    have c3 : (G.between Z (X \ Z)).card =
        (G.between W (X \ Z)).card + (G.between (Z \ W) (X \ Z)).card := by
      rw [← card_between_union_left d2 d3 d1, Finset.union_sdiff_of_subset hW]
    have hWlt : W.card < Z.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW, hWZ⟩)
    have hW'lt : (Z \ W).card < Z.card := Finset.card_lt_card (Finset.sdiff_ssubset hW hWne)
    have hW'ne : (Z \ W).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun h ↦ hWZ (Finset.Subset.antisymm hW h)
    by_cases hc1 : (G.between W (X \ W)).card ≤ 1
    · have := hmin' W hWX hWne hc1
      omega
    · have := hmin' (Z \ W) (Finset.sdiff_subset.trans hZX) hW'ne (by omega)
      omega

/-- **Lemma 4.5.** If `G[X]` is connected and has no leaf, and both sides have at least two
vertices, then at least three vertices are movable in `X`; each of them has exactly one
neighbour outside `X`. -/
theorem lemma_4_5 (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) (hc : InducedConnected G X)
    (h2 : 2 ≤ X.card) (h2' : 2 ≤ (G.Vs \ X).card) (hnl : ∀ z, ¬ IsLeafIn G X z) :
    ∃ M ⊆ X, 3 ≤ M.card ∧ ∀ v ∈ M, Movable G X v ∧ nb G v (G.Vs \ X) = 1 := by
  obtain ⟨Z, hZX, hT, hZ1⟩ := exists_tec_end H hX hc h2 hnl
  have hZV := hZX.trans hX
  have hd : 4 ≤ (G.bd Z).card := H.cut Z hZV hT.1
    (h2'.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (subset_refl _) hZX)))
  rw [bd_eq_between H.closed] at hd
  have e1 : G.Vs \ Z = (X \ Z) ∪ (G.Vs \ X) := by
    ext x
    have := @hZX x
    have := @hX x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have d1 : Disjoint Z (X \ Z) := Finset.disjoint_sdiff
  have d2 : Disjoint Z (G.Vs \ X) := Finset.disjoint_of_subset_left hZX Finset.disjoint_sdiff
  have d3 : Disjoint (X \ Z) (G.Vs \ X) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff
  rw [e1, card_between_union_right d1 d2 d3] at hd
  have hle : ∀ v ∈ Z, nb G v (G.Vs \ X) ≤ 1 := by
    intro v hv
    have a := hT.two_le_degIn H hZV hv
    have b := degIn_mono_set (G := G) hZX v
    have c := degIn_add_nb_compl H hX (hZX hv)
    omega
  have hsum := sum_le_card_filter hle
  rw [sum_nb d2] at hsum
  refine ⟨Z.filter fun v ↦ 0 < nb G v (G.Vs \ X), (Finset.filter_subset _ _).trans hZX,
    by omega, fun v hv ↦ ?_⟩
  rw [Finset.mem_filter] at hv
  have a := hT.two_le_degIn H hZV hv.1
  have b := degIn_mono_set (G := G) hZX v
  have c := degIn_add_nb_compl H hX (hZX hv.1)
  have h1 := hle v hv.1
  have hdeg : G.degIn (G.edgesIn X) v = 2 := by omega
  exact ⟨⟨hZX hv.1, hdeg, ic_erase_tec H hX hc hZX hT hv.1 hdeg⟩, by omega⟩

end Cut
end PrimitiveSnark
end GraphPuzzles
