module

public import GraphPuzzles.PrimitiveSnark.CutPartition

@[expose] public section

/-!
# Lemma 4.3 of *Graph Puzzles IV.5*: balanced partitions of size `s - 1`

If `G` has a balanced partition of size `s - 1`, then both sides induce trees.  Exchanging a leaf
`x` of `G[X]` with a leaf `y` of `G[Y]` not adjacent to it (such a pair exists since `G` has no
`4`-cycle) gives a balanced partition of size `s`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- Moving a leaf `x` of `G[A]` out of `A`, and a vertex `y` with two neighbours in `A` but not
adjacent to `x` into `A`, keeps the set connected and adds one edge. -/
theorem swap_leaf (H : Setting G) {A : Finset ℕ} (hA : A ⊆ G.Vs) (hc : InducedConnected G A)
    (h2 : 2 ≤ A.card) {x y : ℕ} (hx : IsLeafIn G A x) (hy : y ∉ A) (hxy : ¬ Adj G y x)
    (h2y : nb G y A = 2) :
    InducedConnected G (insert y (A.erase x)) ∧
      (G.edgesIn (insert y (A.erase x))).card = (G.edgesIn A).card + 1 := by
  have hic := ic_erase_leaf H hA hc h2 hx
  have hnb : nb G y (A.erase x) = 2 := by
    have := nb_erase (G := G) hy hx.1
    rw [nb_singleton_eq_zero hxy] at this
    omega
  refine ⟨ic_insert hic (by omega), ?_⟩
  have he := card_edgesIn_erase H hA hx.1
  rw [card_edgesIn_insert H (fun h ↦ hy (Finset.mem_of_mem_erase h)), hnb]
  rw [hx.2] at he
  omega

/-- **Lemma 4.3.** A balanced partition of size `s - 1` gives a balanced partition of size `s`. -/
theorem lemma_4_3 (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : (G.edgesIn X).card + 1 = s) :
    ∃ X', Balanced G s X' ∧ (G.edgesIn X').card = s := by
  have hY := hX.compl hn
  have hEY := hX.card_edgesIn_compl H hn
  have hXc := hX.2.1
  have hYc := hY.2.1
  obtain ⟨x1, x2, hx12, hx1, hx2⟩ :=
    exists_two_leaves H hX.1 hX.2.2.1 (by omega) (by omega)
  obtain ⟨y1, y2, hy12, hy1, hy2⟩ :=
    exists_two_leaves H hY.1 hY.2.2.1 (by omega) (by omega)
  have hpair : ∃ x y, IsLeafIn G X x ∧ IsLeafIn G (G.Vs \ X) y ∧ ¬ Adj G y x := by
    by_contra hall
    push Not at hall
    have a11 := hall x1 y1 hx1 hy1
    have a12 := hall x1 y2 hx1 hy2
    have a21 := hall x2 y1 hx2 hy1
    have a22 := hall x2 y2 hx2 hy2
    have hne : ∀ {x y : ℕ}, IsLeafIn G X x → IsLeafIn G (G.Vs \ X) y → x ≠ y := by
      intro x y hx hy h
      exact (Finset.mem_sdiff.mp hy.1).2 (h ▸ hx.1)
    exact no_quad_adj H (hne hx1 hy1) (hne hx2 hy1).symm (hne hx2 hy2) (hne hx1 hy2) hx12 hy12
      a11.symm a21 a22.symm a12
  obtain ⟨x, y, hx, hy, hxy⟩ := hpair
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hy.1).2
  have h2y : nb G y X = 2 := by
    have := nb_of_compl H hX.1 hy.1
    rw [hy.2] at this
    omega
  have h2x : nb G x (G.Vs \ X) = 2 := by
    have := degIn_add_nb_compl H hX.1 hx.1
    rw [hx.2] at this
    omega
  obtain ⟨hic, hcard⟩ := swap_leaf H hX.1 hX.2.2.1 (by omega) hx hyX hxy h2y
  have hxY : x ∉ G.Vs \ X := fun h ↦ (Finset.mem_sdiff.mp h).2 hx.1
  have hyx : ¬ Adj G x y := fun h ↦ hxy h.symm
  obtain ⟨hic', -⟩ := swap_leaf H hY.1 hY.2.2.1 (by omega) hy hxY hyx h2x
  refine ⟨insert y (X.erase x), ⟨exchange_subset hX.1 (Finset.mem_sdiff.mp hy.1).1, ?_, hic, ?_⟩,
    by omega⟩
  · rw [card_exchange hx.1 hyX, hXc]
  · rw [compl_exchange hx.1 hX.1 hy.1]
    exact hic'

end Cut
end PrimitiveSnark
end GraphPuzzles
