module

public import GraphPuzzles.PrimitiveSnark.CutTrees
public import GraphPuzzles.PrimitiveSnark.CutUnicyclic
public import GraphPuzzles.PrimitiveSnark.CutRich

@[expose] public section

/-!
# Proposition 4.1 of *Graph Puzzles IV.5*, from a balanced partition

A balanced partition (Lemma 4.2, another lane; here the hypothesis `hbal`) has size at least
`s - 1`.  Lemmas 4.3 and 4.4 turn a partition of size `s - 1` or `s` into a suitable partition or a
balanced partition of size at least `s + 1`, and Lemma 4.6 turns the latter into a suitable
partition.

The proof uses only that `G` is cubic, simple, of girth at least five and has no nontrivial edge
cut of size below four.  Non-colourability, `2`-connectivity and bicriticality are not used.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

/-- **Proposition 4.1**, from a balanced partition. -/
theorem prop_4_1_of_balanced {G : FinGraph} (hG : IsSnark G) (h2 : TwoConnected G)
    (hb : G.IsBicritical) (hg : G.Girth5) (hs : IsSimple G)
    (hcut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card)
    {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    (hbal : ∃ X ⊆ G.Vs, X.card = s ∧ InducedConnected G X ∧ InducedConnected G (G.Vs \ X)) :
    ∃ X ⊆ G.Vs, 10 ≤ X.card ∧ 10 ≤ (G.Vs \ X).card ∧
      InducedConnected G X ∧ G.HasCycle X ∧ (∃ z, IsLeafIn G X z) ∧
      InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧ ∃ z, IsLeafIn G (G.Vs \ X) z := by
  -- `2`-connectivity and bicriticality are not needed by the argument
  have _ := h2
  have _ := hb
  have H : Cut.Setting G := ⟨hG.1.1, hG.1.2, hg, hs, hcut⟩
  obtain ⟨X, hXV, hXc, hXic, hYic⟩ := hbal
  have hX : Cut.Balanced G s X := ⟨hXV, hXc, hXic, hYic⟩
  have hsuit : ∃ X', Cut.Suitable G X' := by
    have hge := hX.size_ge
    -- partitions of size `s` give a suitable partition or one of size at least `s + 1`
    have step : ∀ X, Cut.Balanced G s X → (G.edgesIn X).card = s → ∃ X', Cut.Suitable G X' := by
      intro X hX hE
      rcases Cut.lemma_4_4 H hn h10 hX hE with h | ⟨X', hX', hE'⟩
      · exact h
      · exact Cut.lemma_4_6 H hn h10 hX' hE'
    rcases Nat.lt_trichotomy ((G.edgesIn X).card + 1) (s + 1) with hlt | heq | hgt
    · obtain ⟨X', hX', hE'⟩ := Cut.lemma_4_3 H hn h10 hX (by omega)
      exact step X' hX' hE'
    · exact step X hX (by omega)
    · exact Cut.lemma_4_6 H hn h10 hX (by omega)
  obtain ⟨X', hX'⟩ := hsuit
  exact ⟨X', hX'⟩

end PrimitiveSnark
end GraphPuzzles
