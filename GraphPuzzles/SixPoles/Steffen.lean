module

public import GraphPuzzles.DefectThree.StrongFive

@[expose] public section

/-!
# Every snark has colouring defect at least three

Steffen, *1-factor and cycle covers of cubic graphs*, J. Graph Theory 78 (2015),
Corollary 2.5: in a cubic graph that is not `3`-edge-colourable every `3`-array of perfect
matchings leaves at least three edges uncovered.

Proof.  Take an optimal `3`-array `N`.  If it left at most two edges uncovered, it would be
regular (no edge in all three matchings), and since the graph is not colourable each two of the
matchings share an edge; this gives three distinct doubly covered edges, whose six ends are
distinct vertices.  Each of these vertices lies on exactly one uncovered edge, so the six ends
inject into the ends of the uncovered edges and `6 ≤ 2 · |uncovered| ≤ 4`.
-/

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E}

/-- **Steffen, Corollary 2.5.** Every `3`-array of a non-colourable loopless cubic graph has at
least three uncovered edges. -/
theorem three_le_uncovered (hc : ∀ v, H.degree v = 3) (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1)
    (hn : ¬ ∃ g : E → Color, H.ProperOff ∅ g) (M : H.MatchingTriple) :
    3 ≤ M.uncovered.card := by
  classical
  by_contra hlt
  have hex : ∃ n, ∃ N : H.MatchingTriple, N.uncovered.card = n := ⟨_, M, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have ho : N.IsOptimal := fun N' ↦ hN ▸ Nat.find_min' hex ⟨N', rfl⟩
  have hle : N.uncovered.card ≤ 2 := by have := ho M; omega
  have hr := ho.regular_of_uncovered_le_three hc hl (by omega)
  obtain ⟨d, hd⟩ := N.exists_double_edges hc hn hr
  let D : N.DoubleFrame := ⟨d, hd⟩
  have hcard := Fintype.card_le_of_injective _ (D.zeroEnd_injective hc)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- A `3`-array with exactly three uncovered edges in a snark is optimal, and the snark has
colouring defect `3`. -/
theorem hasColoringDefect_three (hc : ∀ v, H.degree v = 3) (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1)
    (hn : ¬ ∃ g : E → Color, H.ProperOff ∅ g) {M : H.MatchingTriple}
    (hM : M.uncovered.card = 3) : M.IsOptimal ∧ H.HasColoringDefect 3 := by
  have ho : M.IsOptimal := fun N ↦ hM ▸ three_le_uncovered hc hl hn N
  exact ⟨ho, M, hM, ho⟩

end SixPoles
end GraphPuzzles
