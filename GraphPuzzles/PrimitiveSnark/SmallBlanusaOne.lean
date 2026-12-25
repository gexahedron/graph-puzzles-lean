module

public import GraphPuzzles.PrimitiveSnark.SmallBlanusaCommon

@[expose] public section

/-!
# Small lane: the Blanuša snark `blanusa₁`

`blanusa₁` is the dot product of two copies of `P` in which `a₁b₁ = u₀u₁` and `a₂b₂ = u₂u₃`
are removed from `G₁`.  It is a cubic graph without a colouring (verified backtracking search),
bicritical (an explicit colouring of the pole `G - {x, y}` for each of the `153` pairs) and
`2`-connected (breadth-first reachability).  The decomposition data of the proof of Theorem 1.1
(the case of fewer than `20` vertices) are explicit: the bijections of free ends and the
isomorphisms of the two factors onto `P` are tables checked by the kernel.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

theorem blanusa₁_isCubicGraph : IsCubicGraph blanusa₁ := by decide +kernel

theorem blanusa₁_not_colourable : ¬ blanusa₁.Colourable :=
  not_colourable_of_noCol blanusa₁_isCubicGraph.1 blanusa₁Order (by decide +kernel)
    (by decide +kernel)

theorem blanusa₁_isBicritical' : blanusa₁.IsBicritical :=
  isBicritical_of_table blanusa₁Inc blanusa₁Certs (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem blanusa₁_twoConnected' : TwoConnected blanusa₁ :=
  twoConnected_of_reach (fun v ↦ if v = 0 then 2 else 0) 5 (r₀ := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bijection `σ₁` of free ends for `M_X * pairPole`. -/
def blanusa₁σ₁ : freeEnds (blanusa₁.pole blanusaX) ≃ freeEnds pairPole :=
  equivOfMaps (tableMap blanusaσ₁Tbl) (tableMap (swapTbl' blanusaσ₁Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bijection `σ₂` of free ends for `M_Y * twoEdges`. -/
def blanusa₁σ₂ : freeEnds (blanusa₁.pole (blanusa₁.Vs \ blanusaX)) ≃ freeEnds twoEdges :=
  equivOfMaps (tableMap blanusaσ₂Tbl) (tableMap (swapTbl' blanusaσ₂Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Edge map of `M_Y * twoEdges` onto `P`. -/
def blanusa₁E₂ : List (ℕ × ℕ) :=
  [(8, 1), (24, 3), (32, 4), (40, 5), (48, 6), (56, 7), (64, 8), (72, 9), (80, 10), (88, 11), (96,
    12), (104, 13), (112, 14), (1, 0), (3, 2)]

/-- `M_X * pairPole ≅ P`. -/
def blanusa₁Iso₁ : Iso (attachPole (blanusa₁.pole blanusaX) pairPole blanusa₁σ₁) petersen :=
  isoOfMaps _ _ (tableMap blanusaV₁) (tableMap (swapTbl' blanusaV₁)) (tableMap blanusaE₁)
    (tableMap (swapTbl' blanusaE₁)) (by decide +kernel)

/-- `M_Y * twoEdges ≅ P`. -/
def blanusa₁Iso₂ :
    Iso (attachPole (blanusa₁.pole (blanusa₁.Vs \ blanusaX)) twoEdges blanusa₁σ₂) petersen :=
  isoOfMaps _ _ (tableMap blanusaV₂) (tableMap (swapTbl' blanusaV₂)) (tableMap blanusa₁E₂)
    (tableMap (swapTbl' blanusa₁E₂)) (by decide +kernel)

/-- The decomposition data of `blanusa₁` (proof of Theorem 1.1, fewer than `20` vertices). -/
theorem blanusa₁_data :
    ∃ X ⊆ blanusa₁.Vs, InducedConnected blanusa₁ X ∧ blanusa₁.HasCycle X ∧
      InducedConnected blanusa₁ (blanusa₁.Vs \ X) ∧ blanusa₁.HasCycle (blanusa₁.Vs \ X) ∧
      (blanusa₁.pole X).Colourable ∧ (blanusa₁.pole (blanusa₁.Vs \ X)).Colourable ∧
      ∃ (M' N' : FinGraph) (σ₁ : freeEnds (blanusa₁.pole X) ≃ freeEnds M')
        (σ₂ : freeEnds (blanusa₁.pole (blanusa₁.Vs \ X)) ≃ freeEnds N'),
        IsKPole M' (blanusa₁.bd X).card ∧ IsKPole N' (blanusa₁.bd X).card ∧ M'.Colourable ∧
        N'.Colourable ∧ M'.Vs.card ≤ 9 ∧ N'.Vs.card ≤ 9 ∧
        X.card + M'.Vs.card < blanusa₁.Vs.card ∧
        (blanusa₁.Vs \ X).card + N'.Vs.card < blanusa₁.Vs.card ∧
        Nonempty (Iso (attachPole (blanusa₁.pole X) M' σ₁) petersen) ∧
        Nonempty (Iso (attachPole (blanusa₁.pole (blanusa₁.Vs \ X)) N' σ₂) petersen) := by
  have hX : blanusaX ⊆ blanusa₁.Vs := by decide +kernel
  have hbd : (blanusa₁.bd blanusaX).card = 4 := by decide +kernel
  refine ⟨blanusaX, hX, inducedConnected_of_reach (r := 5) (by decide) 5 (by decide +kernel),
    ⟨{41, 45, 49, 53, 57}, by decide +kernel, by decide, by decide +kernel⟩,
    inducedConnected_of_reach (r := 0) (by decide +kernel) 5 (by decide +kernel),
    ⟨{40, 44, 48, 52, 56}, by decide +kernel, by decide, by decide +kernel⟩,
    blanusa₁_isBicritical'.pole_colourable hX (by decide +kernel),
    blanusa₁_isBicritical'.pole_colourable Finset.sdiff_subset (by decide +kernel),
    pairPole, twoEdges, blanusa₁σ₁, blanusa₁σ₂, hbd ▸ pairPole_isKPole, hbd ▸ twoEdges_isKPole,
    pairPole_colourable, twoEdges_colourable, by decide, by decide, by decide +kernel,
    by decide +kernel, ⟨blanusa₁Iso₁⟩, ⟨blanusa₁Iso₂⟩⟩

end Small
end PrimitiveSnark
end GraphPuzzles
