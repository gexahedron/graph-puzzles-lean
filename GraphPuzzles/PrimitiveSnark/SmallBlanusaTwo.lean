module

public import GraphPuzzles.PrimitiveSnark.SmallBlanusaCommon

@[expose] public section

/-!
# Small lane: the Blanuša snark `blanusa₂`

`blanusa₂` is the dot product of two copies of `P` in which `a₁b₁ = u₀u₁` and `a₂b₂ = u₃v₃`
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

theorem blanusa₂_isCubicGraph : IsCubicGraph blanusa₂ := by decide +kernel

theorem blanusa₂_not_colourable : ¬ blanusa₂.Colourable :=
  not_colourable_of_noCol blanusa₂_isCubicGraph.1 blanusa₂Order (by decide +kernel)
    (by decide +kernel)

theorem blanusa₂_isBicritical' : blanusa₂.IsBicritical :=
  isBicritical_of_table blanusa₂Inc blanusa₂Certs (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem blanusa₂_twoConnected' : TwoConnected blanusa₂ :=
  twoConnected_of_reach (fun v ↦ if v = 0 then 2 else 0) 5 (r₀ := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bijection `σ₁` of free ends for `M_X * pairPole`. -/
def blanusa₂σ₁ : freeEnds (blanusa₂.pole blanusaX) ≃ freeEnds pairPole :=
  equivOfMaps (tableMap blanusaσ₁Tbl) (tableMap (swapTbl' blanusaσ₁Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bijection `σ₂` of free ends for `M_Y * twoEdges`. -/
def blanusa₂σ₂ : freeEnds (blanusa₂.pole (blanusa₂.Vs \ blanusaX)) ≃ freeEnds twoEdges :=
  equivOfMaps (tableMap blanusaσ₂Tbl) (tableMap (swapTbl' blanusaσ₂Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Edge map of `M_Y * twoEdges` onto `P`. -/
def blanusa₂E₂ : List (ℕ × ℕ) :=
  [(8, 1), (16, 2), (24, 3), (32, 4), (40, 5), (48, 6), (56, 7), (72, 9), (80, 10), (88, 11), (96,
    12), (104, 13), (112, 14), (1, 0), (3, 8)]

/-- `M_X * pairPole ≅ P`. -/
def blanusa₂Iso₁ : Iso (attachPole (blanusa₂.pole blanusaX) pairPole blanusa₂σ₁) petersen :=
  isoOfMaps _ _ (tableMap blanusaV₁) (tableMap (swapTbl' blanusaV₁)) (tableMap blanusaE₁)
    (tableMap (swapTbl' blanusaE₁)) (by decide +kernel)

/-- `M_Y * twoEdges ≅ P`. -/
def blanusa₂Iso₂ :
    Iso (attachPole (blanusa₂.pole (blanusa₂.Vs \ blanusaX)) twoEdges blanusa₂σ₂) petersen :=
  isoOfMaps _ _ (tableMap blanusaV₂) (tableMap (swapTbl' blanusaV₂)) (tableMap blanusa₂E₂)
    (tableMap (swapTbl' blanusa₂E₂)) (by decide +kernel)

/-- The decomposition data of `blanusa₂` (proof of Theorem 1.1, fewer than `20` vertices). -/
theorem blanusa₂_data :
    ∃ X ⊆ blanusa₂.Vs, InducedConnected blanusa₂ X ∧ blanusa₂.HasCycle X ∧
      InducedConnected blanusa₂ (blanusa₂.Vs \ X) ∧ blanusa₂.HasCycle (blanusa₂.Vs \ X) ∧
      (blanusa₂.pole X).Colourable ∧ (blanusa₂.pole (blanusa₂.Vs \ X)).Colourable ∧
      ∃ (M' N' : FinGraph) (σ₁ : freeEnds (blanusa₂.pole X) ≃ freeEnds M')
        (σ₂ : freeEnds (blanusa₂.pole (blanusa₂.Vs \ X)) ≃ freeEnds N'),
        IsKPole M' (blanusa₂.bd X).card ∧ IsKPole N' (blanusa₂.bd X).card ∧ M'.Colourable ∧
        N'.Colourable ∧ M'.Vs.card ≤ 9 ∧ N'.Vs.card ≤ 9 ∧
        X.card + M'.Vs.card < blanusa₂.Vs.card ∧
        (blanusa₂.Vs \ X).card + N'.Vs.card < blanusa₂.Vs.card ∧
        Nonempty (Iso (attachPole (blanusa₂.pole X) M' σ₁) petersen) ∧
        Nonempty (Iso (attachPole (blanusa₂.pole (blanusa₂.Vs \ X)) N' σ₂) petersen) := by
  have hX : blanusaX ⊆ blanusa₂.Vs := by decide +kernel
  have hbd : (blanusa₂.bd blanusaX).card = 4 := by decide +kernel
  refine ⟨blanusaX, hX, inducedConnected_of_reach (r := 5) (by decide) 5 (by decide +kernel),
    ⟨{41, 45, 49, 53, 57}, by decide +kernel, by decide, by decide +kernel⟩,
    inducedConnected_of_reach (r := 0) (by decide +kernel) 5 (by decide +kernel),
    ⟨{40, 44, 48, 52, 56}, by decide +kernel, by decide, by decide +kernel⟩,
    blanusa₂_isBicritical'.pole_colourable hX (by decide +kernel),
    blanusa₂_isBicritical'.pole_colourable Finset.sdiff_subset (by decide +kernel),
    pairPole, twoEdges, blanusa₂σ₁, blanusa₂σ₂, hbd ▸ pairPole_isKPole, hbd ▸ twoEdges_isKPole,
    pairPole_colourable, twoEdges_colourable, by decide, by decide, by decide +kernel,
    by decide +kernel, ⟨blanusa₂Iso₁⟩, ⟨blanusa₂Iso₂⟩⟩

end Small
end PrimitiveSnark
end GraphPuzzles
