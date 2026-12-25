module

public import GraphPuzzles.PrimitiveSnark.SmallCheck
public import GraphPuzzles.PrimitiveSnark.SmallData

@[expose] public section

/-!
# Small lane: common data for the Blanuša snarks

`blanusa₁` and `blanusa₂` are dot products `G₁ · G₂` of two copies of `P` (paper, Section 6,
proof of Theorem 1.1): the vertices `x = u₀`, `y = u₁` are removed from `G₂ = P` (vertex labels
`tagR`), and two edges `a₁b₁ = u₀u₁` and `a₂b₂` (`u₂u₃` or `u₃v₃`) from `G₁ = P` (vertex labels
`tagL`); the new edges `2, 3, 6, 7` join `a₁, b₁, a₂, b₂` to `x₁ = u₄`, `x₂ = v₀`, `y₁ = u₂`,
`y₂ = v₁`.  Let `X = V(G₂) \ {x, y}` (the eight `tagR` labels) and `Y = V(G₁)`.

* The complement of `M_X` is `pairPole`: two adjacent vertices `0` (playing `x`) and `1` (playing
  `y`), each with two dangling edges; then `M_X * pairPole ≅ G₂ = P`.
* The complement of `M_Y` is `twoEdges`: two isolated edges, which restore `a₁b₁` and `a₂b₂`;
  then `M_Y * twoEdges ≅ G₁ = P`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

/-- Two adjacent vertices `0`, `1` (edge `0`), each incident with two dangling edges
(`1, 2` at `0` and `3, 4` at `1`; the label `2` is not a vertex). -/
def pairPole : FinGraph :=
  ⟨{0, 1}, range 5, fun e i ↦
    if e = 0 then (if i = 0 then 0 else 1) else if i = 0 then (if e ≤ 2 then 0 else 1) else 2⟩

theorem pairPole_isKPole : IsKPole pairPole 4 := by decide +kernel

theorem pairPole_colourable : pairPole.Colourable :=
  ⟨_, isColouring_code (d := fun e ↦ if e = 0 then 1 else if e % 2 = 1 then 2 else 3)
    (by decide +kernel)⟩

/-- Two isolated edges (the label `0` is not a vertex). -/
def twoEdges : FinGraph := ⟨∅, range 2, fun _ _ ↦ 0⟩

theorem twoEdges_isKPole : IsKPole twoEdges 4 := by decide +kernel

theorem twoEdges_colourable : twoEdges.Colourable :=
  ⟨_, isColouring_code (d := fun _ ↦ 1) (by decide +kernel)⟩

/-- The side `X = V(G₂) \ {x, y}` of the dot product. -/
def blanusaX : Finset ℕ := {5, 7, 9, 11, 13, 15, 17, 19}

/-- The matching of the free ends of `M_X` with those of `pairPole`. -/
def blanusaσ₁Tbl : List ((ℕ × Fin 2) × (ℕ × Fin 2)) :=
  [((2, 0), (1, 1)), ((3, 0), (2, 1)), ((6, 0), (3, 1)), ((7, 0), (4, 1))]

/-- The matching of the free ends of `M_Y` with those of `twoEdges`. -/
def blanusaσ₂Tbl : List ((ℕ × Fin 2) × (ℕ × Fin 2)) :=
  [((2, 1), (0, 0)), ((3, 1), (0, 1)), ((6, 1), (1, 0)), ((7, 1), (1, 1))]

/-- Vertex map of `M_X * pairPole` onto `P`. -/
def blanusaV₁ : List (ℕ × ℕ) := [(10, 2), (14, 3), (18, 4), (22, 5), (26, 6), (30, 7), (34, 8),
    (38, 9), (1, 0), (3, 1)]

/-- Edge map of `M_X * pairPole` onto `P`. -/
def blanusaE₁ : List (ℕ × ℕ) :=
  [(1, 0), (3, 4), (5, 5), (7, 1), (9, 6), (18, 2), (26, 3), (58, 7), (66, 8), (74, 9), (82, 10),
    (90, 11), (98, 12), (106, 13), (114, 14)]

/-- Vertex map of `M_Y * twoEdges` onto `P`. -/
def blanusaV₂ : List (ℕ × ℕ) := [(0, 0), (4, 1), (8, 2), (12, 3), (16, 4), (20, 5), (24, 6), (28,
    7), (32, 8), (36, 9)]

/-- The swapped table. -/
def swapTbl' {α : Type} (tbl : List (α × α)) : List (α × α) := tbl.map fun p ↦ (p.2, p.1)

end Small
end PrimitiveSnark
end GraphPuzzles
