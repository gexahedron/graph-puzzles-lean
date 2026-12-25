module

public import GraphPuzzles.PrimitiveSnark.SmallPetersen

@[expose] public section

/-!
# Small lane: Proposition 1.3 (a decomposition of `P` into two copies of `Q`)

The proof of Proposition 1.3 in the paper (Section 7).  With `u_i = i` and `v_i = 5 + i`,
`X = {u₀, u₁, u₂, u₃, v₃} = {0, 1, 2, 3, 8}` and `Y = {u₄, v₀, v₁, v₂, v₄} = {4, 5, 6, 7, 9}`;
`δ(X)` consists of the seven Petersen edges `3, 4, 5, 6, 7, 11, 13`.  The complement `M'` (and
`N'`, a second copy) is the `7`-pole `bridgePole` with one vertex `f = 0` incident with three
dangling edges `0, 1, 2` and two isolated edges `3, 4`.

* In `M_X * M'` the isolated edges join `u₀` to `u₁` and `u₀` to `u₂`, and `f` is joined to
  `u₃` once and to `v₃` twice; `u₀, u₁, u₂, u₃, v₃, f ↦ a, …, f` is an isomorphism onto `Q`.
* In `M_Y * N'` both isolated edges join `u₄` to `v₁`, and `f` is joined to `v₂` once and to
  `v₀` twice; `u₄, v₁, v₄, v₂, v₀, f ↦ a, …, f` is an isomorphism onto `Q`.

The junctions are written in the explicit form `attachPole`; the bijections of free ends and the
isomorphisms are explicit tables checked by the kernel.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

/-- The `7`-pole of the proof of Proposition 1.3: a vertex `0` with three dangling edges
`0, 1, 2`, and two isolated edges `3, 4` (the label `1` is not a vertex). -/
def bridgePole : FinGraph :=
  ⟨{0}, range 5, fun e i ↦ if e < 3 then (if i = 0 then 0 else 1) else 1⟩

theorem bridgePole_isKPole : IsKPole bridgePole 7 := by decide +kernel

theorem bridgePole_colourable : bridgePole.Colourable :=
  ⟨_, isColouring_code (d := fun e ↦ e + 1) (by decide +kernel)⟩

/-- The side `X = {u₀, u₁, u₂, u₃, v₃}`. -/
def bridgeX : Finset ℕ := {0, 1, 2, 3, 8}

/-- The matching of the free ends of `M_X` with those of `M'`. -/
def bridgeσ₁Tbl : List ((ℕ × Fin 2) × (ℕ × Fin 2)) :=
  [((4, 0), (3, 0)), ((6, 1), (3, 1)), ((5, 1), (4, 0)), ((7, 1), (4, 1)),
    ((3, 1), (0, 1)), ((11, 0), (1, 1)), ((13, 1), (2, 1))]

/-- The matching of the free ends of `M_Y` with those of `N'`. -/
def bridgeσ₂Tbl : List ((ℕ × Fin 2) × (ℕ × Fin 2)) :=
  [((3, 0), (3, 0)), ((6, 0), (3, 1)), ((4, 1), (4, 0)), ((11, 1), (4, 1)),
    ((7, 0), (0, 1)), ((5, 0), (1, 1)), ((13, 0), (2, 1))]

/-- The swapped table. -/
def swapTbl {α : Type} (tbl : List (α × α)) : List (α × α) := tbl.map fun p ↦ (p.2, p.1)

/-- The bijection `σ₁` of free ends for `M_X * M'`. -/
def bridgeσ₁ : freeEnds (petersen.pole bridgeX) ≃ freeEnds bridgePole :=
  equivOfMaps (tableMap bridgeσ₁Tbl) (tableMap (swapTbl bridgeσ₁Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bijection `σ₂` of free ends for `M_Y * N'`. -/
def bridgeσ₂ : freeEnds (petersen.pole (petersen.Vs \ bridgeX)) ≃ freeEnds bridgePole :=
  equivOfMaps (tableMap bridgeσ₂Tbl) (tableMap (swapTbl bridgeσ₂Tbl)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Vertex map of `M_X * M'` onto `Q`: `u₀, u₁, u₂, u₃, v₃, f ↦ a, b, c, d, e, f`. -/
def bridgeV₁ : List (ℕ × ℕ) := [(0, 0), (2, 1), (4, 2), (6, 3), (16, 4), (1, 5)]

/-- Edge map of `M_X * M'` onto `Q`. -/
def bridgeE₁ : List (ℕ × ℕ) :=
  [(0, 0), (7, 1), (2, 2), (9, 3), (16, 4), (3, 5), (5, 6), (1, 7), (4, 8)]

/-- Vertex map of `M_Y * N'` onto `Q`: `u₄, v₁, v₄, v₂, v₀, f ↦ a, b, c, d, e, f`. -/
def bridgeV₂ : List (ℕ × ℕ) := [(8, 0), (12, 1), (18, 2), (14, 3), (10, 4), (1, 5)]

/-- Edge map of `M_Y * N'` onto `Q`. -/
def bridgeE₂ : List (ℕ × ℕ) :=
  [(18, 3), (20, 4), (24, 8), (28, 2), (7, 0), (9, 1), (1, 7), (3, 5), (5, 6)]

/-- `M_X * M' ≅ Q`. -/
def bridgeIso₁ : Iso (attachPole (petersen.pole bridgeX) bridgePole bridgeσ₁) graphQ :=
  isoOfMaps _ _ (tableMap bridgeV₁) (tableMap (swapTbl bridgeV₁)) (tableMap bridgeE₁)
    (tableMap (swapTbl bridgeE₁)) (by decide +kernel)

/-- `M_Y * N' ≅ Q`. -/
def bridgeIso₂ :
    Iso (attachPole (petersen.pole (petersen.Vs \ bridgeX)) bridgePole bridgeσ₂) graphQ :=
  isoOfMaps _ _ (tableMap bridgeV₂) (tableMap (swapTbl bridgeV₂)) (tableMap bridgeE₂)
    (tableMap (swapTbl bridgeE₂)) (by decide +kernel)

/-- **Proposition 1.3**, explicit form. -/
theorem bridges_data' :
    ∃ X ⊆ petersen.Vs, (petersen.bd X).card = 7 ∧ (petersen.pole X).Colourable ∧
      (petersen.pole (petersen.Vs \ X)).Colourable ∧
      ∃ (M' N' : FinGraph) (σ₁ : freeEnds (petersen.pole X) ≃ freeEnds M')
        (σ₂ : freeEnds (petersen.pole (petersen.Vs \ X)) ≃ freeEnds N'),
        IsKPole M' 7 ∧ IsKPole N' 7 ∧ M'.Colourable ∧ N'.Colourable ∧
        X.card + M'.Vs.card < 10 ∧ (petersen.Vs \ X).card + N'.Vs.card < 10 ∧
        Nonempty (Iso (attachPole (petersen.pole X) M' σ₁) graphQ) ∧
        Nonempty (Iso (attachPole (petersen.pole (petersen.Vs \ X)) N' σ₂) graphQ) := by
  have hX : bridgeX ⊆ petersen.Vs := by decide
  refine ⟨bridgeX, hX, by decide +kernel,
    petersen_isBicritical'.pole_colourable hX (by decide +kernel),
    petersen_isBicritical'.pole_colourable Finset.sdiff_subset (by decide +kernel),
    bridgePole, bridgePole, bridgeσ₁, bridgeσ₂, bridgePole_isKPole, bridgePole_isKPole,
    bridgePole_colourable, bridgePole_colourable, by decide +kernel, by decide +kernel,
    ⟨bridgeIso₁⟩, ⟨bridgeIso₂⟩⟩

end Small
end PrimitiveSnark
end GraphPuzzles
