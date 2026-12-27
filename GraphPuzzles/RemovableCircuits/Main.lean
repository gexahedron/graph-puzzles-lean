module

public import GraphPuzzles.RemovableCircuits.Rooted
public import GraphPuzzles.RemovableCircuits.PathMain
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.RemovableCircuits.ChainMain
public import GraphPuzzles.RemovableCircuits.HamMain
public import GraphPuzzles.RemovableCircuits.InsertMain
public import GraphPuzzles.RemovableCircuits.DistMain
public import GraphPuzzles.RemovableCircuits.MarksMain
public import GraphPuzzles.RemovableCircuits.LongMain
public import GraphPuzzles.RemovableCircuits.ShortMain
public import GraphPuzzles.RemovableCircuits.BridgeMain
public import GraphPuzzles.RemovableCircuits.BridgePrism
public import GraphPuzzles.RemovableCircuits.WeightedMain
public import GraphPuzzles.RemovableCircuits.PetersenMain

@[expose] public section

/-!
# Removable circuits and minimal contra pairs: the main theorems

Assembly of the proof. The statements are the definitions of `Defs.lean`:

* `displayStatement`: every display of a loopless cubic graph other than the standard Petersen
  display has a removable circuit;
* `prismStatement`: Goddyn's prism conjecture;
* `weightedStatement`: the conjecture of Fleischner and Jackson on minimal contra pairs;
* `petersenDisplayStatement`, `petersenUniqueDisplayStatement`, `petersenPrismStatement`,
  `petersenPairStatement`: the standard Petersen display is an exception in each case, and it is
  the only display of the Petersen graph.
-/

namespace GraphPuzzles
namespace RemovableCircuits

universe u v

/-! ### The model displays -/

/-- A display without a removable circuit has odd rims of length at least five, and no two
labels are consecutive on both rims. -/
theorem taitStatement : TaitStatement :=
  Tait.taitStatement Path.layerCoverStatement Path.fullCoverStatement

/-- The chain of the chosen cover of the graph with one spoke deleted. -/
theorem chainStatement : ChainStatement :=
  Chain.chainStatement Path.layerCoverStatement Path.pathStatement

/-- The light edges of the compression of two neighbouring circuits of the chain form a Hamilton
circuit. -/
theorem hamStatement : HamStatement :=
  Ham.hamStatement Path.layerCoverStatement Path.phaseStatement

/-- The marked links of the chain. -/
theorem marksStatement : MarksStatement :=
  Marks.marksStatement hamStatement Insert.insertStatement Dist.distStatement chordStatement

/-- **The theorem on removable circuits for the model displays.** A model display with rims of
length at least two has a removable circuit, or its rims have length five and no two labels are
consecutive on both rims. -/
theorem modelStatement : ModelStatement := by
  intro n π hn
  by_cases hR : PermRemovable π
  · exact Or.inl hR
  · right
    obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
    · exact absurd (Tait.twoStatement π) hR
    · obtain ⟨hodd, h5, hNC⟩ := taitStatement n π hn3 hR
      refine ⟨?_, hNC⟩
      have key : ∀ s : Fin n,
          n % 4 = 1 ∧ ∀ j : Fin n, chi (offset (π s) (π j)) = -chi (offset s j) := by
        intro s
        obtain ⟨t, lev, hC⟩ := chainStatement n π s hodd h5 hR
        have hM := marksStatement n π s t lev hodd h5 hR hC
        have ht : t = 3 := by
          by_contra hne
          have h5t : 5 ≤ t := by
            have h1 := hC.odd
            have h2 := hC.three
            omega
          exact hR (Long.longStatement n π s t lev hodd h5 hC hM h5t)
        exact Short.shortStatement n π s t lev hodd h5 hC hM ht
      exact Short.arithStatement n π (key ⟨0, by omega⟩).1 h5 fun s j ↦ (key s).2 j

/-! ### The main theorems -/

/-- **Removable circuits.** Every display of a loopless cubic graph is the standard Petersen
display or has a removable circuit. -/
theorem displayStatement : DisplayStatement.{u, v} :=
  Bridge.displayStatement modelStatement

/-- **Goddyn's prism conjecture.** -/
theorem prismStatement : PrismStatement.{u, v} :=
  Bridge.prismStatement displayStatement

/-- **The conjecture of Fleischner and Jackson.** A minimal contra pair on a bridgeless cubic
graph with weights one and two is the standard weighted Petersen pair. -/
theorem weightedStatement : WeightedStatement.{u, v} :=
  Weighted.weightedStatement displayStatement

/-- The standard Petersen display has no removable circuit. -/
theorem petersenDisplayStatement : PetersenDisplayStatement.{u, v} :=
  Petersen.petersenDisplayStatement

/-- Every display of the Petersen graph is the standard one. -/
theorem petersenUniqueDisplayStatement : PetersenUniqueDisplayStatement.{u, v} :=
  Petersen.petersenUniqueDisplayStatement

/-- The prism of the standard Petersen display has no removable circuit of length at least
three. -/
theorem petersenPrismStatement : PetersenPrismStatement.{u, v} :=
  Petersen.petersenPrismStatement

/-- The standard weighted Petersen pair is a minimal contra pair. -/
theorem petersenPairStatement : PetersenPairStatement :=
  Petersen.petersenPairStatement

end RemovableCircuits
end GraphPuzzles
