module

public import GraphPuzzles.PrimitiveSnark.SmallCheck
public import GraphPuzzles.PrimitiveSnark.SmallData

@[expose] public section

/-!
# Small lane: the Petersen graph

The Petersen graph `P` is a cubic graph without a colouring (verified backtracking search), it
is bicritical (an explicit colouring of `P - {x, y}` for each of the `45` pairs), `2`-connected
(breadth-first reachability in `P` and in every `P - v`), simple, and has girth five (no
nonempty even edge set with at most four edges).  All checks are kernel computations
(`decide +kernel`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

theorem petersen_isCubicGraph : IsCubicGraph petersen := by decide +kernel

theorem petersen_not_colourable : ¬ petersen.Colourable :=
  not_colourable_of_noCol petersen_isCubicGraph.1 petersenOrder (by decide +kernel)
    (by decide +kernel)

theorem petersen_isBicritical' : petersen.IsBicritical :=
  isBicritical_of_table petersenInc petersenCerts (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem petersen_twoConnected' : TwoConnected petersen :=
  twoConnected_of_reach (fun v ↦ if v = 0 then 1 else 0) 4 (r₀ := 0) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem petersen_girth5' : petersen.Girth5 := girth5_of_check (by decide +kernel)

theorem petersen_isSimple' : IsSimple petersen := by decide +kernel

end Small
end PrimitiveSnark
end GraphPuzzles
