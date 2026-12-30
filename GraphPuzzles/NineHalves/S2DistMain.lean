module

public import GraphPuzzles.NineHalves.S2DistBasic
public import GraphPuzzles.NineHalves.S2Statements

@[expose] public section

/-! # Forward distance on a rim -/

namespace GraphPuzzles
namespace NineHalves
namespace S2Dist

theorem preDistStatement : PreDistStatement := fun n _ F c u v ↦
  ⟨succ_pred F c u, pred_succ F c u, dist_lt F c u v, dist_eq_zero F c u v,
    dist_add_dist F c, dist_succ F c, succ_of_dist_eq_one F c,
    fun hn ↦ dist_self_succ F c hn u, fwd_zero F c u, fwd_one F c u, fwd_dist F c u v,
    fun _ hi ↦ dist_fwd F c u hi, succ_fwd F c u, dist_add_mod F c u v,
    fun hn ↦ ⟨succ_ne F c (by omega) u, pred_ne F c (by omega) u, succ_ne_pred F c hn u⟩⟩

end S2Dist
end NineHalves
end GraphPuzzles
