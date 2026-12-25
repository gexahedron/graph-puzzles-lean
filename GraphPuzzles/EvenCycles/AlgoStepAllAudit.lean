module

public import GraphPuzzles.EvenCycles.AlgoStepAllClaims
meta import GraphPuzzles.EvenCycles.AlgoStepAllClaims

@[expose] public section

/-! Exact standard-axiom guards for the claims of `AlgoStepAllClaims` (GP III.4, Theorem 1.3,
the case step `allMk`, Lemma 4.1), and runs of the program. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepAllClaims.stepOK_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepAllClaims.stepOK_all

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepAllClaims.allStep_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepAllClaims.allStep_good

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepAllClaims.allStep_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepAllClaims.allStep_cost

namespace GraphPuzzles.EvenCycles.AlgoStepAllAudit

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.StepAll

/-- A marked dart of parity `0` with mate `(mv, mi)`, incidence vertex `nu`, middle vertex
`mu`. -/
def drM (mv : ℕ) (mi : Fin 3) (nu mu : ℕ) : DR := ⟨mv, mi, true, nu, mu, 0, 0⟩

/-- The theta graph (vertices `0, 1`, dart `(0, i)` mated to `(1, i)`), every edge marked with
parity `0`: incidence vertices `10 + i`, `20 + i`, middle vertices `30 + i`; the triangle edges
opposite dart `0` have sign `t`. -/
def theta (t : F₂) : Inst :=
  [⟨0, drM 1 0 10 30, drM 1 1 11 31, drM 1 2 12 32, t, 0, 0⟩,
   ⟨1, drM 0 0 20 30, drM 0 1 21 31, drM 0 2 22 32, t, 0, 0⟩]

/-! One canonical dart per edge of `K`; Lemma 7.2 returns the three digons of the theta graph
as edge masks `{0, 1}`, `{1, 2}`, `{0, 2}`. -/
#guard GraphPuzzles.EvenCycles.Algo.StepAll.cdsV (theta 0) = [(0, 0), (0, 1), (0, 2)]

#guard GraphPuzzles.EvenCycles.Algo.StepAll.msV (theta 0) = [3, 6, 5]

/-! The output: three cycles, each with one path through each of its two marks and one triangle
edge at each vertex; the digon edges of every mark are used once each, and every cycle has
even sign sum. With the signs `1` on the triangle edges `11 12` and `21 22`, the second cycle
takes the other path through the mark of edge `1`. -/

#guard (GraphPuzzles.EvenCycles.Algo.StepAll.allStep (fun _ => pure []) (theta 0)).val =
  [[(10, 0), (30, 0), (20, 0), (21, 0), (31, 0), (11, 0)],
   [(11, 1), (31, 1), (21, 0), (22, 0), (32, 0), (12, 0)],
   [(10, 1), (30, 1), (20, 0), (22, 1), (32, 1), (12, 0)]]

#guard (GraphPuzzles.EvenCycles.Algo.StepAll.allStep (fun _ => pure []) (theta 1)).val =
  [[(10, 0), (30, 0), (20, 0), (21, 0), (31, 0), (11, 0)],
   [(11, 1), (31, 1), (21, 1), (22, 0), (32, 0), (12, 1)],
   [(10, 1), (30, 1), (20, 0), (22, 1), (32, 1), (12, 0)]]

#guard (GraphPuzzles.EvenCycles.Algo.StepAll.allStep (fun _ => pure []) (theta 0)).cost = 21893

end GraphPuzzles.EvenCycles.AlgoStepAllAudit
