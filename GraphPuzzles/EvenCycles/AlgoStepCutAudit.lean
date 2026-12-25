module

public import GraphPuzzles.EvenCycles.AlgoStepCutClaims
public import GraphPuzzles.EvenCycles.AlgoRec4
meta import GraphPuzzles.EvenCycles.AlgoStepCutClaims
meta import GraphPuzzles.EvenCycles.AlgoRec4

@[expose] public section

/-! Exact standard-axiom guards for the claims of `AlgoStepCutClaims` (GP III.4, Theorem 1.3,
the `3`-edge-connectivity test and the case step `cut`, Lemma 3.1), and runs of the programs. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepCutClaims.not3EC_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepCutClaims.not3EC_ok

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepCutClaims.stepOK_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepCutClaims.stepOK_cut

namespace GraphPuzzles.EvenCycles.AlgoStepCutAudit

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.StepCut

/-- The theta graph, `K₄`, and two copies of `K₄` minus an edge joined by two edges
(`0–4`, `1–5`), all signs `0`. -/
def theta : Inst := (initT [(0, 1), (0, 1), (0, 1)] 2 [0, 1, 0, 0, 0, 0]).val
def k4 : Inst := (initT [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 4 (List.replicate 12 0)).val
def twoK4 : Inst :=
  (initT [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7), (0, 4),
    (1, 5)] 8 (List.replicate 24 0)).val

/-! The test: the theta graph and `K₄` are `3`-edge-connected, the joined copies are not. -/

#guard (not3ECT theta).val = false
#guard (not3ECT k4).val = false
#guard (not3ECT twoK4).val = true

/-! The parts: `{0, 1, 2, 3}` with ends `(0, 2)` (the dart of `0` towards `4`) and `(1, 2)`,
and `{4, …, 7}` with ends `(5, 2)` and `(4, 2)`; both `σ(H_k) = 0`, no marks: Case 1, the
sub-instances are the two open parts on the vertex sets `{0, …, 3}` and `{4, …, 7}`. -/

#guard ((cutPartsT twoK4).val.map fun p => (p.2.1, p.2.2)) = [((0, 2), (1, 2)), ((5, 2), (4, 2))]
#guard ((cutParts twoK4).map fun p => (vsI twoK4).filter fun v => p.1.testBit v) =
  [{0, 1, 2, 3}, {4, 5, 6, 7}]
#guard (cutParts twoK4).map (sgnPart twoK4) = [0, 0]
#guard isCase1 twoK4 (cutParts twoK4) = true
#guard (subsOf twoK4 (cutParts twoK4)).map (fun J => J.map VR.v) = [[0, 1, 2, 3], [4, 5, 6, 7]]

end GraphPuzzles.EvenCycles.AlgoStepCutAudit
