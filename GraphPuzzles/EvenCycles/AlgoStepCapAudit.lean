module

public import GraphPuzzles.EvenCycles.AlgoStepCapClaims
meta import GraphPuzzles.EvenCycles.AlgoStepCapClaims

@[expose] public section

/-! Exact standard-axiom guards for the claims of `AlgoStepCapClaims` (GP III.4, Theorem 1.3,
the case step `cap`, §6), and runs of the program on `K_4` with `Z` a triangle. -/

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepCap.capStep_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepCap.capStep_ok

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepCap.plan_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepCap.plan_ok

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepCap.findPair_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepCap.findPair_spec

/--
info: 'GraphPuzzles.EvenCycles.Algo.StepCap.walk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.Algo.StepCap.walk_eq

namespace GraphPuzzles.EvenCycles.AlgoStepCapAudit

open GraphPuzzles GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo
  GraphPuzzles.EvenCycles.Algo.StepCap

/-- An unmarked cubic instance from adjacency lists; the edge `uv` is named
`100 + min u v · n + max u v`. -/
def mkInst (n : ℕ) (adj : List (List ℕ)) (ts : List (F₂ × F₂ × F₂)) : Inst :=
  (List.range n).map fun v =>
    let nb := adj.getD v []
    let mk : ℕ → DR := fun i =>
      let u := nb.getD i 0
      let j := (adj.getD u []).idxOf v
      ⟨u, ⟨j % 3, Nat.mod_lt _ (by decide)⟩, false, 100 + min u v * n + max u v, 0, 0, 0⟩
    let t := ts.getD v (1, 0, 0)
    ⟨v, mk 0, mk 1, mk 2, t.1, t.2.1, t.2.2⟩

/-- `K_4`. -/
def K4adj : List (List ℕ) := [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]

/-- The cycle program used in the runs: the triangle `0 1 2`. -/
def cycK4 (_ : Inst) : Timed (List ℕ) := ⟨[0, 1, 2], 0⟩

/-- A recursive answer (not used in Case 1). -/
def noRec (_ : Inst) : Timed Out := ⟨[], 0⟩

/-- `K_4` with the signs `τ = (0, 0, 1)` at the vertex `0`: Case 1 (`|A| = 2`, `|V(O)| = 1`). -/
def K4a : Inst := mkInst 4 K4adj [(0, 0, 1), (1, 0, 0), (1, 0, 0), (1, 0, 0)]

/-- `K_4` with the default signs: Case 3 (`|A| = 3`, `S = O + w`). -/
def K4b : Inst := mkInst 4 K4adj []

-- Case 1: no recursive call; three even cycles covering the 12 edges of `H`.
#guard (plan K4a [0, 1, 2]).sub.isNone
#guard (capStep cycK4 noRec K4a).val.length == 3
#guard ((capStep cycK4 noRec K4a).val.map List.length).sum == 12
#guard (capStep cycK4 noRec K4a).val.all fun c => par c == 0

-- Case 3: one recursive call, on the two vertices `w = 0` and `3`.
#guard ((plan K4b [0, 1, 2]).sub.map List.length) == some 2
#guard ((plan K4b [0, 1, 2]).sub.map fun y => y.map VR.v) == some [0, 3]

end GraphPuzzles.EvenCycles.AlgoStepCapAudit
