module

public import GraphPuzzles.EvenCycles.AlgoStepRedClaims
public import GraphPuzzles.EvenCycles.AlgoRec4
meta import GraphPuzzles.EvenCycles.AlgoStepRedClaims
meta import GraphPuzzles.EvenCycles.AlgoRec4

@[expose] public section

/-! Exact standard-axiom guards for the claim of `AlgoStepRedClaims` (GP III.4, Theorem 1.3,
the case step `red`, Lemma 4.2), and runs of the programs. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepRedClaims.stepOK_red' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepRedClaims.stepOK_red

/-! The identification of `p = 0` and `w = 1` with `y₂ = 2`, `y₃ = 3`, `z_u = 0`: the cycle
`2 0 3 1` loses `0`, the cycle `3 2 4` gets the path `3 0 2` in place of the edge `32`, and `1`
is renamed `0`. Without a common cycle of `0` and `1` only the renaming happens. -/

#guard GraphPuzzles.EvenCycles.Algo.StepRed.identOut (0 : ℕ) 1 2 3 0 0 0 none
    [[(2, 0), (0, 0), (3, 0), (1, 0)], [(3, 0), (2, 0), (4, 0)]] =
  [[(2, 0), (3, 0), (0, 0)], [(3, 0), (0, 0), (2, 0), (4, 0)]]

#guard GraphPuzzles.EvenCycles.Algo.StepRed.identOut (0 : ℕ) 1 2 3 0 0 0 none
    [[(2, 0), (0, 0), (3, 0)], [(1, 0), (5, 0)]] = [[(2, 0), (0, 0), (3, 0)], [(0, 0), (5, 0)]]

/-! The step on the theta graph with one odd triangle: the dart `(1, 0)` is chosen
(`z_1 = 0`), its mate `(0, 0)` gets the fresh name `3`, and `3` is renamed back to the name `0`
of `(1, 0)` in the returned cycles. -/

#guard (GraphPuzzles.EvenCycles.Algo.StepRed.findRed
  (GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 1), (0, 1)] 2 [0, 1, 0, 0, 0, 0]).val).map
    (fun p => (p.1.v, p.2)) = some (1, 0)

#guard (GraphPuzzles.EvenCycles.Algo.StepRed.redStep (fun _ => pure [[(5, 0), (3, 1)]])
  (GraphPuzzles.EvenCycles.Algo.initT [(0, 1), (0, 1), (0, 1)] 2 [0, 1, 0, 0, 0, 0]).val).val =
    [[(5, 0), (0, 1)]]
