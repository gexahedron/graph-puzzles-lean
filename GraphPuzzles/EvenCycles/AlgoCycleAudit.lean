module

public import GraphPuzzles.EvenCycles.AlgoCycleClaims
meta import GraphPuzzles.EvenCycles.AlgoCycleClaims

@[expose] public section

/-! Exact standard-axiom guards for Lemma 7.1 of GP III.4, §7. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1

/--
info: 'GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1_frame

/--
info: 'GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1_names' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoCycleClaims.lemma_7_1_names

/-! The programs run: `K₄`, `K₃,₃` and the Petersen graph (outer cycle `0…4`, spokes
`i (i+5)`, inner pentagram `5 7 9 6 8`), each as an edge list. The outputs are induced cycles
whose complements are connected (here even bridgeless). -/

#guard (GraphPuzzles.EvenCycles.Algo.tindCycEdgesT 4
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).val = [2, 3, 1]

#guard (GraphPuzzles.EvenCycles.Algo.tindCycEdgesT 6
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]).val = [4, 2, 5, 1]

#guard (GraphPuzzles.EvenCycles.Algo.tindCycEdgesT 10
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]).val = [8, 5, 7, 9, 6]

/-! `K₄` with vertex names `10, …, 13`, as records `(v, u₀, u₁, u₂)`. -/

#guard (GraphPuzzles.EvenCycles.Algo.tindCycNamesT
  [(10, 11, 12, 13), (11, 10, 12, 13), (12, 10, 11, 13), (13, 10, 11, 12)]).val = [12, 13, 11]
