module

public import GraphPuzzles.PfaffianPermutation.TriMain
public import GraphPuzzles.PfaffianPermutation.SmallMain
public import GraphPuzzles.PfaffianPermutation.EasyMain
public import GraphPuzzles.PfaffianPermutation.ReductionMain

@[expose] public section

/-!
# Theorem 1.1 from the five computations

The paper *Graph Puzzles IV.8* is computer-assisted. Its computations are five closed Boolean
terms of the specification files `SearchSpec.lean` and `WinSpec*.lean`, which import nothing:

* `Search.checkA`, `Search.checkB` — the two searches of Section 4;
* `WinSpec.easy9a`, `WinSpec.easy13` — the windows of Lemma 5.2;
* `WinSpec.records` — the windows, records and rounds of Sections 6 and 9.

Compiled code evaluates each of them to `true`. The kernel is not asked to evaluate them: that
they are `true` is the hypothesis `Computations` of the theorems below, and it is their only
hypothesis beyond those of the paper. All arguments of the paper around the computations are
proved.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

universe u v

/-- The five computations of the paper give `true`. -/
structure Computations : Prop where
  /-- The search (a) of Section 4 ends only in arrangements equivalent to `H_5`, `H_{9a}`,
  `H_{9b}`, `H_{13}`. -/
  searchA : Search.checkA = true
  /-- The search (b) of Section 4 ends in no arrangement. -/
  searchB : Search.checkB = true
  /-- The window computation of Lemma 5.2 for `H_{9a}`. -/
  easy9a : WinSpec.easy9a = true
  /-- The window computation of Lemma 5.2 for `H_{13}`. -/
  easy13 : WinSpec.easy13 = true
  /-- The computation of Sections 6 and 9 for `H_{9b}`. -/
  records : WinSpec.records = true

/-- Theorem 1.1 for arrangements, from the five computations. -/
theorem arrangementOfComputations (h : Computations) : ArrangementStatement :=
  have hEasy := easy h.easy9a h.easy13
  arrangement triangle (small h.searchA h.searchB) hEasy (reduction h.records hEasy)

/-- Theorem 1.1 for the model, from the five computations. -/
theorem modelOfComputations (h : Computations) : ModelStatement :=
  have hEasy := easy h.easy9a h.easy13
  model triangle (small h.searchA h.searchB) hEasy (reduction h.records hEasy)

/-- **Theorem 1.1**, from the five computations. -/
theorem mainOfComputations (h : Computations) : MainStatement.{u, v} :=
  have hEasy := easy h.easy9a h.easy13
  main triangle (small h.searchA h.searchB) hEasy (reduction h.records hEasy)

end PfaffianPermutation
end GraphPuzzles
