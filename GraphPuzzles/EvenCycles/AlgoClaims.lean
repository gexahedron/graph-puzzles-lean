module

public import GraphPuzzles.EvenCycles.AlgoCDC9

@[expose] public section

/-!
# GP III.4, §7. Computing a cycle double cover (Lemma 7.2)

Each algorithm is a computable Lean program in the writer monad `Timed` (`AlgoCost`).
For a computation `p`, `p.val` is its output and `p.cost` counts elementary steps. A list traversal
is charged its length and a bit-vector operation its bit length. A cubic graph is given as
`K : LoopMultigraph (Fin n) (Fin m)` and encoded as its edge list `encode K`.

* `lemma_7_2` — **Lemma 7.2** (`lem:algo-cdc`): a cycle double cover of a 3-edge-connected
  cubic graph is computed in deterministic polynomial time, by the route of the paper
  (Proposition 15 of Oum, via cdc_lean): three spanning trees with empty common
  intersection (Jaeger, Kilpatrick; packing in the doubled graph by Kaiser's exchange),
  the even sets `Fᵢ ⊇ E ∖ Tᵢ`, the compatible labelling, and the eight layers.
* `lemma_7_2_trees` — step (i) alone; `lemma_7_2_from_trees` — steps (ii)–(iv) alone.

For Lemma 7.1 see `AlgoCycleClaims.lemma_7_1`. The two parts of Theorem 1.3 are
`AlgoFinal.theorem_1_3_signing` and `AlgoFinal.theorem_1_3_subdivision`.
-/

namespace GraphPuzzles.EvenCycles.AlgoClaims

open GraphPuzzles.EvenCycles.Algo CDCLean CDCLean.FiniteGraph

variable {n m : ℕ}

/-- **Lemma 7.2.** For a loopless cubic graph `K` on `n ≥ 1` vertices that is 3-edge-connected
(every proper nonempty vertex set has at least three edges in its cut), the program
`cdcT (encode K) n` outputs the circuits (as edge bit vectors) of an ordinary cycle double
cover of `K`, in at most `19000 (n + 2m + 8)¹³` steps. -/
theorem lemma_7_2 (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (hn : 0 < n) (h3 : (toFG K hloop).IsThreeEdgeConnected) :
    (∃ D : K.OrdinaryCycleDoubleCover,
        D.circuits.map (·.edges) = (cdcT (encode K) n).val.map (edgeSetOf m)) ∧
      (cdcT (encode K) n).cost ≤ 19000 * (n + 2 * m + 8) ^ 13 :=
  ⟨cdcT_spec K hloop hcub hn h3, cost_cdcT_le K hloop hcub hn⟩

/-- **Lemma 7.2, step (i).** Three spanning trees of `K` with empty common intersection, as
bit vectors, in at most `14740 (n + 2m + 8)¹³` steps. -/
theorem lemma_7_2_trees (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hn : 0 < n)
    (h3 : (toFG K hloop).IsThreeEdgeConnected) :
    (∃ T : Fin 3 → Finset (Fin m), (∀ i, (toFG K hloop).IsSpanningTree (T i)) ∧
      (∀ e, ∃ i, e ∉ T i) ∧ ∀ i : Fin 3, (treesT (encode K) n).val.getD i 0 = treeMask (T i)) ∧
      (treesT (encode K) n).cost ≤ 14740 * (n + 2 * m + 8) ^ 13 := by
  refine ⟨?_, cost_treesT_le K hloop hn⟩
  rw [val_treesT]
  exact treesV_spec K hloop hn h3

/-- **Lemma 7.2, steps (ii)–(iv).** From three spanning trees with empty common intersection,
the circuits of an ordinary cycle double cover, in at most `4000 (n + m + 8)⁴` steps. -/
theorem lemma_7_2_from_trees (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) (hn : 0 < n)
    (T : Fin 3 → Finset (Fin m)) (hT : ∀ i, (toFG K hloop).IsSpanningTree (T i))
    (hcov : ∀ e, ∃ i, e ∉ T i) :
    (∃ D : K.OrdinaryCycleDoubleCover, D.circuits.map (·.edges) =
        (cdcFromTreesT (encode K) n (treeMask (T 0)) (treeMask (T 1)) (treeMask (T 2))).val.map
          (edgeSetOf m)) ∧
      (cdcFromTreesT (encode K) n (treeMask (T 0)) (treeMask (T 1)) (treeMask (T 2))).cost ≤
        4000 * (n + m + 8) ^ 4 :=
  ⟨cdcFromTrees_spec K hloop hcub hn T hT hcov,
    cost_cdcFromTreesT_le K hn (pos_m_of_cubic K hcub hn) _ _ _ (treeMask_lt _) (treeMask_lt _)
      (treeMask_lt _)⟩

end GraphPuzzles.EvenCycles.AlgoClaims
