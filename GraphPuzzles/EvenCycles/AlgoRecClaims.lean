module

public import GraphPuzzles.EvenCycles.AlgoRec9

@[expose] public section

/-!
# GP III.4, §7: Theorem 1.3 (`thm:algo`) from the case steps

The cost model is `Timed` from `AlgoCost`.
A cubic graph is `G : LoopMultigraph (Fin n) (Fin m)`, given to the programs as
`encode G` (the list of the end pairs of its edges) and `n`. The edge of `L(G)` at the vertex
`v` of `G` opposite to the slot `i` of `v` (slots in the order of `halfList`) has the code
`3v + i` (`lEdgeC`, decoded by `codeL`); the signing `σ` is given as the list `signList G σ`
of the signs in the order of the codes, the lengths `ℓ` of a subdivision as `lenList G ℓ`.

The algorithm is the recursion of §7 (`solveI`, `AlgoRec3`): on a valid instance (a frame
with a presentation, `AlgoRec2`) it dispatches to one of six case steps (suppression of a
vertex of degree `≤ 2`, 2-edge-cut, all edges marked, reducible unmarked edge, theta, cap) and
recurses on the smaller instances the step produces. The steps are abstract here: `Steps` is
the record of the six step programs and the 3-edge-connectivity test, and `StepsOK S C k`
their specification (each step, on an instance of its case, makes recursive calls only on
valid instances of smaller measure, is correct whenever the recursive answers are, and costs
at most `C (μ + nm + 1)^k` beyond the recursive calls). For **every** such `S`:

* `theorem_1_3_signing_of_steps` — **Theorem 1.3 (a)**: for a connected bridgeless loopless
  cubic `G` and `σ : E(L(G)) → F₂` with `∑ σ = 0`, the program `signingT S` outputs (decoded
  by `decodeL`) the circuits of a partition of `E(L(G))` into circuits of `σ`-parity `0`, in at
  most `(2C + 5) (20 (n + 1))^(k+3)` steps;
* `theorem_1_3_subdivision_of_steps` — **Theorem 1.3 (b)**: for lengths `ℓ ≥ 1` with
  `|E(H)| = ∑ ℓ` even, the program `subdivT S` outputs (decoded by `decodeH`) the circuits of a
  partition of `E(H)`, `H = subdivide (lineGraph G) ℓ`, into circuits of even length, in at
  most `(2C + 6) (20 (|E(H)| + 1))^(k+3)` steps;
* `recursion_of_steps` — the recursion itself: on every valid instance `solveI S` returns an
  even-cycle decomposition of its signed graph within the stated bound.

`AlgoFinal.steps` supplies the six programs and the connectivity test. Instantiating the
recursion with that record gives `AlgoFinal.theorem_1_3_signing` and
`AlgoFinal.theorem_1_3_subdivision` under the hypotheses of Theorem 1.3.
-/

namespace GraphPuzzles.EvenCycles.AlgoRecClaims

open GraphPuzzles GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo LoopMultigraph

open scoped BigOperators

variable {n m : ℕ}

/-- **The recursion of §7.** For case steps satisfying `StepsOK S C k`, on every valid instance
`I` the solver returns the step lists of an even-cycle decomposition of the signed graph of `I`,
in at most `((2C + 4) (nm + 5μ + 1)^(k+1) + 1) (μ + 1)² + |I| + 1` steps, where `μ` is the
number of vertices plus the number of vertices of degree `3` and `nm` bounds the names. -/
theorem recursion_of_steps {S : Steps} {C k : ℕ} (hS : StepsOK S C k) (I : Inst)
    (hI : ValidI I) :
    GoodI I (solveI S I).val ∧
      (solveI S I).cost ≤
        ((2 * C + 4) * (nmI I + 5 * μI I + 1) ^ (k + 1) + 1) * (μI I + 1) ^ 2 + I.length + 1 :=
  solveI_spec hS I hI

/-- **Theorem 1.3 (a)** (`thm:algo`), from the case steps. For a connected bridgeless
loopless cubic graph `G` and a signing `σ` of `E(L(G))` of total sum `0`, the program
`signingT S (encode G) n (signList G σ)` outputs the circuits (lists of edge codes, decoded
by `decodeL`) of a partition of `E(L(G))` into circuits of `σ`-parity `0`, in at most
`(2C + 5) (20 (n + 1))^(k+3)` steps. -/
theorem theorem_1_3_signing_of_steps {S : Steps} {C k : ℕ} (hS : StepsOK S C k)
    (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) :
    (∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (signingT S (encode G) n (signList G hcub σ)).val.map (decodeL G hcub) ∧
        ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0) ∧
      (signingT S (encode G) n (signList G hcub σ)).cost ≤
        (2 * C + 5) * (20 * (n + 1)) ^ (k + 3) :=
  signing_of_steps G hcub hloop hS hcon hbr σ hσ

/-- **Theorem 1.3 (b)** (`thm:algo`), from the case steps. For a connected bridgeless
loopless cubic graph `G` and lengths `ℓ ≥ 1` on `E(L(G))` with `∑ ℓ` even, the program
`subdivT S (encode G) n (lenList G ℓ)` outputs the circuits (lists of edge codes, decoded by
`decodeH`) of a partition of the edges of the subdivision `H = subdivide (lineGraph G) ℓ` into
circuits of even length, in at most `(2C + 6) (20 (|E(H)| + 1))^(k+3)` steps. -/
theorem theorem_1_3_subdivision_of_steps {S : Steps} {C k : ℕ} (hS : StepsOK S C k)
    (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (ℓ : LEdge G → ℕ) (hℓ : ∀ x, 1 ≤ ℓ x) (hev : Even (∑ x, ℓ x)) :
    (∃ D : (subdivide (lineGraph G) ℓ).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (subdivT S (encode G) n (lenList G hcub ℓ)).val.map (decodeH G hcub ℓ) ∧
        ∀ C ∈ D.circuits, Even C.edges.card) ∧
      (subdivT S (encode G) n (lenList G hcub ℓ)).cost ≤
        (2 * C + 6) * (20 * (∑ x, ℓ x + 1)) ^ (k + 3) :=
  subdivision_of_steps G hcub hloop hS hcon hbr ℓ hℓ hev

end GraphPuzzles.EvenCycles.AlgoRecClaims
