# Two single-spoke matchings on a prescribed rim

Lean proof for Nikolay Ulyanov, *Berge–Fulkerson covers of cycle permutation graphs*, Graph Puzzles I.2, version 2 ([Hexagon record and version history](https://hexagonmath.org/2612.10000#history)).

The proof is unconditional. Fix a display with odd rims and choose either rim.
There is a Berge–Fulkerson cover in which each of the first two matchings
contains exactly one spoke. Their distinct spokes meet the chosen rim at the
ends of an arc of length 1, 3, 5 or 7, strictly less than the rim length.
The cover can depend on the chosen rim.

## Build and audit

From the repository root with its pinned toolchain, run

```sh
LEAN_NUM_THREADS=1 lake --wfail build GraphPuzzles.BergeFulkersonPermutation.Unsigned.Audit
```

[Audit.lean](Audit.lean) checks the axioms of the six results below.
Each uses only `propext`, `Classical.choice` and `Quot.sound`.
The finite proofs use Lean reduction, including `decide +kernel`.
No external computation is assumed. The case data are in the Lean sources.

## Statements

The namespace is `GraphPuzzles.BergeFulkersonPermutation.Unsigned`.
Statement numbers refer to version 2.

| Statement | Declaration |
| --- | --- |
| Theorem 1.2, the general cover theorem including even rims | [`Claims.theorem_1`](Claims.lean) |
| Theorem 1.3, two single-spoke entries for either prescribed odd rim | [`Claims.theorem_2`](Claims.lean) |
| The odd case in the model with the two singleton sets explicit | [`Claims.theorem_1_odd`](Claims.lean) |
| A successful two-label trial | [`Claims.exists_two_trial`](Claims.lean) |
| Selection of the trial for every odd order at least three | [`selection`](Main.lean) |
| Every width-11 window of a putative counterexample belongs to the retained list | [`windows`](Main.lean) |

## Proof

* [Display.lean](Display.lean) transports the two singleton conditions and their arc to the chosen rim. The model construction reuses the two-label part of Lemma 2.1 and the parity test of Lemma 3.1.
* [Path.lean](Path.lean), [TerminalOrder.lean](TerminalOrder.lean) and [Success.lean](Success.lean) read the doubled paths and the marked cyclic word. [Sound.lean](Sound.lean) proves that a comparison tree excludes its record. Distinctness for a split comes from paths in one trial.
* [Layers.lean](Layers.lean) proves the induction on overlapping windows and the common orientation. [FiniteSound.lean](FiniteSound.lean) proves the checking rules for the finite computation. [Finite.lean](Finite.lean) assembles the layers. The generated data and proofs are in `FiniteLists`, `FiniteData`, `Finite3` through `Finite11` and `Witness3` through `Witness11`.
* [Finish.lean](Finish.lean) uses two adjacent four-label projections of the width-11 records and makes the last comparisons. [CyclicSum.lean](CyclicSum.lean) sums the resulting distance inequalities and obtains the contradiction to oddness.

The [Python programs](../../../papers/gp12/README.md) reproduce the table and examples. Lean checks the necessary inclusions and exclusions using explicit data and comparison trees. For the common orientation it suffices to compare the first two overlapping four-label records of each width-11 window. The paper also reports the counts for all eight projections.

The [proof of version 1](../README.md) remains separate. Four-letter words can still arise from a two-label trial in version 2.
