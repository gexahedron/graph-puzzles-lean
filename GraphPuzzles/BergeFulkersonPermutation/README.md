# Berge–Fulkerson covers of cycle permutation graphs (Graph Puzzles I.2)

The [version 2 proof](Unsigned/README.md) gives two single-spoke matchings
for either chosen odd rim. The [Python checks](../../papers/gp12/README.md)
reproduce the finite calculation and the examples.

## Version 1

The statements and comparison below refer to [Nikolay Ulyanov,
*Berge–Fulkerson covers of cycle permutation graphs*, Graph Puzzles I.2,
version 1](https://hexagonmath.org/2612.10000v1).

```
lake build GraphPuzzles.BergeFulkersonPermutation.Audit --wfail
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used; the finite
checks on words are done by `decide` and `decide +kernel`. Every claim is unconditional.

The top-level `GraphPuzzles.Claims` and `GraphPuzzles.Audit` import these results and their
axiom checks. The [Palomar comparison](../../Palomar/GP12/) covers Theorems 1.1 and 1.2.

## The claims (`Claims.lean`, namespace `GraphPuzzles.BergeFulkersonPermutation.Claims`)

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1` | a loopless cubic graph with a 2-factor of two induced circuits has six perfect matchings containing every edge exactly twice |
| Theorem 1.2, the spoke form | `theorem_2` | for a loopless cubic graph with a display whose rims have odd length, and for either rim `U`, the six matchings can be chosen so that the first two have spokes of one of the stated forms: one spoke each, at the ends of an arc of `U` of length 1, 3, 5 or 7, or the spoke at one end of four consecutive vertices of `U` against the spokes at the other three |
| the spoke form in the model | `theorem_1_odd` | the same for the model graph `permGraph π` with rims of odd length `n ≥ 3`, along its first rim |
| even rims | `theorem_1_even` | the model graph with rims of even length `n ≥ 2` has such six matchings |
| the trial behind the odd case | `exists_trial` | for odd `n ≥ 3` some two-label or four-label trial succeeds |

`theorem_1` and `theorem_2` are about an arbitrary graph with a display. They are deduced from the
model graphs `permGraph π`: every display of a loopless cubic graph is isomorphic to a model graph
(`RemovableCircuits.Bridge.bridgeStatement`). In `theorem_2` the forms are the definitions
`SpokeFormOn`, `IsArc` and `EndOf` of `DisplayOdd.lean`. `DisplayOdd.exists_iso` gives an
isomorphism that sends the chosen rim to the first rim of the model; for this it uses the
isomorphism from `permGraph π` to `permGraph π⁻¹` that exchanges the rims.

## Model

* Graphs are `LoopMultigraph V E` (`GraphPuzzles/Graph/Model.lean`): finite types of vertices and
  edges and the two ends of each edge, so parallel edges are allowed. A perfect matching is an
  edge set `M` with `G.degreeIn M v = 1` at every vertex. `HasBergeFulkersonCover G` says that
  six perfect matchings contain every edge exactly twice; repetitions are allowed.
* `Display G` (`GraphPuzzles/RemovableCircuits/Defs.lean`): two vertex-disjoint induced circuits
  covering the vertices. `permGraph π` is the model display with rims of length `n` and spokes
  given by a permutation `π` of `Fin n`: the spoke `inr i` joins the vertex `(false, i)` of the
  first rim to the vertex `(true, π i)` of the second.
* `twoMult`, `fourMult` are the multiplicities of the two-label and four-label trials.
  `Succeeds π m`: `m` is a sum of four perfect matchings and `2 - m` a sum of two. `AllFail π`: no
  trial succeeds.
* `MarkSystem` is the structure used in the parity lemma: the circuits of `H`, the pairing of
  the vertices of `H` by the paths of doubled edges, and the ends of the even paths.
* `Frame n` is a starting label with a direction of reading on the first rim and an orientation
  of the second rim. `F.x k` is the step from the label `k` to `k + 1`, `F.D j k` the even
  displacement, `F.p k` and `F.m k` the neighbours of `k` on the second rim. `Hyp F` is the
  hypothesis of Sections 4–10: `n` is odd, `n ≥ 3`, and no trial succeeds. `end_` in `Main.lean`
  shows that it never holds.

## The parts of the proof

`Defs.lean` has the definitions and `Statements.lean` every step of the proof as a
`def …Statement : Prop`. The part with prefix `X` proves its statements in `XMain.lean` (and the
helper files `X*.lean`), taking the earlier statements it uses as explicit hypotheses.
`Main.lean` applies the parts in order and proves every statement without hypotheses.
`DisplayOdd.lean` transports the spoke form from the model to an arbitrary display.
The lemma numbers in the table and in the docstrings are those of the paper.

| Paper | Part (file prefix) | Statements |
| --- | --- | --- |
| Section 2, trials and the cover; Lemma 2.1 | `Cover` | `TrialCoverStatement`, `ModelEvenStatement`, `NoAllFailStatement`, `ModelOddStatement`, `DisplayStatement` |
| Sections 2 and 3, from a colouring to a trial | `Ext` | `GenRealStatement` |
| the spoke form for an arbitrary display and either rim | `DisplayOdd.lean` | `DisplayOddStatement` (defined there) |
| Section 3, boundary expansion, (1) and (2) | `Transfer` | `TransferStatement` |
| Section 3, binary evaluation, (3) | `Binary` | `BinaryStatement` |
| Section 3, four groups, rainbow words, (4) | `Rain` | `Rain4Statement` |
| Section 3, four groups, binary words, (5) and (6) | `Bin` | `Bin4Statement` |
| Section 3, Lemma 3.1 | `Parity` | `TwoGroupStatement`, `FourGroupStatement`, `ParityStatement` |
| Section 4, displacements and neighbours, (7) and (8) | `Frame` | `FrameStatement` |
| Section 4, the circuit `H` and the doubled edges of a trial | `Trav` | `TravStatement`, `DAdjStatement` |
| Section 4, Lemma 3.1 for two-label trials | `Gen` | `GenZeroStatement`, `GenTwoStatement`, `GenFourStatement` |
| Section 4, Lemmas 4.1 (the adjacent test) and 4.7(i) (direct contacts) | `Adj` | `AdjStatement`, `DirectStatement` |
| Section 4, Lemmas 4.2 and 4.3 (second marks and words) | `Table` | `TableStatement` |
| Section 4, Lemmas 4.3(ii), 4.3(iii), 4.5 and 4.6 | `Rules` | `TestTwoStatement`, `ForcedStatement`, `RulesStatement`, `FirstStatement` |
| Section 5, four-label trials: Lemma 5.1 and the proof of Lemma 5.3(ii) | `Quad` | `FourCmpAStatement`, `FourCmpBStatement`, `FourChainStatement` |
| Section 5, Lemma 5.2 | `Three` | `ThreeStatement` |
| Section 5, Lemma 5.3 | `Ss` | `SsStatement` |
| Section 5, Lemmas 5.4 (`n ≥ 9`) and 5.5 | `Small` | `SmallStatement`, `FourContactStatement` |
| Section 6, Lemmas 6.1 and 6.2 | `FivePlus` | `FivePlusStatement`, `RunsStatement` |
| Section 6, Lemma 6.3 | `RunFive` | `RunFiveStatement` |
| Section 7, Lemma 7.1 | `Five` | `FiveStatement` |
| Section 8, Lemmas 8.1, 8.2 and 8.3 (first and third lines of (17); the second line, the first one reversed, is `outer_rev` in `NoFourBase.lean`) | `Flank` | `LowStatement`, `FlankStatement`, `OuterStatement` |
| Section 8, Lemma 8.4 | `NoLowFour` | `NoLowFourStatement` |
| Section 8, Lemma 8.5 | `NoFour` | `NoFourStatement` |
| Section 9, Lemmas 9.1, 9.2, 9.3 and 9.4 | `Double` | `ShortFirstStatement`, `DoubletsStatement`, `NoFiveStatement`, `SmallerDoubletStatement`, `PeakStatement` |
| Section 10, Lemma 10.1 | `NoLow` | `NoLowStatement` |
| Section 10, Lemma 10.2 and the final argument | `End` | `EndStatement` |

`Claims.lean` restates the results; `Audit.lean` guards the axioms.

## Where the formal proof is phrased differently

The route is the paper's. The following steps are arranged differently, with the same content.

* "The block may begin anywhere", "by reversal" and "change all signs" are the operations
  `Frame.shift`, `Frame.rev` and `Frame.flip`. Each lemma is stated for the block at the start of
  an arbitrary frame and for one choice of signs.
* Lemma 4.7(ii) is a consequence of the adjacent test and is not a separate statement. Where the
  paper uses it, the formal proof applies `AdjStatement` at the two labels concerned.
* In `Transfer` the coefficients of the boundary expansion are not computed. It is enough that,
  for every pairing of the terminals, the two sets of words have the same parity.
* In `Bin` the binary words are the solutions of sixteen affine equations in sixteen unknowns over
  `ZMod 2`, and the parity of their number is read off from the kernel.
* In `Quad` the orders of the second marks are checked by `decide +kernel`.
* In `Small` the lengths 5 and 7 are excluded by integer arithmetic on three steps instead of a
  sum of gaps on the second rim.
* In Lemma 6.1 (`FivePlus`), for a sum between `2n` and `3n` with all second marks exterior,
  Lemma 5.3 is applied before the word test, so the forced order of the second marks is not needed.
