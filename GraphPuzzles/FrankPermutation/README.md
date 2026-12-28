# Frank number and bipartizing matchings of cycle permutation graphs (Graph Puzzles IV.9)

Lean formalization of *Graph Puzzles IV.9-preview: Frank number and bipartizing matchings of cycle
permutation graphs*: a cycle permutation graph other than the Petersen graph has Frank number two
and a matching of size `n - 1` whose removal leaves a bipartite graph with a perfect matching, and
for permutation snarks the two structures can be chosen together.

```
lake exe cache get
lake --wfail build GraphPuzzles.FrankPermutation.Audit GraphPuzzles.FrankPermutation.FrankSanity GraphPuzzles.FrankPermutation.MatchingSanity
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used; the finite
checks inside the proofs are done by `decide` and `decide +kernel`. **Every claim is
unconditional.** The assertions of the paper on running times are not formalized.

## The claims (`Claims.lean`, namespace `GraphPuzzles.FrankPermutation.Claims`)

A cycle permutation graph is a cubic `LoopMultigraph` `G` with `G.IsSimple` and a `Display`: two
disjoint induced circuits covering the vertices. It is a permutation snark if it is not
`IsColourable`. The Petersen graph is excluded by `¬ Nonempty (EndpointIso G petersen)`.

| Paper | Lean |
| --- | --- |
| Theorem 1.2 | `theorem_1_2` |
| Theorem 1.4, existence | `theorem_1_4` |
| Theorem 1.4, the Petersen graph | `theorem_1_4_petersen` |
| Corollary 1.5 | `corollary_1_5` |
| Theorem 1.7 | `theorem_1_7` |
| Corollary 1.8 | `corollary_1_8` |
| Theorems 1.2, 1.4 and 1.7 for the model `permGraph π` | `model_frank_pair`, `model_matching`, `model_signed_pair` |

## Files

* `../Frank/Defs.lean`: strong orientations, deletable edges, Frank covers and Frank pairs,
  weights across cuts, matchings, bipartitions and 2-bisections.
* `Statements.lean`, `ModelStatements.lean`: the theorems, for graphs with a display and for the
  model.
* `FrankStatements*.lean`, `MatchingStatements*.lean`: every lemma of the paper as a
  `def …Statement : Prop`, with its number in the paper.
* `<Part>*.lean`: the proofs, one prefix for each part of the argument; `<Part>Main.lean` proves
  the statements of that part from the statements it uses.
* `Main.lean`: all 85 statements without hypotheses, in the order of the paper.
* `Claims.lean`, `Audit.lean`: the results in the form of the paper, and the axiom guards.
* `FrankSanity.lean`, `MatchingSanity.lean`: checks that the definitions behave as intended on
  small examples.
