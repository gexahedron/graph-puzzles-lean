module

public import GraphPuzzles.EvenCycles.AlgoCycleT5

@[expose] public section

/-!
# GP III.4, §7: Lemma 7.1 (`lem:algo-cycle`), formalized

Each algorithm is a computable program in the writer monad `Timed` from `AlgoCost`.
For a computation `p`, `p.val` is its output and `p.cost` counts elementary steps. A list traversal
is charged its length and a bit-vector operation its bit length. Every loop runs on explicit fuel.

The program follows the proof of Lemma 7.1 in the paper: a depth-first search for a first
cycle `C` in `G - B` with `B = {0}`; the loop of `C₀'`-replacements (a chord, or a component
of `G - V(C)` other than the one meeting `B`); the bridges and sides of `O = G - V(C)`
(an edge `ab` of `G[O]` is a bridge iff `b` is not reached from `a` in `G[O] - ab`), the
leaves of the bridge-block tree (minimal sides), the test whether all bridges lie on one path
(no three pairwise disjoint sides); the replacement `C'` through a single-vertex leaf `{x}`,
`x ∉ B`, with the shorter arc (`|V(C')| ≤ |V(C)|/2 + 2`); and the enlargement
`B' = V ∖ Π(ℓ*)` for a leaf `ℓ*` whose pendant path avoids `B`, with a new cycle found by
depth-first search inside `ℓ*`. Fuel `n + 1` per loop realizes the measure
`(|V(B)|, |V(R)|, -|V(C)|)` of the paper.

* `lemma_7_1` — the lemma for a multigraph `K` given by its edge list `encode K` (as Lemma
  7.2): its output is an induced cycle `C` with `K - V(C)` nonempty and connected and without
  three pairwise disjoint sides (all bridges of `K - V(C)` on one path), in at most
  `866 (n + m + 1)⁶` steps.
* `lemma_7_1_frame` — the core program on adjacency bit vectors of a frame on `{0, …, n-1}`.
* `lemma_7_1_names` — frames over `ℕ` with arbitrary vertex names, the form used by the
  recursion of Theorem 1.3.

The conclusion is exactly that of `Claims.lemma_5_1` (`Frame.Concl51`), the predicate
consumed by the proof of Theorem 1.1 (`Frame.lemma_5_1`, §6). The bound is polynomial of
degree `6`, not the `O(n³)` of the paper: lists are charged as linked lists and the
reachability closures are recomputed naively.
-/

namespace GraphPuzzles.EvenCycles.AlgoCycleClaims

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo GraphPuzzles.LoopMultigraph

variable {n m : ℕ}

/-- **Lemma 7.1.** Let `K` be a loopless cubic graph on `n ≥ 2` vertices without parallel
edges that is `3`-edge-connected (every proper nonempty vertex set has at least three edges in
its cut, as in Lemma 7.2). Then the program `tindCycEdgesT n (encode K)` outputs the vertices
of an induced cycle `C` of `K` (`Z`, decoded by `decodeCyc`) such that `K - V(C)` is
nonempty and connected and has no three pairwise disjoint sides of bridges (equivalently,
all bridges of `K - V(C)` lie on one path), in at most `866 (n + m + 1)⁶` steps. -/
theorem lemma_7_1 (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hp : NoParallel K)
    (h3 : (toFG K hloop).IsThreeEdgeConnected) (hn : 2 ≤ n) :
    (decodeCyc n (tindCycEdgesT n (encode K)).val ⊆ (frameOf K hcub hloop).vs ∧
      (frameOf K hcub hloop).ICyc (decodeCyc n (tindCycEdgesT n (encode K)).val) ∧
      ((frameOf K hcub hloop).vs \ decodeCyc n (tindCycEdgesT n (encode K)).val).Nonempty ∧
      (frameOf K hcub hloop).RConn
        ((frameOf K hcub hloop).vs \ decodeCyc n (tindCycEdgesT n (encode K)).val) ∧
      ∀ X₁ X₂ X₃,
        (frameOf K hcub hloop).IsSide
          ((frameOf K hcub hloop).vs \ decodeCyc n (tindCycEdgesT n (encode K)).val) X₁ →
        (frameOf K hcub hloop).IsSide
          ((frameOf K hcub hloop).vs \ decodeCyc n (tindCycEdgesT n (encode K)).val) X₂ →
        (frameOf K hcub hloop).IsSide
          ((frameOf K hcub hloop).vs \ decodeCyc n (tindCycEdgesT n (encode K)).val) X₃ →
        Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False) ∧
      (tindCycEdgesT n (encode K)).cost ≤ 866 * (n + m + 1) ^ 6 :=
  indCycEdgesT_spec K hcub hloop hp h3 hn

/-- **Lemma 7.1, core form.** For a simple `3`-edge-connected cubic frame `F` on
`{0, …, n-1}`, `n ≥ 2`, given by the bit vectors of the neighbourhoods (`AdjEnc F n adj`),
`tindCycT n adj` outputs a list of distinct vertices whose set `Z` satisfies the conclusion
of Lemma 5.1, in at most `860 (n + 1)⁶` steps. -/
theorem lemma_7_1_frame {F : Frame ℕ} {adj : List ℕ} (he : AdjEnc F n adj) (hs : F.Simple)
    (h3 : F.ThreeEC) (hn : 2 ≤ n) :
    F.Concl51 (tindCycT n adj).val.toFinset ∧ (tindCycT n adj).val.Nodup ∧
      (tindCycT n adj).cost ≤ 860 * (n + 1) ^ 6 :=
  let h := indCycT_spec he hs h3 hn
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Lemma 7.1, named vertices** (the form used by the recursion of Theorem 1.3). If `vl`
lists the vertices of a simple `3`-edge-connected cubic frame `F` on `ℕ` with at least two
vertices, each with the names of its three neighbours (`NamesEnc F vl`), then
`tindCycNamesT vl` outputs the names of the vertices of a cycle as in Lemma 5.1, without
repetitions, in at most `900 (|V(G)| + 1)⁶` steps. -/
theorem lemma_7_1_names {F : Frame ℕ} {vl : List (ℕ × ℕ × ℕ × ℕ)} (he : NamesEnc F vl)
    (hcub : F.Cubic) (hs : F.Simple) (h3 : F.ThreeEC) (hn : 2 ≤ F.vs.card) :
    F.Concl51 (tindCycNamesT vl).val.toFinset ∧ (tindCycNamesT vl).val.Nodup ∧
      (tindCycNamesT vl).cost ≤ 900 * (vl.length + 1) ^ 6 :=
  indCycNamesT_spec he hcub hs h3 hn

/-- The predicate `Frame.Concl51` is the conclusion of Lemma 5.1 (`Claims.lemma_5_1`). -/
theorem concl51_iff {V : Type*} [DecidableEq V] (F : Frame V) (Z : Finset V) :
    F.Concl51 Z ↔ Z ⊆ F.vs ∧ F.ICyc Z ∧ (F.vs \ Z).Nonempty ∧ F.RConn (F.vs \ Z) ∧
      ∀ X₁ X₂ X₃, F.IsSide (F.vs \ Z) X₁ → F.IsSide (F.vs \ Z) X₂ → F.IsSide (F.vs \ Z) X₃ →
        Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False :=
  Iff.rfl

end GraphPuzzles.EvenCycles.AlgoCycleClaims
