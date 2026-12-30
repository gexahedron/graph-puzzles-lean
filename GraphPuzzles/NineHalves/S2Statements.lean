module

public import GraphPuzzles.NineHalves.S2Defs

@[expose] public section

/-! # Preliminary graph, cut and flow statements -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness RemovableCircuits

universe u v u' v'

/-! ### General graphs -/

/-- The inequalities (1), and the cut of the complement. -/
def PreSubmodStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (X Y : Finset V),
    cutCard G (X ∩ Y) + cutCard G (X ∪ Y) ≤ cutCard G X + cutCard G Y ∧
    cutCard G (X \ Y) + cutCard G (Y \ X) ≤ cutCard G X + cutCard G Y ∧
    cutCard G Xᶜ = cutCard G X ∧ (IsCyclicCut G Xᶜ ↔ IsCyclicCut G X)

/-- In a cubic graph the size of a vertex set, the size of its cut and the sum of a signing over
the set have the same parity, and the number of vertices is even. -/
def PreParityStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) →
    Even (Fintype.card V) ∧
    ∀ X : Finset V, (Even X.card ↔ Even (cutCard G X)) ∧
      ∀ s : V → ℤ, IsSigning s → (Even (∑ v ∈ X, s v) ↔ Even (cutCard G X))

/-- **v1 Lemma 2.1** (`pre:forest`). A set of `m` vertices of a cubic graph that induces a forest with
`r` components is left by `m + 2 r` edges. -/
def PreForestStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → ∀ X : Finset V, ¬ HasCycle G X →
    cutCard G X = X.card + 2 * (FrankPermutation.compsIn G X).card

/-- The facts on edge functions before (2), and (2): `J(X)` is the sum of the divergences over
`X`; `|J(X)| ≤ |δ(X)|` if `|J| ≤ 1`; and `2 s(X) = J(X) + z(X)`. -/
def PreExcessStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (J : E → ℤ) (X : Finset V),
    outSum G J X = ∑ v ∈ X, div G J v ∧
    ((∀ e, |J e| ≤ 1) → |outSum G J X| ≤ (cutCard G X : ℤ)) ∧
    ∀ s : V → ℤ, 2 * ∑ v ∈ X, s v = outSum G J X + ∑ v ∈ X, excess G s J v

/-- **v1 Lemma 2.4** (`pre:jaeger`), the flow. A cubic graph with an `(a, c)`-balanced signing has an
integer flow whose values have absolute value in `{a - c, …, a + c}`, and hence a circular
nowhere-zero `2 a / (a - c)`-flow. -/
def PreJaegerStatement1 : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (a c : ℤ), (∀ v, G.degree v = 3) → 0 < c → c < a →
    HasBalancedSigning G a c →
    (∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, a - c ≤ |φ e| ∧ |φ e| ≤ a + c) ∧
    HasCircularFlow G (2 * (a : ℝ) / ((a : ℝ) - (c : ℝ)))

/-! ### Frames: distances, directions, names of the rims, numberings -/

/-- Successors and forward distances. -/
def PreDistStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n) (c : Bool) (u v : Fin n),
    F.succ c (F.pred c u) = u ∧ F.pred c (F.succ c u) = u ∧
    F.dist c u v < n ∧ (F.dist c u v = 0 ↔ u = v) ∧
    (u ≠ v → F.dist c u v + F.dist c v u = n) ∧
    (F.succ c v ≠ u → F.dist c u (F.succ c v) = F.dist c u v + 1) ∧
    (F.dist c u v = 1 → F.succ c u = v) ∧ (2 ≤ n → F.dist c u (F.succ c u) = 1) ∧
    F.fwd c u 0 = u ∧ F.fwd c u 1 = F.succ c u ∧ F.fwd c u (F.dist c u v) = v ∧
    (∀ i, i < n → F.dist c u (F.fwd c u i) = i) ∧
    (∀ i, F.succ c (F.fwd c u i) = F.fwd c u (i + 1)) ∧
    (∀ w, F.dist c u w % n = (F.dist c u v + F.dist c v w) % n) ∧
    (3 ≤ n → F.succ c u ≠ u ∧ F.pred c u ≠ u ∧ F.succ c u ≠ F.pred c u)

/-- The graph of a frame is a cycle permutation graph, and it is the model graph of the relative
order of the rims. -/
def PreGraphStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n),
    (∀ v, F.graph.degree v = 3) ∧
    (3 ≤ n → F.graph.IsSimple ∧ Nonempty (Display F.graph)) ∧
    ∃ f : EndpointIso F.graph (permGraph ((F.pos false).symm.trans (F.pos true))),
      (∀ c u, f.vertexEquiv (c, u) = (c, F.pos c u)) ∧
      (∀ c u, f.edgeEquiv (.inl (c, u)) = .inl (c, F.pos c u)) ∧
      ∀ u, f.edgeEquiv (.inr u) = .inr (F.pos false u)

/-! ### Frames: cuts and boundaries -/

/-- **v1 Lemma 2.2** (`pre:basic`). -/
def PreBasicStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 →
    5 ≤ n ∧ GirthAtLeast F.graph 5 ∧ (∀ u v, ¬ (F.Adj false u v ∧ F.Adj true u v)) ∧
    (n = 5 → Nonempty (EndpointIso F.graph petersen)) ∧
    (Even n → Frank.IsColourable F.graph)

/-- The fact cited in the proof of v1 Lemma 2.5: a cyclic cut of a cycle permutation graph contains at
least two edges of each rim or consists of all `n` spokes. -/
def PreRimCutStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), 3 ≤ n → ∀ X, IsCyclicCut F.graph X →
    (∀ c, 2 ≤ F.rimCut c X) ∨ ((∀ c, F.rimCut c X = 0) ∧ F.spokeCut X = n)

/-- **v1 Lemma 2.5** (`pre:fivecut`). Here `t` is the split label, `c` is the rim that contains the
long path of the shore `X`, and `I = Frame.fullLabels X`. The hypotheses are symmetric in `X` and
its complement, so the lemma applies to both shores. -/
def PreFivecutStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → 7 ≤ n →
    ∀ X, IsCyclicCut F.graph X → cutCard F.graph X = 5 →
    (∀ e e', Crosses F.graph X e → Crosses F.graph X e' → e ≠ e' →
      ∀ i j, F.graph.endAt e i ≠ F.graph.endAt e' j) ∧
    ((∀ c, F.rimCut c X = 2) ∧ F.spokeCut X = 1) ∧
    (∀ c, F.IsInterval c (Frame.onRim c X) ∧ F.IsInterval c (Frame.onRim c Xᶜ)) ∧
    ∃ c t, Frame.IsLongPath X c t ∧ t ∉ Frame.fullLabels X ∧
      Frame.onRim c X = insert t (Frame.fullLabels X) ∧
      Frame.onRim (!c) X = Frame.fullLabels X ∧
      F.succ c t ∈ Frame.fullLabels X ∧ F.pred c t ∈ Frame.fullLabels X ∧
      2 ≤ (Frame.fullLabels X).card

/-- "The other shore has the same split label, and its long path lies on the other rim"; the full
labels of the two shores and the sizes of the shores. -/
def PreLongPathStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (X : Finset (Frame.Vertex n)) (c : Bool) (t : Fin n),
    Frame.IsLongPath X c t →
    Frame.IsLongPath Xᶜ (!c) t ∧
    Frame.fullLabels Xᶜ = (insert t (Frame.fullLabels X))ᶜ ∧ t ∉ Frame.fullLabels X ∧
    X.card = 2 * (Frame.fullLabels X).card + 1 ∧
    X = insert (c, t) (Frame.lift (Frame.fullLabels X))

/-- "No signing of a counterexample is `(9, 5)`-balanced." -/
def PreCounterStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), F.IsCounter → ∀ s, IsSigning s →
    ¬ IsBalanced F.graph 9 5 s

end NineHalves
end GraphPuzzles
