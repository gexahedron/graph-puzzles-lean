module

public import GraphPuzzles.NineHalves.S3Defs

@[expose] public section

/-! # Alternating matchings and their obstructions -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

universe u v

/-! ### Alternating pairs in cubic graphs -/

/-- **v1 Lemma 3.2** (`sg:arith`). -/
def SgArithStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → NoCyclicCutBelow G 5 →
    ∀ (s : V → ℤ) (U : Finset V), IsSigning s →
    2 * |∑ v ∈ U, s v| ≤ (cutCard G U : ℤ) + 1 → Violates G 9 5 s U →
    cutCard G U = 5 ∧ |∑ v ∈ U, s v| = 3

/-- **v1 Lemma 3.3** (`sg:ineq`). -/
def SgIneqStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) →
    ∀ (M : Finset E) (s : V → ℤ), IsAlternating G M s →
    (∀ U : Finset V, |2 * ∑ v ∈ U, s v + exposedSum G M s U| ≤
      (cutCard G U : ℤ) - (crossCard G M U : ℤ)) ∧
    ((∃ p q, Frank.missed G M = {p, q} ∧ s p = 1 ∧ s q = -1) ∧ ∑ v, s v = 0) ∧
    (∀ U : Finset V, 2 * |∑ v ∈ U, s v| ≤ (cutCard G U : ℤ) + 1) ∧
    (NoCyclicCutBelow G 5 → ∀ U : Finset V, Violates G 9 5 s U →
      cutCard G U = 5 ∧ |∑ v ∈ U, s v| = 3)

/-- **v1 Lemma 3.4** (`sg:violating`). -/
def SgViolatingStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → NoCyclicCutBelow G 5 →
    ∀ (M : Finset E) (s : V → ℤ), IsAlternating G M s →
    ∀ U : Finset V, 0 < ∑ v ∈ U, s v → Violates G 9 5 s U →
    (cutCard G U = 5 ∧ ∑ v ∈ U, s v = 3) ∧
    (∀ v ∈ Frank.missed G M, (s v = -1 → v ∈ U) ∧ (s v = 1 → v ∉ U)) ∧
    (∀ e, Crosses G U e → e ∉ M ∧
      ∀ i, (G.endAt e i ∈ U → s (G.endAt e i) = 1) ∧ (G.endAt e i ∉ U → s (G.endAt e i) = -1)) ∧
    (∀ v ∈ Frank.missed G M, ∀ e, Crosses G U e → ∀ i, G.endAt e i ≠ v) ∧
    IsCyclicCut G U

/-- If a signing with sum zero violates `(a, c)` on some set, then it does so on a set with positive
sum, since the complement of a violating set is violating. -/
def SgComplementStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (s : V → ℤ) (a c : ℤ), 0 ≤ c → ∑ v, s v = 0 →
    (∀ U : Finset V, ∑ v ∈ Uᶜ, s v = -∑ v ∈ U, s v ∧
      (Violates G a c s Uᶜ ↔ Violates G a c s U)) ∧
    (¬ IsBalanced G a c s → ∃ U : Finset V, 0 < ∑ v ∈ U, s v ∧ Violates G a c s U)

/-! ### Label paths -/

/-- A label path read backwards is a label path with the same matching, and its lifted path is
the reversed lifted path. -/
def SgPathReverseStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), 3 ≤ n → ∀ (c : Bool) (l : List (Fin n)),
    F.IsLabelPath c l → ∃ c', F.IsLabelPath c' l.reverse ∧
      F.pathMatching c' l.reverse = F.pathMatching c l ∧
      Frame.liftedPath c' l.reverse = (Frame.liftedPath c l).reverse

/-- **v1 Lemma 3.6** (`sg:path`). The list `P` is the lifted path, in the direction in which it begins
with the negative exposed vertex. The cut vertex pair is `(d, a)`, `(!d, a)`: the edge of `P` in
`δ(U)` is the spoke of the internal label `a`. -/
def SgPathStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → 7 ≤ n →
    ∀ (c : Bool) (l : List (Fin n)) (s : Frame.Vertex n → ℤ), F.IsLabelPath c l →
    IsAlternating F.graph (F.pathMatching c l) s →
    ∀ P : List (Frame.Vertex n),
    (P = Frame.liftedPath c l ∨ P = (Frame.liftedPath c l).reverse) →
    (∀ v, P.head? = some v → s v = -1) →
    ∀ U : Finset (Frame.Vertex n), 0 < ∑ v ∈ U, s v → Violates F.graph 9 5 s U →
    ∃ (d : Bool) (a : Fin n) (p q : List (Frame.Vertex n)),
      P = p ++ (d, a) :: (!d, a) :: q ∧ a ∈ l.tail.dropLast ∧
      (∀ u, Frame.IsSplit U u ↔ u = a) ∧ s (d, a) = 1 ∧
      (∀ v ∈ p, v ∈ U) ∧ (d, a) ∈ U ∧ (!d, a) ∉ U ∧ ∀ v ∈ q, v ∉ U

/-! ### The two-root test -/

/-- The form in which `sg:union` is applied: a label in a union of circuits of `Q` can be given the
value `-1`. -/
def SgUnionSignStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → Odd n → ∀ x y : Fin n,
    ∀ S : Finset (Fin n), F.RootClosed x y S → x ∉ S → y ∉ S → ∀ u ∈ S,
    ∃ σ, F.IsRootSign x y σ ∧ σ u = -1

/-- **v1 Lemma 3.8** (`sg:tworoot`), the two-root test. -/
def SgTworootStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → Odd n → 7 ≤ n →
    ∀ (x y : Fin n) (σ : Fin n → ℤ), F.IsRootSign x y σ →
    (∃ x', F.Adj false x x' ∧ σ x' = -1) → (∃ y', F.Adj true y y' ∧ σ y' = -1) →
    IsSigning (Frame.rootSigning σ) ∧ IsBalanced F.graph 9 5 (Frame.rootSigning σ)

end NineHalves
end GraphPuzzles
