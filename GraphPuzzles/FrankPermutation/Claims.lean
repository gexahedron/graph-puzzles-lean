module

public import GraphPuzzles.FrankPermutation.Main

@[expose] public section

/-!
# Frank number and bipartizing matchings of cycle permutation graphs: the results of the paper

*Graph Puzzles IV.9-preview: Frank number and bipartizing matchings of cycle permutation graphs*.
The definitions are in `GraphPuzzles/Frank/Defs.lean` and `Statements.lean`, the steps of the proof
in the statement files of the two parts, and the proof is assembled in `Main.lean`. The results are
restated here, in the namespace `GraphPuzzles.FrankPermutation.Claims`.

A cycle permutation graph is a cubic graph `G` with `G.IsSimple` and a display `D`: two disjoint
induced circuits covering the vertices. It is a permutation snark if it is not `IsColourable`.

* Theorem 1.2, Frank number two — `Claims.theorem_1_2`;
* Theorem 1.4, the matching — `Claims.theorem_1_4`, and the exception —
  `Claims.theorem_1_4_petersen`;
* Corollary 1.5, oddness two — `Claims.corollary_1_5`;
* Theorem 1.7, the signed pair — `Claims.theorem_1_7`;
* Corollary 1.8 — `Claims.corollary_1_8`;
* the three theorems for the model `permGraph π` — `Claims.model_frank_pair`,
  `Claims.model_matching`, `Claims.model_signed_pair`.

All of them are unconditional. The assertions of the paper on running times are not formalized.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Claims

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.2.** A cycle permutation graph other than the Petersen graph has Frank number two:
two strong orientations such that every edge is deletable in at least one of them, and no single
strong orientation in which every edge is deletable. -/
theorem theorem_1_2 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) : FrankNumberEq G 2 :=
  frank G D h3 hs hP

/-- **Theorem 1.4, existence.** A cycle permutation graph on `2n` vertices other than the Petersen
graph has a matching `M` of size `n - 1` such that `G - M` is bipartite, with bipartition `c`, and
has a perfect matching `L`. -/
theorem theorem_1_4 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool), IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧
      IsBipartition G M c ∧ Disjoint M L ∧ G.IsPerfectMatching L :=
  matching G D h3 hs hP

/-- **Theorem 1.4, the exception.** The Petersen graph has no matching `M` of size four such that
`G - M` is bipartite. -/
theorem theorem_1_4_petersen (M : Finset (Fin 15)) (hM : IsMatching petersen M)
    (h4 : M.card = 4) : ¬ ∃ c : Fin 10 → Bool, IsBipartition petersen M c :=
  petersenMatching M hM h4

/-- **Corollary 1.5.** A permutation snark other than the Petersen graph has oddness two: some
2-factor has two odd circuits and every 2-factor has at least two. A matching `M` as in
Theorem 1.4 misses exactly two vertices, and for every perfect matching `L` of `G - M` the 2-factor
`G - L` has exactly two odd circuits, each containing exactly one vertex missed by `M`. -/
theorem corollary_1_5 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    (∃ L : Finset E, G.IsPerfectMatching L ∧ (oddComponents G Lᶜ).card = 2) ∧
    (∀ L : Finset E, G.IsPerfectMatching L → 2 ≤ (oddComponents G Lᶜ).card) ∧
    ∀ (M L : Finset E) (c : V → Bool), IsMatching G M → 2 * M.card + 2 = Fintype.card V →
      IsBipartition G M c → Disjoint M L → G.IsPerfectMatching L →
      (missed G M).card = 2 ∧ (oddComponents G Lᶜ).card = 2 ∧
        ∀ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card = 1 :=
  oddness G D h3 hs hc hP

/-- **Theorem 1.7.** A permutation snark other than the Petersen graph has a signed pair `F`, `U`
such that each of `F + 2U` and `2F - U` has weight at least two in each direction across every
cut. -/
theorem theorem_1_7 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U ∧
      CutCondition G (fun e ↦ F e + 2 * U e) ∧ CutCondition G (fun e ↦ 2 * F e - U e) :=
  joint G D h3 hs hc hP

/-- **Corollary 1.8.** For a signed pair as in Theorem 1.7 the orientations of `F + 2U` and of
`2F - U` form a Frank pair. In the second one every black vertex has outdegree one and every white
vertex has outdegree two, and the two colour classes form a 2-bisection. -/
theorem corollary_1_8 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (M L : Finset E) (c : V → Bool) (F U : E → ℤ) (hFU : IsSignedPair G M L c F U)
    (h₁ : CutCondition G (fun e ↦ F e + 2 * U e)) (h₂ : CutCondition G (fun e ↦ 2 * F e - U e)) :
    IsFrankPair G (orientationOf fun e ↦ F e + 2 * U e) (orientationOf fun e ↦ 2 * F e - U e) ∧
      (∀ v, outDegree G (orientationOf fun e ↦ 2 * F e - U e) v = if c v then 1 else 2) ∧
      IsTwoBisection G c :=
  jointCorollary G D h3 hs hc hP M L c F U hFU h₁ h₂

/-- **Theorem 1.2 for the model.** The graph `permGraph π` with rims `u_0 … u_{n-1}` and
`v_0 … v_{n-1}` and spokes `u_i v_{π i}`, `n ≥ 3`, has a Frank pair unless it is the Petersen
graph. -/
theorem model_frank_pair (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hP : ¬ Nonempty (EndpointIso (permGraph π) petersen)) :
    ∃ o₁ o₂ : Orientation ((Bool × Fin n) ⊕ Fin n), IsFrankPair (permGraph π) o₁ o₂ :=
  modelFrank n π hn hP

/-- **Theorem 1.4 for the model.** -/
theorem model_matching (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hP : ¬ Nonempty (EndpointIso (permGraph π) petersen)) :
    ∃ (M L : Finset ((Bool × Fin n) ⊕ Fin n)) (c : Bool × Fin n → Bool),
      IsMatching (permGraph π) M ∧ M.card + 1 = n ∧ IsBipartition (permGraph π) M c ∧
      Disjoint M L ∧ (permGraph π).IsPerfectMatching L :=
  modelMatching n π hn hP

/-- **Theorem 1.7 for the model.** -/
theorem model_signed_pair (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ¬ IsColourable (permGraph π)) (hP : ¬ Nonempty (EndpointIso (permGraph π) petersen)) :
    ∃ (M L : Finset ((Bool × Fin n) ⊕ Fin n)) (c : Bool × Fin n → Bool)
      (F U : (Bool × Fin n) ⊕ Fin n → ℤ), IsSignedPair (permGraph π) M L c F U ∧
      CutCondition (permGraph π) (fun e ↦ F e + 2 * U e) ∧
      CutCondition (permGraph π) (fun e ↦ 2 * F e - U e) :=
  modelJoint n π hn hc hP

end Claims
end FrankPermutation
end GraphPuzzles
