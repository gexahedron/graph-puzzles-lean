module

public import GraphPuzzles.BergeFulkersonPermutation.DisplayOdd

@[expose] public section

/-!
# Berge–Fulkerson covers of cycle permutation graphs: the results of the paper

*Graph Puzzles I.2-preview: Berge–Fulkerson covers of cycle permutation graphs*. The definitions
are in `Defs.lean`, the steps of the proof in `Statements.lean`, and the proof is assembled in
`Main.lean` and `DisplayOdd.lean`. The results are restated here, in the namespace
`GraphPuzzles.BergeFulkersonPermutation.Claims`, with the notions of a perfect matching and of a
cover written out.

* Theorem 1.1, the cover — `Claims.theorem_1`;
* Theorem 1.2, the spokes of two matchings when the rims are odd, for every display and either
  rim — `Claims.theorem_2`;
* the same for the model graph, along its first rim — `Claims.theorem_1_odd`;
* the model with rims of even length — `Claims.theorem_1_even`;
* the trial behind the odd case — `Claims.exists_trial`.

All of them are unconditional.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Claims

open LoopMultigraph RemovableCircuits

universe u v

/-- **Theorem 1.1.** Let `G` be a loopless cubic graph with a display `D`: two vertex-disjoint
induced circuits covering the vertices. Then `G` has six perfect matchings such that every edge
lies in exactly two of them. Repetitions are allowed. -/
theorem theorem_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      ∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2 :=
  display G D h3 hl

/-- **Theorem 1.2, the spoke form.** Let `G` be a loopless cubic graph with a display `D` whose rims
have odd length, and let `U` be either of the two rims. Then `G` has six perfect matchings such
that every edge lies in exactly two of them, and the first two, `P = M 0` and `Q = M 1`, satisfy
`SpokeFormOn G D U P Q`. This means one of the following, where the spokes are the edges outside
`D.rim`:

* there are distinct consecutive vertices `w 0, …, w ℓ` of `U`, with `ℓ ∈ {1, 3, 5, 7}`, such that
  the only spoke of `P` is the one at `w 0` and the only spoke of `Q` is the one at `w ℓ`;
* there are distinct consecutive vertices `w 0, w 1, w 2, w 3` of `U` such that the only spoke of
  `P` is the one at `w 0` and the spokes of `Q` are those at `w 1`, `w 2` and `w 3`.

`IsArc G U ℓ w` says that `w 0, …, w ℓ` are distinct and that an edge of `U` joins `w k` to
`w (k + 1)` for every `k < ℓ`; `EndOf G e v` says that `v` is an end of the edge `e`. Both rims have
the same length, so the hypothesis on `D.A` covers `D.B`. -/
theorem theorem_2 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1)
    (U : G.OrdinaryCircuit) (hU : U = D.A ∨ U = D.B) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ SpokeFormOn G D U (M 0) (M 1) :=
  displayOdd G D h3 hl hodd U hU

/-- **The model with rims of odd length.** Let `n ≥ 3` be odd and let `permGraph π` be the graph with
rims `u_0 … u_{n-1}` and `v_0 … v_{n-1}` and spokes `u_i v_{π i}`. It has six perfect matchings
such that every edge lies in exactly two of them, and the spokes of the first two are, named by
their ends on the first rim (`sh i k` is the position `k` steps after `i`), of one of the forms

* one spoke each, at `i` and at `i + ℓ` with `ℓ ∈ {1, 3, 5, 7}` and `ℓ < n`;
* `i` for one matching and `i + 1, i + 2, i + 3` for the other, with `n ≥ 5`;
* `i + 3` for one matching and `i, i + 1, i + 2` for the other, with `n ≥ 5`. -/
theorem theorem_1_odd (n : ℕ) (π : Equiv.Perm (Fin n)) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∃ M : Fin 6 → Finset ((Bool × Fin n) ⊕ Fin n),
      (∀ k v, (permGraph π).degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧
      ((∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧
          (∀ j, .inr j ∈ M 0 ↔ j = i) ∧ ∀ j, .inr j ∈ M 1 ↔ j = sh i ℓ) ∨
        (∃ i : Fin n, 5 ≤ n ∧ (∀ j, .inr j ∈ M 0 ↔ j = i) ∧
          ∀ j, .inr j ∈ M 1 ↔ j = sh i 1 ∨ j = sh i 2 ∨ j = sh i 3) ∨
        ∃ i : Fin n, 5 ≤ n ∧ (∀ j, .inr j ∈ M 0 ↔ j = sh i 3) ∧
          ∀ j, .inr j ∈ M 1 ↔ j = i ∨ j = sh i 1 ∨ j = sh i 2) := by
  obtain ⟨M, hM, h2, hS⟩ := modelOdd n π hodd hn
  have key : ∀ (k : Fin 6) (T : Finset (Fin n)), spokes (M k) = T →
      ∀ j, (.inr j : PEdge n) ∈ M k ↔ j ∈ T := by
    rintro k T rfl j
    simp [spokes]
  refine ⟨M, hM, h2, ?_⟩
  rcases hS with ⟨i, ℓ, hℓ, hlt, h0, h1⟩ | ⟨i, h5, h0, h1⟩ | ⟨i, h5, h0, h1⟩
  · exact .inl ⟨i, ℓ, hℓ, hlt, fun j ↦ by simpa using key 0 _ h0 j,
      fun j ↦ by simpa using key 1 _ h1 j⟩
  · exact .inr (.inl ⟨i, h5, fun j ↦ by simpa using key 0 _ h0 j,
      fun j ↦ by simpa using key 1 _ h1 j⟩)
  · exact .inr (.inr ⟨i, h5, fun j ↦ by simpa using key 0 _ h0 j,
      fun j ↦ by simpa using key 1 _ h1 j⟩)

/-- **Rims of even length.** For even `n ≥ 2` the graph `permGraph π` has six perfect matchings
such that every edge lies in exactly two of them. -/
theorem theorem_1_even (n : ℕ) (π : Equiv.Perm (Fin n)) (heven : n % 2 = 0) (hn : 2 ≤ n) :
    ∃ M : Fin 6 → Finset ((Bool × Fin n) ⊕ Fin n),
      (∀ k v, (permGraph π).degreeIn (M k) v = 1) ∧
      ∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2 :=
  modelEven n π heven hn

/-- **Some trial succeeds.** For odd `n ≥ 3` one of the two-label trials with
`ℓ ∈ {1, 3, 5, 7}`, or one of the four-label trials, gives multiplicities `m` on the edges of
`permGraph π` such that `m` is a sum of four perfect matchings and `2 - m` a sum of two. -/
theorem exists_trial (n : ℕ) (π : Equiv.Perm (Fin n)) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    (∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧
        Succeeds π (twoMult π i ℓ)) ∨
      ∃ (i s₁ s₂ : Fin n) (l₁ l₂ : ℕ), 5 ≤ n ∧ FourValid π i s₁ l₁ s₂ l₂ ∧
        Succeeds π (fourMult i s₁ l₁ s₂ l₂) := by
  by_contra hcon
  rw [not_or] at hcon
  exact noAllFail n π hodd hn
    ⟨fun i ℓ hℓ hlt hs ↦ hcon.1 ⟨i, ℓ, hℓ, hlt, hs⟩,
      fun i s₁ s₂ l₁ l₂ h5 hv hs ↦ hcon.2 ⟨i, s₁, s₂, l₁, l₂, h5, hv, hs⟩⟩

end Claims
end BergeFulkersonPermutation
end GraphPuzzles
