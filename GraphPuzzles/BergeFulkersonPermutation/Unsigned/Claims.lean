module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Main

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-!
# Graph Puzzles I.2, Berge–Fulkerson covers of cycle permutation graphs

The two single-spoke entries of the cover are selected after the display
and the rim. The model statement names the two labels explicitly.
-/

namespace Claims

open LoopMultigraph RemovableCircuits

universe u v

/-- An induced two-circuit display in a loopless cubic graph gives a cover. -/
theorem theorem_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      ∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2 :=
  allDisplays G D h3 hl

/-- For either specified odd rim, the two single spokes lie at the ends
of an arc of length 1, 3, 5 or 7 on that rim. -/
theorem theorem_2 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1)
    (U : G.OrdinaryCircuit) (hU : U = D.A ∨ U = D.B) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ TwoSpokesOn G D U (M 0) (M 1) :=
  oddDisplay G D h3 hl hodd U hU

/-- The selected arc and the singleton spoke sets in the model. -/
theorem theorem_1_odd (n : ℕ) (π : Equiv.Perm (Fin n)) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∃ (i : Fin n) (ℓ : ℕ) (M : Fin 6 → Finset (PEdge n)),
      (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧ i ≠ sh i ℓ ∧
      (∀ k v, (permGraph π).degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧
      spokes (M 0) = {i} ∧ spokes (M 1) = {sh i ℓ} := by
  obtain ⟨i, ℓ, hℓ, hlt, M, hM, hc, hp, hq⟩ := model n π hodd hn
  refine ⟨i, ℓ, M, hℓ, hlt, ?_, hM, hc, hp, hq⟩
  intro heq
  have he : sh i 0 = sh i ℓ := (Cover.sh_zero i).trans heq
  have := (Cover.sh_inj i (by omega) hlt).mp he
  omega

/-- The trial extends by the parity test on its marked circuit. -/
theorem exists_two_trial (n : ℕ) (π : Equiv.Perm (Fin n)) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧
      Succeeds π (twoMult π i ℓ) :=
  selection n π hodd hn

end Claims

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
