module

public import GraphPuzzles.PfaffianPermutation.StatementsTri
public import GraphPuzzles.PfaffianPermutation.TriIndepWalk
public import GraphPuzzles.PfaffianPermutation.TriIndepSet

@[expose] public section

/-!
# An induced odd cycle of the agreement graph

*Graph Puzzles IV.8*, Section 3, "Independent sets": without a common link the agreement graph is
not bipartite (`exists_odd_walk`), and without a triangle a shortest odd cycle is an induced cycle
of length at least five (`oddCycleStatement`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriIndep

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem agree_swap (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (x y : Fin n) (h : Agree π x y) :
    Agree π y x := by
  obtain ⟨h1, h2⟩ := h
  have h3 := off_add h1
  have h4 := off_add (π.injective.ne h1)
  exact ⟨h1.symm, by omega⟩

/-- The agreement graph is not bipartite: it has a closed walk of odd length. -/
theorem exists_odd_walk (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hc : NoCommonAdjacency π) : ∃ k, k % 2 = 1 ∧ ∃ x, Wk (Agree π) k x x := by
  classical
  by_contra h
  obtain ⟨c, hcol⟩ := exists_two_colouring (agree_swap π hn)
    fun k x hk hw ↦ h ⟨k, hk, x, hw⟩
  have h1 := independent_card π hn h3 hc (I := Finset.univ.filter fun x ↦ c x) (by
    intro x hx y hy hA
    rw [Finset.mem_filter] at hx hy
    exact hcol x y hA (iff_of_true hx.2 hy.2))
  have h2 := independent_card π hn h3 hc (I := Finset.univ.filter fun x ↦ ¬ c x) (by
    intro x hx y hy hA
    rw [Finset.mem_filter] at hx hy
    exact hcol x y hA (iff_of_false hx.2 hy.2))
  have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun x ↦ c x)
  rw [Finset.card_univ, Fintype.card_fin] at h4
  omega

/-- A cycle of the agreement graph is a closed walk. -/
theorem wk_of_cycle {π : Equiv.Perm (Fin n)} {k : ℕ} {d : ℕ → Fin n} (hk : 0 < k)
    (h : IsAgreeCycle π k d) : Wk (Agree π) k (d 0) (d 0) := by
  have h1 := wk_of_fun (A := Agree π) (k := k - 1) (d := d) (fun i hi ↦ h.2.1 i (by omega)) 0
    (k - 1) (by omega)
  rw [Nat.zero_add] at h1
  have h2 := h1.trans (Wk.one h.2.2)
  rwa [Nat.sub_add_cancel hk] at h2

/-- **Section 3, "Independent sets".** -/
theorem oddCycleStatement : OddCycleStatement := by
  classical
  intro n π hn h5 hc ht
  have hex := exists_odd_walk π hn (by omega) hc
  obtain ⟨hm, x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, k % 2 = 1 → ∀ x, ¬ Wk (Agree π) k x x :=
    fun k hk hk2 y hy ↦ Nat.find_min hex hk ⟨hk2, y, hy⟩
  generalize Nat.find hex = m at hm hx hmin
  obtain ⟨d, h0, h1, hd⟩ := hx.exists_fun
  have h01 : d m = d 0 := h1.trans h0.symm
  have hs := agree_swap π hn
  have key := fun {i j : ℕ} (hij : i < j) (hj : j < m) ↦ shortest hs hm hmin h01 hd hij hj
  have hstep : ∀ i < m, Agree π (d i) (d ((i + 1) % m)) := by
    intro i hi
    have h2 := hd i hi
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rwa [Nat.mod_eq_of_lt h]
    · have e : i + 1 = m := by omega
      rw [e, h01] at h2
      rwa [e, Nat.mod_self]
  have hchord : ∀ i j, i < j → j < m → Agree π (d i) (d j) →
      j = (i + 1) % m ∨ i = (j + 1) % m := by
    intro i j hij hj hA
    rcases (key hij hj).2 hA with h | ⟨h, h'⟩
    · exact .inl (by rw [Nat.mod_eq_of_lt (by omega)]; exact h)
    · exact .inr (by rw [h', Nat.mod_self]; exact h)
  refine ⟨m, d, hm, ?_, ⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have hm13 : m = 1 ∨ m = 3 := by omega
    rcases hm13 with rfl | rfl
    · exact (hd 0 (by omega)).1 h01.symm
    · have h2 := hd 2 (by omega)
      rw [h01] at h2
      exact ht ⟨d 0, Finset.mem_univ _, d 1, Finset.mem_univ _, d 2, Finset.mem_univ _,
        hd 0 (by omega), hd 1 (by omega), hs _ _ h2⟩
  · intro i hi j hj e
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (key h hj).1
    · exact h
    · exact absurd e.symm (key h hi).1
  · intro i hi j hj
    constructor
    · intro hA
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact hchord i j h hj hA
      · exact absurd (congrArg d h) hA.1
      · exact (hchord j i h hi (hs _ _ hA)).symm
    · rintro (h | h)
      · exact h ▸ hstep i hi
      · exact hs _ _ (h ▸ hstep j hj)
  · rintro k hk hkm ⟨d', hd'⟩
    exact hmin k hkm hk _ (wk_of_cycle (by omega) hd')

end TriIndep
end PfaffianPermutation
end GraphPuzzles
