module

public import GraphPuzzles.AK18.WiringOrg

@[expose] public section

/-!
# Every permutation of the strands is realised by a wiring diagram

A permutation of `Fin (n + 1)` is a product of adjacent transpositions
(`Equiv.Perm.mclosure_swap_castSucc_succ`); the crossings of the wiring diagram are these
transpositions in order (`exists_wiring`).
-/

namespace GraphPuzzles.AK18

open Equiv

theorem exists_adjacent_list (n : ℕ) (π : Perm (Fin (n + 1))) :
    ∃ l : List (Fin n), (l.map fun i ↦ swap i.castSucc i.succ).prod = π := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n ↦ swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top π
  induction hπ using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[i], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l1, h1⟩ := hx
    obtain ⟨l2, h2⟩ := hy
    exact ⟨l1 ++ l2, by simp [h1, h2]⟩

/-- The wiring diagram of a list of adjacent transpositions. -/
def wOfList {n : ℕ} (l : List (Fin n)) : Wiring (n + 1) l.length :=
  ⟨fun c ↦ (l.get c).castSucc, fun c ↦ by simp⟩

theorem org_wOfList {n : ℕ} (l : List (Fin n)) : ∀ k, k ≤ l.length → ∀ p,
    (wOfList l).org k p = ((l.map fun i ↦ swap i.castSucc i.succ).take k).prod p := by
  intro k
  induction k with
  | zero => intro _ p; rfl
  | succ k ih =>
    intro hk p
    have hk' : k < l.length := hk
    have hl : (wOfList l).low ⟨k, hk'⟩ = l[k].castSucc := rfl
    have hu : (wOfList l).up ⟨k, hk'⟩ = l[k].succ := Fin.ext (by simp [Wiring.up, hl])
    rw [show k + 1 = (⟨k, hk'⟩ : Fin l.length).val + 1 from rfl, Wiring.org_succ, ih hk'.le,
      List.prod_take_succ _ _ (by simpa using hk'), Perm.mul_apply, hl, hu, List.getElem_map]

/-- **Every permutation of the positions is the strand permutation of a wiring diagram.** -/
theorem exists_wiring (m : ℕ) (hm : 0 < m) (π : Perm (Fin m)) :
    ∃ N, ∃ W : Wiring m N, ∀ p, W.org N p = π p := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, hl⟩ := exists_adjacent_list n π
  refine ⟨l.length, wOfList l, fun p ↦ ?_⟩
  rw [org_wOfList l _ le_rfl, List.take_of_length_le (by simp), hl]

end GraphPuzzles.AK18
