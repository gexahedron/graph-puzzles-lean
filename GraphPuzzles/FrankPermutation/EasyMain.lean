module

public import GraphPuzzles.FrankPermutation.EasyPetersen
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.TaitMain

@[expose] public section

/-!
# Even rims and common adjacencies

Lemma 7.3 of *Graph Puzzles IV.9*. For even rims the matching consists of all spokes but one. For
odd rims with two labels adjacent on both rims it consists of the two common adjacencies and of
all spokes but three. The other contract theorem of the lane, `petersenMatchingStatement`, is in
`EasyPetersen.lean`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Easy

open LoopMultigraph RemovableCircuits Frank
open BergeFulkersonPermutation (spokeAt)
open BergeFulkersonPermutation.Cover (ind degreeIn_perm)
open RemovableCircuits.Tait (rotate_val offset_rotate offset_eq_zero)

variable {n : ℕ}

theorem decide_ne {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) :
    decide p ≠ decide q := by
  by_cases hq : q <;> simp_all

/-! ### Even rims -/

theorem even_case (hn : n % 2 = 0) (h3 : 3 ≤ n) (π : Equiv.Perm (Fin n)) : HasMatching π := by
  let o : Fin n := ⟨0, by omega⟩
  refine ⟨(Finset.univ.erase o).map ⟨Sum.inr, Sum.inr_injective⟩,
    fun x ↦ if x.1 then decide ((x.2.val + (π o).val) % 2 = 1) else decide (x.2.val % 2 = 0),
    ?_, ?_, ?_⟩
  · rintro ⟨b, q⟩
    rw [degreeIn_perm]
    simp only [ind, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
      exists_false, ↓reduceIte]
    split_ifs <;> omega
  · rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  · rintro (⟨b, q⟩ | q) he
    · have hq := rotate_val q
      have := q.isLt
      cases b
      · refine decide_ne (p := q.val % 2 = 0) (q := (finRotate n q).val % 2 = 0) ?_
        rw [hq]
        split_ifs <;> omega
      · refine decide_ne (p := (q.val + (π o).val) % 2 = 1)
          (q := ((finRotate n q).val + (π o).val) % 2 = 1) ?_
        rw [hq]
        split_ifs <;> omega
    · have hq : q = o := by
        by_contra h
        exact he (by simp [h])
      subst hq
      refine decide_ne (p := 0 % 2 = 0) (q := ((π o).val + (π o).val) % 2 = 1) ?_
      omega

/-! ### Odd rims: the parity of the offset -/

theorem offset_last (k : Fin n) : offset (finRotate n k) k + 1 = n := by
  have h := offset_rotate (finRotate n k) k
  rw [offset_eq_zero.mpr rfl] at h
  split_ifs at h with h'
  exact h'

theorem offset_step {k q : Fin n} (h : q ≠ k) :
    offset (finRotate n k) (finRotate n q) = offset (finRotate n k) q + 1 := by
  rw [offset_rotate]
  split_ifs with h'
  · have h0 : offset (finRotate n k) (finRotate n q) = 0 := by
      rw [offset_rotate]
      simp only [h', ↓reduceIte]
    exact absurd ((finRotate n).injective (offset_eq_zero.mp h0)) h
  · rfl

/-- The indicator of the positions of even offset from the successor of `k`. -/
def ev (k q : Fin n) : ℕ := if offset (finRotate n k) q % 2 = 0 then 1 else 0

/-- One more position has even offset than odd offset. -/
theorem sum_ev (hn : n % 2 = 1) (k : Fin n) : 2 * ∑ q, ev k q = n + 1 := by
  have h1 : ∑ q, ev k (finRotate n q) = ∑ q, ev k q := Equiv.sum_comp (finRotate n) (ev k)
  have h2 : ∀ q, ev k q + ev k (finRotate n q) = 1 + if q = k then 1 else 0 := by
    intro q
    by_cases h : q = k
    · subst h
      have a := offset_last q
      have b : offset (finRotate n q) (finRotate n q) = 0 := offset_eq_zero.mpr rfl
      simp only [ev, b, ↓reduceIte]
      split_ifs <;> omega
    · simp only [ev, offset_step h, h, ↓reduceIte]
      split_ifs <;> omega
  have h3 : ∑ q, (ev k q + ev k (finRotate n q)) = n + 1 := by
    simp [h2, Finset.sum_add_distrib, -finRotate_apply]
  rw [Finset.sum_add_distrib, h1] at h3
  omega

/-! ### Odd rims with a common adjacency -/

/-- The successor of `i` on the first rim is also adjacent to `i` on the second rim: `k` is the
first end of the common edge there. -/
def Common (π : Equiv.Perm (Fin n)) (i k : Fin n) : Prop :=
  (k = π i ∧ finRotate n k = π (finRotate n i)) ∨ (k = π (finRotate n i) ∧ finRotate n k = π i)

theorem exists_common {π : Equiv.Perm (Fin n)} (h : ¬ NoCommonAdjacency π) :
    ∃ i k, Common π i k := by
  simp only [NoCommonAdjacency, not_forall, not_and_or, not_not] at h
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, π i, Or.inl ⟨rfl, h.symm⟩⟩
  · exact ⟨i, π (finRotate n i), Or.inr ⟨rfl, h⟩⟩

theorem ev_common (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {i k : Fin n} (h : Common π i k) :
    ev i i = 1 ∧ ev i (finRotate n i) = 1 ∧ ev k (π i) = 1 ∧ ev k (π (finRotate n i)) = 1 := by
  have last : ∀ j : Fin n, ev j j = 1 := by
    intro j
    have := offset_last j
    unfold ev
    split_ifs <;> omega
  have first : ∀ j : Fin n, ev j (finRotate n j) = 1 := by
    intro j
    simp only [ev, offset_eq_zero.mpr rfl, Nat.zero_mod, ↓reduceIte]
  refine ⟨last i, first i, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact ⟨last k, first k⟩
  · rw [← h1, ← h2]
    exact ⟨first k, last k⟩

/-- A third spoke whose ends have the same parity. -/
theorem exists_third (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {i k : Fin n}
    (hne : i ≠ finRotate n i) (h : Common π i k) :
    ∃ z, z ≠ i ∧ z ≠ finRotate n i ∧ ev i z = ev k (π z) := by
  by_contra hz
  have hz : ∀ z, z ≠ i → z ≠ finRotate n i → ev i z ≠ ev k (π z) :=
    fun z h1 h2 h3 ↦ hz ⟨z, h1, h2, h3⟩
  obtain ⟨a, b, c, d⟩ := ev_common hn h
  have hs : ∀ z, ev i z + ev k (π z) =
      1 + ((if z = i then 1 else 0) + if z = finRotate n i then 1 else 0) := by
    intro z
    by_cases h1 : z = i
    · subst h1
      simp only [a, c, hne, ↓reduceIte]
    · by_cases h2 : z = finRotate n i
      · subst h2
        simp only [b, d, h1, ↓reduceIte]
      · have := hz z h1 h2
        simp only [h1, h2, ↓reduceIte]
        unfold ev at *
        split_ifs at * <;> omega
  have h1 : ∑ z, (ev i z + ev k (π z)) = n + 2 := by
    simp [hs, Finset.sum_add_distrib, -finRotate_apply]
  rw [Finset.sum_add_distrib, Equiv.sum_comp π (ev k)] at h1
  have := sum_ev hn i
  have := sum_ev hn k
  omega

/-- The matching: the two common edges and the spokes other than three. -/
def commonMatching (i k z : Fin n) : Finset ((Bool × Fin n) ⊕ Fin n) :=
  ({(false, i), (true, k)} : Finset (Bool × Fin n)).disjSum {i, finRotate n i, z}ᶜ

theorem common_case (hn : n % 2 = 1) (h3 : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (h : ¬ NoCommonAdjacency π) : HasMatching π := by
  obtain ⟨i, k, hk⟩ := exists_common h
  have hrot : ∀ j : Fin n, j ≠ finRotate n j := by
    intro j hj
    have h1 := congrArg Fin.val hj
    rw [rotate_val] at h1
    split_ifs at h1 <;> omega
  obtain ⟨z, hz1, hz2, hz⟩ := exists_third hn (hrot i) hk
  obtain ⟨a, b, c, d⟩ := ev_common hn hk
  refine ⟨commonMatching i k z,
    fun x ↦ if x.1 then decide (ev k x.2 = 0) else decide (ev i x.2 = 1), ?_, ?_, ?_⟩
  · rintro ⟨e, q⟩
    rw [degreeIn_perm]
    have hs : ∀ j, (finRotate n).symm q = j ↔ q = finRotate n j :=
      fun j ↦ Equiv.symm_apply_eq _
    have hp : ∀ j, π.symm q = j ↔ q = π j := fun j ↦ Equiv.symm_apply_eq _
    cases e
    · have := (hrot i).symm
      simp only [ind, commonMatching, spokeAt, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl, Prod.mk.injEq, true_and,
        false_and, or_false, hs, Bool.false_eq_true]
      split_ifs <;> simp_all [-finRotate_apply]
    · have := (hrot k).symm
      simp only [ind, commonMatching, spokeAt, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, false_or, hs, hp]
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> split_ifs <;>
        simp_all [-finRotate_apply]
  · have h1 : ({i, finRotate n i, z} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hrot i, hz1.symm, hz2.symm, rfl⟩
    rw [commonMatching, Finset.card_disjSum, Finset.card_compl, h1, Fintype.card_fin,
      Finset.card_pair (by simp)]
    omega
  · have toggle : ∀ j q : Fin n, q ≠ j → ev j q + ev j (finRotate n q) = 1 := by
      intro j q hq
      simp only [ev, offset_step hq]
      split_ifs <;> omega
    rintro (⟨e, q⟩ | q) he
    · cases e
      · have := toggle i q (by rintro rfl; exact he (by simp [commonMatching]))
        refine decide_ne (p := ev i q = 1) (q := ev i (finRotate n q) = 1) ?_
        omega
      · have := toggle k q (by rintro rfl; exact he (by simp [commonMatching]))
        refine decide_ne (p := ev k q = 0) (q := ev k (finRotate n q) = 0) ?_
        omega
    · have hq : ev i q = ev k (π q) := by
        have h1 : q = i ∨ q = finRotate n i ∨ q = z := by
          by_contra h
          exact he (by simpa [commonMatching, -finRotate_apply] using h)
        rcases h1 with rfl | rfl | rfl
        · rw [a, c]
        · rw [b, d]
        · exact hz
      have : ev k (π q) ≤ 1 := by unfold ev; split_ifs <;> omega
      refine decide_ne (p := ev i q = 1) (q := ev k (π q) = 0) ?_
      omega

/-- **Lemma 7.3.** Even rims and common adjacencies. -/
theorem elementaryStatement : ElementaryStatement := by
  intro n π h3 h
  by_cases hn : n % 2 = 0
  · exact even_case hn h3 π
  · exact common_case (by omega) h3 π (h.resolve_left hn)

end Easy
end FrankPermutation
end GraphPuzzles
