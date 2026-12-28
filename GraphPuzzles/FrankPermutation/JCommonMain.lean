module

public import GraphPuzzles.FrankPermutation.JCommonCert
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# A common end label

Lemma 13.9 of *Graph Puzzles IV.9* in the case of a common end label. The four labels other than the
common end label form a common interval, so the block has four labels and `n = 9`; the orders of the
two blocks are then known up to sixteen possibilities, which are treated in `JCommonCert.lean`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JCommon

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

/-- Four consecutive positions from `a` on form an interval. -/
theorem isInterval_window {n : ℕ} (a : ℕ) (ha : a + 4 < n) :
    IsInterval (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + 4) := by
  refine ⟨⟨a, by omega⟩, 4, by omega, by omega, fun i ↦ ?_⟩
  have hi := i.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, off]
  by_cases h : a ≤ i.val
  · rw [show i.val + (n - a) = (i.val - a) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The orders of the first block with a common end label. -/
theorem rho_cases (ρ : Equiv.Perm (Fin 5)) (hρ : NoCommonAdjacency ρ) (he : ¬ EndsApart ρ) :
    (ρ 0 = 0 ∧ ρ 1 = 2 ∧ ρ 2 = 4 ∧ ρ 3 = 1 ∧ ρ 4 = 3) ∨
    (ρ 0 = 0 ∧ ρ 1 = 3 ∧ ρ 2 = 1 ∧ ρ 3 = 4 ∧ ρ 4 = 2) ∨
    (ρ 0 = 1 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 2 ∧ ρ 4 = 4) ∨
    (ρ 0 = 2 ∧ ρ 1 = 0 ∧ ρ 2 = 3 ∧ ρ 3 = 1 ∧ ρ 4 = 4) ∨
    (ρ 0 = 2 ∧ ρ 1 = 4 ∧ ρ 2 = 1 ∧ ρ 3 = 3 ∧ ρ 4 = 0) ∨
    (ρ 0 = 3 ∧ ρ 1 = 1 ∧ ρ 2 = 4 ∧ ρ 3 = 2 ∧ ρ 4 = 0) ∨
    (ρ 0 = 4 ∧ ρ 1 = 1 ∧ ρ 2 = 3 ∧ ρ 3 = 0 ∧ ρ 4 = 2) ∨
    (ρ 0 = 4 ∧ ρ 1 = 2 ∧ ρ 2 = 0 ∧ ρ 3 = 3 ∧ ρ 4 = 1) := by
  have key : ∀ a b c d e : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e →
      (b ≠ finRotate 5 a ∧ finRotate 5 b ≠ a) → (c ≠ finRotate 5 b ∧ finRotate 5 c ≠ b) →
      (d ≠ finRotate 5 c ∧ finRotate 5 d ≠ c) → (e ≠ finRotate 5 d ∧ finRotate 5 e ≠ d) →
      ¬ (a ≠ 0 ∧ a ≠ 4 ∧ e ≠ 0 ∧ e ≠ 4) →
      (a = 0 ∧ b = 2 ∧ c = 4 ∧ d = 1 ∧ e = 3) ∨
      (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 4 ∧ e = 2) ∨
      (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2 ∧ e = 4) ∨
      (a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 1 ∧ e = 4) ∨
      (a = 2 ∧ b = 4 ∧ c = 1 ∧ d = 3 ∧ e = 0) ∨
      (a = 3 ∧ b = 1 ∧ c = 4 ∧ d = 2 ∧ e = 0) ∨
      (a = 4 ∧ b = 1 ∧ c = 3 ∧ d = 0 ∧ e = 2) ∨
      (a = 4 ∧ b = 2 ∧ c = 0 ∧ d = 3 ∧ e = 1) := by
    decide +kernel
  have hne : ∀ i j : Fin 5, i ≠ j → ρ i ≠ ρ j := fun i j h ↦ ρ.injective.ne h
  exact key _ _ _ _ _ (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hρ 0) (hρ 1) (hρ 2) (hρ 3) he

/-- The four labels other than the common end label form a common interval. -/
theorem exists_window (ρ : Equiv.Perm (Fin 5)) (he : ¬ EndsApart ρ) :
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      ∀ i : Fin 5, (a ≤ i.val ∧ i.val < a + 4) ↔ (b ≤ (ρ i).val ∧ (ρ i).val < b + 4) := by
  have key : ∀ x y : Fin 5, (x = 0 ∨ x = 4) → (y = 0 ∨ y = 4) → ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      ∀ i j : Fin 5, (i = x ↔ j = y) →
        ((a ≤ i.val ∧ i.val < a + 4) ↔ (b ≤ j.val ∧ j.val < b + 4)) := by
    intro x y hx hy
    refine ⟨if x = 0 then 1 else 0, if y = 0 then 1 else 0, by split_ifs <;> omega,
      by split_ifs <;> omega, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have h : ∃ x : Fin 5, (x = 0 ∨ x = 4) ∧ (ρ x = 0 ∨ ρ x = 4) := by
    by_contra hc
    push Not at hc
    exact he ⟨(hc 0 (.inl rfl)).1, (hc 0 (.inl rfl)).2, (hc 4 (.inr rfl)).1, (hc 4 (.inr rfl)).2⟩
  obtain ⟨x, hx, hy⟩ := h
  obtain ⟨a, b, ha, hb, H⟩ := key x (ρ x) hx hy
  exact ⟨a, b, ha, hb, fun i ↦ H i (ρ i) ρ.injective.eq_iff.symm⟩

/-- The block has four labels. -/
theorem block_eq_four {m : ℕ} {π : Equiv.Perm (Fin (5 + m))} {ρ : Equiv.Perm (Fin 5)}
    (hπ : IsBlockSnark π m) (hr : Reduces π ρ) (he : ¬ EndsApart ρ) :
    m = 4 := by
  obtain ⟨h4, -, -, -, hmin⟩ := hπ.min
  obtain ⟨a, b, ha, hb, H⟩ := exists_window ρ he
  have himg : (Finset.univ.filter fun i : Fin (5 + m) ↦ a ≤ i.val ∧ i.val < a + 4).image π =
      Finset.univ.filter fun i : Fin (5 + m) ↦ b ≤ i.val ∧ i.val < b + 4 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h := (H ⟨i.val, by omega⟩).1 hi
      have hi' : i = Fin.castAdd m ⟨i.val, by omega⟩ := rfl
      rw [hi', hr]
      exact h
    · intro hj
      refine ⟨Fin.castAdd m (ρ.symm ⟨j.val, by omega⟩), ?_, ?_⟩
      · exact (H _).2 (by simpa using hj)
      · rw [hr, Equiv.apply_symm_apply]
        rfl
  have hcard : (Finset.univ.filter fun i : Fin (5 + m) ↦ a ≤ i.val ∧ i.val < a + 4).card = 4 := by
    rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter fun i : Fin (5 + m) ↦
      a ≤ i.val ∧ i.val < a + 4).map Fin.valEmbedding = Finset.Ico a (a + 4) from ?_]
    · simp
    · ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun h ↦ ⟨⟨j, by omega⟩, h, rfl⟩⟩
  have := hmin _ ⟨isInterval_window a (by omega), himg ▸ isInterval_window b (by omega)⟩
    (by rw [hcard]) (by rw [hcard]) (by rw [hcard]; omega)
  omega

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The two orders of the last block. -/
theorem block_cases (π : Equiv.Perm (Fin 9)) (hπ : NoCommonAdjacency π)
    (hlow : ∀ i : Fin 9, 5 ≤ i.val → 5 ≤ (π i).val) :
    (π 5 = 7 ∧ π 6 = 5 ∧ π 7 = 8 ∧ π 8 = 6) ∨ (π 5 = 6 ∧ π 6 = 8 ∧ π 7 = 5 ∧ π 8 = 7) := by
  have key : ∀ a : Fin 9, 5 ≤ a.val → ∀ b : Fin 9, 5 ≤ b.val →
      (b ≠ finRotate 9 a ∧ finRotate 9 b ≠ a) → ∀ c : Fin 9, 5 ≤ c.val →
      (c ≠ finRotate 9 b ∧ finRotate 9 c ≠ b) → ∀ d : Fin 9, 5 ≤ d.val →
      (d ≠ finRotate 9 c ∧ finRotate 9 d ≠ c) →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (a = 7 ∧ b = 5 ∧ c = 8 ∧ d = 6) ∨ (a = 6 ∧ b = 8 ∧ c = 5 ∧ d = 7) := by
    decide +kernel
  have hne : ∀ i j : Fin 9, i ≠ j → π i ≠ π j := fun i j h ↦ π.injective.ne h
  exact key _ (hlow 5 (by decide)) _ (hlow 6 (by decide)) (hπ 5) _ (hlow 7 (by decide)) (hπ 6)
    _ (hlow 8 (by decide)) (hπ 7) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))

/-- A permutation of nine positions is determined by its values. -/
theorem hasTheta_of_values {π σ : Equiv.Perm (Fin 9)} (hσ : HasTheta (permGraph σ))
    (h : π 0 = σ 0 ∧ π 1 = σ 1 ∧ π 2 = σ 2 ∧ π 3 = σ 3 ∧ π 4 = σ 4)
    (h' : π 5 = σ 5 ∧ π 6 = σ 6 ∧ π 7 = σ 7 ∧ π 8 = σ 8) : HasTheta (permGraph π) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6, h7, h8⟩ := h'
  have : π = σ := by
    ext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, *]
  exact this ▸ hσ

/-- Lemma 13.9 (`jt:lem:petersen`), a common end label. -/
theorem petersenCommonStatement : PetersenCommonStatement := by
  intro m π ρ hπ hr hρ he
  obtain rfl := block_eq_four hπ hr he
  have hv : ∀ i : Fin 5, π (Fin.castAdd 4 i) = Fin.castAdd 4 (ρ i) := hr
  have hlow : ∀ i : Fin 9, 5 ≤ i.val → 5 ≤ (π i).val := by
    intro i hi
    by_contra hc
    have h1 := hv (ρ.symm ⟨(π i).val, by omega⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 := congrArg Fin.val (π.injective (h1.trans (rfl : _ = π i)))
    have h3 := (ρ.symm ⟨(π i).val, by omega⟩).isLt
    simp only [Fin.val_castAdd] at h2
    omega
  have hb := block_cases π hπ.adj hlow
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  rcases rho_cases ρ hρ he with ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ |
    ⟨r0, r1, r2, r3, r4⟩ <;>
    rw [r0] at h0 <;> rw [r1] at h1 <;> rw [r2] at h2 <;> rw [r3] at h3 <;> rw [r4] at h4 <;>
    rcases hb with hb | hb
  · exact hasTheta_of_values row0 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row1 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row2 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row3 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row4 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row5 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row6 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row7 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row8 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row9 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row10 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row11 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row12 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row13 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row14 ⟨h0, h1, h2, h3, h4⟩ hb
  · exact hasTheta_of_values row15 ⟨h0, h1, h2, h3, h4⟩ hb

end JCommon
end FrankPermutation
end GraphPuzzles
