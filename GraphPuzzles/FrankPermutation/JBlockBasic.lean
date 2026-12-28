module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Intervals of a cyclic order

Arithmetic of positions, complements and sizes of intervals, and Lemma 13.3 (i) of
*Graph Puzzles IV.9*: no common interval has size two or three.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JBlock

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem off_eq (r i : Fin n) :
    off r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val :=
  Tait.offset_eq r i

theorem off_lt (r i : Fin n) : off r i < n := Nat.mod_lt _ r.pos

theorem sh_val (s : Fin n) {k : ℕ} (hk : k < n) :
    (sh s k).val = if s.val + k < n then s.val + k else s.val + k - n := by
  have hs := s.isLt
  change (s.val + k) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The complement of an interval is an interval. -/
theorem compl_mem {I : Finset (Fin n)} {s : Fin n} {l : ℕ} (hl : l < n)
    (h : ∀ i, i ∈ I ↔ off s i < l) (i : Fin n) : i ∈ Iᶜ ↔ off (sh s l) i < n - l := by
  rw [Finset.mem_compl, h, off_eq, off_eq, sh_val s hl]
  have hs := s.isLt
  have hi := i.isLt
  split_ifs <;> omega

theorem interval_compl {I : Finset (Fin n)} (h : IsInterval I) : IsInterval Iᶜ := by
  obtain ⟨s, l, h0, hl, h⟩ := h
  exact ⟨sh s l, n - l, by omega, by omega, compl_mem hl h⟩

/-- The number of elements of an interval. -/
theorem card_interval {I : Finset (Fin n)} {s : Fin n} {l : ℕ} (hl : l ≤ n)
    (h : ∀ i, i ∈ I ↔ off s i < l) : I.card = l := by
  have h1 : I = (Finset.range l).image (sh s) := by
    ext i
    rw [h, Finset.mem_image]
    constructor
    · exact fun hi ↦ ⟨off s i, Finset.mem_range.2 hi, Cover.sh_off s i⟩
    · rintro ⟨k, hk, rfl⟩
      have := Finset.mem_range.1 hk
      rwa [Cover.off_sh s (by omega)]
  rw [h1, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
  have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
  exact (Cover.sh_inj s (by omega) (by omega)).1 hab

theorem image_compl (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    Iᶜ.image π = (I.image π)ᶜ := by
  ext i
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨j, hj, rfl⟩ ⟨j', hj', h⟩
    exact hj (π.injective h ▸ hj')
  · exact fun h ↦ ⟨π.symm i, fun hc ↦ h ⟨_, hc, π.apply_symm_apply i⟩, π.apply_symm_apply i⟩

theorem common_compl {π : Equiv.Perm (Fin n)} {I : Finset (Fin n)} (h : CommonInterval π I) :
    CommonInterval π Iᶜ :=
  ⟨interval_compl h.1, by rw [image_compl]; exact interval_compl h.2⟩

theorem over_compl (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    over π Iᶜ = (over π I)ᶜ := by
  ext v
  simp [over]

/-- Lemma 13.3 (i). -/
theorem card_ne {π : Equiv.Perm (Fin n)} (hπ : NoCommonAdjacency π) {I : Finset (Fin n)}
    (h : CommonInterval π I) : I.card ≠ 2 ∧ I.card ≠ 3 := by
  obtain ⟨⟨s, l, h0, hl, hs⟩, t, l', h0', hl', ht⟩ := h
  have hc := card_interval hl.le hs
  have hc' := card_interval hl'.le ht
  rw [Finset.card_image_of_injective _ π.injective] at hc'
  obtain rfl : l = l' := by omega
  -- the place of the `j`-th label of `I` on the second rim
  have key : ∀ j, j < l → ∃ x, x < l ∧ π (sh s j) = sh t x := by
    intro j hj
    have h1 : sh s j ∈ I := (hs _).2 (by rwa [Cover.off_sh s (by omega)])
    exact ⟨off t (π (sh s j)), (ht _).1 (Finset.mem_image_of_mem _ h1), (Cover.sh_off _ _).symm⟩
  have step : ∀ j x y, j + 1 < l → π (sh s j) = sh t x → π (sh s (j + 1)) = sh t y →
      y ≠ x + 1 ∧ x ≠ y + 1 := by
    intro j x y _ hx hy
    have h1 := hπ (sh s j)
    simp only [Cover.finRotate_eq_sh, Cover.sh_sh, hx, hy] at h1
    exact ⟨fun h ↦ h1.1 (by rw [h]), fun h ↦ h1.2 (by rw [h])⟩
  have inj : ∀ i j x y, i < l → j < l → i ≠ j → π (sh s i) = sh t x → π (sh s j) = sh t y →
      x ≠ y := by
    rintro i j x y hi hj hij hx hy rfl
    exact hij ((Cover.sh_inj s (by omega) (by omega)).1 (π.injective (hx.trans hy.symm)))
  rw [hc]
  constructor
  · rintro rfl
    obtain ⟨x, hx, ex⟩ := key 0 (by omega)
    obtain ⟨y, hy, ey⟩ := key 1 (by omega)
    have := step 0 x y (by omega) ex ey
    have := inj 0 1 x y (by omega) (by omega) (by omega) ex ey
    omega
  · rintro rfl
    obtain ⟨x, hx, ex⟩ := key 0 (by omega)
    obtain ⟨y, hy, ey⟩ := key 1 (by omega)
    obtain ⟨z, hz, ez⟩ := key 2 (by omega)
    have := step 0 x y (by omega) ex ey
    have := step 1 y z (by omega) ey ez
    have := inj 0 1 x y (by omega) (by omega) (by omega) ex ey
    have := inj 1 2 y z (by omega) (by omega) (by omega) ey ez
    have := inj 0 2 x z (by omega) (by omega) (by omega) ex ez
    omega

end JBlock
end FrankPermutation
end GraphPuzzles
