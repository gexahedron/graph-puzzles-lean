module

public import GraphPuzzles.PfaffianPermutation.StatementsGap
public import GraphPuzzles.PfaffianPermutation.CutsRow

@[expose] public section

/-!
# Lemma 5.1 on one row

The slots `h 0, …, h m` of the anchors cut a row into stretches of odd length. A colouring of the
stretches and of the spokes extends to the rim edges of the row.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Missing

open RemovableCircuits BergeFulkersonPermutation

variable {n m : ℕ}

/-- The slot `i` lies in the stretch from `h j` (included) to `h (j + 1)` (excluded). -/
def InStretch (h : Fin (m + 1) → Fin n) (j : Fin (m + 1)) (i : Fin n) : Prop :=
  off (h j) i < off (h j) (h (j + 1))

/-- Distances in terms of the positions counted from a fixed slot. -/
theorem off_base (r a b : Fin n) :
    off a b = if off r a ≤ off r b then off r b - off r a else off r b + n - off r a := by
  have h1 := r.isLt
  have h2 := a.isLt
  have h3 := b.isLt
  simp only [Cuts.off_eq]
  split_ifs <;> omega

/-- The position of the end of the stretch `j`, counted from `h 0`. -/
def stop (h : Fin (m + 1) → Fin n) (j : Fin (m + 1)) : ℕ :=
  if j = Fin.last m then n else off (h 0) (h (j + 1))

section Row

variable {h : Fin (m + 1) → Fin n} (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))

include H in
theorem stop_le {j k : Fin (m + 1)} (hjk : j < k) : stop h j ≤ off (h 0) (h k) := by
  have hj : j ≠ Fin.last m := (lt_of_lt_of_le hjk (Fin.le_last k)).ne
  simp only [stop, hj, ↓reduceIte]
  refine H.monotone ?_
  rw [Fin.le_def, Fin.val_add_one]
  simp only [hj, ↓reduceIte]
  exact hjk

include H in
theorem lt_stop (j : Fin (m + 1)) : off (h 0) (h j) < stop h j := by
  by_cases hj : j = Fin.last m
  · simp only [stop, hj, ↓reduceIte]
    exact Cuts.off_lt _ _
  · simp only [stop, hj, ↓reduceIte]
    refine H ?_
    rw [Fin.lt_def, Fin.val_add_one]
    simp only [hj, ↓reduceIte]
    exact Nat.lt_succ_self _

theorem stop_le_n (j : Fin (m + 1)) : stop h j ≤ n := by
  unfold stop
  split_ifs
  · exact le_rfl
  · exact (Cuts.off_lt _ _).le

include hm H in
theorem off_next (j : Fin (m + 1)) :
    off (h j) (h (j + 1)) = stop h j - off (h 0) (h j) := by
  have h1 := lt_stop H j
  rw [off_base (h 0)]
  by_cases hj : j = Fin.last m
  · have h0 : j + 1 = 0 := by rw [hj]; exact Fin.last_add_one m
    have h2 : off (h 0) (h 0) < off (h 0) (h j) := by
      refine H ?_
      rw [hj, Fin.lt_def]
      simp only [Fin.val_zero, Fin.val_last]
      omega
    rw [h0]
    rw [Cuts.off_self] at h2 ⊢
    simp only [stop, hj, ↓reduceIte] at h2 ⊢
    split_ifs <;> omega
  · simp only [stop, hj, ↓reduceIte] at h1 ⊢
    split_ifs <;> omega

include hm H in
theorem inStretch_iff {j : Fin (m + 1)} {i : Fin n} :
    InStretch h j i ↔ off (h 0) (h j) ≤ off (h 0) i ∧ off (h 0) i < stop h j := by
  have h1 := lt_stop H j
  have h2 := stop_le_n (h := h) j
  have h3 := Cuts.off_lt (h 0) i
  unfold InStretch
  rw [off_next hm H, off_base (h 0) (h j) i]
  split_ifs <;> omega

include hm H in
theorem stretch_unique {j k : Fin (m + 1)} {i : Fin n} (hj : InStretch h j i)
    (hk : InStretch h k i) : j = k := by
  rw [inStretch_iff hm H] at hj hk
  rcases lt_trichotomy j k with hl | hl | hl
  · have := stop_le H hl
    omega
  · exact hl
  · have := stop_le H hl
    omega

include hm H in
theorem stretch_exists (i : Fin n) : ∃ j, InStretch h j i := by
  have hne : (Finset.univ.filter fun j ↦ off (h 0) (h j) ≤ off (h 0) i).Nonempty :=
    ⟨0, by simp [Cuts.off_self]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun j ↦ j) hne
  refine ⟨j, (inStretch_iff hm H).mpr ⟨(Finset.mem_filter.mp hj).2, ?_⟩⟩
  by_cases hl : j = Fin.last m
  · simp only [stop, hl, ↓reduceIte]
    exact Cuts.off_lt _ _
  · simp only [stop, hl, ↓reduceIte]
    by_contra hcon
    have h1 := hmax (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hcon⟩)
    rw [Fin.le_def, Fin.val_add_one] at h1
    simp only [hl, ↓reduceIte] at h1
    omega

include hm H in
theorem stretch_self (j : Fin (m + 1)) : InStretch h j (h j) :=
  (inStretch_iff hm H).mpr ⟨le_rfl, lt_stop H j⟩

include hm H in
/-- An anchor lies in no gap. -/
theorem gap_ne {j k : Fin (m + 1)} (h0 : 0 < off (h j) (h k)) : ¬ InStretch h j (h k) := by
  intro h1
  rw [stretch_unique hm H h1 (stretch_self hm H k), Cuts.off_self] at h0
  exact lt_irrefl _ h0

include hm H in
theorem next_odd (hn : n % 2 = 1) (hc : (Finset.univ.image h).card % 2 = 1)
    (hA : AltRow (Finset.univ.image h)) (j : Fin (m + 1)) :
    off (h j) (h (j + 1)) % 2 = 1 := by
  refine Cuts.off_odd hn hc hA (Finset.mem_image_of_mem h (Finset.mem_univ _))
    (Finset.mem_image_of_mem h (Finset.mem_univ _)) ?_ ?_
  · intro heq
    have h1 := stretch_self hm H j
    unfold InStretch at h1
    rw [← heq] at h1
    exact lt_irrefl _ h1
  · intro z hz h0
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact gap_ne hm H h0

/-- A colour different from two given ones. -/
def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem third_ne : ∀ a b : Fin 3, third a b ≠ a ∧ third a b ≠ b := by decide

include hm H in
/-- **Lemma 5.1** on one row. -/
theorem row_colouring (hn : n % 2 = 1) (hc : (Finset.univ.image h).card % 2 = 1)
    (hA : AltRow (Finset.univ.image h)) (c : Fin (m + 1) → Fin 3) (s : Fin n → Fin 3)
    (h1 : ∀ j, s (h j) ≠ c j) (h2 : ∀ j, s (h (j + 1)) ≠ c j) (h3 : ∀ j, c j ≠ c (j + 1))
    (hmate : ∀ j x y, 0 < off (h j) x → InStretch h j y → off (h j) x % 2 = 1 →
      off (h j) y = off (h j) x + 1 → s x = s y)
    (hgap : ∀ j x, 0 < off (h j) x → InStretch h j x → s x ≠ c j) :
    ∃ r : Fin n → Fin 3, ∀ i, r i ≠ s i ∧ r i ≠ s (finRotate n i) ∧ r i ≠ r (finRotate n i) := by
  choose J hJ using stretch_exists hm H
  let r : Fin n → Fin 3 := fun i ↦
    if off (h (J i)) i % 2 = 1 then third (c (J i)) (s i) else c (J i)
  have hr : ∀ j i, InStretch h j i →
      r i = if off (h j) i % 2 = 1 then third (c j) (s i) else c j := by
    intro j i hi
    rw [stretch_unique hm H hi (hJ i)]
  refine ⟨r, fun i ↦ ?_⟩
  have hi := hJ i
  generalize J i = j at hi
  have hodd := next_odd hm H hn hc hA j
  have hL := Cuts.off_lt (h j) (h (j + 1))
  have hi' : off (h j) i < off (h j) (h (j + 1)) := hi
  have hrot : off (h j) (finRotate n i) = off (h j) i + 1 := by
    rw [Cuts.off_rotate]
    split_ifs <;> omega
  rw [hr j i hi]
  by_cases hp : off (h j) i % 2 = 1
  · have hs : InStretch h j (finRotate n i) := by
      unfold InStretch
      omega
    have hsi := hmate j i (finRotate n i) (by omega) hs hp hrot
    rw [hr j _ hs, hrot]
    have hp' : ¬ (off (h j) i + 1) % 2 = 1 := by omega
    simp only [hp, hp', ↓reduceIte]
    have ht := third_ne (c j) (s i)
    exact ⟨ht.2, hsi ▸ ht.2, ht.1⟩
  · simp only [hp, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (off (h j) i) with h0 | h0
      · have : h j = i := Cuts.off_inj (r := h j) (by rw [h0, Cuts.off_self])
        rw [← this]
        exact (h1 j).symm
      · exact (hgap j i h0 hi).symm
    · by_cases hs : off (h j) i + 1 = off (h j) (h (j + 1))
      · have : finRotate n i = h (j + 1) := Cuts.off_inj (r := h j) (by rw [hrot, hs])
        rw [this, hr (j + 1) _ (stretch_self hm H _), Cuts.off_self]
        exact ⟨(h2 j).symm, h3 j⟩
      · have hs' : InStretch h j (finRotate n i) := by
          unfold InStretch
          omega
        have hp' : (off (h j) i + 1) % 2 = 1 := by omega
        rw [hr j _ hs', hrot]
        simp only [hp', ↓reduceIte]
        exact ⟨(hgap j _ (by omega) hs').symm, (third_ne _ _).1.symm⟩

end Row

end Missing
end PfaffianPermutation
end GraphPuzzles
