module

public import GraphPuzzles.PfaffianPermutation.StatementsCircuit
public import GraphPuzzles.PfaffianPermutation.MissingRow

@[expose] public section

/-!
# Mates on one row

The slots `h 0, …, h m` of the anchors cut a row into stretches of odd length; the slots of each
gap are paired into dominoes. For the row `B` take `h j = π (f (q j))`: then `MateB π f q x y` is
`MateA h (π x) (π y)` by definition.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Circuit

open RemovableCircuits BergeFulkersonPermutation Missing

variable {n m : ℕ} {h : Fin (m + 1) → Fin n}

theorem mate_rotate {a b : Fin n} (hab : MateA h a b) : finRotate n a = b := by
  obtain ⟨j, -, -, -, h4⟩ := hab
  have h5 := Cuts.off_lt (h j) b
  apply Cuts.off_inj (r := h j)
  rw [Cuts.off_rotate, h4]
  split_ifs <;> omega

theorem mates_link {a b : Fin n} (hab : MatesA h a b) : Link a b :=
  hab.imp mate_rotate mate_rotate

theorem mates_symm {a b : Fin n} (hab : MatesA h a b) : MatesA h b a := hab.symm

variable (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))

include hm H in
theorem not_range {j : Fin (m + 1)} {a : Fin n} (ha : InGapA h j a) : a ∉ Set.range h := by
  rintro ⟨k, rfl⟩
  exact gap_ne hm H ha.1 ha.2

include hm H in
theorem mates_out {a b : Fin n} (hab : MatesA h a b) :
    a ∉ Set.range h ∧ b ∉ Set.range h ∧ a ≠ b := by
  rcases hab with ⟨j, h1, h2, -, h4⟩ | ⟨j, h1, h2, -, h4⟩
  · refine ⟨not_range hm H h1, not_range hm H h2, ?_⟩
    rintro rfl
    omega
  · refine ⟨not_range hm H h2, not_range hm H h1, ?_⟩
    rintro rfl
    omega

include hm H in
theorem mates_unique {a b c : Fin n} (hb : MatesA h a b) (hc : MatesA h a c) : b = c := by
  rcases hb with ⟨j, h1, h2, h3, h4⟩ | ⟨j, h1, h2, h3, h4⟩ <;>
  rcases hc with ⟨k, k1, k2, k3, k4⟩ | ⟨k, k1, k2, k3, k4⟩
  · obtain rfl := stretch_unique hm H h1.2 k1.2
    exact Cuts.off_inj (h4.trans k4.symm)
  · obtain rfl := stretch_unique hm H h1.2 k2.2
    omega
  · obtain rfl := stretch_unique hm H h2.2 k1.2
    omega
  · obtain rfl := stretch_unique hm H h2.2 k2.2
    exact Cuts.off_inj (r := h j) (by omega)

include hm H in
theorem mates_exists (hodd : ∀ j, off (h j) (h (j + 1)) % 2 = 1) {a : Fin n}
    (ha : a ∉ Set.range h) : ∃ b, MatesA h a b := by
  obtain ⟨j, hj⟩ := stretch_exists hm H a
  have hj' : off (h j) a < off (h j) (h (j + 1)) := hj
  have h0 : 0 < off (h j) a := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ha ⟨j, ?_⟩
    exact Cuts.off_inj (r := h j) (by rw [h0, Cuts.off_self])
  have hL := Cuts.off_lt (h j) (h (j + 1))
  have ho := hodd j
  by_cases hp : off (h j) a % 2 = 1
  · have h1 : off (h j) (finRotate n a) = off (h j) a + 1 := by
      rw [Cuts.off_rotate]
      split_ifs <;> omega
    exact ⟨finRotate n a, Or.inl ⟨j, ⟨h0, hj⟩, ⟨by omega, by omega⟩, hp, h1⟩⟩
  · have h1 := Cuts.off_rotate (h j) ((finRotate n).symm a)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : off (h j) a = off (h j) ((finRotate n).symm a) + 1 := by
      split_ifs at h1 <;> omega
    exact ⟨(finRotate n).symm a, Or.inr ⟨j, ⟨by omega, by omega⟩, ⟨h0, hj⟩, by omega, h2⟩⟩

end Circuit
end PfaffianPermutation
end GraphPuzzles
