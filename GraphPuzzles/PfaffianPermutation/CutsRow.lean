module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.RemovableCircuits.TaitMain

@[expose] public section

/-!
# One row with nine anchors

`RowOK h`: the slots `h 0, …, h 8` stand in this cyclic order on a row, and the offset of `h j`
from `h 0` has the parity of `j`. This holds for both rows of a copy of `H_{9b}`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem off_eq (r i : Fin n) :
    off r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val := Tait.offset_eq r i

theorem off_lt (r i : Fin n) : off r i < n := Tait.offset_lt r i

theorem off_self (r : Fin n) : off r r = 0 := Tait.offset_eq_zero.mpr rfl

theorem off_rotate (r i : Fin n) :
    off r (finRotate n i) = if off r i + 1 = n then 0 else off r i + 1 := Tait.offset_rotate r i

theorem off_inj {r i j : Fin n} (h : off r i = off r j) : i = j := by
  have h1 := r.isLt
  have h2 := i.isLt
  have h3 := j.isLt
  rw [off_eq, off_eq] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem off_add {r i j : Fin n} (h : off r i < off r j) : off r j = off r i + off i j := by
  have h1 := r.isLt
  have h2 := i.isLt
  have h3 := j.isLt
  rw [off_eq, off_eq] at h
  rw [off_eq, off_eq, off_eq]
  split_ifs at h ⊢ <;> omega

/-- The distance from a member of an alternating set forwards to the next member is odd. -/
theorem off_odd (hn : n % 2 = 1) {T : Finset (Fin n)} (hT : T.card % 2 = 1) (hA : AltRow T)
    {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hno : ∀ z ∈ T, 0 < off x z → ¬ off x z < off x y) : off x y % 2 = 1 := by
  have h1 := x.isLt
  have h2 := y.isLt
  rcases lt_or_gt_of_ne hxy with h | h
  · have h0 : (T.filter fun z ↦ x < z ∧ z < y) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro z hz ⟨hxz, hzy⟩
      have := hno z hz
      rw [Fin.lt_def] at h hxz hzy
      rw [off_eq, off_eq] at this
      split_ifs at this <;> omega
    have := hA x hx y hy h
    rw [h0, Finset.card_empty] at this
    rw [Fin.lt_def] at h
    rw [off_eq]
    split_ifs <;> omega
  · have h0 : (T.filter fun z ↦ y < z ∧ z < x) = (T.erase x).erase y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hz, h3, h4⟩
        exact ⟨h3.ne', h4.ne, hz⟩
      · rintro ⟨h3, h4, hz⟩
        have := hno z hz
        have h5 := z.isLt
        rw [Fin.lt_def] at h ⊢
        rw [Fin.lt_def]
        have h3' : z.val ≠ y.val := fun h ↦ h3 (Fin.ext h)
        have h4' : z.val ≠ x.val := fun h ↦ h4 (Fin.ext h)
        rw [off_eq, off_eq] at this
        refine ⟨hz, ?_⟩
        split_ifs at this <;> omega
    have := hA y hy x hx h
    have h3 : 0 < (T.erase x).card := Finset.card_pos.mpr ⟨y, Finset.mem_erase.mpr ⟨h.ne, hy⟩⟩
    rw [h0, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.ne, hy⟩)] at this
    rw [Finset.card_erase_of_mem hx] at this h3
    rw [Fin.lt_def] at h
    rw [off_eq]
    split_ifs <;> omega

/-- The order and the parities of the nine anchors on a row. -/
structure RowOK (h : Fin 9 → Fin n) : Prop where
  mono : StrictMono fun j : Fin 9 ↦ off (h 0) (h j)
  par : ∀ j : Fin 9, off (h 0) (h j) % 2 = j.val % 2

theorem rowOK_of (hn : n % 2 = 1) {h : Fin 9 → Fin n}
    (hm : StrictMono fun j : Fin 9 ↦ off (h 0) (h j)) (hc : (Finset.univ.image h).card % 2 = 1)
    (hA : AltRow (Finset.univ.image h)) : RowOK h := by
  refine ⟨hm, ?_⟩
  have key : ∀ k : ℕ, ∀ hk : k < 9, off (h 0) (h ⟨k, hk⟩) % 2 = k % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      change off (h 0) (h 0) % 2 = _
      rw [off_self]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : off (h 0) (h ⟨k, by omega⟩) < off (h 0) (h ⟨k + 1, hk⟩) :=
        hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have h2 : off (h ⟨k, by omega⟩) (h ⟨k + 1, hk⟩) % 2 = 1 := by
        refine off_odd hn hc hA (Finset.mem_image_of_mem h (Finset.mem_univ _))
          (Finset.mem_image_of_mem h (Finset.mem_univ _)) ?_ ?_
        · intro heq
          rw [heq] at hlt
          exact lt_irrefl _ hlt
        · intro z hz hpos hz'
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
          rcases lt_trichotomy j ⟨k, by omega⟩ with hj | hj | hj
          · have h3 : off (h 0) (h j) < off (h 0) (h ⟨k, by omega⟩) := hm hj
            have h4 := off_add hlt
            have h5 := off_add h3
            have h6 := off_lt (h 0) (h ⟨k + 1, hk⟩)
            have h7 : off (h ⟨k, by omega⟩) (h j) + off (h j) (h ⟨k, by omega⟩) = n := by
              have hne : (h j).val ≠ (h ⟨k, by omega⟩).val := by
                intro heq
                rw [Fin.ext heq] at h3
                exact lt_irrefl _ h3
              have h8 := (h j).isLt
              have h9 := (h ⟨k, by omega⟩).isLt
              rw [off_eq, off_eq]
              split_ifs <;> omega
            omega
          · rw [hj, off_self] at hpos
            exact lt_irrefl _ hpos
          · have h3 : off (h 0) (h ⟨k, by omega⟩) < off (h 0) (h j) := hm hj
            have h4 := off_add hlt
            have h5 := off_add h3
            have h6 : off (h 0) (h j) < off (h 0) (h ⟨k + 1, hk⟩) := by omega
            have h7 := hm.lt_iff_lt.mp h6
            rw [Fin.lt_def] at hj h7
            simp only at hj h7
            omega
      rw [off_add hlt]
      omega
  exact fun j ↦ key j.val j.isLt

namespace RowOK

variable {h : Fin 9 → Fin n}

theorem inj (H : RowOK h) : Function.Injective h :=
  fun _ _ hij ↦ H.mono.injective (congrArg (off (h 0)) hij)

/-- An anchor whose successor is an anchor is followed by the next anchor. -/
theorem next (H : RowOK h) {j k : Fin 9} (hjk : finRotate n (h j) = h k) : k = j + 1 := by
  have h1 := off_rotate (h 0) (h j)
  rw [hjk] at h1
  have hj := j.isLt
  have hk := k.isLt
  have hlt := off_lt (h 0) (h 8)
  have hv : (j + 1).val = (j.val + 1) % 9 := by
    rw [Fin.val_add]
    rfl
  split_ifs at h1 with h2
  · have hk0 : k = 0 := H.mono.injective (h1.trans (off_self _).symm)
    have hj8 : ¬ j < 8 := by
      intro h3
      have := H.mono h3
      simp only at this
      omega
    rw [Fin.lt_def, show (8 : Fin 9).val = 8 from rfl] at hj8
    apply Fin.ext
    rw [hv, hk0, show j.val = 8 by omega]
    rfl
  · have h3 : j < k := H.mono.lt_iff_lt.mp (show off (h 0) (h j) < off (h 0) (h k) by omega)
    rw [Fin.lt_def] at h3
    have h4 : ¬ (⟨j.val + 1, by omega⟩ : Fin 9) < k := by
      intro h5
      have h6 := H.mono h5
      have h7 := H.mono (show j < ⟨j.val + 1, by omega⟩ from Fin.lt_def.mpr (Nat.lt_succ_self _))
      simp only at h6 h7
      omega
    rw [Fin.lt_def] at h4
    simp only at h4
    apply Fin.ext
    rw [hv]
    omega

/-- An unoccupied gap is an edge of the row. -/
theorem rotate_of_off {a b : Fin n} (hab : off a b = 1) : finRotate n a = b := by
  have h0 := off_rotate a a
  have h1 := off_lt a b
  rw [off_self] at h0
  apply off_inj (r := a)
  rw [h0, hab]
  split_ifs <;> omega

end RowOK

/-- The two rows of a copy of `H_{9b}`. -/
def row (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (b : Bool) (k : Fin 9) : Fin n :=
  if b then π (f (rowB9b k)) else f k

theorem row_ok (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n}
    (hR : Reads π f rowB9b) (hS : IsSupport π (Finset.univ.image f)) (b : Bool) :
    RowOK (row π f b) := by
  obtain ⟨hA, hB⟩ := hR
  obtain ⟨hc, hSA, hSB⟩ := hS
  cases b
  · exact rowOK_of hn hA hc hSA
  · have himg : Finset.univ.image (row π f true) = (Finset.univ.image f).image π := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, row,
        ↓reduceIte]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨j, rfl⟩ := (by decide : Function.Surjective rowB9b) k
        exact ⟨j, rfl⟩
    refine rowOK_of hn hB ?_ ?_
    · rw [himg, Finset.card_image_of_injective _ π.injective]
      exact hc
    · rw [himg]
      exact hSB

end Cuts
end PfaffianPermutation
end GraphPuzzles
