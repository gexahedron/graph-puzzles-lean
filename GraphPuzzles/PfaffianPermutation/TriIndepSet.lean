module

public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# Independent sets of the agreement graph

*Graph Puzzles IV.8*, Section 3, "Independent sets": without a common link, an independent set of
the agreement graph has at most `(n - 1) / 2` labels (`independent_card`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriIndep

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation BergeFulkersonPermutation.Cover

variable {n : ℕ}

/-- The slots strictly between `a` and `b`. -/
def arc (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun z ↦ 0 < off a z ∧ off a z < off a b

theorem off_lt (a b : Fin n) : off a b < n := Nat.mod_lt _ a.pos

theorem off_self (a : Fin n) : off a a = 0 := by simp [Basic.off_eq]

theorem off_pos {a b : Fin n} (h : a ≠ b) : 0 < off a b := by
  have h1 := Basic.val_ne h
  have := a.isLt
  rw [Basic.off_eq]
  split_ifs <;> omega

theorem off_inj {a b c : Fin n} (h : off a b = off a c) : b = c := by
  rw [← sh_off a b, h, sh_off]

theorem off_add {a b : Fin n} (h : a ≠ b) : off a b + off b a = n := by
  have h1 := Basic.val_ne h
  have := a.isLt
  have := b.isLt
  rw [Basic.off_eq, Basic.off_eq]
  split_ifs <;> omega

theorem arc_card (a b : Fin n) : (arc a b).card = off a b - 1 := by
  have e : arc a b = (Finset.Ioo 0 (off a b)).image (sh a) := by
    ext z
    simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_Ioo]
    constructor
    · exact fun h ↦ ⟨off a z, h, sh_off a z⟩
    · rintro ⟨k, hk, rfl⟩
      rwa [off_sh a (hk.2.trans (off_lt a b))]
  rw [e, Finset.card_image_of_injOn, Nat.card_Ioo, Nat.sub_zero]
  intro k hk l hl hkl
  simp only [Finset.coe_Ioo, Set.mem_Ioo] at hk hl
  exact (sh_inj a (hk.2.trans (off_lt a b)) (hl.2.trans (off_lt a b))).1 hkl

/-- If no slot of `T` lies strictly between `s x` and `t x`, for the indices `x` of `I` with
distinct slots `s x` of `T`, then these arcs are disjoint from each other and from `T`. -/
theorem row_count {I T : Finset (Fin n)} {s t : Fin n → Fin n} (hs : ∀ x ∈ I, s x ∈ T)
    (hinj : ∀ x ∈ I, ∀ y ∈ I, s x = s y → x = y)
    (hmin : ∀ x ∈ I, ∀ w ∈ T, w ≠ s x → off (s x) (t x) ≤ off (s x) w) :
    ∑ x ∈ I, (off (s x) (t x) - 1) + T.card ≤ n := by
  have e : ∑ x ∈ I, (off (s x) (t x) - 1) = (I.biUnion fun x ↦ arc (s x) (t x)).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ ↦ (arc_card _ _).symm
    · intro x hx y hy hxy
      have hne : s x ≠ s y := fun h ↦ hxy (hinj x hx y hy h)
      refine Finset.disjoint_left.2 ?_
      intro z h1 h2
      simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have h3 := h1.2.trans_le (hmin x hx _ (hs y hy) hne.symm)
      have h4 := h2.2.trans_le (hmin y hy _ (hs x hx) hne)
      have h5 := Basic.val_ne hne
      have h6 := h1.1
      have := (s x).isLt
      have := (s y).isLt
      have := z.isLt
      rw [Basic.off_eq, Basic.off_eq] at h3 h4
      rw [Basic.off_eq] at h6
      split_ifs at h3 h4 h6 <;> omega
  have hd : Disjoint (I.biUnion fun x ↦ arc (s x) (t x)) T := by
    rw [Finset.disjoint_left]
    intro w h1 hw
    simp only [arc, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨x, hx, h2, h3⟩ := h1
    have hne : w ≠ s x := by
      rintro rfl
      rw [off_self] at h2
      exact lt_irrefl _ h2
    exact absurd h3 (not_lt.2 (hmin x hx w hw hne))
  rw [e, ← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Three pairwise nonadjacent labels stand in opposite cyclic orders on the two rows. -/
theorem opposite (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {I : Finset (Fin n)}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ Agree π x y) {x y z : Fin n} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (h : off x y < off x z) :
    off (π y) (π x) < off (π y) (π z) := by
  have hsub : ∀ w ∈ ({x, y, z} : Finset (Fin n)), w ∈ I := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h0 : agreeCount π {x, y, z} = 0 := by
    unfold agreeCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hc
    rw [Finset.mem_product] at hp
    exact hI _ (hsub _ hp.1) _ (hsub _ hp.2) hc.2
  have h1 := triple n π hn x y z hxy hyz hxz
  rw [h0] at h1
  have h2 : ¬ off (π x) (π y) < off (π x) (π z) := fun h' ↦
    absurd (h1.1 ⟨fun _ ↦ h', fun _ ↦ h⟩) (by omega)
  have a := Basic.val_ne (π.injective.ne hxy)
  have b := Basic.val_ne (π.injective.ne hyz)
  have c := Basic.val_ne (π.injective.ne hxz)
  have := (π x).isLt
  have := (π y).isLt
  have := (π z).isLt
  rw [Basic.off_eq, Basic.off_eq] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- An independent set of the agreement graph has at most `(n - 1) / 2` labels. -/
theorem independent_card (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hc : NoCommonAdjacency π) {I : Finset (Fin n)} (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ Agree π x y) :
    2 * I.card < n := by
  rcases Nat.lt_or_ge I.card 2 with h2 | h2
  · omega
  have hex : ∀ x, ∃ y, x ∈ I → y ∈ I ∧ y ≠ x ∧ ∀ z ∈ I, z ≠ x → off x y ≤ off x z := by
    intro x
    by_cases hx : x ∈ I
    · have hne : (I.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
        omega
      obtain ⟨y, hy, hm⟩ := Finset.exists_min_image (I.erase x) (off x) hne
      rw [Finset.mem_erase] at hy
      exact ⟨y, fun _ ↦ ⟨hy.2, hy.1, fun z hz hzx ↦ hm z (Finset.mem_erase.2 ⟨hzx, hz⟩)⟩⟩
    · exact ⟨x, fun h ↦ absurd h hx⟩
  choose f hf using hex
  -- on the row `B` the label `x` follows `f x`
  have hB : ∀ x ∈ I, ∀ z ∈ I, z ≠ f x → off (π (f x)) (π x) ≤ off (π (f x)) (π z) := by
    intro x hx z hz hzf
    obtain ⟨h4, h5, h6⟩ := hf x hx
    by_cases hzx : z = x
    · rw [hzx]
    · have h7 : off x (f x) ≠ off x z := fun h ↦ hzf (off_inj h).symm
      exact (opposite π hn hI hx h4 hz h5.symm (Ne.symm hzf) (Ne.symm hzx)
        (lt_of_le_of_ne (h6 z hz hzx) h7)).le
  have hinj : ∀ x ∈ I, ∀ y ∈ I, f x = f y → x = y := by
    intro x hx y hy hxy
    have h4 := hB x hx y hy (hxy ▸ (hf y hy).2.1.symm)
    have h5 := hB y hy x hx (hxy ▸ (hf x hx).2.1.symm)
    rw [← hxy] at h5
    exact π.injective (off_inj (le_antisymm h4 h5))
  have rA := row_count (I := I) (T := I) (s := id) (t := f) (fun _ h ↦ h) (fun _ _ _ _ h ↦ h)
    fun x hx w hw hwx ↦ (hf x hx).2.2 w hw hwx
  have rB := row_count (I := I) (T := I.image π) (s := fun x ↦ π (f x)) (t := π)
    (fun x hx ↦ Finset.mem_image_of_mem _ (hf x hx).1)
    (fun x hx y hy h ↦ hinj x hx y hy (π.injective h))
    (by
      intro x hx w hw hwx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact hB x hx z hz fun h ↦ hwx (h ▸ rfl))
  rw [Finset.card_image_of_injective _ π.injective] at rB
  have hsum : ∑ _x ∈ I, 2 ≤ ∑ x ∈ I, ((off x (f x) - 1) + (off (π (f x)) (π x) - 1)) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨h4, h5, _⟩ := hf x hx
    have h7 := off_add (π.injective.ne h5)
    have h8 := off_pos h5.symm
    have h9 := off_pos (π.injective.ne h5)
    have h10 : off x (f x) % 2 ≠ off (π x) (π (f x)) % 2 := fun h ↦ hI x hx _ h4 ⟨h5.symm, h⟩
    have h11 : ¬ (off x (f x) = 1 ∧ off (π (f x)) (π x) = 1) := by
      rintro ⟨h12, h13⟩
      have e1 : finRotate n x = f x := by rw [finRotate_eq_sh, ← h12, sh_off]
      have e2 : finRotate n (π (f x)) = π x := by rw [finRotate_eq_sh, ← h13, sh_off]
      exact (hc x).2 (by rw [e1, e2])
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  simp only [id] at rA
  omega

end TriIndep
end PfaffianPermutation
end GraphPuzzles
