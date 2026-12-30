module

public import GraphPuzzles.NineHalves.S13CutBasic
public import Mathlib.GroupTheory.Perm.Finite

@[expose] public section

/-!
# The numbering of the vertices at a four-cut

Both rims are rotated so that the common interval occupies the first positions. The permutation of
the spokes then preserves the set of the first `p` positions, and so it is a `joinPerm σ ρ`.
The two other contract theorems of the lane, `fcBasicStatement` and `fcReduceStatement`, are in
`S13CutBasic.lean`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Cut

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation
open FrankPermutation (CommonInterval IsInterval over)
open FrankPermutation.JBlock (mem_over_false mem_over_true card_interval off_eq off_lt)

variable {n : ℕ}

/-- The rotation of a rim that moves the position `s` to the position `0`. -/
def turn (s : Fin n) : Equiv.Perm (Fin n) where
  toFun i := ⟨off s i, off_lt s i⟩
  invFun k := sh s k.val
  left_inv i := Cover.sh_off s i
  right_inv k := Fin.ext (Cover.off_sh s k.isLt)

theorem turn_val (s i : Fin n) : (turn s i).val = off s i := rfl

theorem turn_rotate (s i : Fin n) : turn s (finRotate n i) = finRotate n (turn s i) := by
  have hs := s.isLt
  have hi := i.isLt
  rw [Fin.ext_iff, Tait.rotate_val, turn_val, turn_val, off_eq, off_eq, Tait.rotate_val]
  split_ifs <;> omega

/-- Rotating the rims gives an isomorphic model display. -/
def turnIso (π : Equiv.Perm (Fin n)) (s t : Fin n) :
    EndpointIso (permGraph π) (permGraph ((turn s).symm.trans (π.trans (turn t)))) where
  vertexEquiv := Equiv.prodShear (Equiv.refl Bool) fun b ↦ if b then turn t else turn s
  edgeEquiv := Equiv.sumCongr
    (Equiv.prodShear (Equiv.refl Bool) fun b ↦ if b then turn t else turn s) (turn s)
  endEquiv _ := Equiv.refl _
  map_endAt := by
    rintro (⟨b, i⟩ | i) k
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · rfl
      · cases b
        · exact Prod.ext rfl (turn_rotate s i)
        · exact Prod.ext rfl (turn_rotate t i)
    · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · rfl
      · refine Prod.ext rfl ?_
        change turn t (π i) = turn t (π ((turn s).symm (turn s i)))
        rw [Equiv.symm_apply_apply]

theorem shorePos_inl {p q : ℕ} (i : Fin p) : (shorePos p q (.inl i)).val = i.val := by
  simp [shorePos]

theorem shorePos_inr {p q : ℕ} (i : Fin q) : p ≤ (shorePos p q (.inr i)).val := by
  simp [shorePos]

/-- A permutation that preserves the set of the first `p` positions is a `joinPerm`. -/
theorem exists_join {p q : ℕ} (τ : Equiv.Perm (Fin (p + q)))
    (h : ∀ i, i.val < p → (τ i).val < p) :
    ∃ (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)), joinPerm σ ρ = τ := by
  let κ : Equiv.Perm (Fin p ⊕ Fin q) := (shorePos p q).trans (τ.trans (shorePos p q).symm)
  have hκ : Set.MapsTo κ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have h1 := h (shorePos p q (.inl i)) (by rw [shorePos_inl]; exact i.isLt)
    have h2 : shorePos p q (κ (.inl i)) = τ (shorePos p q (.inl i)) :=
      (shorePos p q).apply_symm_apply _
    rw [← h2] at h1
    rcases hx : κ (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · rw [hx] at h1
      have := shorePos_inr (p := p) j
      omega
  obtain ⟨⟨σ, ρ⟩, h1⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hκ
  refine ⟨σ, ρ, Equiv.ext fun i ↦ ?_⟩
  have h2 : Equiv.sumCongr σ ρ = κ := h1
  unfold joinPerm
  rw [h2]
  simp [κ]

/-- The numbering of the vertices in Section 9. -/
theorem fcNumberStatement : FcNumberStatement := by
  rintro n π I ⟨⟨s, l, h0, hl, hs⟩, t, l', h0', hl', ht⟩
  have hc := card_interval hl.le hs
  have hc' := card_interval hl'.le ht
  rw [Finset.card_image_of_injective _ π.injective, hc] at hc'
  subst hc'
  obtain ⟨q, rfl⟩ : ∃ q, n = l + q := ⟨n - l, by omega⟩
  obtain ⟨σ, ρ, h⟩ := exists_join ((turn s).symm.trans (π.trans (turn t))) fun i hi ↦ by
    change off t (π ((turn s).symm i)) < l
    refine (ht _).1 (Finset.mem_image_of_mem _ ((hs _).2 ?_))
    rwa [← turn_val, Equiv.apply_symm_apply]
  suffices hf : ∃ f : EndpointIso (permGraph π) (permGraph (joinPerm σ ρ)),
      ∀ v, v ∈ over π I ↔ f.vertexEquiv v ∈ oddShore l q by
    obtain ⟨f, hf⟩ := hf
    exact ⟨l, q, σ, ρ, f, hc.symm, rfl, hf⟩
  rw [h]
  refine ⟨turnIso π s t, ?_⟩
  rintro ⟨b, i⟩
  unfold oddShore
  rw [Finset.mem_filter]
  cases b
  · rw [mem_over_false, hs]
    exact (and_iff_right (Finset.mem_univ _)).symm
  · rw [mem_over_true, ht]
    exact (and_iff_right (Finset.mem_univ _)).symm

end S13Cut
end NineHalves
end GraphPuzzles
