module

public import GraphPuzzles.NineHalves.S13CutMain
public import GraphPuzzles.FrankPermutation.JBlockSplit

@[expose] public section

/-!
# The closures of the shores have no `3`-edge-colouring

A `3`-edge-colouring of the odd closure `permGraph σ` or of the even closure
`permGraph (capPerm ρ)` extends to `permGraph (joinPerm σ ρ)`. The spokes of the other shore all
receive one colour, and its two paths are coloured alternately with two colours. Both extensions
are made rim by rim: `JBlock.rim_extend` for the odd closure and `rim_fill` for the even one.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Clo

open LoopMultigraph RemovableCircuits Frank
open FrankPermutation (Reduces)
open FrankPermutation.JBlock (RimOK colourable_of_rims rims_of_colouring rim_extend exists_third)
open S13Cut (shorePos_inl)

variable {p q : ℕ}

/-! ### The spokes of the graph and of the even closure -/

theorem shorePos_inr_val (i : Fin q) : (shorePos p q (.inr i)).val = p + (q - 1 - i.val) := by
  have := i.isLt
  simp only [shorePos, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Fin.revPerm_apply,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_rev]
  omega

theorem joinPerm_shorePos (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (x : Fin p ⊕ Fin q) :
    joinPerm σ ρ (shorePos p q x) = shorePos p q (Equiv.sumCongr σ ρ x) := by
  simp only [joinPerm, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem joinPerm_symm_shorePos (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q))
    (x : Fin p ⊕ Fin q) : (joinPerm σ ρ).symm (shorePos p q x) =
      shorePos p q (Equiv.sumCongr σ.symm ρ.symm x) := by
  rw [Equiv.symm_apply_eq, joinPerm_shorePos]
  rcases x with i | i <;> simp

theorem reduces_join (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) :
    Reduces (joinPerm σ ρ) σ := fun i ↦ joinPerm_shorePos σ ρ (.inl i)

theorem capPerm_symm_castSucc (ρ : Equiv.Perm (Fin q)) (i : Fin q) :
    (capPerm ρ).symm i.castSucc = (ρ.symm i).castSucc := by
  have h : ∀ j : Fin q, finSumFinEquiv.symm j.castSucc = (Sum.inl j : Fin q ⊕ Fin 1) := fun j ↦ by
    rw [Equiv.symm_apply_eq]; rfl
  rw [Equiv.symm_apply_eq]
  simp only [capPerm, Equiv.trans_apply, h, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.apply_symm_apply]
  rfl

theorem capPerm_symm_last (ρ : Equiv.Perm (Fin q)) :
    (capPerm ρ).symm (Fin.last q) = Fin.last q := by
  have h : finSumFinEquiv.symm (Fin.last q) = (Sum.inr 0 : Fin q ⊕ Fin 1) := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [Equiv.symm_apply_eq]
  simp only [capPerm, Equiv.trans_apply, h]
  rfl

/-! ### The odd closure -/

/-- A `3`-edge-colouring of `O` gives one of `G`. -/
theorem colourable_of_odd (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (hp : 2 ≤ p)
    (hq : 0 < q) (he : q % 2 = 0) (h : IsColourable (permGraph σ)) :
    IsColourable (permGraph (joinPerm σ ρ)) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hA, hB⟩ := rims_of_colouring hp hc
  obtain ⟨γ, h1, h2⟩ : ∃ γ, γ ≠ c (.inl (false, ⟨p - 1, by omega⟩)) ∧
      γ ≠ c (.inl (true, ⟨p - 1, by omega⟩)) := exists_third _ _
  let z : Fin (p + q) → Fin 3 := fun i ↦ if hi : i.val < p then c (.inr ⟨i.val, hi⟩) else γ
  have hz : ∀ i : Fin p, z (Fin.castAdd q i) = c (.inr i) := fun i ↦ by
    simp only [z, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  have hz' : ∀ i, p ≤ i.val → z i = γ := fun i hi ↦ by
    simp only [z, not_lt.2 hi, ↓reduceDIte]
  have hR := reduces_join σ ρ
  obtain ⟨fA, hfA⟩ := rim_extend hp hq he hA h1 hz hz'
  obtain ⟨fB, hfB⟩ := rim_extend hp hq he hB h2 (G := fun i ↦ z ((joinPerm σ ρ).symm i))
    (fun i ↦ by rw [FrankPermutation.JBlock.Reduces.symm hR, hz]) fun i hi ↦ hz' _ (by
      have := FrankPermutation.JBlock.Reduces.lt_iff hR ((joinPerm σ ρ).symm i)
      rw [Equiv.apply_symm_apply] at this
      omega)
  exact colourable_of_rims (by omega) hfA hfB

/-! ### The even closure -/

/-- The colouring of a rim of the even closure extends through the odd shore. The colours of the
edges `e₂` and `e₁` are `f (q - 1)` and `f q`. -/
theorem rim_fill (hq : 2 ≤ q) (hp : p % 2 = 1) {f g : Fin (q + 1) → Fin 3} (h : RimOK f g)
    {G : Fin (p + q) → Fin 3} (hG : ∀ i, G (shorePos p q (.inl i)) = g (Fin.last q))
    (hG' : ∀ i, G (shorePos p q (.inr i)) = g i.castSucc) : ∃ F, RimOK F G := by
  -- the colours as functions of natural numbers
  obtain ⟨f', hf⟩ : ∃ f' : ℕ → Fin 3, ∀ i : Fin (q + 1), f i = f' i.val :=
    ⟨fun j ↦ f (Fin.ofNat (q + 1) j), fun i ↦ by simp⟩
  obtain ⟨g', hg⟩ : ∃ g' : ℕ → Fin 3, ∀ i : Fin (q + 1), g i = g' i.val :=
    ⟨fun j ↦ g (Fin.ofNat (q + 1) j), fun i ↦ by simp⟩
  have hstep : ∀ j < q, f' j ≠ f' (j + 1) ∧ f' j ≠ g' j ∧ f' j ≠ g' (j + 1) := by
    intro j hj
    have h1 := h ⟨j, by omega⟩
    have h2 : (finRotate (q + 1) ⟨j, by omega⟩).val = j + 1 := by
      rw [Tait.rotate_val]; simp only; split_ifs <;> omega
    rwa [hf, hf, hg, hg, h2] at h1
  have hlast : f' q ≠ f' 0 ∧ f' q ≠ g' q ∧ f' q ≠ g' 0 := by
    have h1 := h (Fin.last q)
    have h2 : (finRotate (q + 1) (Fin.last q)).val = 0 := by
      rw [Tait.rotate_val, Fin.val_last]; simp
    rwa [hf, hf, hg, hg, h2, Fin.val_last] at h1
  have hlow : ∀ i, i.val < p → G i = g' q := by
    intro i hi
    have h1 : i = shorePos p q (.inl ⟨i.val, hi⟩) := Fin.ext (by rw [shorePos_inl])
    rw [h1, hG, hg, Fin.val_last]
  have hhigh : ∀ i, p ≤ i.val → G i = g' (p + q - 1 - i.val) := by
    intro i hi
    have := i.isLt
    have h1 : i = shorePos p q (.inr ⟨p + q - 1 - i.val, by omega⟩) := Fin.ext (by
      rw [shorePos_inr_val]; simp only; omega)
    conv_lhs => rw [h1]
    rw [hG', hg, Fin.val_castSucc]
  have hq1 := hstep (q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hq1
  refine ⟨fun i ↦ if i.val < p then (if i.val % 2 = 0 then f' (q - 1) else f' q)
    else if i.val + 1 = p + q then f' q else f' (p + q - 2 - i.val), fun i ↦ ?_⟩
  have hi := i.isLt
  have hr := Tait.rotate_val i
  by_cases h1 : i.val + 1 < p
  · -- an edge of the path of the odd shore
    have h2 : (finRotate (p + q) i).val = i.val + 1 := by rw [hr]; split_ifs <;> omega
    have h3 : i.val < p := by omega
    simp only [hlow i h3, hlow _ (h2 ▸ h1), h2, h1, h3, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one i.val with h4 | h4
    · have h5 : (i.val + 1) % 2 ≠ 0 := by omega
      simp only [h4, h5, ↓reduceIte]
      exact ⟨hq1.1, hq1.2.2, hq1.2.2⟩
    · have h5 : (i.val + 1) % 2 = 0 := by omega
      simp only [h4, h5, one_ne_zero, ↓reduceIte]
      exact ⟨hq1.1.symm, hlast.2.1, hlast.2.1⟩
  by_cases h3 : i.val < p
  · -- the edge `e₂`
    have h2 : (finRotate (p + q) i).val = p := by rw [hr]; split_ifs <;> omega
    have h4 : i.val % 2 = 0 := by omega
    have h5 : ¬ p + 1 = p + q := by omega
    have h6 := hstep (q - 2) (by omega)
    rw [show q - 2 + 1 = q - 1 by omega] at h6
    simp only [hlow i h3, hhigh _ h2.ge, h2, h3, h4, h5, lt_irrefl, ↓reduceIte]
    rw [show p + q - 2 - p = q - 2 by omega, show p + q - 1 - p = q - 1 by omega]
    exact ⟨h6.1.symm, hq1.2.2, hq1.2.1⟩
  by_cases h4 : i.val + 1 = p + q
  · -- the edge `e₁`
    have h2 : (finRotate (p + q) i).val = 0 := by rw [hr]; split_ifs; rfl
    have h5 : 0 < p := by omega
    simp only [hhigh i (not_lt.1 h3), hlow _ (h2 ▸ h5), h2, h3, h4, h5, Nat.zero_mod, ↓reduceIte]
    rw [show p + q - 1 - i.val = 0 by omega]
    exact ⟨hq1.1.symm, hlast.2.2, hlast.2.1⟩
  · -- an edge of the path of the even shore
    have h2 : (finRotate (p + q) i).val = i.val + 1 := by rw [hr]; split_ifs; rfl
    have h5 : ¬ i.val + 1 < p := by omega
    have h6 := hstep (p + q - 2 - i.val) (by omega)
    rw [show p + q - 2 - i.val + 1 = p + q - 1 - i.val by omega] at h6
    simp only [hhigh i (not_lt.1 h3), hhigh _ (h2 ▸ not_lt.1 h5), h2, h3, h4, h5, ↓reduceIte]
    rw [show p + q - 1 - (i.val + 1) = p + q - 2 - i.val by omega]
    refine ⟨?_, h6.2.2, h6.2.1⟩
    split_ifs with h7
    · rw [show p + q - 2 - i.val = 0 by omega]
      exact hlast.1.symm
    · have h8 := hstep (p + q - 2 - (i.val + 1)) (by omega)
      rw [show p + q - 2 - (i.val + 1) + 1 = p + q - 2 - i.val by omega] at h8
      exact h8.1.symm

/-- A `3`-edge-colouring of `C` gives one of `G`. -/
theorem colourable_of_even (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (hp : p % 2 = 1)
    (hq : 2 ≤ q) (h : IsColourable (permGraph (capPerm ρ))) :
    IsColourable (permGraph (joinPerm σ ρ)) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hA, hB⟩ := rims_of_colouring (by omega) hc
  let z : Fin (p + q) → Fin 3 := fun i ↦
    ((shorePos p q).symm i).elim (fun _ ↦ c (.inr (Fin.last q))) fun j ↦ c (.inr j.castSucc)
  have hz : ∀ i, z (shorePos p q (.inl i)) = c (.inr (Fin.last q)) := fun i ↦ by
    simp only [z, Equiv.symm_apply_apply, Sum.elim_inl]
  have hz' : ∀ i, z (shorePos p q (.inr i)) = c (.inr i.castSucc) := fun i ↦ by
    simp only [z, Equiv.symm_apply_apply, Sum.elim_inr]
  obtain ⟨fA, hfA⟩ := rim_fill hq hp hA hz hz'
  obtain ⟨fB, hfB⟩ := rim_fill hq hp hB (G := fun i ↦ z ((joinPerm σ ρ).symm i))
    (fun i ↦ by
      rw [joinPerm_symm_shorePos, capPerm_symm_last]
      exact hz _)
    fun i ↦ by
      rw [joinPerm_symm_shorePos, capPerm_symm_castSucc]
      exact hz' _
  exact colourable_of_rims (by omega) hfA hfB

/-- **Closures**. -/
theorem fcClosuresStatement : FcClosuresStatement := by
  intro p q σ ρ h
  have h3 := h.three
  have h2 := h.two
  have hO : ¬ IsColourable (permGraph σ) := fun hc ↦
    h.snark (colourable_of_odd σ ρ (by omega) (by omega) (Nat.even_iff.1 h.even) hc)
  have hC : ¬ IsColourable (permGraph (capPerm ρ)) := fun hc ↦
    h.snark (colourable_of_even σ ρ (Nat.odd_iff.1 h.odd) h2 hc)
  have h5 := (S13Cut.fcReduceStatement p σ h3 hO).1.2
  have h5' := (S13Cut.fcReduceStatement (q + 1) (capPerm ρ) (by omega) hC).1.2
  exact ⟨hO, hC, by omega, by omega, h5, by omega⟩

end S13Clo
end NineHalves
end GraphPuzzles
