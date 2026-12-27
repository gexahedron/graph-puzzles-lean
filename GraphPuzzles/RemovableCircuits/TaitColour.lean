module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.WeightedBasic

@[expose] public section

/-!
# Proper three-edge-colourings of the model display and layer covers

A proper colouring of the edges by three colours gives three layers: for a colour `a`, the rim
edges of colour `a` and the spokes of the other two colours (the symmetric difference of the spoke
matching with the colour class).  The layers have degrees zero or two and contain every rim edge
once and every spoke twice.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tait

open LoopMultigraph

variable {n : ℕ}

/-- The three edges at a vertex of the model display. -/
theorem degreeIn_eq (π : Equiv.Perm (Fin n)) (H : Finset (PermEdge n)) (x : Bool × Fin n) :
    (permGraph π).degreeIn H x =
      (if Sum.inl x ∈ H then 1 else 0) +
      (if Sum.inl (x.1, (finRotate n).symm x.2) ∈ H then 1 else 0) +
      (if Sum.inr (lab π x) ∈ H then 1 else 0) := by
  have key : ∀ e : PermEdge n,
      (∑ i : Fin 2, if (permGraph π).endAt e i = x then 1 else 0) =
      (if e = Sum.inl x then 1 else 0) +
      (if e = Sum.inl (x.1, (finRotate n).symm x.2) then 1 else 0) +
      (if e = Sum.inr (lab π x) then 1 else 0) := by
    obtain ⟨b, i⟩ := x
    rintro (⟨b', j⟩ | j)
    · rw [Fin.sum_univ_two]
      change (if (b', j) = (b, i) then 1 else 0) +
        (if (b', finRotate n j) = (b, i) then 1 else 0) = _
      simp only [Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, ite_false, Equiv.eq_symm_apply,
        add_zero]
    · rw [Fin.sum_univ_two]
      change (if (false, j) = (b, i) then 1 else 0) + (if (true, π j) = (b, i) then 1 else 0) = _
      cases b <;> simp [lab, Equiv.eq_symm_apply]
  simp only [degreeIn, Finset.card_filter, Finset.sum_product]
  rw [Finset.sum_congr rfl fun e _ ↦ key e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']

/-- A proper colouring of the edges of the model display by three colours. -/
structure IsColouring (π : Equiv.Perm (Fin n)) (col : PermEdge n → Fin 3) : Prop where
  rim : ∀ x : Bool × Fin n, col (Sum.inl (x.1, (finRotate n).symm x.2)) ≠ col (Sum.inl x)
  out : ∀ x : Bool × Fin n, col (Sum.inl x) ≠ col (Sum.inr (lab π x))
  into : ∀ x : Bool × Fin n,
    col (Sum.inl (x.1, (finRotate n).symm x.2)) ≠ col (Sum.inr (lab π x))

/-- The rim edges of colour `a` and the spokes of the other colours. -/
def layer (col : PermEdge n → Fin 3) (a : Fin 3) : Finset (PermEdge n) :=
  Finset.univ.filter fun e ↦ (col e = a) = (e.isLeft = true)

theorem inl_mem {col : PermEdge n → Fin 3} {a : Fin 3} {x : Bool × Fin n} :
    Sum.inl x ∈ layer col a ↔ col (Sum.inl x) = a := by simp [layer]

theorem inr_mem {col : PermEdge n → Fin 3} {a : Fin 3} {j : Fin n} :
    Sum.inr j ∈ layer col a ↔ col (Sum.inr j) ≠ a := by simp [layer]

theorem degree_count : ∀ p q r a : Fin 3, q ≠ p → p ≠ r → q ≠ r →
    ((if p = a then 1 else 0) + (if q = a then 1 else 0) + (if r ≠ a then 1 else 0) = 0 ∨
      (if p = a then 1 else 0) + (if q = a then 1 else 0) + (if r ≠ a then 1 else 0) = 2) := by
  decide

theorem count_eq : ∀ p : Fin 3,
    ([0, 1, 2].filter fun a : Fin 3 ↦ decide (p = a)).length = 1 := by decide

theorem count_ne : ∀ p : Fin 3,
    ([0, 1, 2].filter fun a : Fin 3 ↦ decide (p ≠ a)).length = 2 := by decide

/-- The three layers of a proper colouring form a layer cover. -/
theorem isLayerCover {π : Equiv.Perm (Fin n)} {col : PermEdge n → Fin 3}
    (h : IsColouring π col) : IsLayerCover π none ([0, 1, 2].map (layer col)) where
  regular := by
    intro H hH x
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hH
    rw [degreeIn_eq]
    simp only [inl_mem, inr_mem]
    exact degree_count _ _ _ a (h.rim x) (h.out x) (h.into x)
  rim := by
    intro x
    rw [List.filter_map, List.length_map, ← count_eq (col (Sum.inl x))]
    simp only [Function.comp_def, inl_mem]
  spoke := by
    intro j
    rw [List.filter_map, List.length_map]
    simp only [Function.comp_def, inr_mem, reduceCtorEq, ite_false]
    exact count_ne _

/-- A display with a proper colouring has a removable circuit. -/
theorem removable_of_colouring (hL : LayerCoverStatement) (hF : FullCoverStatement) (h3 : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} {col : PermEdge n → Fin 3} (h : IsColouring π col) :
    PermRemovable π := by
  obtain ⟨F, hF', -⟩ := hL n π none _ (isLayerCover h)
  exact hF n π F h3 hF'

end Tait
end RemovableCircuits
end GraphPuzzles
