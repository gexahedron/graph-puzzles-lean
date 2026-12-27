module

public import GraphPuzzles.RemovableCircuits.BridgeIso
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# The model display on five spokes without a common adjacency is the Petersen display

The second rim visits the labels in an order in which consecutive labels are never adjacent on the
first rim, so consecutive labels differ by `2` throughout or by `-2` throughout.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (NoCommonAdjacency π) := by
  unfold NoCommonAdjacency
  infer_instance

/-- The vertex of the Petersen graph at a position: labels go to the outer circuit, and the second
rim to the inner pentagram, each position to the vertex with its label. -/
def petV (q : Fin 5 → Fin 5) (p : Bool × Fin 5) : Fin 10 :=
  if p.1 then ⟨5 + (q p.2).1, by omega⟩ else ⟨p.2.1, by omega⟩

/-- The edge of the Petersen graph at an edge of the model display. -/
def petE (q : Fin 5 → Fin 5) (x : (Bool × Fin 5) ⊕ Fin 5) : Fin 15 :=
  match x with
  | .inl p =>
    if p.1 then
      (if q (finRotate 5 p.2) = q p.2 + 2 then ⟨10 + (q p.2).1, by omega⟩
        else ⟨10 + (q (finRotate 5 p.2)).1, by omega⟩)
    else ⟨p.2.1, by omega⟩
  | .inr i => ⟨5 + i.1, by omega⟩

/-- The order of the labels on the second rim is one of the two pentagrams. -/
theorem pentagram : ∀ π : Equiv.Perm (Fin 5), NoCommonAdjacency π →
    ∃ a, (∀ j, π.symm j = a + 2 * j) ∨ (∀ j, π.symm j = a + 3 * j) := by
  decide +kernel

theorem petV_bijective : ∀ a : Fin 5, Function.Bijective (petV fun j ↦ a + 2 * j) ∧
    Function.Bijective (petV fun j ↦ a + 3 * j) := by
  decide +kernel

theorem petE_bijective : ∀ a : Fin 5, Function.Bijective (petE fun j ↦ a + 2 * j) ∧
    Function.Bijective (petE fun j ↦ a + 3 * j) := by
  decide +kernel

theorem petE_rim_joins : ∀ a : Fin 5, ∀ p : Bool × Fin 5,
    Joins petersen (petE (fun j ↦ a + 2 * j) (.inl p)) (petV (fun j ↦ a + 2 * j) p)
      (petV (fun j ↦ a + 2 * j) (p.1, finRotate 5 p.2)) ∧
    Joins petersen (petE (fun j ↦ a + 3 * j) (.inl p)) (petV (fun j ↦ a + 3 * j) p)
      (petV (fun j ↦ a + 3 * j) (p.1, finRotate 5 p.2)) := by
  decide +kernel

theorem petersen_spoke : ∀ i : Fin 5,
    Joins petersen ⟨5 + i.1, by omega⟩ ⟨i.1, by omega⟩ ⟨5 + i.1, by omega⟩ := by
  decide

theorem petE_mem_rim : ∀ a : Fin 5, ∀ x,
    (x ∈ permRim 5 ↔ petE (fun j ↦ a + 2 * j) x ∈ petersenRim) ∧
    (x ∈ permRim 5 ↔ petE (fun j ↦ a + 3 * j) x ∈ petersenRim) := by
  decide +kernel

/-- The model display with five spokes and no common adjacency is the standard Petersen display. -/
theorem exists_petersen_iso (π : Equiv.Perm (Fin 5)) (h : NoCommonAdjacency π) :
    ∃ f : EndpointIso (permGraph π) petersen,
      ∀ x, x ∈ permRim 5 ↔ f.edgeEquiv x ∈ petersenRim := by
  have key : ∀ q : Fin 5 → Fin 5, (∀ j, π.symm j = q j) → Function.Bijective (petV q) →
      Function.Bijective (petE q) →
      (∀ p : Bool × Fin 5, Joins petersen (petE q (.inl p)) (petV q p)
        (petV q (p.1, finRotate 5 p.2))) →
      (∀ x, x ∈ permRim 5 ↔ petE q x ∈ petersenRim) →
      ∃ f : EndpointIso (permGraph π) petersen,
        ∀ x, x ∈ permRim 5 ↔ f.edgeEquiv x ∈ petersenRim := by
    intro q hq hV hE hj hr
    refine ⟨isoOfJoins (petV q) hV (petE q) hE ?_, hr⟩
    rintro (⟨b, i⟩ | i)
    · exact hj (b, i)
    · have hi : q (π i) = i := by rw [← hq, Equiv.symm_apply_apply]
      have h1 : petV q (true, π i) = ⟨5 + i.1, by omega⟩ := by
        simp [petV, hi]
      change Joins petersen _ (petV q (false, i)) (petV q (true, π i))
      rw [h1]
      exact petersen_spoke i
  obtain ⟨a, ha | ha⟩ := pentagram π h
  · exact key _ ha (petV_bijective a).1 (petE_bijective a).1 (fun p ↦ (petE_rim_joins a p).1)
      (fun x ↦ (petE_mem_rim a x).1)
  · exact key _ ha (petV_bijective a).2 (petE_bijective a).2 (fun p ↦ (petE_rim_joins a p).2)
      (fun x ↦ (petE_mem_rim a x).2)

end Bridge
end RemovableCircuits
end GraphPuzzles
