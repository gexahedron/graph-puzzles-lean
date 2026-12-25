module

public import GraphPuzzles.PrimitiveSnark.CompletionPetersen

@[expose] public section

/-!
# Finite facts about `P − {p, q}` and `P − p` used in the proof of Proposition 3.2

`pVs = {2, …, 9}` and `pEs = {1, …, 14}` are the vertices and edges of `F`.  The free ends of
`F` are the ends `(1, 0)`, `(6, 0)` (at `q = 1`) and `(4, 1)`, `(5, 0)` (at `p = 0`).  `P − p`
has the vertices `1, …, 9` and the edges `pmEs`; every nontrivial cut of it has at least two
edges.  All facts are checked by `decide`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

set_option maxRecDepth 100000

/-- The vertices of `F`. -/
def pVs : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9}

/-- The edges of `F`. -/
def pEs : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}

/-- The edges of `F` with both ends in `F`. -/
def pRest : Finset ℕ := {2, 3, 7, 8, 9, 10, 11, 12, 13, 14}

/-- The vertices of `P − p`. -/
def pmVs : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9}

/-- The edges of `P − p`. -/
def pmEs : Finset ℕ := {1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14}

theorem poleF_Vs' : poleF.Vs = pVs := poleF_Vs

theorem poleF_Es' : poleF.Es = pEs := poleF_Es

theorem pEs_eq : pEs = insert 1 (insert 4 (insert 5 (insert 6 pRest))) := by decide

theorem not_mem_pRest : 1 ∉ insert 4 (insert 5 (insert 6 pRest)) ∧ 4 ∉ insert 5 (insert 6 pRest) ∧
    5 ∉ insert 6 pRest ∧ 6 ∉ pRest := by decide

theorem pet_cases : ∀ m ∈ pEs, ∀ i : Fin 2, petersen.ends m i ∈ pVs ∨ (m = 1 ∧ i = 0) ∨
    (m = 6 ∧ i = 0) ∨ (m = 4 ∧ i = 1) ∨ (m = 5 ∧ i = 0) := by decide

theorem pet_rest : ∀ m ∈ pRest, ∀ i : Fin 2, petersen.ends m i ∈ pVs := by decide

theorem pet_ends_1_0 : petersen.ends 1 0 = 1 := rfl
theorem pet_ends_1_1 : petersen.ends 1 1 = 2 := rfl
theorem pet_ends_6_0 : petersen.ends 6 0 = 1 := rfl
theorem pet_ends_6_1 : petersen.ends 6 1 = 6 := rfl
theorem pet_ends_4_0 : petersen.ends 4 0 = 4 := rfl
theorem pet_ends_4_1 : petersen.ends 4 1 = 0 := rfl
theorem pet_ends_5_0 : petersen.ends 5 0 = 0 := rfl
theorem pet_ends_5_1 : petersen.ends 5 1 = 5 := rfl

theorem pet_some_end : ∀ m ∈ pEs, petersen.ends m 0 ∈ pVs ∨ petersen.ends m 1 ∈ pVs := by
  decide

theorem pet_loopless : ∀ m ∈ pEs, petersen.ends m 0 ≠ petersen.ends m 1 := by decide

theorem pet_simple : ∀ m ∈ pEs, ∀ m' ∈ pEs, m ≠ m' →
    ¬ ((petersen.ends m 0 = petersen.ends m' 0 ∧ petersen.ends m 1 = petersen.ends m' 1) ∨
      (petersen.ends m 0 = petersen.ends m' 1 ∧ petersen.ends m 1 = petersen.ends m' 0)) := by
  decide

theorem pet_degIn : ∀ v ∈ pVs, petersen.degIn pEs v = 3 := by decide

theorem pet_vertices : ∀ m ∈ pEs, ∀ i : Fin 2, petersen.ends m i < 10 := by decide

theorem pmEs_ends : ∀ m ∈ pmEs, ∀ i : Fin 2, petersen.ends m i ∈ pmVs := by decide

theorem pmEs_sub : pmEs ⊆ pEs := by decide

theorem pmVs_eq : pmVs = insert 1 pVs := by decide

/-- `P − p` is `2`-edge-connected. -/
theorem pm_two_cut : ∀ S ∈ pmVs.powerset, S.Nonempty → S ≠ pmVs →
    2 ≤ (pmEs.filter fun m ↦ ¬ (petersen.ends m 0 ∈ S ↔ petersen.ends m 1 ∈ S)).card := by
  decide

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
