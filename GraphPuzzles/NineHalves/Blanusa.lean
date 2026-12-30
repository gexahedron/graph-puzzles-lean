module

public import GraphPuzzles.NineHalves.SharpGraph

@[expose] public section

/-! # The 18-vertex Blanuša snark

The construction is the k = 2 step of Goedgebeur, Mattiolo and
Mazzuoccolo, Section 4.1. The first coordinate identifies the Petersen
copy. In the first copy remove independent edges 4–0 and 5–7 at distance
one. The edge 0–5 witnesses that distance. In the second copy remove the
adjacent vertices 0 and 5. Attach the ends of the first removed edge to
the remaining neighbours of 0, and the ends of the other to those of 5.
-/

namespace GraphPuzzles.NineHalves

open LoopMultigraph

/-- All vertices in the first copy and the eight survivors in the second. -/
def blanusaKept (u : Bool × Fin 10) : Prop :=
  u.1 = false ∨ (u.2 ≠ 0 ∧ u.2 ≠ 5)

/-- The four new edges, listed from the first copy to the second. -/
def blanusaLink (a b : Fin 10) : Prop :=
  (a = 4 ∧ b = 1) ∨ (a = 0 ∧ b = 4) ∨ (a = 7 ∧ b = 8) ∨ (a = 5 ∧ b = 7)

/-- Adjacency on the surviving labels. Edges 4 and 10 of the Petersen
edge list are 4–0 and 5–7. -/
def blanusaAdj (u v : Bool × Fin 10) : Prop :=
  if u.1 = v.1 then
    ∃ e, (u.1 = true ∨ (e ≠ 4 ∧ e ≠ 10)) ∧ petersen.Joins e u.2 v.2
  else if u.1 = false then blanusaLink u.2 v.2 else blanusaLink v.2 u.2

/-- A vertex bijection onto the surviving labels preserving and reflecting
adjacency. The graph in the sharpness theorem is simple. -/
def IsBlanusa {V E : Type*} [Fintype V] [Fintype E] (G : LoopMultigraph V E) : Prop :=
  ∃ name : V → Bool × Fin 10, Function.Injective name ∧
    (∀ p, (∃ x, name x = p) ↔ blanusaKept p) ∧
    ∀ x y, (∃ e, G.Joins e x y) ↔ blanusaAdj (name x) (name y)

namespace Sharp

def name (v : V) : Bool × Fin 10 :=
  (decide (5 ≤ v.2.val), if v.1 then ![5,8,6,9,7,8,6,9,7] v.2
                          else ![0,1,2,3,4,1,2,3,4] v.2)

private theorem distinct_names : ∀ x y, name x = name y → x = y := by decide +kernel

private theorem covers : ∀ p, (∃ x, name x = p) ↔ blanusaKept p := by
  unfold blanusaKept
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem edges : ∀ x y, (∃ e, G.Joins e x y) ↔ blanusaAdj (name x) (name y) := by
  unfold blanusaAdj blanusaLink LoopMultigraph.Joins
  decide +kernel

theorem blanusa : IsBlanusa G :=
  ⟨name, fun {_ _} h ↦ distinct_names _ _ h, covers, edges⟩

end Sharp
end GraphPuzzles.NineHalves
