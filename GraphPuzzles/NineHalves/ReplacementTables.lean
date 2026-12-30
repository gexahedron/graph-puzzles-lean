module

public import GraphPuzzles.NineHalves.CloseOdd
public import GraphPuzzles.NineHalves.CloseEven

@[expose] public section

/-! # The finite check at the replacement vertices

There are just eight choices per cell, two signs times four possible
matching states. The table keeps one of the two opposite words. Its
first column is the number of holes to realize in the other shore.
With two adjacent holes on the replacement we can use zero holes there.
-/

namespace GraphPuzzles.NineHalves.Replacement

abbrev Table := List (ℕ × Pattern)

def same (a b : Pattern) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3 && a 4 == b 4

theorem same_eq {a b : Pattern} (h : same a b = true) : a = b := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  funext t
  fin_cases t
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def covers (l : Table) (k : ℕ) (a : Pattern) : Bool :=
  l.any fun v ↦ v.1 == k && (same a v.2 || same a (invert v.2))

theorem lift {α : Type*} [DecidableEq α] [Fintype α] {Y : Shore α} {l : Table} {k : ℕ}
    {a : Pattern} (hl : ∀ v ∈ l, Y.Lift v.1 v.2) (ha : covers l k a = true) : Y.Lift k a := by
  obtain ⟨⟨j,b⟩,hmem,h⟩ := List.any_eq_true.mp ha
  have hh : Y.Lift j b := hl _ hmem
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
  obtain ⟨rfl,h|h⟩ := h
  · rw [same_eq h]; exact hh
  · rw [same_eq h]; exact hh.neg

def oddTable : Table :=
  [(0,two 2 3),(0,two 2 4),(0,two 3 4),
   (0,four 2 0),(0,four 2 1),(0,four 3 0),(0,four 3 1),(0,four 4 0),(0,four 4 1),
   (1,uniform 2 3 4),
   (1,allFive true false true true true),(1,allFive true false false false false)]

def evenTable : Table :=
  [(0,two 0 2),(0,two 0 3),(0,two 2 4),(0,two 3 4),
   (0,four 0 1),(0,four 0 4),(0,four 2 1),(0,four 2 3),
   (0,four 3 1),(0,four 3 2),(0,four 4 0),(0,four 4 1),
   (1,uniform 2 0 4),(1,uniform 3 0 4),
   (1,minor 1 0 2),(1,minor 1 0 3),(1,minor 1 2 4),(1,minor 1 3 4),
   (1,uniform 0 2 3),(1,uniform 2 3 4),
   (1,allFive true false true true true),(1,allFive true false false false true),
   (1,allFive false false true true false)]

def state (b : Bool) (i : Fin 4) : Cell := ⟨b,decide (i = 1),decide (i = 2),decide (i = 3)⟩

theorem state_complete {v : Cell} (h : v.wt ≤ 1) : ∃ b i, v = state b i := by
  obtain ⟨b,x,y,z⟩ := v
  refine ⟨b,?_⟩
  cases x <;> cases y <;> cases z <;>
    first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | simp [Cell.wt] at h

theorem odd (a : Pin) {v : Cell} (hv : v.wt ≤ 1) :
    covers oddTable (cost v%2) (triWord a v) = true := by
  obtain ⟨b,i,rfl⟩ := state_complete hv
  revert a b i
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem even {u v w : Cell} (hu : u.wt ≤ 1) (hv : v.wt ≤ 1) (hw : w.wt ≤ 1)
    (huv : u.left = opp v.right) (hvw : v.spoke = opp w.spoke)
    (huw : u.wt = 0 → w.wt = 0 → u.z ≠ w.z) :
    covers evenTable ((cost u+cost v+cost w)%2) (pathWord u v w) = true := by
  obtain ⟨a,i,rfl⟩ := state_complete hu
  obtain ⟨b,j,rfl⟩ := state_complete hv
  obtain ⟨c,k,rfl⟩ := state_complete hw
  clear hu hv hw
  revert a i b j c k
  decide +kernel

end GraphPuzzles.NineHalves.Replacement
