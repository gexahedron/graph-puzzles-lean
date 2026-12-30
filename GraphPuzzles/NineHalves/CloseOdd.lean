module

public import GraphPuzzles.NineHalves.Closures
public import GraphPuzzles.NineHalves.Cases

@[expose] public section

/-! # The edge and single vertex replacement of the triangle shore -/

namespace GraphPuzzles.NineHalves

def triWord (a : Pin) (v : Cell) : Pattern := ![a,opp a,v.right,v.left,v.spoke]

namespace Triangle

variable {α : Type*} [DecidableEq α] {X Y : Shore α} (s : Triangle X Y)

include s in
theorem fresh : X.t ∉ (X.row true).set := by simp [X.labels,s.left,X.split]

def rings (s : Triangle X Y) : Rings α (X.full.card+1) where
  row c := if c then (X.row true).snoc X.t s.fresh else X.row false
  set := insert X.t X.full
  length c := by cases c <;> simp [X.length,s.left]
  labels c := by cases c <;> ext x <;> simp [X.labels,s.left,or_comm]

theorem closure : Closure X s.rings {(true,X.t)} where
  bound c := by cases c <;> simp [X.length,s.left]
  agree c i hi := by
    cases c
    · rfl
    · exact (X.row true).snoc_get (hx := s.fresh) hi
  part c x := by cases c <;> simp [rings,X.labels,s.left,or_comm]
  disj c x := by cases c <;> simp [X.labels,s.left]; exact fun h e ↦ X.split (e ▸ h)

theorem boundary {w : Board α} (hw : s.rings.Valid w) :
    invert (X.out w) = triWord (opp (X.out w 0)) (w true X.t) := by
  have n0 : (X.row false).n = X.full.card+1 := by simp [X.length,s.left]
  have n1 : (X.row true).n = X.full.card := by simp [X.length,s.left]
  have he : (s.rings.row true).get (X.full.card+1-1) = X.t := by
    rw [Nat.add_sub_cancel]
    exact (congrArg (s.rings.row true).get n1.symm).trans ((X.row true).snoc_last _ s.fresh)
  have f := hw.wrap false
  rw [show X.full.card+1-1 = (X.row false).n-1 by omega,s.closure.last,s.closure.first] at f
  have r := hw.wrap true
  rw [he,s.closure.first] at r
  have l := hw.adj true ((X.row true).n-1) (by have := X.pos true; omega)
  rw [s.closure.last,Nat.sub_add_cancel (X.pos true),n1] at l
  rw [Nat.add_sub_cancel] at he
  rw [he] at l
  have t := hw.spoke X.t (Finset.mem_insert_self _ _)
  funext i
  fin_cases i
  · rfl
  · exact congrArg opp f
  · exact r.symm
  · exact (opp_swap l).symm
  · change opp (w X.J X.t).spoke = _
    rw [s.left]; exact (opp_swap t).symm

include s in
theorem big (hf : 1 < X.tau ∧ X.tau + 2 < (X.row X.J).n) : 5 < X.full.card+1 := by
  have h : X.tau % 2 = 1 := bit_true.mp s.p
  rw [X.long_n] at hf
  omega

end Triangle
end GraphPuzzles.NineHalves
