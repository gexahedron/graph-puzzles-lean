module

public import GraphPuzzles.NineHalves.Closures
public import GraphPuzzles.NineHalves.Cases

@[expose] public section

/-! # The three-vertex path replacement of the square shore -/

namespace GraphPuzzles.NineHalves

def pathWord (u v w : Cell) : Pattern := ![u.right,v.left,w.right,w.left,u.spoke]

namespace Square

variable {α : Type*} [DecidableEq α] {X Y : Shore α} (s : Square X Y)
  {x : α} (hx : x ∉ (X.row true).set)

include s hx in
theorem unused : x ∉ X.full ∧ x ≠ X.t := by simpa [X.labels,s.left] using hx

include s hx in
theorem fresh : x ∉ (X.row false).set := by simp [X.labels,s.left,(s.unused hx).1]

theorem fresh_t : X.t ∉ ((X.row false).snoc x (s.fresh hx)).set := by
  simp [X.labels,s.left,X.split,Ne.symm (s.unused hx).2]

def rings (s : Square X Y) {x : α} (hx : x ∉ (X.row true).set) : Rings α (X.full.card+2) where
  row c := if c then (X.row true).snoc x hx else
    ((X.row false).snoc x (s.fresh hx)).snoc X.t (s.fresh_t hx)
  set := insert x (insert X.t X.full)
  length c := by cases c <;> simp [X.length,s.left]
  labels c := by cases c <;> ext v <;> simp [X.labels,s.left,or_comm,or_left_comm]

def extra (X : Shore α) (x : α) : Finset (Bool × α) := {(false,X.t),(false,x),(true,x)}

theorem closure : Closure X (s.rings hx) (extra X x) where
  bound c := by cases c <;> simp [X.length,s.left]
  agree c i hi := by
    cases c
    · exact (((X.row false).snoc _ (s.fresh hx)).snoc_get (hx := s.fresh_t hx)
        (Nat.lt_succ_of_lt hi)).trans ((X.row false).snoc_get (hx := s.fresh hx) hi)
    · exact (X.row true).snoc_get (hx := hx) hi
  part c v := by
    cases c <;> simp [rings,extra,X.labels,s.left,or_comm,or_assoc]
  disj c v := by
    cases c <;> simp [extra,X.labels,s.left]
    · intro hv
      exact ⟨fun h ↦ X.split (h ▸ hv),fun h ↦ (s.unused hx).1 (h ▸ hv)⟩
    · rintro hv rfl
      exact hv.elim (s.unused hx).1 (s.unused hx).2

theorem boundary {w : Board α} (hw : (s.rings hx).Valid w) :
    invert (X.out w) = pathWord (w false X.t) (w false x) (w true x) ∧
    (w false X.t).left = opp (w false x).right ∧
    (w false x).spoke = opp (w true x).spoke := by
  have n0 : (X.row false).n = X.full.card := by simp [X.length,s.left]
  have n1 : (X.row true).n = X.full.card+1 := by simp [X.length,s.left]
  let R := s.rings hx
  have hu : (R.row false).get (X.full.card+1) = X.t := by
    refine (congrArg (R.row false).get (congrArg Nat.succ n0.symm)).trans ?_
    exact ((X.row false).snoc _ (s.fresh hx)).snoc_last _ (s.fresh_t hx)
  have hv : (R.row false).get X.full.card = x := by
    refine (congrArg (R.row false).get n0.symm).trans ?_
    exact (((X.row false).snoc _ (s.fresh hx)).snoc_get (hx := s.fresh_t hx)
      (Nat.lt_succ_self _)).trans ((X.row false).snoc_last _ (s.fresh hx))
  have hz : (R.row true).get (X.full.card+1) = x := by
    exact (congrArg (R.row true).get n1.symm).trans ((X.row true).snoc_last x hx)
  have hp := hw.adj false X.full.card (by omega)
  rw [hv,hu] at hp
  refine ⟨?_,opp_swap hp,hw.spoke x (Finset.mem_insert_self _ _)⟩
  have a := hw.wrap false
  have b := hw.wrap true
  rw [show X.full.card+2-1 = X.full.card+1 by rfl,hu,(s.closure hx).first] at a
  rw [show X.full.card+2-1 = X.full.card+1 by rfl,hz,(s.closure hx).first] at b
  have c := hw.adj false ((X.row false).n-1) (by omega)
  have d := hw.adj true ((X.row true).n-1) (by omega)
  rw [(s.closure hx).last,Nat.sub_add_cancel (X.pos false),n0,hv] at c
  rw [(s.closure hx).last,Nat.sub_add_cancel (X.pos true),n1,hz] at d
  have t := hw.spoke X.t (by simp [rings])
  funext i
  fin_cases i
  · exact a.symm
  · exact (opp_swap c).symm
  · exact b.symm
  · exact (opp_swap d).symm
  · change opp (w X.J X.t).spoke = _
    rw [s.left]; exact t.symm

end Square
end GraphPuzzles.NineHalves
