module

public import GraphPuzzles.NineHalves.Steps

@[expose] public section

/-! # Geometry of the two outward moves in the five-cycle exception -/

namespace GraphPuzzles.NineHalves.Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

abbrev backTwo := D.atMate true false false
abbrev forwardFour := D.atSplit true

structure Outward (D : Chart n) : Prop where
  row : D.A.J = false
  lt : D.A.mate true false < D.A.tau

namespace Outward

variable {D} (q : D.Outward)

include q

theorem eq : D.forwardFour.c = D.backTwo.c := q.row

theorem bounds : D.backTwo.dest < D.backTwo.atIndex ∧ D.backTwo.atIndex < D.forwardFour.atIndex ∧
    D.forwardFour.atIndex < D.forwardFour.dest := by
  have ha := D.backTwo.bounds.1
  refine ⟨?_,q.lt,?_⟩
  · change D.backTwo.atIndex - 1 < D.backTwo.atIndex; omega
  · exact Nat.lt_succ_self _

theorem order : D.backTwo.edge < D.forwardFour.edge :=
  lt_trans (show D.backTwo.edge < D.forwardFour.atIndex from q.lt) (Nat.lt_succ_self _)

theorem before : D.forwardFour.after D.backTwo.c D.backTwo.u = false := by
  have he : ¬ D.forwardFour.edge ≤ (D.A.row D.backTwo.c).idx D.backTwo.u := by
    rw [Cut.u_pos]
    exact not_le.mpr (lt_trans (show D.backTwo.dest < D.backTwo.edge from q.bounds.1) q.order)
  simp [Cut.after,he]

theorem after : D.backTwo.after D.forwardFour.c D.forwardFour.u = true := by
  have he : D.backTwo.edge ≤ (D.A.row D.forwardFour.c).idx D.forwardFour.u := by
    rw [Cut.u_pos]
    exact q.order.le
  exact decide_eq_true ⟨q.eq,he⟩

theorem different : D.backTwo.u ≠ D.forwardFour.u := by
  intro h
  have := D.forwardFour.u_pos
  rw [← h,q.eq,D.backTwo.u_pos] at this
  have hb := q.bounds
  omega

theorem back : D.backTwo.u ∈ D.A.full ∧ retained D.A true false D.backTwo.u = true := by
  apply (D.mate_case true false false).resolve_left
  intro h
  have hp : (D.A.row D.forwardFour.c).idx D.forwardFour.v = D.forwardFour.atIndex := rfl
  have hv : D.backTwo.u = D.forwardFour.v := (Prod.mk.inj h).2
  rw [q.eq,← hv,D.backTwo.u_pos] at hp
  have hb := q.bounds
  omega

theorem front : D.forwardFour.u ∈ D.A.full ∧ retained D.A true false D.forwardFour.u = true := by
  apply (D.split_case true false true).resolve_left
  intro h
  have hp := D.forwardFour.u_pos
  have hv : D.forwardFour.u = D.backTwo.v := (Prod.mk.inj h).2
  rw [q.eq,hv] at hp
  change D.backTwo.atIndex = D.forwardFour.dest at hp
  have hb := q.bounds
  omega

end Outward
end GraphPuzzles.NineHalves.Chart
