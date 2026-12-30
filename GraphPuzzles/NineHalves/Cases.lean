module

public import GraphPuzzles.NineHalves.OddSigns
public import GraphPuzzles.NineHalves.SweepPatterns

@[expose] public section

/-! # The two palette configurations and the common uniform pattern -/

namespace GraphPuzzles.NineHalves

def high (i : Stub) := i = 2 ∨ i = 3
def outerStub (i : Stub) := i = 0 ∨ i = 4
def triangle (i j : Stub) := i ≠ j ∧ 2 ≤ i ∧ 2 ≤ j
def square (i j : Stub) := (outerStub i ∧ high j) ∨ (high i ∧ outerStub j)

instance (i : Stub) : Decidable (high i) := by unfold high; infer_instance
instance (i : Stub) : Decidable (outerStub i) := by unfold outerStub; infer_instance
instance (i j : Stub) : Decidable (triangle i j) := by unfold triangle; infer_instance
instance (i j : Stub) : Decidable (square i j) := by unfold square; infer_instance

variable {α : Type*} [DecidableEq α]

structure Triangle (X Y : Shore α) : Prop where
  left : X.J = false
  right : Y.J = false
  p : X.p = true
  r : Y.p = false
  pal : ∀ i j, Y.P i j ↔ triangle i j

structure Square (X Y : Shore α) : Prop where
  left : X.J = true
  right : Y.J = true
  p : X.p = false
  r : Y.p = false
  mate0 : Y.mateBit false false = true
  mate1 : Y.mateBit false true = true
  mate3 : Y.mateBit true true = false
  pal : ∀ i j, Y.P i j ↔ square i j
  near : ∀ i, X.Pair 0 i ↔ (i = 1 ∨ i = 4)
  base : X.Pair 1 4

variable {X Y : Shore α}

theorem Square.cross (s : Square X Y) {i j : Stub} (hi : high i) (hj : outerStub j) : Y.P i j :=
  (s.pal _ _).mpr (.inr ⟨hi,hj⟩)

variable [Fintype α]

theorem Clash.lift234 (h : Clash X Y) (h2 : Y.P 2 4) (h3 : Y.P 3 4)
    (hv : (OddPair.walk X).Visit (OddPair.q X)) : Y.Lift 1 (uniform 2 3 4) := by
  by_contra hn
  have hn' : ¬ Y.Lift 1 (uniform 3 2 4) := by rwa [uniform_swap]
  obtain hm|hm := OddPair.either_minor hv
  · exact h.one hm ((h3.release (by decide : (2:Stub) ≠ 3) (by decide)).resolve_left hn)
  · exact h.one hm ((h2.release (by decide : (3:Stub) ≠ 2) (by decide)).resolve_left hn')

theorem Triangle.lift234 (s : Triangle X Y) (h : Clash X Y) : Y.Lift 1 (uniform 2 3 4) := by
  have hn : ¬ X.Pair 2 3 := fun hx ↦ h.separate hx ((s.pal _ _).mpr (by decide))
  exact h.lift234 ((s.pal _ _).mpr (by decide)) ((s.pal _ _).mpr (by decide))
    (OddPair.visit_triangle s.left hn)

theorem Square.lift234 (s : Square X Y) (h : Clash X Y) : Y.Lift 1 (uniform 2 3 4) := by
  have hn : ¬ X.Full (four 0 1) := by
    intro hh
    obtain ⟨i,j,hij,hi,hj,pi,pj⟩ := hh.four_pair (by decide)
    exact hij ((((s.near _).mp pi).resolve_left hi).trans (((s.near _).mp pj).resolve_left hj).symm)
  exact h.lift234 ((s.pal _ _).mpr (by decide)) ((s.pal _ _).mpr (by decide))
    (OddPair.visit_square hn)

/-- A spare ambient label is all that the two long-row slides require. -/
def Spare (H : Shore α) := ∃ x, x ∉ (H.row true).set

theorem Chart.spareA {n : ℕ} [NeZero n] (D : Chart n) : Spare D.A :=
  ⟨_,fun h ↦ (Finset.mem_compl.mp (D.after true)) (D.mem_A.mp h)⟩

theorem Chart.spareB {n : ℕ} [NeZero n] (D : Chart n) : Spare D.B :=
  ⟨_,fun h ↦ (Finset.mem_compl.mp (D.mem_B.mp h)) (D.at_start false)⟩

end GraphPuzzles.NineHalves
