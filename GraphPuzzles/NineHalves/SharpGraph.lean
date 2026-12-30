module

public import GraphPuzzles.NineHalves.S13PetMain
public import GraphPuzzles.NineHalves.S13IsoMain

@[expose] public section

/-! # An explicit sharp example on eighteen vertices

The vertices are the positions on the two rims. In the cut list we
number the first rim 0 through 8 and the second 9 through 17.
Every fact about a cut is checked on the actual endpoint graph.
-/

namespace GraphPuzzles.NineHalves.Sharp

open LoopMultigraph RemovableCircuits SixFlow

def perm : Equiv.Perm (Fin 9) where
  toFun := ![0,2,4,1,3,6,8,5,7]
  invFun := ![0,3,1,4,2,7,5,8,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

abbrev V := Bool × Fin 9
abbrev E := (Bool × Fin 9) ⊕ Fin 9
def G : LoopMultigraph V E := permGraph perm

def other (b : Bool) (i : Fin 9) : Fin 9 := if b then perm.symm i else perm i
def next (d : Bool) (i : Fin 9) := if d then i+1 else i-1

theorem single : ∀ v, cutCard G {v} = 3 := by decide +kernel

theorem parity : ∀ v, div G (fun _ ↦ (1 : ZMod 2)) v = 1 := by decide +kernel

theorem rim_path : ∀ (b : Bool) (i : Fin 9),
    cutCard G {(b,i-1),(b,i),(b,i+1)} = 5 ∧
    (b,i-1) ≠ (b,i) ∧ (b,i-1) ≠ (b,i+1) ∧ (b,i) ≠ (b,i+1) := by
  decide +kernel

theorem spoke_path : ∀ (b d : Bool) (i : Fin 9),
    cutCard G {(!b,other b i),(b,i),(b,next d i)} = 5 ∧
    (!b,other b i) ≠ (b,i) ∧ (!b,other b i) ≠ (b,next d i) ∧ (b,i) ≠ (b,next d i) := by
  decide +kernel

def vertex (i : ℕ) : V := (decide (i ≥ 9),Fin.ofNat 9 i)

def set (l : List ℕ) : Finset V := (l.map vertex).toFinset

/-- The first coordinate is the cut size. The full set tests balance. -/
def cuts : List (ℕ × Finset V) :=
  [(0,Finset.univ),
   (9,set [0,1,2,3,8,11,12]),
   (9,set [0,1,6,7,8,15,16]),
   (5,set [1,2,3,4,10,11,12]),
   (5,set [1,2,3,4,11,12,13]),
   (5,set [1,2,3,10,11,12,13]),
   (9,set [2,3,4,5,11,12,15]),
   (5,set [2,3,4,10,11,12,13]),
   (9,set [2,3,11,12,13,14,15]),
   (9,set [4,5,6,7,12,15,16]),
   (5,set [5,6,7,8,15,16,17]),
   (5,set [6,7,8,14,15,16,17]),
   (9,set [6,7,12,13,14,15,16]),
   (9,set [0,1,3,4,5,6,10,11,12]),
   (9,set [0,3,4,5,6,8,15,16,17])]

theorem cut_sizes : ∀ p ∈ cuts, cutCard G p.2 = p.1 := by decide +kernel

end GraphPuzzles.NineHalves.Sharp
