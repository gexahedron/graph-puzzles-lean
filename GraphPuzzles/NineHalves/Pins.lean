module

public import GraphPuzzles.NineHalves.Cells
public import GraphPuzzles.NineHalves.Ends

@[expose] public section

/-! # The five ports and the three ends at a vertex -/

namespace GraphPuzzles.NineHalves

abbrev Stub := Fin 5
abbrev Pattern := Stub → Pin

def rim (c e : Bool) : Stub := if c then if e then 3 else 2 else if e then 1 else 0

def turn : Stub → Stub := ![3,2,0,1,4]
def unturn : Stub → Stub := ![2,3,1,0,4]

@[simp] theorem turn_unturn (i : Stub) : turn (unturn i) = i := by fin_cases i <;> rfl
@[simp] theorem unturn_turn (i : Stub) : unturn (turn i) = i := by fin_cases i <;> rfl

theorem rim_ne (c e : Bool) : rim c e ≠ 4 := by cases c <;> cases e <;> decide

theorem rim_eq {c d e f : Bool} : rim c e = rim d f ↔ c = d ∧ e = f := by
  cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem by_stub {C : Stub → Prop} (h : ∀ c e, C (rim c e)) (hs : C 4) (i : Stub) : C i := by
  fin_cases i
  · exact h false false
  · exact h false true
  · exact h true false
  · exact h true true
  · exact hs

def two (i j : Stub) : Pattern := fun t ↦ if t = i ∨ t = j then some true else none

def four (i l : Stub) : Pattern := fun t ↦
  if t = i then none else some (decide (t ≠ l))

def invert (a : Pattern) : Pattern := fun t ↦ opp (a t)

@[simp] theorem invert_invert (a : Pattern) : invert (invert a) = a := by
  funext t; simp [invert]

theorem two_symm (i j : Stub) : two i j = two j i := by funext t; simp [two,or_comm]

inductive Slot where
  | l | r | s
  deriving DecidableEq, Repr

instance : Fintype Slot := ⟨{.l,.r,.s},by intro i; cases i <;> simp⟩

namespace Slot

def next : Slot → Slot
  | .l => .r
  | .r => .s
  | .s => .l

def swap (t i : Slot) : Slot := if i = t then t else if i = t.next then t.next.next else t.next

@[simp] theorem next3 (i : Slot) : i.next.next.next = i := by cases i <;> rfl
@[simp] theorem next_ne (i : Slot) : i.next ≠ i := by cases i <;> decide
@[simp] theorem next2_ne (i : Slot) : i.next.next ≠ i := by cases i <;> decide
@[simp] theorem swap_self (i : Slot) : i.swap i = i := by cases i <;> rfl
@[simp] theorem swap_next (i : Slot) : i.swap i.next = i.next.next := by cases i <;> rfl
@[simp] theorem swap_next2 (i : Slot) : i.swap i.next.next = i.next := by cases i <;> rfl
@[simp] theorem swap_swap (i j : Slot) : i.swap (i.swap j) = j := by cases i <;> cases j <;> rfl

theorem swap_ne {t i : Slot} (h : i ≠ t) : t.swap i ≠ i := by
  cases t <;> cases i <;> first | decide | contradiction

theorem other {a b c : Slot} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (t : Slot) :
    t = a ∨ t = b ∨ t = c := by
  revert ab ac bc
  exact (by decide : ∀ a b c t : Slot, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c)
    a b c t

theorem cases_next (t i : Slot) : i = t ∨ i = t.next ∨ i = t.next.next :=
  other (t.next_ne.symm) (t.next2_ne.symm) (t.next.next_ne.symm) i

end Slot

namespace Cell

def bit (x : Cell) : Slot → Bool
  | .l => x.l
  | .r => x.r
  | .s => x.s

def emit (x : Cell) (i : Slot) : Pin := pin x.z (x.bit i)

def place (x : Cell) : Slot := if x.l then .l else if x.r then .r else .s

def make (b : Bool) (t : Slot) : Cell :=
  ⟨b,decide (t = .l),decide (t = .r),decide (t = .s)⟩

@[simp] theorem make_wt (b : Bool) (t : Slot) : (make b t).wt = 1 := by cases t <;> rfl

@[simp] theorem make_bit (b : Bool) (i t : Slot) : (make b t).bit i = decide (t = i) := by
  cases i <;> rfl

theorem bit_place {x : Cell} (hw : x.wt = 1) (i : Slot) : x.bit i = decide (x.place = i) := by
  obtain ⟨b,l,r,s⟩ := x
  cases l <;> cases r <;> cases s <;> cases i <;> first | rfl | simp [wt] at hw

theorem emit_place {x : Cell} (hw : x.wt = 1) (i : Slot) :
    x.emit i = if x.place = i then none else some x.z := by
  simp [emit,pin,bit_place hw]

theorem emit_make (b : Bool) (t i : Slot) :
    (make b t).emit i = if t = i then none else some b := by simp [emit,pin,make_bit]; rfl

end Cell
end GraphPuzzles.NineHalves
