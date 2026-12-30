module

public import GraphPuzzles.NineHalves.Six

@[expose] public section

/-! # Exhausting the disjoint pairs of palettes -/

namespace GraphPuzzles.NineHalves.Six

/-- Each string of bits lists 01, 02, 03, 12, 13, 23 in that order. -/
def choices : List (Six × Six) :=
  let f := false
  let t := true
  [(⟨f,t,t,f,f,f⟩, ⟨t,f,f,f,f,f⟩),
   (⟨f,t,t,f,f,f⟩, ⟨t,f,f,t,t,t⟩),
   (⟨t,f,t,t,f,f⟩, ⟨f,t,f,f,t,t⟩),
   (⟨t,t,f,f,t,f⟩, ⟨f,f,t,t,f,t⟩),
   (⟨f,f,f,t,t,f⟩, ⟨t,f,f,f,f,f⟩),
   (⟨f,f,f,t,t,f⟩, ⟨t,t,t,f,f,t⟩),
   (⟨f,t,t,t,t,f⟩, ⟨t,f,f,f,f,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨t,f,f,f,f,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨f,t,f,t,f,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨t,t,f,t,f,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨f,f,t,f,t,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨t,f,t,f,t,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨f,t,t,t,t,f⟩),
   (⟨f,f,f,f,f,t⟩, ⟨t,t,t,t,t,f⟩),
   (⟨f,t,t,f,f,t⟩, ⟨t,f,f,f,f,f⟩),
   (⟨t,t,f,t,f,t⟩, ⟨f,f,t,f,t,f⟩),
   (⟨t,f,t,f,t,t⟩, ⟨f,t,f,t,f,f⟩),
   (⟨f,f,f,t,t,t⟩, ⟨t,f,f,f,f,f⟩),
   (⟨f,t,t,t,t,t⟩, ⟨t,f,f,f,f,f⟩)]

def bothBits (f : Bool → Bool) := f false && f true

def every (w : Six → Bool) : Bool :=
  bothBits fun a ↦ bothBits fun b ↦ bothBits fun c ↦
    bothBits fun d ↦ bothBits fun e ↦ bothBits fun f ↦ w ⟨a,b,c,d,e,f⟩

theorem bool_all {w : Bool → Bool} : bothBits w = true ↔ ∀ b, w b = true := by
  simp [bothBits,Bool.forall_bool]

theorem every_of {w : Six → Bool} (h : every w = true) (s : Six) : w s = true := by
  simp only [every,bool_all] at h
  exact h s.e01 s.e02 s.e03 s.e12 s.e13 s.e23

set_option maxHeartbeats 6000000 in
theorem exhaustive : every (fun s ↦ every fun t ↦ decide
    (s.disjoint t = true → s.regular true → t.regular false → (s,t) ∈ choices)) = true := by
  decide +kernel

theorem exhaust (s t : Six) :
    s.disjoint t = true → s.regular true → t.regular false → (s,t) ∈ choices :=
  of_decide_eq_true (every_of (every_of exhaustive s) t)

theorem member {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α} (h : Clash X Y) :
    (P Y,Q X) ∈ choices := exhaust _ _ (separate h) (validP h) (validQ h)

end GraphPuzzles.NineHalves.Six
