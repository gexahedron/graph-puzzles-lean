module

public import GraphPuzzles.NineHalves.Release
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # Three retained stubs and the release dichotomy -/

namespace GraphPuzzles.NineHalves

def uniform (i j k : Stub) : Pattern := fun t ↦
  if t = i ∨ t = j ∨ t = k then some true else none

/-- The first argument is the sole negative end. -/
def minor (i j k : Stub) : Pattern := fun t ↦
  if t = i then some false else if t = j ∨ t = k then some true else none

def allFive (a b c d e : Bool) : Pattern := ![some a,some b,some c,some d,some e]

theorem uniform_rotate (i j k : Stub) : uniform i j k = uniform j k i := by
  funext t; simp [uniform,or_comm,or_left_comm]

theorem uniform_swap (i j k : Stub) : uniform i j k = uniform j i k := by
  funext t; simp [uniform,or_left_comm]

theorem minor_swap (i j k : Stub) : minor i j k = minor i k j := by
  funext t; simp [minor,or_comm]

@[simp] theorem toY_uniform (i j k : Stub) :
    toY (uniform i j k) = uniform (unturn i) (unturn j) (unturn k) := by
  funext t; simp [toY,uniform,toY_eq]

@[simp] theorem toY_minor (i j k : Stub) :
    toY (minor i j k) = minor (unturn i) (unturn j) (unturn k) := by
  funext t; simp [toY,minor,toY_eq]

variable {α : Type*} [DecidableEq α] [Fintype α] {H : Shore α} {i j k : Stub}

theorem Shore.Pair.release (h : H.Pair j k) (h1 : i ≠ j) (h2 : i ≠ k) :
    H.Offers 1 (uniform i j k) ∨ H.Offers 1 (minor i j k) := by
  obtain ⟨b,hb⟩ := h.two.release i (by simp [NineHalves.two,h1,h2])
  cases b
  · right
    have hh : Function.update (NineHalves.two j k) i (some false) = minor i j k := by
      funext t; by_cases h : t = i <;> simp [h,minor,NineHalves.two]
    rwa [hh] at hb
  · left
    have hh : Function.update (NineHalves.two j k) i (some true) = uniform i j k := by
      funext t; by_cases h : t = i <;> simp [h,uniform,NineHalves.two]
    rwa [hh] at hb

theorem Shore.P.release (h : H.P j k) (h1 : i ≠ j) (h2 : i ≠ k) :
    H.Lift 1 (uniform i j k) ∨ H.Lift 1 (minor i j k) := by
  unfold Lift
  rw [toY_uniform,toY_minor]
  have hi : Function.Injective unturn := Function.LeftInverse.injective turn_unturn
  exact Pair.release h (fun e ↦ h1 (hi e)) (fun e ↦ h2 (hi e))

end GraphPuzzles.NineHalves
