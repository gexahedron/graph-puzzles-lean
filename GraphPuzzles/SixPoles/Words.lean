module

public import GraphPuzzles.Core.Color

@[expose] public section

/-!
# Boundary words of six-poles

Colour vectors of poles.  Colours are the nonzero elements of `F₂²`, written
`c₁ = (1,0)`, `c₂ = (0,1)`, `c₃ = (1,1)`; the colour `0` marks a boundary slot without an edge.
Every theorem in this file is a finite check.
-/

namespace GraphPuzzles
namespace SixPoles

/-- A boundary word of length `k`. -/
abbrev Word (k : ℕ) := Fin k → Color

/-- The colour `1`. -/
def c₁ : Color := (1, 0)
/-- The colour `2`. -/
def c₂ : Color := (0, 1)
/-- The colour `3`. -/
def c₃ : Color := (1, 1)

theorem c₃_ne_zero : c₃ ≠ 0 := by decide

/-! ## Global colour permutations -/

/-- The six invertible `2 × 2` matrices over `F₂`, i.e. all permutations of the nonzero
colours. -/
def permMat : Fin 6 → F₂ × F₂ × F₂ × F₂ :=
  ![(1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 0)]

/-- The `s`-th global colour permutation. -/
def cperm (s : Fin 6) (x : Color) : Color :=
  ((permMat s).1 * x.1 + (permMat s).2.1 * x.2, (permMat s).2.2.1 * x.1 + (permMat s).2.2.2 * x.2)

/-- The index of the inverse permutation. -/
def permInv : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]

theorem cperm_zero (s : Fin 6) : cperm s 0 = 0 := by revert s; decide

theorem cperm_permInv (s : Fin 6) (x : Color) : cperm (permInv s) (cperm s x) = x := by
  revert s x; decide

theorem cperm_injective (s : Fin 6) : Function.Injective (cperm s) := by
  intro x y h
  rw [← cperm_permInv s x, ← cperm_permInv s y, h]

theorem cperm_ne_zero {s : Fin 6} {x : Color} (hx : x ≠ 0) : cperm s x ≠ 0 := by
  intro h; exact hx (cperm_injective s (h.trans (cperm_zero s).symm))

/-- Apply a global colour permutation to a word. -/
def act {k : ℕ} (s : Fin 6) (x : Word k) : Word k := fun i ↦ cperm s (x i)

theorem act_permInv {k : ℕ} (s : Fin 6) (x : Word k) : act (permInv s) (act s x) = x := by
  funext i; exact cperm_permInv s (x i)

/-! ## Involutions of the six boundary positions -/

/-- All `76` involutions of `Fin 6`. -/
def invList : List (Fin 6 → Fin 6) := [
  ![0, 1, 2, 3, 4, 5],
  ![0, 1, 2, 3, 5, 4],
  ![0, 1, 2, 4, 3, 5],
  ![0, 1, 2, 5, 4, 3],
  ![0, 1, 3, 2, 4, 5],
  ![0, 1, 3, 2, 5, 4],
  ![0, 1, 4, 3, 2, 5],
  ![0, 1, 4, 5, 2, 3],
  ![0, 1, 5, 3, 4, 2],
  ![0, 1, 5, 4, 3, 2],
  ![0, 2, 1, 3, 4, 5],
  ![0, 2, 1, 3, 5, 4],
  ![0, 2, 1, 4, 3, 5],
  ![0, 2, 1, 5, 4, 3],
  ![0, 3, 2, 1, 4, 5],
  ![0, 3, 2, 1, 5, 4],
  ![0, 3, 4, 1, 2, 5],
  ![0, 3, 5, 1, 4, 2],
  ![0, 4, 2, 3, 1, 5],
  ![0, 4, 2, 5, 1, 3],
  ![0, 4, 3, 2, 1, 5],
  ![0, 4, 5, 3, 1, 2],
  ![0, 5, 2, 3, 4, 1],
  ![0, 5, 2, 4, 3, 1],
  ![0, 5, 3, 2, 4, 1],
  ![0, 5, 4, 3, 2, 1],
  ![1, 0, 2, 3, 4, 5],
  ![1, 0, 2, 3, 5, 4],
  ![1, 0, 2, 4, 3, 5],
  ![1, 0, 2, 5, 4, 3],
  ![1, 0, 3, 2, 4, 5],
  ![1, 0, 3, 2, 5, 4],
  ![1, 0, 4, 3, 2, 5],
  ![1, 0, 4, 5, 2, 3],
  ![1, 0, 5, 3, 4, 2],
  ![1, 0, 5, 4, 3, 2],
  ![2, 1, 0, 3, 4, 5],
  ![2, 1, 0, 3, 5, 4],
  ![2, 1, 0, 4, 3, 5],
  ![2, 1, 0, 5, 4, 3],
  ![2, 3, 0, 1, 4, 5],
  ![2, 3, 0, 1, 5, 4],
  ![2, 4, 0, 3, 1, 5],
  ![2, 4, 0, 5, 1, 3],
  ![2, 5, 0, 3, 4, 1],
  ![2, 5, 0, 4, 3, 1],
  ![3, 1, 2, 0, 4, 5],
  ![3, 1, 2, 0, 5, 4],
  ![3, 1, 4, 0, 2, 5],
  ![3, 1, 5, 0, 4, 2],
  ![3, 2, 1, 0, 4, 5],
  ![3, 2, 1, 0, 5, 4],
  ![3, 4, 2, 0, 1, 5],
  ![3, 4, 5, 0, 1, 2],
  ![3, 5, 2, 0, 4, 1],
  ![3, 5, 4, 0, 2, 1],
  ![4, 1, 2, 3, 0, 5],
  ![4, 1, 2, 5, 0, 3],
  ![4, 1, 3, 2, 0, 5],
  ![4, 1, 5, 3, 0, 2],
  ![4, 2, 1, 3, 0, 5],
  ![4, 2, 1, 5, 0, 3],
  ![4, 3, 2, 1, 0, 5],
  ![4, 3, 5, 1, 0, 2],
  ![4, 5, 2, 3, 0, 1],
  ![4, 5, 3, 2, 0, 1],
  ![5, 1, 2, 3, 4, 0],
  ![5, 1, 2, 4, 3, 0],
  ![5, 1, 3, 2, 4, 0],
  ![5, 1, 4, 3, 2, 0],
  ![5, 2, 1, 3, 4, 0],
  ![5, 2, 1, 4, 3, 0],
  ![5, 3, 2, 1, 4, 0],
  ![5, 3, 4, 1, 2, 0],
  ![5, 4, 2, 3, 1, 0],
  ![5, 4, 3, 2, 1, 0]]

set_option maxHeartbeats 0 in
/-- Every involution of `Fin 6` occurs in `invList`. -/
theorem mem_invList (m : Fin 6 → Fin 6) (hm : ∀ i, m (m i) = i) : m ∈ invList := by
  have key : ∀ a b c d e f : Fin 6, (∀ i, ![a, b, c, d, e, f] (![a, b, c, d, e, f] i) = i) →
      ![a, b, c, d, e, f] ∈ invList := by
    -- Split the first two finite coordinates to keep kernel reduction within the memory budget.
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  have hm' : m = ![m 0, m 1, m 2, m 3, m 4, m 5] := by
    funext j; fin_cases j <;> rfl
  rw [hm']
  exact key _ _ _ _ _ _ (hm' ▸ hm)

/-! ## Kempe switches of words -/

/-- Interchange the two colours other than `γ` at the positions in `A`; positions of colour
`0` or `γ` are unchanged. -/
def swapAt {k : ℕ} (γ : Color) (A : Finset (Fin k)) (x : Word k) : Word k :=
  fun i ↦ if i ∈ A ∧ x i ≠ 0 ∧ x i ≠ γ then x i + γ else x i

/-- An involution `m` is the Kempe pairing type of `x` for the colour `γ`: it fixes exactly
the positions coloured `0` or `γ`. -/
def Compat {k : ℕ} (m : Fin k → Fin k) (γ : Color) (x : Word k) : Prop :=
  ∀ i, m i = i ↔ (x i = 0 ∨ x i = γ)

instance {k : ℕ} (m : Fin k → Fin k) (γ : Color) (x : Word k) : Decidable (Compat m γ x) :=
  inferInstanceAs (Decidable (∀ i, m i = i ↔ (x i = 0 ∨ x i = γ)))

/-- The subsets of positions closed under an involution. -/
def closedSets {k : ℕ} (m : Fin k → Fin k) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun A ↦ ∀ i ∈ A, m i ∈ A

/-! ## Words of length six -/

/-- Word from six colours. -/
def w6 (a b c d e f : Color) : Word 6 := ![a, b, c, d, e, f]

theorem eq_w6 (x : Word 6) : x = w6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  funext j; fin_cases j <;> rfl

/-- The reordering `π₀ = (1,2,4,6,5,3)` of the free ends: `π₀(x₁…x₆) = x₁x₂x₄x₆x₅x₃`. -/
def piMap : Fin 6 → Fin 6 := ![0, 1, 3, 5, 4, 2]

end SixPoles
end GraphPuzzles
