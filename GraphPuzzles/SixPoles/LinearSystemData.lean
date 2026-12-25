module

public import GraphPuzzles.SixPoles.LinearSystemGordan
public import GraphPuzzles.SixPoles.LinearSystemN1
public import GraphPuzzles.SixPoles.LinearSystemN2
public import GraphPuzzles.SixPoles.LinearSystemN3
public import GraphPuzzles.SixPoles.LinearSystemN4
public import GraphPuzzles.SixPoles.LinearSystemN5
public import GraphPuzzles.SixPoles.LinearSystemN6

@[expose] public section

/-!
# Remark 3.1: the final statements

Only the zero solution for `𝓔₁₃, 𝓔₁₄, 𝓔₁₅, 𝓔₁₆, 𝓔₂₈` (`LinearSystemGordan.lean`), nonzero
solutions for the other `33` members of `𝓕` (`LinearSystemN1.lean`, …, `LinearSystemN6.lean`).
-/

namespace GraphPuzzles
namespace SixPoles

/-! ### Remark 3.1 -/

/-- **Remark 3.1.** For `E₁₃, E₁₄, E₁₅, E₁₆, E₂₈` the linear system has only the zero
solution. -/
theorem zero_only : ∀ i ∈ ({13, 14, 15, 16, 28} : Finset ℕ), ∀ lam : Finset (Word 6) → ℝ,
    IsSol (Eset i) lam → lam = 0 := by
  intro i hi lam h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact zero_of_cert gorbE13 gposE13 h
  · exact zero_of_cert gorbE14 gposE14 h
  · exact zero_of_cert gorbE15 gposE15 h
  · exact zero_of_cert gorbE16 gposE16 h
  · exact zero_of_cert gorbE28 gposE28 h

/-- **Remark 3.1.** For the other `24` sets `E_i` the linear system has a nonzero solution. -/
theorem nonzero_E : ∀ i < 29, i ∉ ({13, 14, 15, 16, 28} : Finset ℕ) →
    ∃ lam : Finset (Word 6) → ℝ, IsSol (Eset i) lam ∧ lam ≠ 0 := by
  intro i hi hn
  interval_cases i <;> simp at hn
  · exact ⟨_, sol_of_check nsolE0⟩
  · exact ⟨_, sol_of_check nsolE1⟩
  · exact ⟨_, sol_of_check nsolE2⟩
  · exact ⟨_, sol_of_check nsolE3⟩
  · exact ⟨_, sol_of_check nsolE4⟩
  · exact ⟨_, sol_of_check nsolE5⟩
  · exact ⟨_, sol_of_check nsolE6⟩
  · exact ⟨_, sol_of_check nsolE7⟩
  · exact ⟨_, sol_of_check nsolE8⟩
  · exact ⟨_, sol_of_check nsolE9⟩
  · exact ⟨_, sol_of_check nsolE10⟩
  · exact ⟨_, sol_of_check nsolE11⟩
  · exact ⟨_, sol_of_check nsolE12⟩
  · exact ⟨_, sol_of_check nsolE17⟩
  · exact ⟨_, sol_of_check nsolE18⟩
  · exact ⟨_, sol_of_check nsolE19⟩
  · exact ⟨_, sol_of_check nsolE20⟩
  · exact ⟨_, sol_of_check nsolE21⟩
  · exact ⟨_, sol_of_check nsolE22⟩
  · exact ⟨_, sol_of_check nsolE23⟩
  · exact ⟨_, sol_of_check nsolE24⟩
  · exact ⟨_, sol_of_check nsolE25⟩
  · exact ⟨_, sol_of_check nsolE26⟩
  · exact ⟨_, sol_of_check nsolE27⟩

/-- **Remark 3.1.** For the nine sets `A_j` the linear system has a nonzero solution. -/
theorem nonzero_A : ∀ j, 1 ≤ j → j ≤ 9 →
    ∃ lam : Finset (Word 6) → ℝ, IsSol (Aset j) lam ∧ lam ≠ 0 := by
  intro j h1 h9
  interval_cases j
  · exact ⟨_, sol_of_check nsolA1⟩
  · exact ⟨_, sol_of_check nsolA2⟩
  · exact ⟨_, sol_of_check nsolA3⟩
  · exact ⟨_, sol_of_check nsolA4⟩
  · exact ⟨_, sol_of_check nsolA5⟩
  · exact ⟨_, sol_of_check nsolA6⟩
  · exact ⟨_, sol_of_check nsolA7⟩
  · exact ⟨_, sol_of_check nsolA8⟩
  · exact ⟨_, sol_of_check nsolA9⟩

/-- The linear system gives a second proof of the five obstructions: an ordered cubic
`6`-pole with all free ends live and `Col(P)` inside `E₁₃, E₁₄, E₁₅, E₁₆` or `E₂₈` is
uncolourable. -/
theorem uncolourable_of_system {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {H : LoopMultigraph V E} {P : Pole H 6} (hl : P.AllLive) {i : ℕ}
    (hi : i ∈ ({13, 14, 15, 16, 28} : Finset ℕ)) (hX : P.Col ⊆ Eset i) (g : E → Color) :
    ¬ P.IsColouring g := by
  intro hg
  obtain ⟨hs, hn, -⟩ := pole_solution hl hX
  have h0 := zero_only i hi _ hs
  have h1 := hn (P.bd g)
  rw [h0] at h1
  have h2 : nSum (0 : Finset (Word 6) → ℝ) (P.bd g) = 0 := by simp [nSum]
  rw [h2] at h1
  have := Pole.N_bd_pos hg
  have h3 : (0 : ℝ) < P.N (P.bd g) := by exact_mod_cast this
  linarith

end SixPoles
end GraphPuzzles
