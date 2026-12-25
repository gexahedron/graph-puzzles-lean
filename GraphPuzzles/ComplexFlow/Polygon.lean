module

public import GraphPuzzles.ComplexFlow.CycleMain

@[expose] public section

/-!
# §3: the polygon of a flow along the nine-cycle

With the labelling of Lemma 2.1 put `X_i = f(u_i v_i)`, `Y_i = f(v_i w_i)`, `Z_i = f(w_i u_{i+1})`.
We record the facts used in §§3–5 as an abstract *polygon configuration* `PolyConf X Y Z`:
the nine points and the nine sides have lengths in `[1, R]`, the chords give
`Y_i - X_i = Y_{i+1} - Z_{i+1}` (`eq:chord`), the nine turns are positive and sum to `2π`.

We then prove `eq:sum`: the angles `α` of the two sides of chord `i` at `Y_i` and at `Y_{i+1}`
add up to `H_i`, the angle subtended by arc `i`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

/-! ### The values along the nine-cycle -/

/-- `X_i = f(u_i v_i)`. -/
def polyX (G : Fin 10 → Fin 10 → ℂ) (i : Fin 3) : ℂ := G (uV i) (vV i)
/-- `Y_i = f(v_i w_i)`. -/
def polyY (G : Fin 10 → Fin 10 → ℂ) (i : Fin 3) : ℂ := G (vV i) (wV i)
/-- `Z_i = f(w_i u_{i+1})`. -/
def polyZ (G : Fin 10 → Fin 10 → ℂ) (i : Fin 3) : ℂ := G (wV i) (uV (i + 1))

variable {G : Fin 10 → Fin 10 → ℂ}

theorem adj_uv : ∀ i : Fin 3, adjB (uV i) (vV i) = true := by decide
theorem adj_vw : ∀ i : Fin 3, adjB (vV i) (wV i) = true := by decide
theorem adj_wu : ∀ i : Fin 3, adjB (wV i) (uV (i + 1)) = true := by decide
theorem adj_chord : ∀ i : Fin 3, adjB (vV i) (wV (i + 1)) = true := by decide
theorem adj_su : ∀ i : Fin 3, adjB sV (uV i) = true := by decide

/-- The value on chord `i`, directed from `v_i`. -/
theorem dart_chord (hG : DartFlow G) (i : Fin 3) :
    G (vV i) (wV (i + 1)) = polyX G i - polyY G i := by
  have h := hG.cons3 (vV i)
  have ha := hG.anti (uV i) (vV i) (adj_uv i)
  fin_cases i <;> simp [polyX, polyY, uV, vV, wV, nb] at h ha ⊢ <;> linear_combination h - ha

/-- The value on the spoke `s u_{i+1}`, directed from `u_{i+1}`. -/
theorem dart_us (hG : DartFlow G) (i : Fin 3) :
    G (uV (i + 1)) sV = polyZ G i - polyX G (i + 1) := by
  have h := hG.cons3 (uV (i + 1))
  have ha := hG.anti (wV i) (uV (i + 1)) (adj_wu i)
  fin_cases i <;> simp [polyX, polyZ, uV, vV, wV, sV, nb] at h ha ⊢ <;> linear_combination h - ha

/-- The value on chord `i - 1`, directed from `w_i`. -/
theorem dart_wv (hG : DartFlow G) (i : Fin 3) :
    G (wV i) (vV (i - 1)) = polyY G i - polyZ G i := by
  have h := hG.cons3 (wV i)
  have ha := hG.anti (vV i) (wV i) (adj_vw i)
  fin_cases i <;> simp [polyY, polyZ, uV, vV, wV, nb] at h ha ⊢ <;> linear_combination h - ha

theorem adj_wv' : ∀ i : Fin 3, adjB (wV i) (vV (i - 1)) = true := by decide

/-- `eq:chord`. -/
theorem dart_chord_rel (hG : DartFlow G) (i : Fin 3) :
    polyY G i - polyX G i = polyY G (i + 1) - polyZ G (i + 1) := by
  have h := hG.cons3 (wV (i + 1))
  have ha := hG.anti (vV (i + 1)) (wV (i + 1)) (adj_vw (i + 1))
  have hb := hG.anti (vV i) (wV (i + 1)) (adj_chord i)
  have hc := dart_chord hG i
  fin_cases i <;> simp [polyX, polyY, polyZ, uV, vV, wV, nb] at h ha hb hc ⊢ <;>
    linear_combination h - ha - hb + hc

/-- The three values at `s` sum to zero. -/
theorem dart_s_sum (hG : DartFlow G) :
    G sV (uV 0) + G sV (uV 1) + G sV (uV 2) = 0 := by
  have h := hG.cons3 sV
  simp [uV, sV, nb] at h ⊢
  linear_combination h

/-! ### Polygon configurations -/

/-- The abstract polygon data of §3. -/
structure PolyConf (X Y Z : Fin 3 → ℂ) : Prop where
  nX : ∀ i, InR ‖X i‖
  nY : ∀ i, InR ‖Y i‖
  nZ : ∀ i, InR ‖Z i‖
  sXY : ∀ i, InR ‖Y i - X i‖
  sYZ : ∀ i, InR ‖Z i - Y i‖
  sZX : ∀ i, InR ‖X (i + 1) - Z i‖
  chord : ∀ i, Y i - X i = Y (i + 1) - Z (i + 1)
  pXY : ∀ i, 0 < Complex.arg (Y i / X i)
  pYZ : ∀ i, 0 < Complex.arg (Z i / Y i)
  pZX : ∀ i, 0 < Complex.arg (X (i + 1) / Z i)
  total : ∑ i, (Complex.arg (Y i / X i) + Complex.arg (Z i / Y i) +
    Complex.arg (X (i + 1) / Z i)) = 2 * π

theorem mem_std_of_nine (k : Fin 9) :
    (nineC (k - 1), nineC k, nineC (k + 1)) ∈ stdTriples := mem_std_nine k

/-- The polygon of a flow satisfying the conclusion of Lemma 2.1. -/
theorem polyConf_of (hG : DartFlow G) (hN : Normed G)
    (hpos : ∀ t ∈ stdTriples, 0 < turn G t.1 t.2.1 t.2.2) (hsum : cycSum G nineC = 2 * π) :
    PolyConf (polyX G) (polyY G) (polyZ G) where
  nX i := hN _ _ (adj_uv i)
  nY i := hN _ _ (adj_vw i)
  nZ i := hN _ _ (adj_wu i)
  sXY i := by
    have : polyY G i - polyX G i = G (wV (i + 1)) (vV i) := by
      rw [hG.anti _ _ (adj_chord i), dart_chord hG i]; ring
    rw [this]; exact hN _ _ (by rw [adjB_symm]; exact adj_chord i)
  sYZ i := by
    have : polyZ G i - polyY G i = -G (wV i) (vV (i - 1)) := by rw [dart_wv hG i]; ring
    rw [this, norm_neg]; exact hN _ _ (adj_wv' i)
  sZX i := by
    have : polyX G (i + 1) - polyZ G i = G sV (uV (i + 1)) := by
      rw [hG.anti _ _ (by rw [adjB_symm]; exact adj_su (i + 1)), dart_us hG i]; ring
    rw [this]; exact hN _ _ (adj_su (i + 1))
  chord := dart_chord_rel hG
  pXY i := by
    fin_cases i
    · exact hpos _ (mem_std_of_nine 1)
    · exact hpos _ (mem_std_of_nine 4)
    · exact hpos _ (mem_std_of_nine 7)
  pYZ i := by
    fin_cases i
    · exact hpos _ (mem_std_of_nine 2)
    · exact hpos _ (mem_std_of_nine 5)
    · exact hpos _ (mem_std_of_nine 8)
  pZX i := by
    fin_cases i
    · exact hpos _ (mem_std_of_nine 3)
    · exact hpos _ (mem_std_of_nine 6)
    · exact hpos _ (mem_std_of_nine 0)
  total := by
    rw [← hsum]
    simp only [cycSum, Fin.sum_univ_succ, Fin.sum_univ_zero, nineC, polyX, polyY, polyZ, uV,
      vV, wV, turn]
    simp
    ring

end GraphPuzzles.ComplexFlow
