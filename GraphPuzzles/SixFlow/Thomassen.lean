module

public import GraphPuzzles.SixFlow.Tutte

@[expose] public section

/-!
# Thomassen's Proposition 1 in integer form

Thomassen (*Group flow, complex flow, unit vector flow, and the (2+ε)-flow conjecture*, JCTB 108
(2014), Proposition 1): a graph with a nowhere-zero 3-flow has, after reorientation, a flow with
values in the cube roots of unity `{1, ω, ω²}`; with respect to a fixed reference orientation the
values are the sixth roots of unity `±1, ±ω, ±ω²`. Writing such a flow as `h = a - b ω` with real
flows `a, b`, the identity `ω² = -1 - ω` turns the six values into the six integer pairs
`±(1,0), ±(0,1), ±(1,-1)` (equation `(eq:pairs)` of the paper, in the order `h = ±1, ∓ω, ∓ω²`).

We prove the statement directly in this integer form, following Thomassen's argument: the
edges with odd value `±1` form an even subgraph, which carries a circulation `d`; then
`g = (φ - d) / 2` is a `{0, ±1}`-flow, and `a = d + g`, `b = -g` are the required flows. They
satisfy `a - b = φ`, i.e. `h ≡ φ` modulo `1 - ω`.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The six integer pairs `±(1,0), ±(0,1), ±(1,-1)`: the coordinates `(a, b)` of the sixth roots
of unity `h = a - b ω`. -/
def IsSixthRootPair (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)

/-- **Thomassen's Proposition 1**, integer form: an integer flow with values in `{0, ±1, ±2}`
splits as `φ = a - b` into two integer flows such that `(a e, b e)` is one of the six pairs
`±(1,0), ±(0,1), ±(1,-1)` wherever `φ e ≠ 0`, and `a e = b e = 0` wherever `φ e = 0`. -/
theorem exists_sixthRoot_pair (φ : E → ℤ) (hφ : IsFlow G φ) (hb : ∀ e, |φ e| < 3) :
    ∃ a b : E → ℤ, IsFlow G a ∧ IsFlow G b ∧ (∀ e, a e - b e = φ e) ∧
      (∀ e, φ e = 0 → a e = 0 ∧ b e = 0) ∧ ∀ e, φ e ≠ 0 → IsSixthRootPair (a e) (b e) := by
  obtain ⟨d, hd, hdmod⟩ := exists_parity_flow (G := G) φ (fun v ↦ by rw [hφ v]; exact dvd_zero 2)
  have hpar : ∀ e, 2 ∣ φ e - d e := fun e ↦
    Int.ModEq.dvd (hdmod e).1
  let g : E → ℤ := fun e ↦ (φ e - d e) / 2
  have hg2 : ∀ e, 2 * g e = φ e - d e := fun e ↦ Int.mul_ediv_cancel' (hpar e)
  have hgflow : IsFlow G g := by
    intro v
    have h2 : (2 : ℤ) • g = φ - d := funext fun e ↦ by simp [hg2 e]
    have := (hφ.sub hd) v
    rw [← h2, div_zsmul, smul_eq_mul] at this
    omega
  refine ⟨d + g, -g, hd.add hgflow, hgflow.neg, fun e ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.neg_apply]
    linarith [hg2 e]
  · have h1 := hb e
    have h2 := (hdmod e).2
    have h3 := (hdmod e).1
    have h4 := hg2 e
    rw [abs_lt] at h1 h2
    unfold Int.ModEq at h3
    simp only [Pi.add_apply, Pi.neg_apply]
    omega
  · have h1 := hb e
    have h2 := (hdmod e).2
    have h3 := (hdmod e).1
    have h4 := hg2 e
    rw [abs_lt] at h1 h2
    unfold Int.ModEq at h3
    simp only [Pi.add_apply, Pi.neg_apply, IsSixthRootPair]
    omega

end GraphPuzzles.SixFlow
