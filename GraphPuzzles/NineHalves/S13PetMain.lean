module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.NineHalves.S2JaeMain
public import GraphPuzzles.FlowPolynomial.Petersen
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The circular flow number of the Petersen graph is `5`

`fcPetersenFiveStatement`: the Petersen graph has no `3`-edge-colouring, it has a circular
nowhere-zero `5`-flow, and it has no circular nowhere-zero `r`-flow with `r < 5`.

For the lower bound, let `φ` be a circular nowhere-zero `r`-flow with `r < 5`, let `σ e` be the
sign of `φ e`, and let `s = div σ`. For every vertex set `X` with a non-empty cut,
`5 |s(X)| < 3 |δ(X)|` (`sign_cut_lt`). In the Petersen graph this makes `s` a signing, and no path
with three vertices is monochromatic, because its cut has five edges. The ten signings with this
property have a non-zero sum over all vertices, whereas `s(V) = 0`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Pet

open LoopMultigraph SixFlow Frank

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : LoopMultigraph V E}

/-- The sign of a real number, with value `1` at `0`. -/
noncomputable def sgn (x : ℝ) : ℤ := if 0 ≤ x then 1 else -1

theorem sgn_cases (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The estimate for one value of the flow. -/
theorem sgn_bound {r x : ℝ} (h1 : 1 ≤ |x|) (h2 : |x| ≤ r - 1) :
    |r * (sgn x : ℝ) - 2 * x| ≤ r - 2 := by
  unfold sgn
  split_ifs with h
  · rw [abs_of_nonneg h] at h1 h2
    rw [abs_le]; push_cast; constructor <;> linarith
  · rw [abs_of_neg (not_le.mp h)] at h1 h2
    rw [abs_le]; push_cast; constructor <;> linarith

/-- For a circular nowhere-zero `r`-flow, `r |s(X)| ≤ (r - 2) |δ(X)|`, where `s` is the divergence
of the signs of the flow. -/
theorem sign_cut_le {r : ℝ} {φ : E → ℝ} (hφ : IsFlow G φ)
    (hb : ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1) (X : Finset V) :
    |r * ((∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v : ℤ) : ℝ)| ≤ (r - 2) * (cutCard G X : ℝ) := by
  have h0 : ∑ v ∈ X, div G φ v = 0 := Finset.sum_eq_zero fun v _ ↦ hφ v
  rw [sum_div, ← Finset.sum_sub_distrib] at h0
  have hs : r * ((∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v : ℤ) : ℝ) =
      ∑ e, (r * (((if G.endAt e 0 ∈ X then sgn (φ e) else 0) -
        (if G.endAt e 1 ∈ X then sgn (φ e) else 0) : ℤ) : ℝ) -
        2 * ((if G.endAt e 0 ∈ X then φ e else 0) - (if G.endAt e 1 ∈ X then φ e else 0))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, sum_div,
      ← Finset.sum_sub_distrib]
    push_cast
    ring
  rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold cutCard
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hk := sgn_bound (hb e).1 (hb e).2
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X
  · simp [Crosses, h0, h1]
  · simpa [Crosses, h0, h1] using hk
  · rw [← abs_neg]
    simp only [h0, h1, ↓reduceIte]
    refine le_trans (le_of_eq ?_) (hk.trans (le_of_eq ?_))
    · congr 1; ring
    · simp [Crosses, h0, h1]
  · simp [Crosses, h0, h1]

/-- For a circular nowhere-zero `r`-flow with `r < 5`, `5 |s(X)| < 3 |δ(X)|` for every vertex set
`X` with a non-empty cut. -/
theorem sign_cut_lt {r : ℝ} (hr : r < 5) {φ : E → ℝ} (hφ : IsFlow G φ)
    (hb : ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1) (X : Finset V) (hX : 0 < cutCard G X) :
    5 * |∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v| < 3 * (cutCard G X : ℤ) := by
  have h := sign_cut_le hφ hb X
  have hE : Nonempty E := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [cutCard] at hX
  obtain ⟨e⟩ := hE
  have hr2 : 2 ≤ r := by linarith [(hb e).1, (hb e).2]
  have hc : (0 : ℝ) < cutCard G X := by exact_mod_cast hX
  rw [abs_mul, abs_of_nonneg (by linarith)] at h
  have key : 5 * |((∑ v ∈ X, div G (fun e ↦ sgn (φ e)) v : ℤ) : ℝ)| < 3 * (cutCard G X : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ r),
      mul_pos (by linarith : (0 : ℝ) < 5 - r) hc]
  exact_mod_cast key

end General

/-- The vertex sets of the thirty paths with three vertices. -/
def paths : List (Fin 10 × Fin 10 × Fin 10) :=
  [(1, 0, 4), (1, 0, 5), (4, 0, 5), (0, 1, 2), (0, 1, 6), (2, 1, 6), (1, 2, 3), (1, 2, 7),
   (3, 2, 7), (2, 3, 4), (2, 3, 8), (4, 3, 8), (3, 4, 0), (3, 4, 9), (0, 4, 9), (0, 5, 7),
   (0, 5, 8), (7, 5, 8), (1, 6, 8), (1, 6, 9), (8, 6, 9), (2, 7, 5), (2, 7, 9), (5, 7, 9),
   (3, 8, 6), (3, 8, 5), (6, 8, 5), (4, 9, 7), (4, 9, 6), (7, 9, 6)]

theorem paths_cut : ∀ p ∈ paths, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
    cutCard petersen {p.1, p.2.1, p.2.2} = 5 := by decide +kernel

theorem vertex_cut : ∀ v, cutCard petersen {v} = 3 := by decide +kernel

/-- Value of a sign. -/
def val (b : Bool) : ℤ := if b then 1 else -1

/-- A signing in which no path with three vertices is monochromatic has a non-zero sum. -/
theorem no_signing : ∀ a b c d e f g h i j : Bool,
    (∀ p ∈ paths, ¬ (![a, b, c, d, e, f, g, h, i, j] p.1 = ![a, b, c, d, e, f, g, h, i, j] p.2.1 ∧
      ![a, b, c, d, e, f, g, h, i, j] p.2.1 = ![a, b, c, d, e, f, g, h, i, j] p.2.2)) →
    val a + val b + val c + val d + val e + val f + val g + val h + val i + val j ≠ 0 := by
  decide +kernel

theorem div_one : ∀ v, div petersen (fun _ ↦ (1 : ZMod 2)) v = 1 := by decide +kernel

/-- The divergence of a function with values `±1` is odd at every vertex. -/
theorem div_odd {σ : Fin 15 → ℤ} (hσ : ∀ e, σ e = 1 ∨ σ e = -1) (v : Fin 10) :
    div petersen σ v ≠ 0 := by
  intro h
  have h1 := div_map (G := petersen) (Int.castAddHom (ZMod 2)) σ v
  have h2 : (fun e ↦ Int.castAddHom (ZMod 2) (σ e)) = fun _ ↦ (1 : ZMod 2) := by
    funext e
    rcases hσ e with h | h <;> rw [h] <;> decide
  rw [h2, div_one, h, map_zero] at h1
  exact absurd h1 (by decide)

/-- The Petersen graph has no circular nowhere-zero `r`-flow with `r < 5`. -/
theorem not_hasCircularFlow {r : ℝ} (hr : r < 5) : ¬ HasCircularFlow petersen r := by
  rintro ⟨φ, hφ, hb⟩
  have hcut := sign_cut_lt hr hφ hb
  have hodd := div_odd (σ := fun e ↦ sgn (φ e)) fun e ↦ sgn_cases _
  have hsum := sum_univ_div (G := petersen) (fun e ↦ sgn (φ e))
  generalize div petersen (fun e ↦ sgn (φ e)) = s at hcut hodd hsum
  have hs : ∀ v, s v = val (decide (0 < s v)) := by
    intro v
    have h := hcut {v} (by rw [vertex_cut]; decide)
    rw [vertex_cut, Finset.sum_singleton] at h
    have h0 := hodd v
    have h1 := abs_lt.mp (show |s v| < 2 by push_cast at h; omega)
    unfold val
    by_cases hp : 0 < s v <;> simp [hp] <;> omega
  obtain ⟨t, hs⟩ : ∃ t : Fin 10 → Bool, ∀ v, s v = val (t v) := ⟨_, hs⟩
  have ht : ![t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9] = t := by
    funext v; fin_cases v <;> rfl
  refine no_signing (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) ?_ ?_
  · rw [ht]
    rintro p hp ⟨h1, h2⟩
    obtain ⟨n1, n2, n3, hc⟩ := paths_cut p hp
    have h := hcut {p.1, p.2.1, p.2.2} (by rw [hc]; decide)
    rw [hc, Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
      Finset.sum_singleton, hs, hs, hs, h1, h2] at h
    generalize t p.2.2 = b at h
    revert h
    cases b <;> decide
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hs] at hsum
    rw [← hsum]
    simp only [add_assoc, add_zero]
    rfl

/-- Twice an integer nowhere-zero `5`-flow. -/
def flow : Fin 15 → ℤ := ![2, 4, 2, 4, 6, 4, -2, 2, -2, -2, 6, 4, 8, 2, 6]

theorem flow_isFlow : IsFlow petersen flow := by
  unfold IsFlow; decide +kernel

theorem flow_bound : ∀ e, (5 : ℤ) - 3 ≤ |flow e| ∧ |flow e| ≤ 5 + 3 := by decide +kernel

theorem hasCircularFlow_five : HasCircularFlow petersen 5 := by
  have h := S2Jae.hasCircularFlow_of_flow (by norm_num) flow_isFlow flow_bound
  norm_num at h
  exact h

/-- The three non-zero colours. -/
def col : Fin 3 → Color := ![(1, 0), (0, 1), (1, 1)]

theorem col_ne : ∀ i, col i ≠ 0 := by decide

theorem col_inj : ∀ i j, col i = col j → i = j := by decide

theorem loopless : ∀ e, ∀ i j : Fin 2, petersen.endAt e i = petersen.endAt e j → i = j := by
  decide +kernel

theorem not_isColourable : ¬ IsColourable petersen := by
  rintro ⟨c, hc⟩
  refine FlowPolynomial.petersen_not_colourable ⟨fun e ↦ col (c e), fun e _ ↦ col_ne _, ?_⟩
  rintro v - ⟨⟨e, i⟩, h₁⟩ ⟨⟨e', j⟩, h₂⟩ - - h
  have hend : petersen.endAt e i = petersen.endAt e' j := h₁.trans h₂.symm
  have hee : e = e' := by
    by_contra hne
    exact hc e e' hne i j hend (col_inj _ _ h)
  subst hee
  obtain rfl := loopless e i j hend
  rfl

/-- The circular flow number of the Petersen graph is `5`, and the Petersen graph has no
`3`-edge-colouring. -/
theorem fcPetersenFiveStatement : FcPetersenFiveStatement :=
  ⟨not_isColourable, hasCircularFlow_five, fun _ hr ↦ not_hasCircularFlow hr⟩

end S13Pet
end NineHalves
end GraphPuzzles
