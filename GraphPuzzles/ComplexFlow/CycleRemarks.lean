module

public import GraphPuzzles.ComplexFlow.CycleMain

@[expose] public section

/-!
# Lemma 2.1: the remaining edges and the thirty positive turns

The labels of Lemma 2.1 are `s = 0`, `(u₀, u₁, u₂) = (1, 4, 5)`, `(v₀, v₁, v₂) = (2, 9, 8)` and
`(w₀, w₁, w₂) = (3, 7, 6)` (`sV`, `uV`, `vV`, `wV` of `PetersenData`).

* `nineC_labels`, `pent_labels`, `hexC_labels`: the five cycles of `CycleMain` are the paper's
  `u₀v₀w₀u₁v₁w₁u₂v₂w₂`, `uᵢ w_{i-1} v_{i+1} u_{i+1} s` and `v₀w₁v₁w₂v₂w₀`.
* `remaining_edges`: the edges of `P` off the nine-cycle are `s uᵢ` and `vᵢ w_{i+1}`.
* `positive_turns_once`: after the relabelling of Lemma 2.1, a turn `x → c → y` of the flow is
  positive exactly when `(x, c, y)` is one of the thirty triples along the five cycles, and these
  thirty triples are distinct; so the five cycles contain each of the `30` positive turns once.
-/

namespace GraphPuzzles.ComplexFlow

open Real

theorem labels_cover : ∀ x : Fin 10, x = sV ∨ ∃ i, x = uV i ∨ x = vV i ∨ x = wV i := by
  decide

/-- The nine-cycle is `u₀ v₀ w₀ u₁ v₁ w₁ u₂ v₂ w₂`. -/
theorem nineC_labels : nineC = ![uV 0, vV 0, wV 0, uV 1, vV 1, wV 1, uV 2, vV 2, wV 2] := by
  decide

/-- The three pentagons are `uᵢ w_{i-1} v_{i+1} u_{i+1} s`. -/
theorem pent_labels :
    pentA = ![uV 0, wV 2, vV 1, uV 1, sV] ∧ pentB = ![uV 1, wV 0, vV 2, uV 2, sV] ∧
      pentC = ![uV 2, wV 1, vV 0, uV 0, sV] := by
  decide

/-- The hexagon is `v₀ w₁ v₁ w₂ v₂ w₀`. -/
theorem hexC_labels : hexC = ![vV 0, wV 1, vV 1, wV 2, vV 2, wV 0] := by decide

/-- **Lemma 2.1, the remaining edges.** Two vertices of `P` are adjacent iff they are
consecutive on the nine-cycle, or form one of the pairs `s uᵢ` or `vᵢ w_{i+1}`. -/
theorem remaining_edges : ∀ x y : Fin 10, adjB x y = true ↔
    (∃ k : Fin 9, (x = nineC k ∧ y = nineC (k + 1)) ∨ (y = nineC k ∧ x = nineC (k + 1))) ∨
    (∃ i : Fin 3, (x = sV ∧ y = uV i) ∨ (y = sV ∧ x = uV i)) ∨
    (∃ i : Fin 3, (x = vV i ∧ y = wV (i + 1)) ∨ (y = vV i ∧ x = wV (i + 1))) := by
  decide

/-- The thirty triples are distinct. -/
theorem stdTriples_nodup : stdTriples.Nodup ∧ stdTriples.length = 30 := by
  refine ⟨?_, by decide⟩
  decide +kernel

/-- At every vertex, each ordered pair of distinct neighbours occurs in `stdTriples` in exactly
one of its two orders. -/
theorem std_or_rev : ∀ x c y : Fin 10, adjB c x = true → adjB c y = true → x ≠ y →
    ((x, c, y) ∈ stdTriples ↔ (y, c, x) ∉ stdTriples) := by
  decide +kernel

variable {F : Fin 10 → Fin 10 → ℂ}

/-- The turns along `x → c → y` and `y → c → x` are not both positive. -/
theorem not_both_pos (hF : DartFlow F) (hN : Normed F) {x c y : Fin 10} (hx : adjB c x = true)
    (hy : adjB c y = true) (hxy : x ≠ y) (h1 : 0 < turn F x c y) : ¬ 0 < turn F y c x := by
  obtain ⟨i, rfl⟩ := (adjB_iff c x).1 hx
  obtain ⟨j, rfl⟩ := (adjB_iff c y).1 hy
  have hij : i ≠ j := fun h ↦ hxy (by rw [h])
  rw [turn_pos_iff hF hN c hij] at h1
  rw [turn_pos_iff hF hN c (Ne.symm hij), cross_anti]
  intro h2; linarith

/-- **Lemma 2.1, the thirty positive turns.** For the relabelling of Lemma 2.1, the turn along
`x → c → y` is positive exactly when `(x, c, y)` is one of the thirty triples along the
nine-cycle, the three pentagons and the hexagon, and these triples are distinct: the five
cycles contain each of the `30` positive turns once. -/
theorem positive_turns_once (hF : DartFlow F) (hN : Normed F) : ∃ φ ∈ auts,
    stdTriples.Nodup ∧ stdTriples.length = 30 ∧
    ∀ x c y : Fin 10, adjB c x = true → adjB c y = true → x ≠ y →
      (0 < turn (pullF F φ) x c y ↔ (x, c, y) ∈ stdTriples) := by
  obtain ⟨φ, hφ, hpos, -⟩ := cycle_lemma hF hN
  have hA := auts_isAut hφ
  refine ⟨φ, hφ, stdTriples_nodup.1, stdTriples_nodup.2, fun x c y hx hy hxy ↦ ⟨fun h ↦ ?_,
    fun h ↦ hpos _ h⟩⟩
  by_contra hn
  have hrev : (y, c, x) ∈ stdTriples := by
    by_contra h'
    exact hn ((std_or_rev x c y hx hy hxy).2 h')
  exact not_both_pos (hF.pull hA) (hN.pull hA) hx hy hxy h (hpos _ hrev)

end GraphPuzzles.ComplexFlow
