module

public import GraphPuzzles.SixPoles.Counts
public import GraphPuzzles.SixPoles.Table

@[expose] public section

/-!
# Five unrealisable colour sets (Section 3 of the paper)

For `i ∈ {13, 14, 15, 16, 28}` and an ordered cubic `6`-pole `P` with `Col(P) ⊆ E_i`, every
count vanishes, so `P` is uncolourable (Theorem five-obstructions).  The proofs follow
Section 3 of the paper line by line: Lemma rect-sq (i) expresses the counts `b_e` through the
three `4`-cycles of the bichromatic graph, rules (a) and (b) (instances of Lemma rect-sq (ii))
give the paper's equations, and `omega` solves the resulting system over `ℕ`.

Pairs and matchings are numbered from `0`: the pair `e_j` of the paper is `pr (j - 1)` and the
matching `M_i` is `mt (i - 1)`.  In the comments pairs are written with the paper's positions.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

/-! ## The bichromatic graphs and their `4`-cycles -/

/-- `C₁ = {14, 16, 34, 36}` in the prism `Γ_pr`. -/
def C1 : Finset (Fin 15) := {2, 4, 9, 11}
/-- `C₂ = {15, 16, 25, 26}` in the prism `Γ_pr`. -/
def C2 : Finset (Fin 15) := {3, 4, 7, 8}
/-- `C₃ = {23, 25, 34, 45}` in the prism `Γ_pr`. -/
def C3 : Finset (Fin 15) := {5, 7, 9, 12}
/-- `C₁ = {15, 16, 45, 46}` in `Γ₂₈`. -/
def D1 : Finset (Fin 15) := {3, 4, 12, 13}
/-- `C₂ = {23, 24, 36, 46}` in `Γ₂₈`. -/
def D2 : Finset (Fin 15) := {5, 6, 11, 13}
/-- `C₃ = {34, 36, 45, 56}` in `Γ₂₈`. -/
def D3 : Finset (Fin 15) := {9, 11, 12, 14}

/-- The prism `Γ_pr = {14,15,16,23,25,26,34,36,45}` (eq:Gpr). -/
def Gpr : Finset (Fin 15) := {2, 3, 4, 5, 7, 8, 9, 11, 12}
/-- The graph `Γ₂₈ = {15,16,23,24,34,36,45,46,56}` (eq:G28). -/
def G28 : Finset (Fin 15) := {3, 4, 5, 6, 9, 11, 12, 13, 14}

/-- Decoding the five integers of Table 2 by the mask formula (eq:mask-formula): none of the
five sets contains `A`, their bichromatic graphs are `Γ_pr` and `Γ₂₈`, and their index sets
`I` are those of the table in Section 3. -/
theorem five_decoded :
    Eset 13 = triple false Gpr {7, 11, 12} ∧
    Eset 14 = triple false Gpr {3, 5, 6, 7, 8, 11, 13} ∧
    Eset 15 = triple false Gpr {1, 2, 3, 4, 6, 11, 13} ∧
    Eset 16 = triple false Gpr {0, 2, 3, 4, 8, 9, 13} ∧
    Eset 28 = triple false G28 {3, 4, 10, 12, 14} := by
  decide +kernel

/-- The characteristic vectors agree with the paper's formula `ch(α; Γ; I)`. -/
theorem five_masks :
    ch false Gpr {7, 11, 12} = 259391628 ∧ ch false Gpr {3, 5, 6, 7, 8, 11, 13} = 259394506 ∧
    ch false Gpr {1, 2, 3, 4, 6, 11, 13} = 259407114 ∧
    ch false Gpr {0, 2, 3, 4, 8, 9, 13} = 259415138 ∧
    ch false G28 {3, 4, 10, 12, 14} = 127372309 := by
  decide +kernel

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {P : Pole H 6}

/-! ## The set `E₁₃` -/

theorem counts_E13 (hl : P.AllLive) (hX : P.Col ⊆ Eset 13) : ∀ y ∈ Eset 13, P.count y = 0 := by
  have hA : tA ∉ Eset 13 := by decide +kernel
  -- Lemma rect-sq (i): the counts `b_e` through `q₁, q₂, q₃`.
  have b14 := count_tB hl hX hA 2 [C1] (by decide +kernel)
  have b15 := count_tB hl hX hA 3 [C2] (by decide +kernel)
  have b16 := count_tB hl hX hA 4 [C1, C2] (by decide +kernel)
  have b23 := count_tB hl hX hA 5 [C3] (by decide +kernel)
  have b25 := count_tB hl hX hA 7 [C2, C3] (by decide +kernel)
  have b26 := count_tB hl hX hA 8 [C2] (by decide +kernel)
  have b34 := count_tB hl hX hA 9 [C1, C3] (by decide +kernel)
  have b36 := count_tB hl hX hA 11 [C1] (by decide +kernel)
  have b45 := count_tB hl hX hA 12 [C3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  -- Rule (a) at the pairs `14, 25, 15, 34, 23, 16`.
  have r14 := rule_two hl hX 2 (tB 2) (tT 7) (by decide +kernel) (by decide)
  have r25 := rule_two hl hX 7 (tB 7) (tT 7) (by decide +kernel) (by decide)
  have r15 := rule_two hl hX 3 (tB 3) (tT 11) (by decide +kernel) (by decide)
  have r34 := rule_two hl hX 9 (tB 9) (tT 11) (by decide +kernel) (by decide)
  have r23 := rule_two hl hX 5 (tB 5) (tT 12) (by decide +kernel) (by decide)
  have r16 := rule_two hl hX 4 (tB 4) (tT 12) (by decide +kernel) (by decide)
  have hmem : ∀ y ∈ Eset 13, y = tB 2 ∨ y = tB 3 ∨ y = tB 4 ∨ y = tB 5 ∨ y = tB 7 ∨
      y = tB 8 ∨ y = tB 9 ∨ y = tB 11 ∨ y = tB 12 ∨ y = tT 7 ∨ y = tT 11 ∨ y = tT 12 := by
    decide +kernel
  intro y hy
  rcases hmem y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ## The set `E₁₄` -/

theorem counts_E14 (hl : P.AllLive) (hX : P.Col ⊆ Eset 14) : ∀ y ∈ Eset 14, P.count y = 0 := by
  have hA : tA ∉ Eset 14 := by decide +kernel
  have b14 := count_tB hl hX hA 2 [C1] (by decide +kernel)
  have b15 := count_tB hl hX hA 3 [C2] (by decide +kernel)
  have b16 := count_tB hl hX hA 4 [C1, C2] (by decide +kernel)
  have b23 := count_tB hl hX hA 5 [C3] (by decide +kernel)
  have b25 := count_tB hl hX hA 7 [C2, C3] (by decide +kernel)
  have b26 := count_tB hl hX hA 8 [C2] (by decide +kernel)
  have b34 := count_tB hl hX hA 9 [C1, C3] (by decide +kernel)
  have b36 := count_tB hl hX hA 11 [C1] (by decide +kernel)
  have b45 := count_tB hl hX hA 12 [C3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  -- Rule (a) at `36, 25, 15, 34`.
  have r36 := rule_two hl hX 11 (tB 11) (tT 7) (by decide +kernel) (by decide)
  have r25 := rule_two hl hX 7 (tB 7) (tT 7) (by decide +kernel) (by decide)
  have r15 := rule_two hl hX 3 (tB 3) (tT 11) (by decide +kernel) (by decide)
  have r34 := rule_two hl hX 9 (tB 9) (tT 11) (by decide +kernel) (by decide)
  -- Rule (b) at `13` and `24`.
  have r13 := rule_two hl hX 1 (tT 3) (tT 5) (by decide +kernel) (by decide)
  have r24 := rule_two hl hX 6 (tT 3) (tT 13) (by decide +kernel) (by decide)
  -- Rule (a) at `45` and `16`.
  have r45 := rule_two hl hX 12 (tB 12) (tT 5) (by decide +kernel) (by decide)
  have r16 := rule_two hl hX 4 (tB 4) (tT 13) (by decide +kernel) (by decide)
  -- Rule (a) at `23`, rule (b) at `35`.
  have r23 := rule_two hl hX 5 (tB 5) (tT 6) (by decide +kernel) (by decide)
  have r35 := rule_two hl hX 10 (tT 8) (tT 13) (by decide +kernel) (by decide)
  have hmem : ∀ y ∈ Eset 14, y = tB 2 ∨ y = tB 3 ∨ y = tB 4 ∨ y = tB 5 ∨ y = tB 7 ∨
      y = tB 8 ∨ y = tB 9 ∨ y = tB 11 ∨ y = tB 12 ∨ y = tT 3 ∨ y = tT 5 ∨ y = tT 6 ∨
      y = tT 7 ∨ y = tT 8 ∨ y = tT 11 ∨ y = tT 13 := by
    decide +kernel
  intro y hy
  rcases hmem y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> omega

/-! ## The set `E₁₅` -/

theorem counts_E15 (hl : P.AllLive) (hX : P.Col ⊆ Eset 15) : ∀ y ∈ Eset 15, P.count y = 0 := by
  have hA : tA ∉ Eset 15 := by decide +kernel
  have b14 := count_tB hl hX hA 2 [C1] (by decide +kernel)
  have b15 := count_tB hl hX hA 3 [C2] (by decide +kernel)
  have b16 := count_tB hl hX hA 4 [C1, C2] (by decide +kernel)
  have b23 := count_tB hl hX hA 5 [C3] (by decide +kernel)
  have b25 := count_tB hl hX hA 7 [C2, C3] (by decide +kernel)
  have b26 := count_tB hl hX hA 8 [C2] (by decide +kernel)
  have b34 := count_tB hl hX hA 9 [C1, C3] (by decide +kernel)
  have b36 := count_tB hl hX hA 11 [C1] (by decide +kernel)
  have b45 := count_tB hl hX hA 12 [C3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  -- Rule (b) at `12, 46, 35`.
  have r12 := rule_two hl hX 0 (tT 1) (tT 2) (by decide +kernel) (by decide)
  have r46 := rule_two hl hX 13 (tT 1) (tT 4) (by decide +kernel) (by decide)
  have r35 := rule_two hl hX 10 (tT 1) (tT 13) (by decide +kernel) (by decide)
  -- Rule (a) at `36, 25, 15, 34, 45, 16`.
  have r36 := rule_two hl hX 11 (tB 11) (tT 2) (by decide +kernel) (by decide)
  have r25 := rule_two hl hX 7 (tB 7) (tT 4) (by decide +kernel) (by decide)
  have r15 := rule_two hl hX 3 (tB 3) (tT 11) (by decide +kernel) (by decide)
  have r34 := rule_two hl hX 9 (tB 9) (tT 11) (by decide +kernel) (by decide)
  have r45 := rule_two hl hX 12 (tB 12) (tT 2) (by decide +kernel) (by decide)
  have r16 := rule_two hl hX 4 (tB 4) (tT 13) (by decide +kernel) (by decide)
  -- Rule (a) at `14`, rule (b) at `13`.
  have r14 := rule_two hl hX 2 (tB 2) (tT 6) (by decide +kernel) (by decide)
  have r13 := rule_two hl hX 1 (tT 3) (tT 4) (by decide +kernel) (by decide)
  have hmem : ∀ y ∈ Eset 15, y = tB 2 ∨ y = tB 3 ∨ y = tB 4 ∨ y = tB 5 ∨ y = tB 7 ∨
      y = tB 8 ∨ y = tB 9 ∨ y = tB 11 ∨ y = tB 12 ∨ y = tT 1 ∨ y = tT 2 ∨ y = tT 3 ∨
      y = tT 4 ∨ y = tT 6 ∨ y = tT 11 ∨ y = tT 13 := by
    decide +kernel
  intro y hy
  rcases hmem y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> omega

/-! ## The set `E₁₆` -/

theorem counts_E16 (hl : P.AllLive) (hX : P.Col ⊆ Eset 16) : ∀ y ∈ Eset 16, P.count y = 0 := by
  have hA : tA ∉ Eset 16 := by decide +kernel
  have b14 := count_tB hl hX hA 2 [C1] (by decide +kernel)
  have b15 := count_tB hl hX hA 3 [C2] (by decide +kernel)
  have b16 := count_tB hl hX hA 4 [C1, C2] (by decide +kernel)
  have b23 := count_tB hl hX hA 5 [C3] (by decide +kernel)
  have b25 := count_tB hl hX hA 7 [C2, C3] (by decide +kernel)
  have b26 := count_tB hl hX hA 8 [C2] (by decide +kernel)
  have b34 := count_tB hl hX hA 9 [C1, C3] (by decide +kernel)
  have b36 := count_tB hl hX hA 11 [C1] (by decide +kernel)
  have b45 := count_tB hl hX hA 12 [C3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  -- Rule (b) at `35`, rule (a) at `14` and `16`.
  have r35 := rule_two hl hX 10 (tT 8) (tT 13) (by decide +kernel) (by decide)
  have r14 := rule_two hl hX 2 (tB 2) (tT 8) (by decide +kernel) (by decide)
  have r16 := rule_two hl hX 4 (tB 4) (tT 13) (by decide +kernel) (by decide)
  -- Rule (a) at `23, 15, 36, 45`.
  have r23 := rule_two hl hX 5 (tB 5) (tT 9) (by decide +kernel) (by decide)
  have r15 := rule_two hl hX 3 (tB 3) (tT 9) (by decide +kernel) (by decide)
  have r36 := rule_two hl hX 11 (tB 11) (tT 2) (by decide +kernel) (by decide)
  have r45 := rule_two hl hX 12 (tB 12) (tT 2) (by decide +kernel) (by decide)
  -- Rule (a) at `34` and `25`, rule (b) at `13`.
  have r34 := rule_two hl hX 9 (tB 9) (tT 0) (by decide +kernel) (by decide)
  have r25 := rule_two hl hX 7 (tB 7) (tT 4) (by decide +kernel) (by decide)
  have r13 := rule_two hl hX 1 (tT 3) (tT 4) (by decide +kernel) (by decide)
  have hmem : ∀ y ∈ Eset 16, y = tB 2 ∨ y = tB 3 ∨ y = tB 4 ∨ y = tB 5 ∨ y = tB 7 ∨
      y = tB 8 ∨ y = tB 9 ∨ y = tB 11 ∨ y = tB 12 ∨ y = tT 0 ∨ y = tT 2 ∨ y = tT 3 ∨
      y = tT 4 ∨ y = tT 8 ∨ y = tT 9 ∨ y = tT 13 := by
    decide +kernel
  intro y hy
  rcases hmem y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> omega

/-! ## The set `E₂₈` -/

theorem counts_E28 (hl : P.AllLive) (hX : P.Col ⊆ Eset 28) : ∀ y ∈ Eset 28, P.count y = 0 := by
  have hA : tA ∉ Eset 28 := by decide +kernel
  have b15 := count_tB hl hX hA 3 [D1] (by decide +kernel)
  have b16 := count_tB hl hX hA 4 [D1] (by decide +kernel)
  have b23 := count_tB hl hX hA 5 [D2] (by decide +kernel)
  have b24 := count_tB hl hX hA 6 [D2] (by decide +kernel)
  have b34 := count_tB hl hX hA 9 [D3] (by decide +kernel)
  have b36 := count_tB hl hX hA 11 [D2, D3] (by decide +kernel)
  have b45 := count_tB hl hX hA 12 [D1, D3] (by decide +kernel)
  have b46 := count_tB hl hX hA 13 [D1, D2] (by decide +kernel)
  have b56 := count_tB hl hX hA 14 [D3] (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
  -- Rule (a) at `15, 36, 23, 45`.
  have r15 := rule_two hl hX 3 (tB 3) (tT 10) (by decide +kernel) (by decide)
  have r36 := rule_two hl hX 11 (tB 11) (tT 10) (by decide +kernel) (by decide)
  have r23 := rule_two hl hX 5 (tB 5) (tT 12) (by decide +kernel) (by decide)
  have r45 := rule_two hl hX 12 (tB 12) (tT 12) (by decide +kernel) (by decide)
  -- Rule (b) at `13`, rule (a) at `56, 46` and `34`.
  have r13 := rule_two hl hX 1 (tT 3) (tT 4) (by decide +kernel) (by decide)
  have r56 := rule_two hl hX 14 (tB 14) (tT 3) (by decide +kernel) (by decide)
  have r46 := rule_two hl hX 13 (tB 13) (tT 4) (by decide +kernel) (by decide)
  have r34 := rule_two hl hX 9 (tB 9) (tT 14) (by decide +kernel) (by decide)
  have hmem : ∀ y ∈ Eset 28, y = tB 3 ∨ y = tB 4 ∨ y = tB 5 ∨ y = tB 6 ∨ y = tB 9 ∨
      y = tB 11 ∨ y = tB 12 ∨ y = tB 13 ∨ y = tB 14 ∨ y = tT 3 ∨ y = tT 4 ∨ y = tT 10 ∨
      y = tT 12 ∨ y = tT 14 := by
    decide +kernel
  intro y hy
  rcases hmem y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> omega

/-! ## Theorem five-obstructions -/

/-- **Theorem five-obstructions.** Let `P` be an ordered cubic `6`-pole. If
`Col(P) ⊆ E_i` for some `i ∈ {13, 14, 15, 16, 28}`, then `P` is uncolourable. -/
theorem five_obstructions (hl : P.AllLive) {i : ℕ} (hi : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
    i = 28) (h : P.Col ⊆ Eset i) (g : E → Color) : ¬ P.IsColouring g := by
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact not_isColouring_of_counts hl h (counts_E13 hl h) g
  · exact not_isColouring_of_counts hl h (counts_E14 hl h) g
  · exact not_isColouring_of_counts hl h (counts_E15 hl h) g
  · exact not_isColouring_of_counts hl h (counts_E16 hl h) g
  · exact not_isColouring_of_counts hl h (counts_E28 hl h) g

end Pole
end SixPoles
end GraphPuzzles
