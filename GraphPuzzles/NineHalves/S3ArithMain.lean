module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2GenMain

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: v1 Lemma 3.2 and complements of violating sets

`sgArithStatement` lists the violations of `(9, 5)` that the inequality `2 |s(U)| ≤ |δ(U)| + 1`
permits; `sgComplementStatement` passes from a violating set to its complement.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Arith

open LoopMultigraph SixFlow FiveFlowOddness

universe u v

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a cubic graph a non-empty vertex set that induces a forest is left by at least three
edges. -/
theorem three_le_cutCard {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3) {X : Finset V}
    (hne : X.Nonempty) (hX : ¬ HasCycle G X) : 3 ≤ cutCard G X := by
  have h := S2Gen.preForestStatement V E G hdeg X hX
  obtain ⟨v, hv⟩ := hne
  have h1 : 0 < X.card := Finset.card_pos.2 ⟨v, hv⟩
  have h2 : 0 < (FrankPermutation.compsIn G X).card :=
    Finset.card_pos.2 ⟨_, FrankPermutation.FCuts.mem_compsIn.2 ⟨v, hv, rfl⟩⟩
  omega

omit [DecidableEq E] in
theorem nonempty_of_cutCard_ne_zero {G : LoopMultigraph V E} {X : Finset V}
    (h : cutCard G X ≠ 0) : X.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  exact h (by simp [cutCard, Crosses])

/-- In a cyclically `5`-edge-connected cubic graph every non-empty cut has at least three edges. -/
theorem cutCard_eq_zero_or_three_le {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) (U : Finset V) : cutCard G U = 0 ∨ 3 ≤ cutCard G U := by
  by_cases h0 : cutCard G U = 0
  · exact Or.inl h0
  right
  have hc : cutCard G Uᶜ = cutCard G U := Shore.cutCard_compl G U
  by_cases h1 : HasCycle G U
  · by_cases h2 : HasCycle G Uᶜ
    · have := hcyc U ⟨h1, h2⟩
      omega
    · rw [← hc]
      exact three_le_cutCard hdeg (nonempty_of_cutCard_ne_zero (by rwa [hc])) h2
  · exact three_le_cutCard hdeg (nonempty_of_cutCard_ne_zero h0) h1

omit [Fintype E] [DecidableEq E] in
theorem sum_compl_of_sum_eq_zero {s : V → ℤ} (hs : ∑ v, s v = 0) (U : Finset V) :
    ∑ v ∈ Uᶜ, s v = -∑ v ∈ U, s v := by
  have := Finset.sum_add_sum_compl U s
  omega

omit [DecidableEq E] in
/-- The complement of a violating set is violating, for a function with sum zero. -/
theorem violates_compl {G : LoopMultigraph V E} {s : V → ℤ} {a c : ℤ} (hs : ∑ v, s v = 0)
    (U : Finset V) : Violates G a c s Uᶜ ↔ Violates G a c s U := by
  unfold Violates
  rw [sum_compl_of_sum_eq_zero hs, abs_neg, Shore.cutCard_compl G U]

end General

/-- **v1 Lemma 3.2** (`sg:arith`). -/
theorem sgArithStatement : SgArithStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg hcyc s U hs hle hviol
  have hpar : Even |∑ v ∈ U, s v| ↔ Even (cutCard G U) :=
    even_abs.trans (((S2Gen.preParityStatement V E G hdeg).2 U).2 s hs)
  have hb := cutCard_eq_zero_or_three_le hdeg hcyc U
  have hd := abs_nonneg (∑ v ∈ U, s v)
  unfold Violates at hviol
  generalize |∑ v ∈ U, s v| = d at *
  generalize cutCard G U = b at *
  rw [Int.even_iff, Nat.even_iff] at hpar
  have hb9 : b < 9 := by omega
  interval_cases b <;> omega

/-- The complement of a violating set is violating, and one of the two sets has a positive sum. -/
theorem sgComplementStatement : SgComplementStatement.{u, v} := by
  intro V E _ _ _ _ G s a c hc hs
  refine ⟨fun U ↦ ⟨sum_compl_of_sum_eq_zero hs U, violates_compl hs U⟩, fun hnot ↦ ?_⟩
  unfold IsBalanced at hnot
  push Not at hnot
  obtain ⟨U, hU⟩ := hnot
  rcases lt_trichotomy (∑ v ∈ U, s v) 0 with h | h | h
  · refine ⟨Uᶜ, ?_, (violates_compl hs U).2 hU⟩
    rw [sum_compl_of_sum_eq_zero hs]
    omega
  · rw [h, abs_zero, mul_zero] at hU
    exact absurd hU (not_lt.2 (by positivity))
  · exact ⟨U, h, hU⟩

end S3Arith
end NineHalves
end GraphPuzzles
