module

public import GraphPuzzles.NineHalves.S5Statements
public import GraphPuzzles.NineHalves.S2GenMain
public import GraphPuzzles.FiveFlowOddness.SmallMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: 2-bisections (v1 Lemma 5.7)

The edges inside a vertex set `X` are counted from the two classes of a 2-bisection: an edge
inside `X` joins two vertices of the first class, or it has an end in the second class. Both
parts of v1 Lemma 5.7 follow from this count.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S5Bis

open LoopMultigraph SixFlow FiveFlowOddness

universe u v

set_option linter.unusedSectionVars false

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem sum_ite_and (S : Finset V) (a : V) (Q : V → Prop) [DecidablePred Q] :
    (∑ v ∈ S, if a = v ∧ Q v then 1 else 0) = if a ∈ S ∧ Q a then 1 else 0 := by
  simp only [ite_and, Finset.sum_ite_eq]

/-- The edges inside `X`, counted from the class `b` and from the other class. -/
theorem inside_le (G : LoopMultigraph V E) (c : V → Bool) (b : Bool) (X : Finset V) :
    2 * insideCard G Finset.univ X ≤
      ∑ v ∈ X.filter (fun v ↦ c v = b), Frank.sameColourDegree G c v +
        2 * ∑ v ∈ X.filter (fun v ↦ ¬ c v = b),
          G.degreeIn (Finset.univ.filter (Inside G X)) v := by
  unfold Frank.sameColourDegree insideCard
  simp only [Small.degreeIn_eq_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := X.filter fun v ↦ ¬ c v = b), Finset.card_filter,
    Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  simp only [Finset.sum_add_distrib, sum_ite_and, Finset.sum_ite_eq, Finset.mem_filter]
  by_cases h : Inside G X e
  · have h0 := h.1
    have h1 := h.2
    simp only [h, h0, h1, true_and, ↓reduceIte]
    by_cases k0 : c (G.endAt e 0) = b <;> by_cases k1 : c (G.endAt e 1) = b <;>
      simp [k0, k1]
  · simp [h]

/-- The sum of a signing over `X` is the difference of the sizes of the two classes. -/
theorem sum_signing {s : V → ℤ} (hs : IsSigning s) (X : Finset V) :
    ∑ v ∈ X, s v = ((X.filter fun v ↦ decide (s v = 1) = true).card : ℤ) -
      ((X.filter fun v ↦ ¬ decide (s v = 1) = true).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases hs v with h | h <;> simp [h]

/-- The count for a 2-bisection, if the vertices of `X` have degree at most `k` inside `X`: with
`p` and `q` vertices of the two signs, at most `p + 2 k q` ends of edges lie inside `X`, and the
same holds with the signs exchanged. -/
theorem count {G : LoopMultigraph V E} {s : V → ℤ} (hs : IsBisection G s) (X : Finset V) (k : ℕ)
    (hk : ∀ v ∈ X, G.degreeIn (Finset.univ.filter (Inside G X)) v ≤ k) :
    ∃ p q : ℕ, p + q = X.card ∧ |∑ v ∈ X, s v| = (p : ℤ) - q ∧
      2 * insideCard G Finset.univ X ≤ p + 2 * (q * k) := by
  set c : V → Bool := fun w ↦ decide (s w = 1) with hc
  have key : ∀ b, 2 * insideCard G Finset.univ X ≤ (X.filter fun v ↦ c v = b).card +
      2 * ((X.filter fun v ↦ ¬ c v = b).card * k) := fun b ↦ by
    refine (inside_le G c b X).trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 ?_))
    · rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v _ ↦ hs.2.2 v
    · rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ hk v (Finset.mem_filter.mp hv).1
  have hsum := sum_signing hs.1 X
  have hcard := Finset.card_filter_add_card_filter_not (s := X) fun v ↦ c v = true
  have k1 := key true
  have k2 := key false
  simp only [Bool.not_eq_false] at k2
  simp only [Bool.not_eq_true] at k1 hcard hsum
  change _ = ((X.filter fun v ↦ c v = true).card : ℤ) - ((X.filter fun v ↦ c v = false).card : ℤ)
    at hsum
  rcases le_total (X.filter fun v ↦ c v = false).card (X.filter fun v ↦ c v = true).card
    with h | h
  · exact ⟨_, _, hcard, by rw [hsum, abs_of_nonneg (by omega)], k1⟩
  · exact ⟨_, _, (Nat.add_comm _ _).trans hcard,
      by rw [hsum, abs_of_nonpos (by omega)]; ring, k2⟩

/-- **v1 Lemma 5.7 (i)** for cubic graphs. -/
theorem forest_bound {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3) {s : V → ℤ}
    (hs : IsBisection G s) {X : Finset V} (hX : ¬ HasCycle G X) :
    5 * |∑ v ∈ X, s v| ≤
      3 * (cutCard G X : ℤ) - 2 * ((FrankPermutation.compsIn G X).card : ℤ) := by
  obtain ⟨p, q, h1, h2, h3⟩ := count hs X 3 fun v _ ↦
    (Small.degreeIn_le_degree G _ v).trans (hdeg v).le
  have h4 := S2Gen.preForestStatement V E G hdeg X hX
  have h5 := Forest.cutCountStatement V E G hdeg X
  rw [h2]
  omega

/-- **v1 Lemma 5.7 (ii)** for cubic graphs of girth at least five. -/
theorem card_ne_five {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hg : GirthAtLeast G 5) {s : V → ℤ} (hs : IsBisection G s) {X : Finset V}
    (hcut : cutCard G X = 5) (hsum : |∑ v ∈ X, s v| = 3) : X.card ≠ 5 := by
  intro hX
  have h5 := Forest.cutCountStatement V E G hdeg X
  have hcyc : HasCycle G X := by
    by_contra h
    have := forest_bound hdeg hs h
    have h4 := S2Gen.preForestStatement V E G hdeg X h
    have h6 : 0 < (FrankPermutation.compsIn G X).card := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      exact Finset.card_pos.mpr ⟨_, FrankPermutation.FCuts.mem_compsIn.2 ⟨v, hv, rfl⟩⟩
    omega
  obtain ⟨C, hne, -, hev, hin⟩ := hcyc
  have hC : C = Finset.univ.filter (Inside G X) := by
    refine Finset.eq_of_subset_of_card_le
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin e he⟩) ?_
    have := hg C hne hev
    change insideCard G Finset.univ X ≤ _
    omega
  obtain ⟨p, q, h1, h2, h3⟩ := count hs X 2 fun v _ ↦ by
    rw [← hC]
    rcases Small.degreeIn_even G C hdeg hev v with h | h <;> omega
  omega

end General

/-- **v1 Lemma 5.7** (`mk:bisection`). -/
theorem mkBisectionStatement (hGraph : PreGraphStatement) (hBasic : PreBasicStatement) :
    MkBisectionStatement := by
  intro n _ F hcyc _ s hs X _ _
  have hdeg := (hGraph n F).1
  exact ⟨forest_bound hdeg hs, card_ne_five hdeg (hBasic n F hcyc).2.1 hs⟩

end S5Bis
end NineHalves
end GraphPuzzles
