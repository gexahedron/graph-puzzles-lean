module

public import GraphPuzzles.NineHalves.S13ColBasic

@[expose] public section

/-!
# Colourings, 4-flows and signings of cubic graphs

* `fcColourFlowStatement`, `fcFlowColourStatement`: Tutte's equivalence of `3`-edge-colourings
  and nowhere-zero `4`-flows for cubic graphs.
* `fcAboveFourStatement`: a cubic graph without a `3`-edge-colouring has no circular
  nowhere-zero `r`-flow with `r < 4 + 1/(|E| + 1)`.
* `fcColourSigningStatement`: the signing that alternates along the circuits of two colours.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Col

open LoopMultigraph SixFlow Frank FiveFlowOddness

universe u v

/-- A loopless cubic graph with a `3`-edge-colouring has a nowhere-zero `4`-flow. -/
theorem fcColourFlowStatement : FcColourFlowStatement.{u, v} := by
  intro V E _ _ _ _ G hcub hl ⟨c, hc⟩
  have hev : ∀ i, G.IsEvenEdgeSet (colourClass c i)ᶜ := fun i ↦ (Frame.even_iff _).2 fun w ↦ by
    rw [degreeIn_compl_colourClass hcub hl hc]
    decide
  obtain ⟨d, hd, hd1, hd0⟩ := exists_circulation (hev 1)
  obtain ⟨d', hd', hd1', hd0'⟩ := exists_circulation (hev 2)
  refine ⟨d + (2 : ℤ) • d', hd.add (hd'.zsmul 2), fun e ↦ ?_⟩
  have h1 : c e ≠ 1 → d e = 1 ∨ d e = -1 := fun h ↦
    hd1 e (Finset.mem_compl.2 fun h' ↦ h (mem_colourClass.1 h'))
  have h2 : c e ≠ 2 → d' e = 1 ∨ d' e = -1 := fun h ↦
    hd1' e (Finset.mem_compl.2 fun h' ↦ h (mem_colourClass.1 h'))
  have h3 : c e = 1 → d e = 0 := fun h ↦
    hd0 e fun h' ↦ Finset.mem_compl.1 h' (mem_colourClass.2 h)
  have h4 : c e = 2 → d' e = 0 := fun h ↦
    hd0' e fun h' ↦ Finset.mem_compl.1 h' (mem_colourClass.2 h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hc1 : c e = 1
  · rw [h3 hc1]
    rcases h2 (by rw [hc1]; decide) with h | h <;> rw [h] <;> decide
  · by_cases hc2 : c e = 2
    · rw [h4 hc2]
      rcases h1 hc1 with h | h <;> rw [h] <;> decide
    · rcases h1 hc1 with h | h <;> rcases h2 hc2 with h' | h' <;> rw [h, h'] <;> decide

/-- A cubic graph with a nowhere-zero `4`-flow has a `3`-edge-colouring. -/
theorem fcFlowColourStatement : FcFlowColourStatement.{u, v} := by
  intro V E _ _ _ _ G hcub ⟨φ, hφ, hb⟩
  obtain ⟨D, hD, hcov⟩ := UniversalFlow.exists_threeCover_of_fourFlow G φ hφ fun e ↦ by
    have := hb e
    omega
  -- the colour of an edge is the index of the set that does not contain it
  have hex : ∀ e, ∃ i, ∀ j, e ∉ D j ↔ i = j := by
    intro e
    have h := hcov e
    rw [UniversalFlow.coverCount_three] at h
    by_cases h0 : e ∈ D 0 <;> by_cases h1 : e ∈ D 1 <;> by_cases h2 : e ∈ D 2 <;>
      simp only [h0, h1, h2, ↓reduceIte] at h <;> try omega
    · exact ⟨2, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨1, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨0, fun j ↦ by fin_cases j <;> simp [h0, h1, h2]⟩
  choose c hc using hex
  have hcl : ∀ i, colourClass c i = (D i)ᶜ := fun i ↦ by
    ext e
    rw [mem_colourClass, Finset.mem_compl, hc]
  have hone : ∀ i w, G.degreeIn (colourClass c i) w = 1 := by
    intro i w
    have hge : ∀ i, 1 ≤ G.degreeIn (colourClass c i) w := by
      intro i
      have h1 := Iso.degreeIn_add_compl G (D i) w
      obtain ⟨a, ha⟩ := (Frame.even_iff (D i)).1 (hD i) w
      rw [hcub] at h1
      rw [hcl]
      omega
    have hsum := sum_degreeIn_colourClass G c w
    rw [hcub w, Fin.sum_univ_three] at hsum
    have h0 := hge 0
    have h1 := hge 1
    have h2 := hge 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  refine ⟨c, fun e e' hne i j hij hcc ↦ hne ?_⟩
  have h1 := hone (c e) (G.endAt e i)
  unfold degreeIn at h1
  have h2 := Finset.card_le_one.1 h1.le (e, i) (by simp [mem_colourClass])
    (e', j) (by simp [mem_colourClass, hcc, hij])
  exact congrArg Prod.fst h2

/-- A cubic graph without a `3`-edge-colouring has no circular nowhere-zero `r`-flow with
`r < 4 + 1/(|E| + 1)`. -/
theorem fcAboveFourStatement (hround : FcRoundStatement.{u, v}) :
    FcAboveFourStatement.{u, v} := by
  intro V E _ _ _ _ G hcub hG r hr ⟨φ, hφ, hb⟩
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) + 1 := by positivity
  refine hG (fcFlowColourStatement V E G hcub
    (hround V E G 1 3 (1 / ((Fintype.card E : ℝ) + 1)) φ (by norm_num) (by positivity) ?_ hφ
      fun e ↦ ⟨by simpa using (hb e).1, ?_⟩))
  · rw [one_div, inv_mul_eq_div, div_lt_one hpos]
    linarith
  · have := (hb e).2
    push_cast
    linarith

/-- The signing that alternates along the circuits formed by the colours `0` and `1` satisfies
`2|s(X)| ≤ |δ(X)|` for every set `X` of vertices. -/
theorem fcColourSigningStatement : FcColourSigningStatement.{u, v} := by
  intro V E _ _ _ _ G hcub hl ⟨c, hc⟩
  have hF := degreeIn_compl_colourClass hcub hl hc 2
  have hsub : ∀ i, i ≠ 2 → colourClass c i ⊆ (colourClass c 2)ᶜ := fun i hi e he ↦
    Finset.mem_compl.2 fun h ↦ hi ((mem_colourClass.1 he).symm.trans (mem_colourClass.1 h))
  have hodd : oddComponents G (colourClass c 2)ᶜ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun K hK ↦ ?_
    obtain ⟨w, -, hw⟩ := Iso.exists_degreeIn_ne_one G (hsub 0 (by decide)) hK
    exact hw (degreeIn_colourClass hcub hl hc 0 w)
  obtain ⟨t, h, σ, D⟩ := Frame.exists_dir (G := G) (colourClass c 2)ᶜ fun w ↦ Or.inr (hF w)
  obtain ⟨p, hp⟩ := FrankPermutation.Oddness.exists_alternating D hF hodd
  let s : V → ℤ := fun v ↦ if p v = true then 1 else -1
  have hs : IsSigning s := fun v ↦ by
    by_cases h : p v = true <;> simp [s, h]
  -- the ends of an edge of the 2-factor have opposite signs
  have hopp : ∀ e ∈ (colourClass c 2)ᶜ, s (G.endAt e 0) + s (G.endAt e 1) = 0 := by
    intro e he
    have h1 := hp (t e)
    rw [D.succ e he] at h1
    rcases D.ends e with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;> rw [h0, h0'] <;> simp only [s] <;>
      cases h2 : p (t e) <;> cases h3 : p (h e) <;> simp_all
  refine ⟨s, hs, fun X ↦ ?_⟩
  -- each of the two colours bounds the sum
  have key : ∀ i, i ≠ 2 →
      |∑ v ∈ X, s v| ≤ (((colourClass c i).filter (Crosses G X)).card : ℤ) := by
    intro i hi
    have h1 : ∑ v ∈ X, s v = ∑ e ∈ colourClass c i,
        ((if G.endAt e 0 ∈ X then s (G.endAt e 0) else 0) +
          if G.endAt e 1 ∈ X then s (G.endAt e 1) else 0) := by
      have h2 : ∀ v ∈ X, s v = ∑ e ∈ colourClass c i,
          ((if G.endAt e 0 = v then s v else 0) + if G.endAt e 1 = v then s v else 0) := by
        intro v _
        have h3 := congrArg (fun k : ℕ ↦ (k : ℤ) * s v) (degreeIn_colourClass hcub hl hc i v)
        simp only [degreeIn_sum, Nat.cast_one, one_mul] at h3
        refine h3.symm.trans ?_
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ by simp only [add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    rw [h1, Finset.card_filter]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
    have h4 := hopp e (hsub i hi he)
    have h5 := hs (G.endAt e 0)
    have h6 := hs (G.endAt e 1)
    unfold Crosses
    by_cases h7 : G.endAt e 0 ∈ X <;> by_cases h8 : G.endAt e 1 ∈ X <;>
      simp only [h7, h8, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false,
        or_false, or_true, add_zero, zero_add, abs_zero, le_refl]
    · rw [h4, abs_zero]
    · rcases h5 with h | h <;> rw [h] <;> decide
    · rcases h6 with h | h <;> rw [h] <;> decide
  have hcard : ((colourClass c 0).filter (Crosses G X)).card +
      ((colourClass c 1).filter (Crosses G X)).card ≤ cutCard G X := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_union.1 he with h | h <;>
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
    · refine Finset.disjoint_left.2 fun e he he' ↦ ?_
      have h1 := mem_colourClass.1 (Finset.mem_filter.1 he).1
      rw [mem_colourClass.1 (Finset.mem_filter.1 he').1] at h1
      exact absurd h1 (by decide)
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  omega

end S13Col
end NineHalves
end GraphPuzzles
