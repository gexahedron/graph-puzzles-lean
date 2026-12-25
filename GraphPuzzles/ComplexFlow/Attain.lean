module

public import GraphPuzzles.ComplexFlow.Defs

@[expose] public section

/-!
# The infimum defining the flow number is attained (MMRT23, p. 2)

For a graph with at least one edge and values in a proper normed group (e.g. `ℂ`), if some
`(r, ·)`-NZF exists then `flowNum` is the least `r` for which one exists.  The proof is MMRT's
compactness argument: the flows with `1 ≤ ‖f e‖ ≤ r₀ - 1` form a compact set, on which the
maximal length `‖f‖` (sup norm on `E → M`) attains its minimum.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {M : Type*} [NormedAddCommGroup M]

theorem continuous_inflowV (G : LoopMultigraph V E) (v : V) :
    Continuous (fun f : E → M => inflowV G f v) := by
  unfold inflowV
  refine continuous_finsetSum _ fun e _ => Continuous.sub ?_ ?_
  · by_cases h : G.endAt e 1 = v
    · simp only [h, ite_true]; exact continuous_apply e
    · simp only [h, ite_false]; exact continuous_const
  · by_cases h : G.endAt e 0 = v
    · simp only [h, ite_true]; exact continuous_apply e
    · simp only [h, ite_false]; exact continuous_const

theorem isClosed_isVFlow (G : LoopMultigraph V E) : IsClosed {f : E → M | IsVFlow G f} := by
  have : {f : E → M | IsVFlow G f} = ⋂ v, {f | inflowV G f v = 0} := by
    ext f; simp [IsVFlow]
  rw [this]
  exact isClosed_iInter fun v => isClosed_eq (continuous_inflowV G v) continuous_const

/-- **Attainment** (MMRT23, p. 2): the set of admissible `r` has a least element. -/
theorem flowNum_isLeast [ProperSpace M] [Nonempty E] (G : LoopMultigraph V E)
    (h : ∃ r, ∃ f : E → M, IsRFlow G r f) :
    IsLeast {r : ℝ | ∃ f : E → M, IsRFlow G r f} (flowNum M G) := by
  obtain ⟨r₀, f₀, hf₀⟩ := h
  set K : Set (E → M) := {f | IsVFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r₀ - 1} with hK
  have he := Classical.arbitrary E
  have hr₀ : 1 ≤ r₀ - 1 := (hf₀.2 he).1.trans (hf₀.2 he).2
  have hKc : IsClosed K := by
    have : K = {f | IsVFlow G f} ∩ ⋂ e, ({f : E → M | 1 ≤ ‖f e‖} ∩ {f | ‖f e‖ ≤ r₀ - 1}) := by
      ext f; simp [hK, forall_and]
    rw [this]
    refine (isClosed_isVFlow G).inter (isClosed_iInter fun e => IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply e))
    · exact isClosed_le (continuous_norm.comp (continuous_apply e)) continuous_const
  have hKb : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨r₀ - 1, fun f hf => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by linarith)).2 fun e => (hf.2 e).2
  have hKk : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  obtain ⟨f₁, hf₁, hmin⟩ := hKk.exists_isMinOn ⟨f₀, hf₀⟩ continuous_norm.continuousOn
  have hleast : IsLeast {r : ℝ | ∃ f : E → M, IsRFlow G r f} (1 + ‖f₁‖) := by
    refine ⟨⟨f₁, hf₁.1, fun e => ⟨(hf₁.2 e).1, by linarith [norm_le_pi_norm f₁ e]⟩⟩, ?_⟩
    rintro r ⟨f, hf, hb⟩
    have hr1 : 0 ≤ r - 1 := by linarith [(hb he).1, (hb he).2]
    have hfn : ‖f‖ ≤ r - 1 := (pi_norm_le_iff_of_nonneg hr1).2 fun e => (hb e).2
    rcases le_or_gt r r₀ with hr | hr
    · have hfK : f ∈ K := ⟨hf, fun e => ⟨(hb e).1, by linarith [(hb e).2]⟩⟩
      have : ‖f₁‖ ≤ ‖f‖ := isMinOn_iff.1 hmin f hfK
      linarith
    · have : ‖f₁‖ ≤ ‖f₀‖ := isMinOn_iff.1 hmin f₀ hf₀
      have h0 : ‖f₀‖ ≤ r₀ - 1 := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun e => (hf₀.2 e).2
      linarith
  rw [flowNum, hleast.csInf_eq]
  exact hleast

theorem flowNum_attained [ProperSpace M] [Nonempty E] (G : LoopMultigraph V E)
    (h : ∃ r, ∃ f : E → M, IsRFlow G r f) : ∃ f : E → M, IsRFlow G (flowNum M G) f :=
  (flowNum_isLeast G h).1

theorem flowNum_le [ProperSpace M] [Nonempty E] (G : LoopMultigraph V E) {r : ℝ} {f : E → M}
    (hf : IsRFlow G r f) : flowNum M G ≤ r :=
  (flowNum_isLeast G ⟨r, f, hf⟩).2 ⟨f, hf⟩

end GraphPuzzles.ComplexFlow
