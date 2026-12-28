module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Edge counts at a vertex set, and cycles inside it

* `looplessStatement`: a bridgeless cubic graph has no loop;
* `cutCountStatement`: `3|X| = 2 · #inner edges + #cut edges`;
* `pigeonStatement`: a nonempty vertex set with at least `|X|` inner edges of `S` contains a cycle
  of `S` (two subsets of the inner edges have the same binary boundary);
* `forestStatement`: an acyclic nonempty vertex set of a cubic graph has a cut of at least
  `|X| + 2` edges;
* `cycleCardStatement`, `factorPortsEvenStatement`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Forest

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The degree as a sum over the edges. -/
theorem degree_eq_sum (G : LoopMultigraph V E) (w : V) :
    G.degree w = ∑ e, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
/-- The incidences of an edge summed over a vertex set. -/
theorem sum_edgeIncidence (G : LoopMultigraph V E) (X : Finset V) (e : E) :
    ∑ w ∈ X, G.edgeIncidence w e = if Crosses G X e then 1 else 0 := by
  have h2 : (1 : F₂) + 1 = 0 := by decide
  simp only [edgeIncidence_eq_ite, Finset.sum_add_distrib, Finset.sum_ite_eq]
  unfold Crosses
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1, h2]

omit [DecidableEq E] in
/-- The binary boundary of an edge set, summed over a vertex set, counts the cut edges. -/
theorem sum_boundary (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) :
    ∑ w ∈ X, G.boundary F w = ((F.filter (Crosses G X)).card : F₂) := by
  unfold LoopMultigraph.boundary
  rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ ↦ sum_edgeIncidence G X e,
    Finset.sum_boole]

theorem looplessStatement : LooplessStatement.{u, v} := by
  intro V E _ _ _ _ G hB hdeg e he
  set w := G.endAt e 0 with hw
  let inc : E → ℕ := fun f ↦
    (if G.endAt f 0 = w then 1 else 0) + (if G.endAt f 1 = w then 1 else 0)
  have hsum : ∑ f, inc f = 3 := (degree_eq_sum G w).symm.trans (hdeg w)
  have hince : inc e = 2 := by simp [inc, ← hw, ← he]
  have h1 : ∑ f ∈ Finset.univ.erase e, inc f = 1 := by
    have := Finset.add_sum_erase Finset.univ inc (Finset.mem_univ e)
    omega
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ Finset.univ.erase e, inc f ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    omega
  have h2 := Finset.add_sum_erase _ inc hf
  have hf1 : inc f = 1 := by omega
  have hrest : ∀ g, g ≠ e → g ≠ f → inc g = 0 := by
    intro g hge hgf
    have : ∑ g ∈ (Finset.univ.erase e).erase f, inc g = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp this g (by simp [hge, hgf])
  have hbr := hB f (fun a ↦ decide (a = w)) (by
    intro g hg
    by_cases hge : g = e
    · subst hge; simp [← hw, ← he]
    · have := hrest g hge hg
      simp only [inc] at this
      by_cases h0 : G.endAt g 0 = w <;> by_cases h1 : G.endAt g 1 = w <;> simp_all)
  simp only [inc] at hf1
  by_cases h0 : G.endAt f 0 = w <;> by_cases h1 : G.endAt f 1 = w <;> simp_all

theorem cutCountStatement : CutCountStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg X
  have h : ∑ w ∈ X, G.degree w = 3 * X.card := by
    rw [Finset.sum_congr rfl fun w _ ↦ hdeg w, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← h, Finset.sum_congr rfl fun w _ ↦ degree_eq_sum G w, Finset.sum_comm]
  unfold insideCard cutCard
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
  unfold Inside Crosses
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]

theorem pigeonStatement : PigeonStatement.{u, v} := by
  intro V E _ _ _ _ G S X hX hcard
  obtain ⟨x, hx⟩ := hX
  set T := S.filter (Inside G X) with hT
  -- the boundary on `X \ {x}`; its value at `x` is determined by the others
  let β : Finset E → ({w // w ∈ X.erase x} → F₂) := fun P w ↦ G.boundary P w.1
  have hlt : (Finset.univ : Finset ({w // w ∈ X.erase x} → F₂)).card < T.powerset.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_powerset, ZMod.card,
      Finset.card_erase_of_mem hx]
    have : 0 < X.card := Finset.card_pos.mpr ⟨x, hx⟩
    unfold insideCard at hcard
    rw [← hT] at hcard
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨A, hA, B, hB, hne, hAB⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := β) fun _ _ ↦ Finset.mem_univ _
  rw [Finset.mem_powerset] at hA hB
  have hsub : symmDiff A B ⊆ T := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with h | h
    · exact hA h.1
    · exact hB h.1
  have hin : ∀ e ∈ symmDiff A B, Inside G X e := fun e he ↦ (Finset.mem_filter.mp (hsub he)).2
  have hoff : ∀ w, w ≠ x → G.boundary (symmDiff A B) w = 0 := by
    intro w hwx
    by_cases hw : w ∈ X
    · have := congrFun hAB ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩
      change G.boundary A w = G.boundary B w at this
      rw [boundary_symmDiff, this]
      exact CharTwo.add_self_eq_zero _
    · refine Finset.sum_eq_zero fun e he ↦ ?_
      have h0 : G.endAt e 0 ≠ w := fun h ↦ hw (h ▸ (hin e he).1)
      have h1 : G.endAt e 1 ≠ w := fun h ↦ hw (h ▸ (hin e he).2)
      simp [edgeIncidence_eq_ite, h0, h1]
  refine ⟨symmDiff A B, ?_, fun e he ↦ (Finset.mem_filter.mp (hsub he)).1, ?_, hin⟩
  · refine Finset.ne_empty_iff_nonempty.mp fun h ↦ ?_
    exact hne (symmDiff_eq_bot.mp h)
  · intro w
    change G.boundary (symmDiff A B) w = 0
    by_cases hwx : w = x
    · subst hwx
      have hs := sum_boundary G X (symmDiff A B)
      rw [Finset.sum_eq_single_of_mem w hx fun b _ hb ↦ hoff b hb] at hs
      rw [hs, Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero]
      intro e he hc
      have := hin e he
      unfold Inside at this
      unfold Crosses at hc
      tauto
    · exact hoff w hwx

theorem forestStatement : ForestStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg X hX hC
  have h1 := cutCountStatement V E G hdeg X
  have h2 : ¬ X.card ≤ insideCard G Finset.univ X := fun h ↦
    hC (pigeonStatement V E G Finset.univ X hX h)
  omega

theorem cycleCardStatement : CycleCardStatement.{u, v} := by
  rintro V E _ _ _ _ G hloop X ⟨C, ⟨e, he⟩, -, -, hin⟩
  exact Finset.one_lt_card.mpr ⟨_, (hin e he).1, _, (hin e he).2, hloop e⟩

theorem factorPortsEvenStatement : FactorPortsEvenStatement.{u, v} := by
  intro V E _ _ _ _ G F X hF
  have h := sum_boundary G X F
  have h0 : ∑ w ∈ X, G.boundary F w = 0 := Finset.sum_eq_zero fun w _ ↦ hF w
  rw [h0] at h
  have hset : (ports G X).filter (fun e ↦ e ∈ F) = F.filter (Crosses G X) := by
    ext e; simp [ports, and_comm]
  rw [hset]
  exact (ZMod.natCast_eq_zero_iff_even).mp h.symm

end Forest
end FiveFlowOddness
end GraphPuzzles
