module

public import GraphPuzzles.SignedPermutationSnarks.Claims

/-!
# Graph Puzzles V.8 — Proofs for the comparison statements

The two classification theorems use only the displayed graph and signature hypotheses.
The proof also establishes both flow numbers of the exceptional signed graph.
-/

@[expose] public section

namespace GraphPuzzles.SignedPermutationSnarks.GP58

open LoopMultigraph SignedFlowSix RemovableCircuits

/-- Both flow numbers of the exceptional signing equal six (Kompišová and Máčajová, Theorem 5). -/
theorem petersen_values : pSigma.IsFlowNumber 6 ∧ pSigma.IsCircularFlowNumber 6 :=
  petersenNumbers

/-- Admissibility makes both the minimum and the infimum well-defined. -/
theorem numbers_exist (S : SG) (hadm : S.FlowAdmissible) :
    (∃ k, S.IsFlowNumber k) ∧ (∃ r, S.IsCircularFlowNumber r) := by
  classical
  have hex : ∃ k : ℕ, S.HasNZFlow k := hadm
  obtain ⟨k, hk, φ, hf, hb⟩ := hadm
  have hc : S.HasCircularFlow k :=
    ⟨by exact_mod_cast hk, φ, hf, fun e ↦ (hb e).2⟩
  exact ⟨⟨Nat.find hex, Nat.find_spec hex, fun _ hj ↦ Nat.find_min' hex hj⟩,
    ⟨_, isGLB_csInf ⟨(k : ℝ), hc⟩ ⟨2, fun _ h ↦ h.1⟩⟩⟩

/-- The gap has no external arithmetic or existence assumptions. -/
theorem corollary_1_3 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hu : Uncolourable S) (hadm : S.FlowAdmissible) :
    ∃ (k : ℕ) (r : ℝ), S.IsFlowNumber k ∧ S.IsCircularFlowNumber r ∧ (k : ℝ) - r ≤ 1 := by
  obtain ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ := numbers_exist S hadm
  exact ⟨k, r, hk, hr, Claims.corollary_1_3 S D hc hl hu hadm k r hk hr⟩

/-- The exceptional switching class forbids a nowhere-zero 5-flow. -/
theorem obstruction (S : SG) (he : IsPSigma S) : ¬ S.HasNZFlow 5 := by
  intro h
  have h5 : pSigma.HasNZFlow 5 := ((Tr.isoFlowStatement S pSigma he).2.1 5).mp h
  have : (6 : ℕ) ≤ 5 := petersenNumbers.1.2 h5
  exact (by decide : ¬ (6 : ℕ) ≤ 5) this

/-- Theorem 1.2 gives an equivalence even with the literal endpoint model. -/
theorem theorem_1_2 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hu : Uncolourable S) (hadm : S.FlowAdmissible) : ¬ S.HasNZFlow 5 ↔ IsPSigma S :=
  ⟨fun h ↦ (Claims.theorem_1_2 S D hc hl hu hadm).resolve_left h, obstruction S⟩

/-- Theorem 1.4 gives the same equivalence for cyclically 5-edge-connected graphs. -/
theorem theorem_1_4 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hcyc : IsCyc5 S) (ho : Odd D.A.edges.card) (hadm : S.FlowAdmissible) :
    ¬ S.HasNZFlow 5 ↔ IsPSigma S :=
  ⟨fun h ↦ (Claims.theorem_1_4 S D hc hl hcyc ho hadm).resolve_left h, obstruction S⟩

end GraphPuzzles.SignedPermutationSnarks.GP58
