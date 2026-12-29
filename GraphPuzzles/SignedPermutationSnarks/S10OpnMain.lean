module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Failed tests: opening of Section 10

A test of `(G, σ)` that fails without conflict gives the situation `Strip.S10Fail`, with the
alternatives of Lemma 9.12 for the component `K`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Opn

variable {ι : Type} [DecidableEq ι]

/-- The next label is a cyclic neighbour. -/
theorem cycAdj_cycNext {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {x : ι} (hx : x ∈ l) :
    Strip.CycAdj l x (cycNext l x) := by
  have hlt : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have he : cycNext l x = l[(l.idxOf x + 1) % l.length] := by
    simp [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hidx : l.idxOf (cycNext l x) = (l.idxOf x + 1) % l.length := by
    rw [he]; exact hl.idxOf_getElem _ hlt
  refine ⟨hx, he ▸ List.getElem_mem hlt, fun h ↦ ?_, Or.inl hidx.symm⟩
  have hx' := List.idxOf_lt_length_iff.2 hx
  rw [← h] at hidx
  rcases Nat.lt_or_ge (l.idxOf x + 1) l.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hidx; omega
  · rw [show l.idxOf x + 1 = l.length by omega, Nat.mod_self] at hidx; omega

/-- The tests of `(G, σ)` are tests in the sense of `Strip.S10Test`: for `D ≥ 5` no edge of `C_A`
is parallel to an edge of `C_B`. -/
theorem s10Test (hInt : S9NoIntervalStatement) {T : Strip ι} {Θ : TestGraph ι} (h1 : T.H1)
    (h3 : T.H3) (h4 : T.H4) (ht : T.IsTest Θ) : T.S10Test Θ := by
  rcases ht with ⟨d, r, hr, rfl⟩ | ⟨x, hx, h5, rfl⟩
  · exact Or.inl ⟨d, r, hr.1, hr.2.1, rfl⟩
  · refine Or.inr ⟨x, hx, fun hb ↦ ?_, rfl⟩
    have hn : 2 ≤ T.α.length := le_trans (by omega) h1.five
    exact (hInt ι T h1 h3 h4 h5).2 _ _ ⟨cycAdj_cycNext T.nodup_α hn hx, hb⟩

/-- Every test of `(G, σ)` is a good test graph. -/
theorem good (hGood : S9TestGoodStatement) {T : Strip ι} {Θ : TestGraph ι} (h1 : T.H1)
    (ht : T.S10Test Θ) : Θ.Good := by
  rcases ht with ⟨d, r, hr, hb, rfl⟩ | ⟨x, hx, hb, rfl⟩
  · exact ((hGood ι T h1.odd h1.five).1 d r hr hb).1
  · exact ((hGood ι T h1.odd h1.five).2 x hx hb).1

/-- **Opening of Section 10**: a failed test of `(G, σ)` without conflict gives `S10Fail`, and
Lemma 9.12 gives the shape of `K`. -/
theorem s10OpenStatement (hFailed : S9FailedStatement) (hRuns : S9RunsStatement)
    (hGood : S9TestGoodStatement) (hInt : S9NoIntervalStatement) : S10OpenStatement := by
  intro ι _ T Θ h1 h3 h4 ht hc hp
  obtain ⟨S, K, hb, -⟩ := hFailed ι T Θ h1 h3 h4 ht hc hp
  have hT := s10Test hInt h1 h3 h4 ht
  have hg := good hGood h1 hT
  have hr := hRuns ι Θ S K hg hb
  refine ⟨S, K, ⟨h1.odd, h1.five, hT, hg, hc, hb⟩, hr.1, fun hz ↦ ?_⟩
  rcases hr.2 hz with h | h | h
  · exact Or.inl ⟨hz, Or.inl h⟩
  · exact Or.inl ⟨hz, Or.inr h⟩
  · exact Or.inr ⟨hz, h⟩

end S10Opn
end SignedPermutationSnarks
end GraphPuzzles
