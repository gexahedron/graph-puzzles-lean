module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Signed permutation snarks: Lemma 11.4, Steps 4 and 5

`s11StepFourStatement` and `s11StepFiveStatement`. An end `v` of an `A`-run with at least two labels
of a maximal set `M` has exactly two neighbours in `M`, one along `C_A` and one along `C_B`. The bits at `v` and at its neighbour along `C_B` are `0`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Stq

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

theorem mem_nbrs {X : Finset ι} {v j : ι} : j ∈ T.S11nbrs X v ↔ j ∈ X ∧ T.S11HAdj v j := by
  simp [Strip.S11nbrs]

/-- `A`-adjacent labels are joined by the `A`-edge from one of them to the next label. -/
theorem aAdj_nxt (hNb : S11NeighbourStatement) (h5 : 5 ≤ T.len) (hs : T.NoCommonAdj) {v w : ι}
    (h : T.AAdj v w) : w = T.S11nxt false v ∨ v = T.S11nxt false w := by
  obtain ⟨-, -, hnp, -, -, -, -, hiff⟩ := (hNb ι T h5 hs v h.1).1 false
  rcases (hiff w).1 h with e | e
  · exact Or.inl e
  · exact Or.inr (by rw [e, hnp])

/-- A label `A`-adjacent to `v` is one of two given different labels `A`-adjacent to `v`. -/
theorem aAdj_two (hNb : S11NeighbourStatement) (h5 : 5 ≤ T.len) (hs : T.NoCommonAdj)
    {v p w j : ι} (hp : T.AAdj v p) (hw : T.AAdj v w) (hpw : p ≠ w) (hj : T.AAdj v j) :
    j = p ∨ j = w := by
  obtain ⟨-, -, -, -, -, -, -, hiff⟩ := (hNb ι T h5 hs v hp.1).1 false
  rcases (hiff p).1 hp with a | a <;> rcases (hiff w).1 hw with b | b <;>
    rcases (hiff j).1 hj with c | c <;> grind

/-- A label has at most four neighbours. -/
theorem card_nbrs_le (hNb : S11NeighbourStatement) (h5 : 5 ≤ T.len) (hs : T.NoCommonAdj)
    {v : ι} (hv : v ∈ T.α) (X : Finset ι) : (T.S11nbrs X v).card ≤ 4 := by
  have hN := (hNb ι T h5 hs v hv).1
  have hsub : T.S11nbrs X v ⊆
      {T.S11nxt false v, T.S11prv false v, T.S11nxt true v, T.S11prv true v} := by
    intro j hj
    obtain ⟨-, hj | hj⟩ := mem_nbrs.1 hj
    · have := ((hN false).2.2.2.2.2.2.2 j).1 hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have := ((hN true).2.2.2.2.2.2.2 j).1 hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  exact (Finset.card_le_card hsub).trans Finset.card_le_four

/-- Step 2 for two `A`-adjacent labels. -/
theorem exists_max (hNb : S11NeighbourStatement) (h2 : S11StepTwoStatement) (hB : T.S11Base)
    (hC : T.S11Case2) {v w : ι} (h : T.AAdj v w) :
    ∃ N, T.S11Max N ∧ v ∈ N ∧ w ∈ N ∧ 3 ≤ N.card ∧
      ∀ N', T.S11Max N' → v ∈ N' → w ∈ N' → N' = N := by
  rcases aAdj_nxt hNb hB.five hB.simple h with e | e
  · obtain ⟨N, a, b, c, d, u⟩ := h2 ι T v hB hC h.1
    rw [← e] at c u
    exact ⟨N, a, b, c, d, u⟩
  · obtain ⟨N, a, b, c, d, u⟩ := h2 ι T w hB hC h.2.1
    rw [← e] at c u
    exact ⟨N, a, c, b, d, fun N' m x y ↦ u N' m y x⟩

/-- **Lemma 11.4, Step 4.** -/
theorem s11StepFourStatement (h1 : S11StepOneStatement) (h2 : S11StepTwoStatement)
    (hNb : S11NeighbourStatement) : S11StepFourStatement := by
  intro ι _ T v p w M hB hC hM hvM hvp hpM hvw hwM
  have hG := hB.toS11Geo
  obtain ⟨M', -, -, -, hM3, hMu⟩ := exists_max hNb h2 hB hC hvp
  rw [← hMu M hM hvM hpM] at hM3
  obtain ⟨N, hN, hvN, hwN, hN3, -⟩ := exists_max hNb h2 hB hC hvw
  have hne : M ≠ N := fun h ↦ hwM (h ▸ hwN)
  have hint := h1 ι T M N hG hC hM hN hne
  have dM := hG.S2deg M hM.1 hM3 v hvM
  have dN := hG.S2deg N hN.1 hN3 v hvN
  have hdisj : Disjoint (T.S11nbrs M v) (T.S11nbrs N v) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨jM, ja⟩ := mem_nbrs.1 hj
    have jN := (mem_nbrs.1 hj').1
    have hvj : v = j := Finset.card_le_one.1 hint v (Finset.mem_inter.2 ⟨hvM, hvN⟩) j
      (Finset.mem_inter.2 ⟨jM, jN⟩)
    rcases ja with ja | ja <;> exact ja.2.2.1 hvj
  have hsub : T.S11nbrs M v ∪ T.S11nbrs N v ⊆ T.S11nbrs (M ∪ N) v := by
    intro j hj
    simp only [Finset.mem_union, mem_nbrs] at hj ⊢
    tauto
  have hle := (Finset.card_le_card hsub).trans (card_nbrs_le hNb hG.five hG.simple hvp.1 _)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hc : (T.S11nbrs M v).card = 2 := by omega
  have hpn : p ∈ T.S11nbrs M v := mem_nbrs.2 ⟨hpM, Or.inl hvp⟩
  obtain ⟨r, hr, hrp⟩ := Finset.exists_mem_ne (by omega : 1 < (T.S11nbrs M v).card) p
  have heq : T.S11nbrs M v = {p, r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hpn
      · rwa [Finset.mem_singleton.1 hj]
    · rw [hc, Finset.card_pair hrp.symm]
  obtain ⟨hrM, hr | hr⟩ := mem_nbrs.1 hr
  · rcases aAdj_two hNb hG.five hG.simple hvp hvw (fun h ↦ hwM (h ▸ hpM)) hr with h | h
    · exact absurd h hrp
    · exact absurd (h ▸ hrM) hwM
  · exact ⟨r, hr, heq⟩

/-- **Lemma 11.4, Step 5.** -/
theorem s11StepFiveStatement (h3 : S11StepThreeStatement) (hTw : S11TwiceStatement)
    (hNb : S11NeighbourStatement) : S11StepFiveStatement := by
  intro ι _ T v p w r M hB hC hM hvM hvp hpM hvw hwM hvr hnb
  have hG := hB.toS11Geo
  have hv : T.bitR v = false := by
    by_contra h
    exact hwM ((h3 ι T v M hB hC hM hvM (by simpa using h)).2 w (Or.inl hvw))
  refine ⟨hv, ?_⟩
  by_contra h
  have hr1 : T.bitR r = true := by simpa using h
  have hrM : r ∈ M := (mem_nbrs.1 (show r ∈ T.S11nbrs M v by rw [hnb]; simp)).1
  have hrv := hvr.symm
  have hrα : r ∈ T.α := (T.perm.mem_iff).2 hvr.2.1
  have hsub := (h3 ι T r M hB hC hM hrM hr1).1
  have key : ∀ d X, T.S11ShoreR d r X → T.S11nbrs X v = {p, r} := by
    intro d X hX
    have hvX : v ∈ X := by
      obtain ⟨-, -, -, -, -, -, -, hiff⟩ := (hNb ι T hG.five hG.simple r hrα).1 true
      rcases (hiff v).1 hrv with e | e
      · exact e ▸ hX.mem_nxt
      · exact e ▸ hX.mem_prv
    have hd := hG.S2deg X hX.tight hX.three v hvX
    apply Finset.eq_of_subset_of_card_le
    · rw [← hnb]
      intro j hj
      obtain ⟨a, b⟩ := mem_nbrs.1 hj
      exact mem_nbrs.2 ⟨hsub d X hX a, b⟩
    · exact Finset.card_le_two.trans hd
  obtain ⟨X₁, hX₁⟩ := hB.shoreR true r hrα hr1
  obtain ⟨X₂, hX₂⟩ := hB.shoreR false r hrα hr1
  exact hTw ι T r X₁ X₂ hG.five hG.simple hX₁ hX₂
    ⟨v, p, hrv, hv, hvp, key _ _ hX₁, key _ _ hX₂⟩

end S11Stq
end SignedPermutationSnarks
end GraphPuzzles
