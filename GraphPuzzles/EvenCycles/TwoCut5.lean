module

public import GraphPuzzles.EvenCycles.TwoCut4
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Lemma 3.1 (`lem:3ec`)

The cubic graph of a minimum counterexample to Theorem 2.2 is `3`-edge-connected. In the
internal form: if Theorem 2.2 holds below `n` vertices, then a signed marked line graph of
parity `0` over a connected bridgeless cubic frame with `n` vertices and a `2`-edge cut has an
even-cycle decomposition.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V} {m : ℕ} {X : ℕ → Finset V}
  {a b : ℕ → Dart V}

theorem CycDec.idx_eq (h : F.CycDec m X a b) {k l : ℕ} {x : V} (hk : k < m) (hl : l < m)
    (hxk : x ∈ X k) (hxl : x ∈ X l) : k = l := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.disj k hk l hl hne) hxk hxl

/-- The index of the next part. -/
def nx (m k : ℕ) : ℕ := if k + 1 < m then k + 1 else 0

theorem nx_lt {k : ℕ} (hm : 2 ≤ m) : nx m k < m := by
  unfold nx; split_ifs <;> omega

theorem CycDec.mate_b (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) : F.mate (b k) = a (nx m k) := by
  unfold nx
  split_ifs with h'
  · exact h.link k h'
  · have : k = m - 1 := by omega
    subst this; exact h.close

theorem CycDec.mate_a (h : F.CycDec m X a b) {i : ℕ} (hi : i < m) :
    ∃ k < m, F.mate (a i) = b k := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact ⟨m - 1, by have := h.two_le; omega, by rw [F.mate_eq_iff, h.close]⟩
  · refine ⟨i - 1, by omega, ?_⟩
    rw [F.mate_eq_iff, h.link (i - 1) (by omega), Nat.sub_add_cancel hi0]

theorem CycDec.partHyp (h : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) {k : ℕ}
    (hk : k < m) : F.PartHyp (X k) (a k) (b k) :=
  ⟨h.sub k hk, h.cut k hk, h.ends_ne hcub hbr hk, hcub⟩

end Frame

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

open Frame

theorem hasECD_sum_range {R : ℕ → SGraph N} :
    ∀ m, (∀ k < m, HasECD (R k)) → HasECD (∑ k ∈ Finset.range m, R k)
  | 0, _ => by simpa using hasECD_zero
  | m + 1, h => by
    rw [Finset.sum_range_succ]
    exact (hasECD_sum_range m fun k hk ↦ h k (by omega)).add (h m (by omega))

theorem sgn_sum_range (R : ℕ → SGraph N) :
    ∀ m, sgn (∑ k ∈ Finset.range m, R k) = ∑ k ∈ Finset.range m, sgn (R k)
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, Finset.sum_range_succ, sgn_add, sgn_sum_range R m]

/-- **Lemma 3.1** (`lem:3ec`), internal form. -/
theorem lemma_3_1 [Infinite N] {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (hcon : F.Connected) (hbr : F.Bridgeless) (hn : F.vs.card = n)
    (hP : WF F P) (hs : sgn (HH F P) = 0) (h3 : ¬ F.ThreeEC) : HasECD (HH F P) := by
  classical
  -- a `2`-edge cut
  obtain ⟨X₀, hX₀, hne, hX₀v, hlt⟩ : ∃ X ⊆ F.vs, X.Nonempty ∧ X ≠ F.vs ∧ (F.cut X).card < 3 := by
    simp only [ThreeEC] at h3
    push Not at h3
    exact h3
  have h2 : (F.cut X₀).card = 2 := by
    have := (hcon.2 X₀ hX₀ hne hX₀v).card_pos
    have := hbr X₀ hX₀
    omega
  -- a cyclic decomposition with the largest number of parts
  let Q : ℕ → Prop := fun m ↦ ∃ X a b, F.CycDec m X a b
  have hQ2 : Q 2 := exists_cycDec hX₀ h2
  obtain ⟨X₂, a₂, b₂, hD₂⟩ := hQ2
  have h2n : 2 ≤ F.vs.card := hD₂.m_le
  obtain ⟨X, a, b, hD⟩ : Q (Nat.findGreatest Q F.vs.card) :=
    Nat.findGreatest_spec h2n ⟨X₂, a₂, b₂, hD₂⟩
  set m := Nat.findGreatest Q F.vs.card
  have hmax : ∀ m' X' a' b', F.CycDec m' X' a' b' → m' ≤ m := fun m' X' a' b' h' ↦
    Nat.le_findGreatest h'.m_le ⟨X', a', b', h'⟩
  have hm2 := hD.two_le
  have hpart : ∀ k < m, F.PartHyp (X k) (a k) (b k) := fun k hk ↦ hD.partHyp hcub hbr hk
  have hcon' : ∀ k < m, ∀ Y ⊆ X k, Y.Nonempty → Y ≠ X k → (F.openCut Y (a k) (b k)).Nonempty :=
    fun k hk Y hY hne hYX ↦ hD.open_conn hcon hbr hk hY hne hYX
  have hbr' : ∀ k < m, ∀ Y ⊆ X k, (F.openCut Y (a k) (b k)).card ≠ 1 :=
    fun k hk Y hY ↦ hD.open_bridgeless hbr hmax hk hY
  have hXn : ∀ k < m, (X k).card < n := fun k hk ↦ by
    rw [← hn]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD.sub k hk, hD.ne_vs hk⟩)
  have hbv : ∀ k < m, (b k).1 ∈ F.vs := fun k hk ↦ hD.sub k hk (hD.memB k hk)
  have hav : ∀ k < m, (a k).1 ∈ F.vs := fun k hk ↦ hD.sub k hk (hD.memA k hk)
  -- the pieces `H_k` followed by the marks on the cut edges
  set R : ℕ → SGraph N := fun k ↦
    partH F P (X k) (a k) (b k) + chainFrom (P.ν (b k)) (edgeChain F P (b k)) with hRdef
  have hHH : HH F P = ∑ k ∈ Finset.range m, R k := by
    have hvs : F.vs = (Finset.range m).biUnion X := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hx; exact hD.cover x hx
      · rintro ⟨k, hk, hx⟩; exact hD.sub k hk hx
    have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint X := by
      intro k hk l hl hkl
      exact hD.disj k (by simpa using hk) l (by simpa using hl) hkl
    have hshift : ∑ k ∈ Finset.range m, hm F P (F.mate (b k)) =
        ∑ k ∈ Finset.range m, hm F P (a k) := by
      obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hD.mate_b (Finset.mem_range.mp hk)], hq,
        Finset.sum_range_succ, Finset.sum_range_succ' (fun k ↦ hm F P (a k))]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have : k < q := Finset.mem_range.mp hk
        simp only [nx]
        rw [ite_eq_left (by omega)]
      · simp [nx]
    calc HH F P = ∑ k ∈ Finset.range m, ∑ v ∈ X k, block F P v := by
          rw [HH, hvs, Finset.sum_biUnion hdisj]
      _ = ∑ k ∈ Finset.range m, (partH F P (X k) (a k) (b k) + hm F P (a k) + hm F P (b k)) :=
          Finset.sum_congr rfl fun k hk ↦ sum_block_part (hpart k (Finset.mem_range.mp hk)) hP
      _ = ∑ k ∈ Finset.range m, (partH F P (X k) (a k) (b k) + hm F P (b k) +
            hm F P (F.mate (b k))) := by
          simp only [Finset.sum_add_distrib, hshift]; abel
      _ = ∑ k ∈ Finset.range m, R k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' := Finset.mem_range.mp hk
          simp only [hRdef]
          rw [chainFrom_edgeChain hP (hbv k hk') (hcub _ (hbv k hk'))]
          abel
  by_cases hcase : ∀ k < m, sgn (partH F P (X k) (a k) (b k)) = 0 ∧ F.mkd (b k) = false
  · -- Case 1: every `H_k` is even and no edge of the cut is marked
    rw [hHH]
    refine hasECD_sum_range m fun k hk ↦ ?_
    have hL : edgeChain F P (b k) = [] := by simp [edgeChain, (hcase k hk).2]
    simp only [hRdef, hL, chainFrom_nil, add_zero]
    exact part_hasECD (hpart k hk) (hcon' k hk) (hbr' k hk) hIH (hXn k hk).le hP (hcase k hk).1
  · -- Case 2: the ring of the two paths through the parts
    push Not at hcase
    obtain ⟨k₀, hk₀, hflex⟩ := hcase
    have hflex' : sgn (partH F P (X k₀) (a k₀) (b k₀)) = 1 ∨ F.mkd (b k₀) = true := by
      by_cases h0 : sgn (partH F P (X k₀) (a k₀) (b k₀)) = 0
      · right; simpa using hflex h0
      · left; exact (F₂_eq_add_one_of_ne _ _ h0).trans (by decide)
    have hpiece : ∀ k, ∃ t t' : F₂, k < m → (t + t' = sgn (R k) ∧
        TwoTrack (R k) (P.ν (a k)) (P.ν (F.mate (b k))) t t' ∧
        ((sgn (partH F P (X k) (a k) (b k)) = 1 ∨ F.mkd (b k) = true) →
          TwoTrack (R k) (P.ν (a k)) (P.ν (F.mate (b k))) (t + 1) (t' + 1))) := by
      intro k
      by_cases hk : k < m
      · obtain ⟨t₁, t₁', htt, hT⟩ :=
          part_twoTrack (hpart k hk) (hcon' k hk) (hbr' k hk) hIH (hXn k hk) hP
        obtain ⟨t, t', h1, h2, h3⟩ := piece_twoTrack (hpart k hk) hP hT htt
        exact ⟨t, t', fun _ ↦ ⟨h1, h2, h3⟩⟩
      · exact ⟨0, 0, fun h ↦ absurd h hk⟩
    choose t t' ht using hpiece
    -- the vertices `a_k` on the ring
    set A : ℕ → N := fun j ↦ P.ν (a (if j < m then j else 0)) with hAdef
    have hA0 : ∀ j < m, A j = P.ν (a j) := fun j hj ↦ by simp [hAdef, hj]
    have hA1 : ∀ j < m, A (j + 1) = P.ν (F.mate (b j)) := fun j hj ↦ by
      rw [hD.mate_b hj]
      simp only [hAdef, nx]
    -- names owned by the darts of a part
    have hvmemR : ∀ j < m, ∀ v, VMem v (R j) → v = P.ν (a j) ∨
        ∃ d : Dart V, d.1 ∈ X j ∧ d ≠ a j ∧ Owns F P d v := by
      intro j hj v hv
      simp only [hRdef, vmem_add] at hv
      have hba : b j ≠ a j := fun e ↦ (hpart j hj).ab e.symm
      rcases hv with hv | hv
      · rcases vmem_partH hv with hv | hv | ⟨d, hd, hown⟩
        · exact Or.inl hv
        · exact Or.inr ⟨b j, hD.memB j hj, hba, hv ▸ owns_ν_self _⟩
        · exact Or.inr ⟨d, hd.1, hd.2.1, hown⟩
      · refine Or.inr ⟨b j, hD.memB j hj, hba, ?_⟩
        rcases vmem_chainFrom hv with rfl | hv
        · exact owns_ν_self _
        · exact owns_of_mem_nodes (List.mem_cons_of_mem _ hv)
    have hcross : ∀ j < m, ∀ l < m, j ≠ l → ∀ d d' : Dart V, ∀ v, d.1 ∈ X j → d'.1 ∈ X l →
        Owns F P d v → Owns F P d' v → (d = a j ∨ d = b j) ∧ d' = F.mate d := by
      intro j hj l hl hjl d d' v hd hd' hown hown'
      rcases owns_unique hP (hD.sub j hj hd) (hD.sub l hl hd') hown hown' with e | e
      · subst e; exact absurd (hD.idx_eq hj hl hd hd') hjl
      · refine ⟨?_, e⟩
        have hdc : d ∈ F.cut (X j) := by
          refine (mem_cut F).mpr ⟨hd, hcub d (hD.sub j hj hd), fun hm ↦ hjl ?_⟩
          exact hD.idx_eq hj hl hm (e ▸ hd')
        rw [hD.cut j hj] at hdc
        simpa using hdc
    have hring : ∀ u u' : ℕ → F₂,
        (∀ k < m, TwoTrack (R k) (A k) (A (k + 1)) (u k) (u' k)) →
        ∑ k ∈ Finset.range m, u k = 0 → ∑ k ∈ Finset.range m, u' k = 0 →
        HasECD (∑ k ∈ Finset.range m, R k) := by
      intro u u' hT hu hu'
      refine hasECD_ring hm2 A R u u' hT ?_ ?_ ?_ hu hu'
      · intro i hi j hj he
        rw [hA0 i hi, hA0 j hj] at he
        rcases (hP.ν_eq _ _ (hav i hi) (hav j hj)).mp he with e | ⟨e, -, -⟩
        · exact hD.idx_eq hi hj (hD.memA i hi) (e ▸ hD.memA j hj)
        · exfalso
          obtain ⟨k, hk, hk'⟩ := hD.mate_a hi
          rw [hk'] at e
          have := hD.idx_eq hj hk (hD.memA j hj) (e ▸ hD.memB k hk)
          subst this
          exact (hpart j hj).ab e
      · simp [hAdef]
      · intro j hj v hv
        rcases hvmemR j hj v hv with hv' | ⟨d, hd, hda, hown⟩
        · exact Or.inl (by rw [hA0 j hj]; exact hv')
        by_cases hvn : v = P.ν (F.mate (b j))
        · exact Or.inr (Or.inl (by rw [hA1 j hj]; exact hvn))
        right; right
        have hnotA : ∀ i < m, v ≠ A i := by
          intro i hi he
          rw [hA0 i hi] at he
          have hown' : Owns F P (a i) v := he ▸ owns_ν_self _
          by_cases hij : j = i
          · subst hij
            rcases owns_unique hP (hD.sub j hj hd) (hav j hj) hown hown' with e | e
            · exact hda e.symm
            · exact (hpart j hj).a_out (by rw [← F.mate_eq_iff.mp e.symm]; exact hd)
          · obtain ⟨hd2, e⟩ := hcross j hj i hi hij d (a i) v hd (hD.memA i hi) hown hown'
            rcases hd2 with rfl | rfl
            · exact hda rfl
            · exact hvn (by rw [← e]; exact he)
        refine ⟨fun l hl hlj hvl ↦ ?_, hnotA⟩
        rcases hvmemR l hl v hvl with hv' | ⟨d', hd', hda', hown'⟩
        · exact hnotA l hl (by rw [hA0 l hl]; exact hv')
        · obtain ⟨hd2, e⟩ := hcross j hj l hl (Ne.symm hlj) d d' v hd hd' hown hown'
          rcases hd2 with rfl | rfl
          · exact hda rfl
          · rw [hD.mate_b hj] at e
            subst e
            have := hD.idx_eq (nx_lt hm2) hl (hD.memA _ (nx_lt hm2)) hd'
            exact hda' (by rw [this])
    -- the parities of all paths add up to `σ(H) = 0`
    have hsum : ∑ k ∈ Finset.range m, (t k + t' k) = 0 := by
      rw [Finset.sum_congr rfl fun k hk ↦ (ht k (Finset.mem_range.mp hk)).1, ← sgn_sum_range,
        ← hHH, hs]
    have hT : ∀ k < m, TwoTrack (R k) (A k) (A (k + 1)) (t k) (t' k) := fun k hk ↦ by
      rw [hA0 k hk, hA1 k hk]; exact (ht k hk).2.1
    rw [hHH]
    by_cases hz : ∑ k ∈ Finset.range m, t k = 0
    · refine hring t t' hT hz ?_
      rw [Finset.sum_add_distrib, hz, zero_add] at hsum
      exact hsum
    · -- exchange the two paths in the flexible piece `k₀`
      have hz1 : ∑ k ∈ Finset.range m, t k = 1 := (F₂_eq_add_one_of_ne _ _ hz).trans (by decide)
      refine hring (fun k ↦ t k + if k = k₀ then 1 else 0) (fun k ↦ t' k + if k = k₀ then 1 else 0)
        (fun k hk ↦ ?_) ?_ ?_
      · by_cases hkk : k = k₀
        · subst hkk
          simp only [ite_true]
          rw [hA0 k hk, hA1 k hk]; exact (ht k hk).2.2 hflex'
        · simp only [hkk, ite_false, add_zero]; exact hT k hk
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m) k₀,
          ite_eq_left (Finset.mem_range.mpr hk₀), hz1]
        decide
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range m) k₀,
          ite_eq_left (Finset.mem_range.mpr hk₀)]
        rw [Finset.sum_add_distrib, hz1] at hsum
        linear_combination (norm := f2norm) hsum

end Pres

end GraphPuzzles.EvenCycles
