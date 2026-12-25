module

public import GraphPuzzles.EvenCycles.AlgoStepCut7

@[expose] public section

/-!
# Lemma 3.1 step, part 8: the pieces of `H` along a cyclic decomposition

The facts about the pieces `R_k = H_k + (mark on the cut edge at b_k)` used in the proof of
`lemma_3_1` (taken from it, stated for a given decomposition):

* `HH_eq_sum_R`: `H = ∑ R_k`;
* `ringA_*`, `ring_site`: the vertices `A_k = ν(a_k)` of the ring, distinct, and the pieces
  meet only there (hypotheses of `hasECD_ring`);
* `vmem_partH_owned`: names of `H_k`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres

open scoped BigOperators

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N} {m : ℕ}
  {X : ℕ → Finset V} {a b : ℕ → Dart V}

/-- The piece `R_k`. -/
def pieceR (F : Frame V) (P : Pres V N) (X : ℕ → Finset V) (a b : ℕ → Dart V) (k : ℕ) :
    SGraph N :=
  partH F P (X k) (a k) (b k) + chainFrom (P.ν (b k)) (edgeChain F P (b k))

/-- **`H = ∑ R_k`** (proof of `lemma_3_1`). -/
theorem HH_eq_sum_R (hD : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) (hP : WF F P) :
    HH F P = ∑ k ∈ Finset.range m, pieceR F P X a b k := by
  have hm2 := hD.two_le
  have hpart : ∀ k < m, F.PartHyp (X k) (a k) (b k) := fun k hk ↦ hD.partHyp hcub hbr hk
  have hbv : ∀ k < m, (b k).1 ∈ F.vs := fun k hk ↦ hD.sub k hk (hD.memB k hk)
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
    _ = ∑ k ∈ Finset.range m, pieceR F P X a b k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        simp only [pieceR]
        rw [chainFrom_edgeChain hP (hbv k hk') (hcub _ (hbv k hk'))]
        abel

/-- The vertices `A_j` of the ring. -/
def ringA (P : Pres V N) (m : ℕ) (a : ℕ → Dart V) (j : ℕ) : N := P.ν (a (if j < m then j else 0))

omit [DecidableEq V] [DecidableEq N] in
theorem ringA_lt {j : ℕ} (hj : j < m) : ringA P m a j = P.ν (a j) := by simp [ringA, hj]

omit [DecidableEq N] in
theorem ringA_succ (hD : F.CycDec m X a b) {j : ℕ} (hj : j < m) :
    ringA P m a (j + 1) = P.ν (F.mate (b j)) := by
  rw [hD.mate_b hj]
  simp only [ringA, nx]

omit [DecidableEq V] [DecidableEq N] in
theorem ringA_wrap : ringA P m a m = ringA P m a 0 := by
  simp only [ringA, lt_irrefl, ite_false]
  by_cases h : 0 < m
  · simp [h]
  · simp [h]

omit [DecidableEq N] in
theorem ringA_inj (hD : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) (hP : WF F P) :
    ∀ i < m, ∀ j < m, ringA P m a i = ringA P m a j → i = j := by
  have hpart : ∀ k < m, F.PartHyp (X k) (a k) (b k) := fun k hk ↦ hD.partHyp hcub hbr hk
  have hav : ∀ k < m, (a k).1 ∈ F.vs := fun k hk ↦ hD.sub k hk (hD.memA k hk)
  intro i hi j hj he
  rw [ringA_lt hi, ringA_lt hj] at he
  rcases (hP.ν_eq _ _ (hav i hi) (hav j hj)).mp he with e | ⟨e, -, -⟩
  · exact hD.idx_eq hi hj (hD.memA i hi) (e ▸ hD.memA j hj)
  · exfalso
    obtain ⟨k, hk, hk'⟩ := hD.mate_a hi
    rw [hk'] at e
    have := hD.idx_eq hj hk (hD.memA j hj) (e ▸ hD.memB k hk)
    subst this
    exact (hpart j hj).ab e

/-- **The pieces meet only at the vertices of the ring** (proof of `lemma_3_1`). -/
theorem ring_site (hD : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) (hP : WF F P) :
    ∀ j < m, ∀ v, VMem v (pieceR F P X a b j) → v = ringA P m a j ∨ v = ringA P m a (j + 1) ∨
      ((∀ l < m, l ≠ j → ¬ VMem v (pieceR F P X a b l)) ∧ ∀ i < m, v ≠ ringA P m a i) := by
  have hm2 := hD.two_le
  have hpart : ∀ k < m, F.PartHyp (X k) (a k) (b k) := fun k hk ↦ hD.partHyp hcub hbr hk
  have hav : ∀ k < m, (a k).1 ∈ F.vs := fun k hk ↦ hD.sub k hk (hD.memA k hk)
  have hvmemR : ∀ j < m, ∀ v, VMem v (pieceR F P X a b j) → v = P.ν (a j) ∨
      ∃ d : Dart V, d.1 ∈ X j ∧ d ≠ a j ∧ Owns F P d v := by
    intro j hj v hv
    simp only [pieceR, vmem_add] at hv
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
  intro j hj v hv
  rcases hvmemR j hj v hv with hv' | ⟨d, hd, hda, hown⟩
  · exact Or.inl (by rw [ringA_lt hj]; exact hv')
  by_cases hvn : v = P.ν (F.mate (b j))
  · exact Or.inr (Or.inl (by rw [ringA_succ hD hj]; exact hvn))
  right; right
  have hnotA : ∀ i < m, v ≠ ringA P m a i := by
    intro i hi he
    rw [ringA_lt hi] at he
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
  · exact hnotA l hl (by rw [ringA_lt hl]; exact hv')
  · obtain ⟨hd2, e⟩ := hcross j hj l hl (Ne.symm hlj) d d' v hd hd' hown hown'
    rcases hd2 with rfl | rfl
    · exact hda rfl
    · rw [hD.mate_b hj] at e
      subst e
      have := hD.idx_eq (nx_lt hm2) hl (hD.memA _ (nx_lt hm2)) hd'
      exact hda' (by rw [this])

/-- The sum of the parities of the pieces is `σ(H)`. -/
theorem sgn_sum_R (hD : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) (hP : WF F P) :
    ∑ k ∈ Finset.range m, sgn (pieceR F P X a b k) = sgn (HH F P) := by
  rw [HH_eq_sum_R hD hcub hbr hP, sgn_finset_sum]

/-! ### Names owned inside a part -/

/-- The chain of the cut edge at `b` avoids the names of `H_k` other than `ν(b)`. -/
theorem chain_avoids (hP : WF F P) {Y : Finset V} {a' b' : Dart V} (h : F.PartHyp Y a' b') {v : N}
    (hv : v ∈ chainTail (edgeChain F P b')) (hvm : VMem v (partH F P Y a' b')) : False := by
  have hbv : b'.1 ∈ F.vs := h.sub h.b_mem
  have hav : a'.1 ∈ F.vs := h.sub h.a_mem
  have hown : Owns F P b' v := owns_of_mem_nodes (List.mem_cons_of_mem _ hv)
  have hnd := nodes_nodup hP hbv h.b_nd
  rcases vmem_partH hvm with he | he | ⟨d, hd, hown'⟩
  · subst he
    rcases owns_ν hP hav hbv hown with e | e
    · exact h.ab e.symm
    · exact h.a_out (e ▸ h.b_mem)
  · subst he
    exact (List.nodup_cons.mp hnd).1 hv
  · rcases owns_unique hP (h.sub hd.1) hbv hown' hown with e | e
    · exact hd.2.2 e.symm
    · exact (h.inner' hd).2.2 e.symm

end GraphPuzzles.EvenCycles.Algo.StepCut
