module

public import GraphPuzzles.EvenCycles.TwoCut3
public import GraphPuzzles.EvenCycles.Subcubic
public import GraphPuzzles.EvenCycles.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Lemma 3.1: the two decompositions of `H_i`

`partH F P X a b` is the graph `H_i`: the triangles of the part and the marks on its inner
edges. We prove the two decompositions used in the proof of Lemma 3.1:

* `part_twoTrack`: `H_i` plus a marked edge `f_i` of parity `s_i` is a signed marked line graph
  over the smaller cubic graph `K_i`; by minimality it has an even-cycle decomposition, and
  Lemma 2.1(i) gives two `a_i`–`b_i` paths of parities adding up to `s_i` (a two-track
  decomposition);
* `part_hasECD`: if `s_i = 0`, Lemma 2.4 applied to `B_i` decomposes `H_i`.

`piece_twoTrack` appends the mark on the cut edge leaving the part at `b_i`
(paths `Q_{i,1}, Q_{i,2}`) and records when the parities of the two paths can be exchanged.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

open Frame

/-- The graph `H_i` of a part. -/
def partH (F : Frame V) (P : Pres V N) (X : Finset V) (a b : Dart V) : SGraph N :=
  ∑ v ∈ X, (tri P v + ∑ i : Fin 3, if Inner X a b (v, i) then hm F P (v, i) else 0)

variable {F : Frame V} {P : Pres V N} {X : Finset V} {a b : Dart V}

theorem HH_openPart (h : F.PartHyp X a b) : HH (openPart h) P = partH F P X a b := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have : ∀ i : Fin 3, hm (openPart h) P (v, i) =
      if Inner X a b (v, i) then hm F P (v, i) else 0 := by
    intro i
    by_cases hi : Inner X a b (v, i)
    · rw [ite_eq_left hi]
      exact hm_congr (openPart_mkd_inner h hi) rfl rfl rfl rfl (by rw [openPart_mate_inner h hi])
    · rw [ite_eq_right hi]
      have : (openPart h).mkd (v, i) = false := by simp [openPart, hi]
      exact hm_of_not_mk P this
  simp only [block, this, Fin.sum_univ_three]
  abel

theorem sum_block_part (h : F.PartHyp X a b) (hP : WF F P) :
    ∑ v ∈ X, block F P v = partH F P X a b + hm F P a + hm F P b := by
  rw [sum_block_open h hP, HH_openPart h]

/-- The vertices of `H_i`. -/
theorem vmem_partH {n : N} (hn : VMem n (partH F P X a b)) :
    n = P.ν a ∨ n = P.ν b ∨ ∃ d, Inner X a b d ∧ Owns F P d n := by
  obtain ⟨x, hx, hn⟩ := vmem_finset_sum hn
  rw [vmem_add] at hn
  rcases hn with hn | hn
  · obtain ⟨i, rfl⟩ := vmem_tri hn
    by_cases ha : (x, i) = a
    · rw [ha]; exact Or.inl rfl
    by_cases hb : (x, i) = b
    · rw [hb]; exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨(x, i), ⟨hx, ha, hb⟩, owns_ν_self _⟩)
  · obtain ⟨i, -, hn⟩ := vmem_finset_sum hn
    by_cases hi : Inner X a b (x, i)
    · rw [ite_eq_left hi] at hn
      exact Or.inr (Or.inr ⟨(x, i), hi, owns_of_vmem_hm hn⟩)
    · rw [ite_eq_right hi] at hn; exact absurd hn not_vmem_zero

/-- A name not used by the frame. -/
theorem exists_fresh [Infinite N] (F : Frame V) (P : Pres V N) :
    ∃ w : N, ∀ d : Dart V, d.1 ∈ F.vs → w ≠ P.ν d ∧ w ≠ P.μ d := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
    ((F.vs ×ˢ (Finset.univ : Finset (Fin 3))).image P.ν ∪
      (F.vs ×ˢ (Finset.univ : Finset (Fin 3))).image P.μ)
  refine ⟨w, fun d hd ↦ ⟨fun e ↦ hw ?_, fun e ↦ hw ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, by simp [hd], e.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, by simp [hd], e.symm⟩)

variable (h : F.PartHyp X a b)
  (hcon : ∀ Y ⊆ X, Y.Nonempty → Y ≠ X → (F.openCut Y a b).Nonempty)
  (hbr : ∀ Y ⊆ X, (F.openCut Y a b).card ≠ 1)

include h hcon hbr in
/-- **First decomposition of `H_i`** (proof of Lemma 3.1): two `a_i`–`b_i` paths whose
parities add up to `s_i = σ(H_i)`, and even cycles. -/
theorem part_twoTrack [Infinite N] {n : ℕ} (hIH : Thm22Below V N n) (hXn : X.card < n)
    (hP : WF F P) : ∃ t t', t + t' = sgn (partH F P X a b) ∧
      TwoTrack (partH F P X a b) (P.ν a) (P.ν b) t t' := by
  set s := sgn (partH F P X a b)
  obtain ⟨w, hw⟩ := exists_fresh F P
  set P' := closedPres P a b s w
  have hP' : WF (closedPart h) P' := wf_closedPart h hP s hw
  have ha : a.1 ∈ (closedPart h).vs := h.a_mem
  have hna : (closedPart h).mate a ≠ a := by rw [closedPart_mate_a]; exact Ne.symm h.ab
  have hmka : (closedPart h).mkd a = true := closedPart_mkd_a h
  set L := edgeChain (closedPart h) P' a
  have hchain : chainFrom (P.ν a) L = hm (closedPart h) P' a + hm (closedPart h) P' b := by
    have := chainFrom_edgeChain hP' ha hna
    rw [closedPart_mate_a] at this
    exact this
  have hHH : HH (closedPart h) P' = chainFrom (P.ν a) L + partH F P X a b := by
    rw [HH_closedPart h s w, HH_openPart h, hchain]; abel
  have hkp : P'.kp a = s := by simp [P', closedPres]
  have hpar : chainParity L = s := by
    rw [chainParity_edgeChain hP' ha, hmka, ite_eq_left rfl, hkp]
  have hdec : HasECD (HH (closedPart h) P') := by
    refine hIH _ _ (closedPart_cubic h) (closedPart_connected h hcon)
      (closedPart_bridgeless h hcon hbr) hXn hP' ?_
    rw [hHH, sgn_add, sgn_chainFrom, hpar, F₂_add_self]
  rw [hHH] at hdec
  have hnd : (P.ν a :: chainTail L).Nodup := nodes_nodup hP' ha hna
  have hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v (partH F P X a b) := by
    intro v hv hvm
    rw [chainTail_edgeChain, hmka, ite_eq_left rfl] at hv
    by_cases hk : P'.kp a = 0
    · rw [ite_eq_left hk] at hv
      simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.mem_singleton] at hv
      have hvw : v = w := by rw [hv]; simp [P', closedPres]
      subst hvw
      rcases vmem_partH hvm with he | he | ⟨d, hd, hown⟩
      · exact (hw a (h.sub h.a_mem)).1 he
      · exact (hw b (h.sub h.b_mem)).1 he
      · have hdv := h.sub hd.1
        rcases hown with he | ⟨-, -, he⟩ | ⟨-, he⟩
        · exact (hw d hdv).1 he
        · exact (hw d hdv).2 he
        · exact (hw _ (F.mate_vs _ hdv)).1 he
    · rw [ite_eq_right hk] at hv
      simp at hv
  obtain ⟨t, t', htt, hT⟩ := TwoTrack.of_chain L hdec (hasOddDigon_edgeChain hP' ha hmka) hnd hint
  have hend : chainEnd (P.ν a) L = P.ν b := by
    have := chainEnd_edgeChain hP' ha hna
    rw [closedPart_mate_a] at this
    exact this
  rw [hend] at hT
  exact ⟨t, t', htt.trans hpar, hT⟩

include h hcon hbr in
/-- **Second decomposition of `H_i`** (proof of Lemma 3.1): if `σ(H_i) = 0`, Lemma 2.4
applied to `B_i`. -/
theorem part_hasECD {n : ℕ} (hIH : Thm22Below V N n) (hXn : X.card ≤ n) (hP : WF F P)
    (hs : sgn (partH F P X a b) = 0) : HasECD (partH F P X a b) := by
  rw [← HH_openPart h]
  refine lemma_2_4 hIH X.card (openPart h) P rfl (openPart_connected h hcon)
    (openPart_bridgeless h hbr) ?_ (wf_openPart h hP) (by rw [HH_openPart h]; exact hs)
  have h1 := Finset.card_le_card (openPart_deg3 h)
  have h2 := Finset.card_erase_of_mem h.a_mem
  have h3 : 0 < X.card := Finset.card_pos.mpr ⟨_, h.a_mem⟩
  omega

omit hcon hbr in
include h in
/-- **A piece of the ring**: `H_i` followed by the mark on the cut edge at `b_i`. -/
theorem piece_twoTrack (hP : WF F P) {t₁ t₁' : F₂}
    (hT : TwoTrack (partH F P X a b) (P.ν a) (P.ν b) t₁ t₁')
    (htt : t₁ + t₁' = sgn (partH F P X a b)) :
    ∃ t t', t + t' = sgn (partH F P X a b + chainFrom (P.ν b) (edgeChain F P b)) ∧
      TwoTrack (partH F P X a b + chainFrom (P.ν b) (edgeChain F P b)) (P.ν a)
        (P.ν (F.mate b)) t t' ∧
      ((sgn (partH F P X a b) = 1 ∨ F.mkd b = true) →
        TwoTrack (partH F P X a b + chainFrom (P.ν b) (edgeChain F P b)) (P.ν a)
          (P.ν (F.mate b)) (t + 1) (t' + 1)) := by
  have hbv : b.1 ∈ F.vs := h.sub h.b_mem
  have hav : a.1 ∈ F.vs := h.sub h.a_mem
  by_cases hmk : F.mkd b = true
  · set L := edgeChain F P b
    have hodd := hasOddDigon_edgeChain hP hbv hmk
    have hnd : (P.ν b :: chainTail L).Nodup := nodes_nodup hP hbv h.b_nd
    have hend : chainEnd (P.ν b) L = P.ν (F.mate b) := chainEnd_edgeChain hP hbv h.b_nd
    -- the series composition with the connector oriented so that its first path has parity `u`
    have conn : ∀ u : F₂, TwoTrack (partH F P X a b + chainFrom (P.ν b) L) (P.ν a)
        (P.ν (F.mate b)) (t₁ + u) (t₁' + (chainParity L + u)) := by
      intro u
      obtain ⟨L₀, h1, h2, h3, h4, -, h6⟩ := exists_orient L hodd u
      have hL₀ : L₀ ≠ [] := by
        rintro rfl
        obtain ⟨d, hd, -⟩ := hodd
        have : chainTail L = [] := by rw [← h2]; rfl
        simp only [chainTail, List.map_eq_nil_iff] at this
        have he : edgeChain F P b = [] := this
        rw [he] at hd; simp at hd
      have hC := twoTrack_chain (A := P.ν b) hL₀ (by rw [h2]; exact hnd)
      rw [h1, h3, hend, h6] at hC
      have hsec : chainSecond L₀ = chainParity L + u := by
        have := chainFirst_add_chainSecond L₀
        rw [h4, h6] at this
        linear_combination (norm := f2norm) this
      rw [hsec] at hC
      refine TwoTrack.series hT hC ?_
      intro v h₁ h₂
      have hown : Owns F P b v := by
        rcases h₂ with rfl | rfl | h₂
        · exact owns_ν_self _
        · exact owns_of_mem_nodes (chainEnd_eq_nodes_getLast hP hbv h.b_nd)
        · rcases vmem_chainFrom h₂ with rfl | h₂
          · exact owns_ν_self _
          · exact owns_of_mem_nodes (List.mem_cons_of_mem _ h₂)
      have key : v = P.ν a → False := by
        rintro rfl
        rcases owns_ν hP hav hbv hown with e | e
        · exact h.ab e.symm
        · exact h.a_out (e ▸ h.b_mem)
      rcases h₁ with h₁ | h₁ | h₁
      · exact absurd h₁ key
      · exact h₁
      · rcases vmem_partH h₁ with h₁ | h₁ | ⟨d, hd, hown'⟩
        · exact absurd h₁ key
        · exact h₁
        · exfalso
          rcases owns_unique hP (h.sub hd.1) hbv hown' hown with e | e
          · exact hd.2.2 e.symm
          · exact (h.inner' hd).2.2 e.symm
    refine ⟨t₁, t₁' + chainParity L, ?_, by simpa using conn 0, fun _ ↦ ?_⟩
    · rw [sgn_add, sgn_chainFrom, ← htt]; ring
    · have := conn 1
      rwa [← add_assoc] at this
  · have hf : F.mkd b = false := by simpa using hmk
    have hL : edgeChain F P b = [] := by simp [edgeChain, hf]
    have hν : P.ν (F.mate b) = P.ν b :=
      ((hP.ν_eq b (F.mate b) hbv (F.mate_vs _ hbv)).mpr (Or.inr ⟨rfl, h.b_nd, hf⟩)).symm
    rw [hL, chainFrom_nil, add_zero, hν]
    refine ⟨t₁, t₁', htt, hT, fun hs ↦ ?_⟩
    rcases hs with hs | hs
    · have : t₁' = t₁ + 1 := by linear_combination (norm := f2norm) htt.trans hs
      rw [this]
      have h2 : t₁ + 1 + 1 = t₁ := by linear_combination (norm := f2norm)
      rw [h2]
      exact this ▸ hT.swap
    · exact absurd hs hmk

end Pres

end GraphPuzzles.EvenCycles
