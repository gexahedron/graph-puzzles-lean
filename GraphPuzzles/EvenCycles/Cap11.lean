module

public import GraphPuzzles.EvenCycles.Cap10
public import GraphPuzzles.EvenCycles.BridgePath5

@[expose] public section

/-!
# §6 (`sec:cap`), part 11: completion of the proof of Theorem 2.2

`lemma_cap` is the body of the proof of Theorem 2.2 in §6: for `G` simple, cubic,
`3`-edge-connected, with `M = ∅` and `z_v = 1` for all `v`, the induction hypothesis gives an
even-cycle decomposition of `H = L(G)`. Following the paper: take the induced cycle `C` of
Lemma 5.1, choose `A` with `σ(L_1(A)) = 0`, delete `L_1`, suppress the vertices `x_{c_i}`, and
apply Lemma 2.4 to the graph `S` (Cases 2 and 3) or Lemma 2.3 (Case 1).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- An induced cycle of a simple graph has at least three vertices. -/
theorem three_le_Z {F : Frame V} (hcub : F.Cubic) (hs : F.Simple) {Z : Finset V}
    (hZv : Z ⊆ F.vs) (hZc : F.ICyc Z) : 3 ≤ Z.card := by
  obtain ⟨v, hv⟩ := hZc.1
  obtain ⟨i, j, hij, hi, hj, -⟩ := two_nbrs (hZc.2.2 v hv)
  have hvv := hZv hv
  have h1 : (F.mate (v, i)).1 ≠ v := F.loopless _ hvv (hcub _ hvv)
  have h2 : (F.mate (v, j)).1 ≠ v := F.loopless _ hvv (hcub _ hvv)
  have h3 : (F.mate (v, i)).1 ≠ (F.mate (v, j)).1 := hs v hvv i j hij
  have hsub : ({v, (F.mate (v, i)).1, (F.mate (v, j)).1} : Finset V) ⊆ Z := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]), Finset.card_pair h3]
    at this
  omega

/-- **§6, the proof of Theorem 2.2 for a minimum counterexample.** -/
theorem lemma_cap {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (h3 : F.ThreeEC) (hs : F.Simple) (hn : F.vs.card = n)
    (h2 : 2 ≤ F.vs.card) (hP : WF F P) (hsg : sgn (HH F P) = 0)
    (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (hz : ∀ v ∈ F.vs, z P v = 1) :
    HasECD (HH F P) := by
  classical
  obtain ⟨Z, hZv, hZc, hOne, hOc, da, db, hda, hdb, hdab, hma, hmb, hsep0⟩ :=
    lemma_5_1_attach hcub h3 hs h2
  let T : (circOf hcub hZv hZc).restricted.EulerTour := (circOf hcub hZv hZc).eulerTour
  obtain ⟨pa, hpa⟩ := att_of_mem T hda hma
  obtain ⟨pb, hpb⟩ := att_of_mem T hdb hmb
  have hab : pa ≠ pb := fun h ↦ hdab (by rw [← hpa, ← hpb, h])
  have hsep : ∀ X, F.IsSide (F.vs \ Z) X → ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X) := by
    intro X hX; rw [tA, tA, hpa, hpb]; exact hsep0 X hX
  have hZ3 := three_le_Z hcub hs hZv hZc
  have hcard := card_pos_eq T
  have h1 : 1 ≤ T.n := by omega
  have hOZ := Finset.card_sdiff_add_card_eq_card hZv
  -- the choice of `A`
  obtain ⟨A, hpaA, hpbA, hA23, hL1⟩ : ∃ A : Finset T.Pos, pa ∈ A ∧ pb ∈ A ∧
      (A.card = 2 ∨ A.card = 3) ∧ (Lcyc T hP hM0 h1 Aᶜ).parity = 0 := by
    by_cases h0 : (Lcyc T hP hM0 h1 ({pa, pb} : Finset T.Pos)ᶜ).parity = 0
    · exact ⟨{pa, pb}, by simp, by simp, Or.inl (Finset.card_pair hab), h0⟩
    · obtain ⟨pc, hpc⟩ : ∃ pc, pc ∉ ({pa, pb} : Finset T.Pos) := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (fun p _ ↦ hall p : (Finset.univ : Finset T.Pos) ⊆ {pa, pb})
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab] at this
        omega
      refine ⟨insert pc {pa, pb}, by simp, by simp, Or.inr ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hpc, Finset.card_pair hab]
      · have hc : pc ∈ ({pa, pb} : Finset T.Pos)ᶜ := Finset.mem_compl.mpr hpc
        have := parity_Lcyc_erase T hP hM0 h1 _ hc
        rw [hz _ (hZv (wp_mem T pc))] at this
        have he : ({pa, pb} : Finset T.Pos)ᶜ.erase pc = (insert pc {pa, pb})ᶜ := by
          ext p; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert]; tauto
        rw [he] at this
        have h0' := F₂_eq_add_one_of_ne _ _ h0
        rw [zero_add] at h0'
        linear_combination (norm := f2norm) h0'.symm.trans this
  -- `H = L_1 + L_2 + H_O`
  have hH : HH F P = (Lcyc T hP hM0 h1 Aᶜ).edges +
      ((Lcyc T hP hM0 h1 A).edges + ∑ u ∈ F.vs \ Z, tri P u) := by
    rw [HH_split_Z hM0 hZv, ← add_assoc]
    congr 1
    have := Lcyc_add_compl T hP hM0 h1 Aᶜ
    rw [compl_compl] at this
    exact this.symm
  have hpar2 : (Lcyc T hP hM0 h1 A).parity + sgn (∑ u ∈ F.vs \ Z, tri P u) = 0 := by
    have := hsg
    rw [hH, sgn_add, sgn_add, SCycle.sgn_edges, SCycle.sgn_edges, hL1, zero_add] at this
    exact this
  suffices hK : HasECD ((Lcyc T hP hM0 h1 A).edges + ∑ u ∈ F.vs \ Z, tri P u) by
    rw [hH]; exact (hasECD_cycle _ hL1).add hK
  obtain ⟨c', hcv, hcl, hcp, himp⟩ :=
    suppress_L2 T hP hM0 h1 A (by rcases hA23 with h | h <;> omega)
  apply himp
  have hdeg : (F.vs \ Z).card + 1 < n := by omega
  rcases hA23 with hA2 | hA3
  · ------------------------------------------------------------------ `|A| = 2`
    have hAeq : A = {pa, pb} := (Finset.eq_of_subset_of_card_le (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption) (by rw [hA2, Finset.card_pair hab])).symm
    obtain ⟨y0, y1, s, t, hv, he, hst⟩ := c'.edges_of_length_two (by rw [hcl, hA2])
    have hy : ∀ y ∈ c'.verts, y = P.ν (tA T pa) ∨ y = P.ν (tA T pb) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := (hcv y).mp hy
      rw [hAeq] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Or.inl (ν_tA T hP hM0 _).symm
      · exact Or.inr (ν_tA T hP hM0 _).symm
    have hnd : y0 ≠ y1 := by
      have := c'.verts_nodup; rw [hv] at this; simpa using this
    have hc'e : c'.edges = digon (P.ν (tA T pa)) (P.ν (tA T pb)) s t := by
      rw [he]
      rcases hy y0 (by rw [hv]; simp) with h0 | h0 <;>
        rcases hy y1 (by rw [hv]; simp) with h1' | h1'
      · exact absurd (h0.trans h1'.symm) hnd
      · rw [h0, h1']
      · rw [h0, h1', digon_swap]
      · exact absurd (h0.trans h1'.symm) hnd
    have hpar : s + t + sgn (∑ u ∈ F.vs \ Z, tri P u) = 0 := by rw [hst, hcp]; exact hpar2
    rw [hc'e]
    by_cases hO1 : (F.vs \ Z).card = 1
    · ---------------------------------------------------------------- Case 1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hO1
      have hall : ∀ r, (tA T r).1 = u := fun r ↦ by
        have := tA_mem_O T r; rw [hu] at this; simpa using this
      have hka : (tA T pa).2 ≠ (tA T pb).2 := fun h ↦
        hab (tA_injective T (Prod.ext ((hall pa).trans (hall pb).symm) h))
      have huv : u ∈ F.vs := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hc1 := case1 hcub hP huv hka (s := s) (t := t)
        (by rw [hu, Finset.sum_singleton, sgn_tri] at hpar; exact hpar)
      rw [hu, Finset.sum_singleton, tA_eta T pa, tA_eta T pb, hall pa, hall pb]
      exact hc1
    have hO2 : 2 ≤ (F.vs \ Z).card := by
      have := hOne.card_pos; omega
    by_cases hst1 : s + t = 1
    · ---------------------------------------------------------------- Case 2, `D_L` odd
      have hK := lemma_2_4 hIH _ (S2 T hOc hO2 hsep hab true) (pres2odd T (pa := pa) P s t) rfl
        (S2_connected T hOc hO2 hsep hab hOne true) (S2_bridgeless T hOc hO2 hsep hab true)
        (lt_of_le_of_lt (S2_deg3 T hOc hO2 hsep hab true) (by omega))
        (wf_pres2odd T hOc hO2 hsep hab hP hM0 hst1)
        (by rw [HH_pres2odd, sgn_add, sgn_digon]; linear_combination (norm := f2norm) hpar)
      rw [HH_pres2odd, add_comm] at hK
      exact hK
    · ---------------------------------------------------------------- Case 2, `D_L` even
      have hts : t = s := by
        have := F₂_eq_add_one_of_ne _ _ hst1
        linear_combination (norm := f2norm) this
      have hK := lemma_2_4 hIH _ (S2 T hOc hO2 hsep hab false)
        (pres2even T (pa := pa) (pb := pb) P s) rfl
        (S2_connected T hOc hO2 hsep hab hOne false) (S2_bridgeless T hOc hO2 hsep hab false)
        (lt_of_le_of_lt (S2_deg3 T hOc hO2 hsep hab false) (by omega))
        (wf_pres2even T hOc hO2 hsep hab hP hM0 s)
        (by rw [sgn_pres2even T hOc hO2 hsep hab]; rw [hts] at hpar
            linear_combination (norm := f2norm) hpar)
      have := case2_even_restore T hOc hO2 hsep hab hP hM0 s hK
      rw [hts, add_comm]
      exact this
  · ------------------------------------------------------------------ `|A| = 3`: Case 3
    obtain ⟨y0, y1, y2, s0, s1, s2, hv, he, hst⟩ := c'.edges_of_length_three (by rw [hcl, hA3])
    have hy : ∀ j : Fin 3, ∃ p ∈ A, ![y0, y1, y2] j = P.ν (att T p) := fun j ↦
      (hcv _).mp (by rw [hv]; fin_cases j <;> simp)
    choose tj htjA htjy using hy
    have hnd := c'.verts_nodup
    rw [hv] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have htj : Function.Injective tj := by
      intro i j hij
      have := (htjy i).trans ((congrArg (fun p ↦ P.ν (att T p)) hij).trans (htjy j).symm)
      fin_cases i <;> fin_cases j <;> simp at this ⊢ <;> tauto
    have hinact : ∀ p q, p ∉ A → q ∉ A → (tA T p).1 = (tA T q).1 → p = q := by
      by_cases hO1 : (F.vs \ Z).card = 1
      · intro p q hp _ _
        exfalso
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hO1
        have hall : ∀ r, (tA T r).1 = u := fun r ↦ by
          have := tA_mem_O T r; rw [hu] at this; simpa using this
        have hinj : Function.Injective fun r ↦ (tA T r).2 := fun r r' h ↦
          tA_injective T (Prod.ext ((hall r).trans (hall r').symm) h)
        have hcP := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin, Fintype.card_fin] at hcP
        have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by
          have := Finset.card_le_univ A; rw [Fintype.card_fin] at this ⊢; omega)
        exact hp (hAu ▸ Finset.mem_univ p)
      · have hO2 : 2 ≤ (F.vs \ Z).card := by
          have := hOne.card_pos; omega
        exact fun p q hp hq hpq ↦ inactive_unique T hOc hO2 hsep hpaA hpbA hp hq hpq
    have hw := wp_mem T pa
    have hyj : ∀ j, ![y0, y1, y2] j = P.ν (tA T (tj j)) := fun j ↦
      (htjy j).trans (ν_tA T hP hM0 _).symm
    have hy0 := hyj 0
    have hy1 := hyj 1
    have hy2 := hyj 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hy0 hy1 hy2
    have hHH := HH_pres3 T (wp T pa) hw tj htj htjA hA3 hinact (P := P) ![s1, s2, s0]
    have hK := lemma_2_4 hIH _ (S3 T (wp T pa) hw tj htj htjA hA3 hinact)
      (pres3 T (wp T pa) tj P ![s1, s2, s0]) rfl
      (S3_connected T (wp T pa) hw tj htj htjA hA3 hinact hOc)
      (S3_bridgeless T (wp T pa) hw tj htj htjA hA3 hinact hOc hpaA hpbA hsep)
      (lt_of_le_of_lt (S3_deg3 T (wp T pa) hw tj htj htjA hA3 hinact) hdeg)
      (wf_pres3 T (wp T pa) hw tj htj htjA hA3 hinact hP hM0 _)
      (by
        rw [hHH, sgn_add]
        simp only [sgn_cons, sgn_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← hcp, ← hst] at hpar2
        linear_combination (norm := f2norm) hpar2)
    rw [hHH] at hK
    convert hK using 1
    rw [he, ← hy0, ← hy1, ← hy2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    mabel

end Pres

end GraphPuzzles.EvenCycles
