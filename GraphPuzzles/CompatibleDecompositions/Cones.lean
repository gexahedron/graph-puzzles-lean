module

public import GraphPuzzles.CompatibleDecompositions.LocalTools

@[expose] public section

/-!
# Block and cone lemmas relative to a window `C`

The block and cone lemmas of `Ambient.lean` recognise the summands of a complex by the selected
positions inside the block `B` (respectively `B₂`).  Here the recognition uses the selected
positions inside a larger window `C ⊇ B`, which separates summands that agree on `B` but differ
outside it.  The complexes `P`, `P₁`, `P₂` are then required to avoid all of `C`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule Module

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

theorem secCut_mulB_self {B C : Finset α} (hBC : B ⊆ C) {w T : Ch F α} (hw : IsDsp B w)
    (hT : SuppOff C T) : secCut C B (mulB B w T) = mulB B w T := by
  rw [secCut_mulB hw (hT.mono Finset.sdiff_subset), ite_eq_left (Finset.inter_eq_left.mpr hBC)]

theorem secCut_mulB_ne {B C D : Finset α} (hBC : B ⊆ C) (hne : B ≠ D) {w T : Ch F α}
    (hw : IsDsp B w) (hT : SuppOff C T) : secCut C D (mulB B w T) = 0 := by
  rw [secCut_mulB hw (hT.mono Finset.sdiff_subset), ite_eq_right (by
    rw [Finset.inter_eq_left.mpr hBC]; exact hne)]

section Block

variable [CharP F 2] {χ : Fnl F α}
variable {B C : Finset α} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exactRel_blockC (hBC : B ⊆ C) {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, IsDsp B (w k)) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) (hdisj : Disjoint (span F (Set.range w)) W')
    {P P' A : Submodule F (Ch F α)} (hP : ∀ T ∈ P, SuppOff C T) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P, mulB B (bd χ (w k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P', mulB B (w k) T ∈ A)
    (hA3 : ∀ T ∈ A, secCut C B T ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P')
    {j : ℕ} (hj : ExactRel χ P P' j) :
    ExactRel χ (A ⊔ map₂ (mulB B) (span F (Set.range w)) P) A (j + B.card) := by
  intro z hz hzj hza
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.mp hz
  obtain ⟨p, hpP, rfl⟩ := (mem_map₂_span_iff w P t).mp ht
  have hwd : ∀ k, IsHom B.card (w k) := fun k ↦ (hwB k).isHom
  set a' := hp (j + B.card) a with ha'
  set p' : ι → Ch F α := fun k ↦ hp j (p k) with hp'
  have hz' : a + ∑ k, mulB B (w k) (p k) = a' + ∑ k, mulB B (w k) (p' k) := by
    rw [← hzj.hp_eq, map_add, map_sum]
    simp only [hp_mulB (hwd _), a', p']
  rw [hz'] at hza ⊢
  have ha'A : a' ∈ A := hAg _ _ ha
  have hp'P : ∀ k, p' k ∈ P := fun k ↦ hPg _ _ (hpP k)
  have hp'j : ∀ k, IsHom j (p' k) := fun k ↦ isHom_hp _ _
  have hp'C : ∀ k, SuppOff C (p' k) := fun k ↦ hP _ (hp'P k)
  have hp'off : ∀ k, SuppOff B (p' k) := fun k ↦ (hp'C k).mono hBC
  have hbd : bd χ (a' + ∑ k, mulB B (w k) (p' k)) = bd χ a' +
      (∑ k, mulB B (bd χ (w k)) (p' k) + ∑ k, mulB B (w k) (bd χ (p' k))) := by
    rw [map_add, map_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    exact bd_mulB χ (hwB k).suppIn (hp'off k)
  have hfull : ∑ k, mulB B (w k) (bd χ (p' k)) ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P' := by
    have e : ∑ k, mulB B (w k) (bd χ (p' k)) =
        secCut C B (bd χ (a' + ∑ k, mulB B (w k) (p' k))) - secCut C B (bd χ a') := by
      rw [hbd, map_add, map_add, map_sum, map_sum]
      simp only [secCut, exCut_mulB_bd (hwB _) (hp'C _),
        exCut_mulB hBC (hwB _) (hp'C _).bd_supp, Finset.sum_const_zero, zero_add]
      abel
    rw [e]
    exact sub_mem (hA3 _ hza) (hA3 _ (hAc _ ha'A))
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.mp hfull
  obtain ⟨q, hqP', rfl⟩ := (mem_map₂_span_iff w P' y).mp hy
  have hdiff : ∑ k, mulB B (w k) (bd χ (p' k) - q k) ∈ map₂ (mulB B) W' ⊤ := by
    have : ∑ k, mulB B (w k) (bd χ (p' k) - q k) = x := by
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [← hxy]; abel
    rw [this]; exact hx
  have hq := extract hw (fun k ↦ (hwB k).suppIn) hW' hdisj
    (fun k ↦ mem_offSp.mp (sub_mem (show bd χ (p' k) ∈ offSp B from (hp'off k).bd_supp)
      (show q k ∈ offSp B from (hP _ (hPP' (hqP' k))).mono hBC))) hdiff
  have hcyc : ∀ k, bd χ (p' k) ∈ P' := fun k ↦ by
    have := hq k; rw [sub_eq_zero] at this; rw [this]; exact hqP' k
  choose s hsP hs using fun k ↦ hj (p' k) (hp'P k) (hp'j k) (hcyc k)
  refine ⟨∑ k, mulB B (w k) (s k),
    mem_sup_right ((mem_map₂_span_iff w P _).mpr ⟨s, hsP, rfl⟩), ?_⟩
  have : a' + ∑ k, mulB B (w k) (p' k) - bd χ (∑ k, mulB B (w k) (s k)) =
      a' + ∑ k, mulB B (w k) (p' k - bd χ (s k)) - ∑ k, mulB B (bd χ (w k)) (s k) := by
    rw [map_sum]
    simp only [bd_mulB χ (hwB _).suppIn ((hP _ (hsP _)).mono hBC), map_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  rw [this]
  exact sub_mem (add_mem ha'A (sum_mem fun k _ ↦ hA2 k _ (hs k)))
    (sum_mem fun k _ ↦ hA1 k _ (hsP k))

theorem bound_blockC (hBC : B ⊆ C) {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, IsDsp B (w k)) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) (hdisj : Disjoint (span F (Set.range w)) W')
    {P P' A : Submodule F (Ch F α)} (hP : ∀ T ∈ P, SuppOff C T) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P, mulB B (bd χ (w k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P', mulB B (w k) T ∈ A)
    (hA3 : ∀ T ∈ A, secCut C B T ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P')
    {c : ℕ} (hc : Bound χ P P' c) :
    Bound χ (A ⊔ map₂ (mulB B) (span F (Set.range w)) P) A (c + 6 * B.card) := by
  intro J hJ
  by_cases hJB : J < B.card
  · exact exactRel_block_low hwB hAg hJB
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + B.card := ⟨J - B.card, by omega⟩
    exact exactRel_blockC hBC hw hwB hW' hdisj hP hPP' hPg hAg hAc hA1 hA2 hA3 (hc j (by omega))

variable {B1 B2 : Finset α}

theorem exactRel_coneC (hB : B1 ⊆ B2) (hBC : B2 ⊆ C) (hcard : B2.card = B1.card + 1)
    {w1 w2 : ι → Ch F α} (hw1 : LinearIndependent F w1) (hw2 : LinearIndependent F w2)
    (hw1B : ∀ k, IsDsp B1 (w1 k)) (hw2B : ∀ k, IsDsp B2 (w2 k))
    {W1' W2' : Submodule F (Ch F α)} (hW1' : ∀ T ∈ W1', SuppIn B1 T)
    (hW2' : ∀ T ∈ W2', SuppIn B2 T)
    (hd1 : Disjoint (span F (Set.range w1)) W1') (hd2 : Disjoint (span F (Set.range w2)) W2')
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : ∀ T ∈ P1, SuppOff C T) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P1, mulB B1 (bd χ (w1 k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P2, mulB B2 (bd χ (w2 k)) T - mulB B1 (w1 k) T ∈ A)
    (hA3 : ∀ T ∈ A, secCut C B2 T ∈ map₂ (mulB B2) W2' ⊤)
    (hA4 : ∀ T ∈ A, secCut C B1 T ∈ map₂ (mulB B1) W1' ⊤)
    {j : ℕ} (hj : ExactRel χ P1 P2 j) :
    ExactRel χ (A ⊔ map₂ (mulB B1) (span F (Set.range w1)) P1 ⊔
      map₂ (mulB B2) (span F (Set.range w2)) P2) A (j + B1.card) := by
  have hne : B1 ≠ B2 := fun h ↦ by rw [h] at hcard; omega
  have hB1C : B1 ⊆ C := hB.trans hBC
  intro z hz hzj hza
  obtain ⟨at1, hat1, t2, ht2, rfl⟩ := mem_sup.mp hz
  obtain ⟨a, ha, t1, ht1, rfl⟩ := mem_sup.mp hat1
  obtain ⟨t, htP, rfl⟩ := (mem_map₂_span_iff w1 P1 t1).mp ht1
  obtain ⟨s, hsP, rfl⟩ := (mem_map₂_span_iff w2 P2 t2).mp ht2
  set a' := hp (j + B1.card) a
  set t' : ι → Ch F α := fun k ↦ hp j (t k)
  set s' : ι → Ch F α := fun k ↦
    if B2.card ≤ j + B1.card then hp (j + B1.card - B2.card) (s k) else 0
  have hz' : a + ∑ k, mulB B1 (w1 k) (t k) + ∑ k, mulB B2 (w2 k) (s k) =
      a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k) := by
    rw [← hzj.hp_eq, map_add, map_add, map_sum, map_sum]
    simp only [hp_mulB ((hw1B _).isHom), hp_mulB' ((hw2B _).isHom) (j + B1.card), a', t', s']
  rw [hz'] at hza ⊢
  have ha'A : a' ∈ A := hAg _ _ ha
  have ht'P : ∀ k, t' k ∈ P1 := fun k ↦ hP1g _ _ (htP k)
  have ht'j : ∀ k, IsHom j (t' k) := fun k ↦ isHom_hp _ _
  have hs'P : ∀ k, s' k ∈ P2 := fun k ↦ by
    simp only [s']; split_ifs
    · exact hP2g _ _ (hsP k)
    · exact zero_mem _
  have ht'off : ∀ k, SuppOff C (t' k) := fun k ↦ hP1 _ (ht'P k)
  have hs'off : ∀ k, SuppOff C (s' k) := fun k ↦ hP1 _ (hP21 (hs'P k))
  set R := bd χ (a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k)) - bd χ a' -
    ∑ k, mulB B1 (bd χ (w1 k)) (t' k) -
    ∑ k, (mulB B2 (bd χ (w2 k)) (s' k) - mulB B1 (w1 k) (s' k)) with hR
  have hRA : R ∈ A := by
    refine sub_mem (sub_mem (sub_mem hza (hAc _ ha'A)) (sum_mem fun k _ ↦ hA1 k _ (ht'P k)))
      (sum_mem fun k _ ↦ hA2 k _ (hs'P k))
  have hR' : R = ∑ k, mulB B1 (w1 k) (bd χ (t' k) + s' k) +
      ∑ k, mulB B2 (w2 k) (bd χ (s' k)) := by
    rw [hR, map_add, map_add, map_sum, map_sum]
    simp only [bd_mulB χ (hw1B _).suppIn ((ht'off _).mono hB1C),
      bd_mulB χ (hw2B _).suppIn ((hs'off _).mono hBC), map_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  have hTs : ∀ k, SuppOff C (bd χ (t' k) + s' k) := fun k ↦
    mem_offSp.mp (add_mem (show bd χ (t' k) ∈ offSp C from (ht'off k).bd_supp)
      (show s' k ∈ offSp C from hs'off k))
  have h2 : ∀ k, bd χ (s' k) = 0 := by
    apply extract hw2 (fun k ↦ (hw2B k).suppIn) hW2' hd2
      (fun k ↦ ((hs'off k).mono hBC).bd_supp)
    have := hA3 R hRA
    rw [hR', map_add, map_sum, map_sum] at this
    simpa only [secCut_mulB_ne hB1C hne (hw1B _) (hTs _),
      secCut_mulB_self hBC (hw2B _) (hs'off _).bd_supp, Finset.sum_const_zero,
      zero_add] using this
  have h1 : ∀ k, bd χ (t' k) + s' k = 0 := by
    apply extract hw1 (fun k ↦ (hw1B k).suppIn) hW1' hd1 (fun k ↦ (hTs k).mono hB1C)
    have := hA4 R hRA
    rw [hR'] at this
    simpa only [h2, map_zero, Finset.sum_const_zero, add_zero, map_sum,
      secCut_mulB_self hB1C (hw1B _) (hTs _)] using this
  have hs't : ∀ k, s' k = bd χ (t' k) := fun k ↦ by
    funext m
    have := congrFun (h1 k) m
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this
    exact this.symm
  choose y hyP hy using fun k ↦ hj (t' k) (ht'P k) (ht'j k) (hs't k ▸ hs'P k)
  refine ⟨∑ k, mulB B1 (w1 k) (y k) + ∑ k, mulB B2 (w2 k) (t' k - bd χ (y k)),
    add_mem (mem_sup_left (mem_sup_right ((mem_map₂_span_iff w1 P1 _).mpr ⟨y, hyP, rfl⟩)))
      (mem_sup_right ((mem_map₂_span_iff w2 P2 _).mpr ⟨_, hy, rfl⟩)), ?_⟩
  have hyoff : ∀ k, SuppOff C (y k) := fun k ↦ hP1 _ (hyP k)
  have hdoff : ∀ k, SuppOff C (t' k - bd χ (y k)) := fun k ↦ hP1 _ (hP21 (hy k))
  have e : a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k) -
      bd χ (∑ k, mulB B1 (w1 k) (y k) + ∑ k, mulB B2 (w2 k) (t' k - bd χ (y k))) =
      a' - ∑ k, mulB B1 (bd χ (w1 k)) (y k) -
      ∑ k, (mulB B2 (bd χ (w2 k)) (t' k - bd χ (y k)) - mulB B1 (w1 k) (t' k - bd χ (y k))) := by
    have e1 : ∀ k, bd χ (mulB B1 (w1 k) (y k)) =
        mulB B1 (bd χ (w1 k)) (y k) + mulB B1 (w1 k) (bd χ (y k)) :=
      fun k ↦ bd_mulB χ (hw1B k).suppIn ((hyoff k).mono hB1C)
    have e2 : ∀ k, bd χ (mulB B2 (w2 k) (t' k - bd χ (y k))) =
        mulB B2 (bd χ (w2 k)) (t' k - bd χ (y k)) + mulB B2 (w2 k) (s' k) := fun k ↦ by
      rw [bd_mulB χ (hw2B k).suppIn ((hdoff k).mono hBC), map_sub (bd χ), bd_bd, sub_zero, hs't]
    rw [map_add, map_sum, map_sum]
    simp only [e1, e2]
    simp only [Finset.sum_add_distrib, map_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact sub_mem (sub_mem ha'A (sum_mem fun k _ ↦ hA1 k _ (hyP k)))
    (sum_mem fun k _ ↦ hA2 k _ (hy k))

theorem bound_coneC (hB : B1 ⊆ B2) (hBC : B2 ⊆ C) (hcard : B2.card = B1.card + 1)
    {w1 w2 : ι → Ch F α} (hw1 : LinearIndependent F w1) (hw2 : LinearIndependent F w2)
    (hw1B : ∀ k, IsDsp B1 (w1 k)) (hw2B : ∀ k, IsDsp B2 (w2 k))
    {W1' W2' : Submodule F (Ch F α)} (hW1' : ∀ T ∈ W1', SuppIn B1 T)
    (hW2' : ∀ T ∈ W2', SuppIn B2 T)
    (hd1 : Disjoint (span F (Set.range w1)) W1') (hd2 : Disjoint (span F (Set.range w2)) W2')
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : ∀ T ∈ P1, SuppOff C T) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P1, mulB B1 (bd χ (w1 k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P2, mulB B2 (bd χ (w2 k)) T - mulB B1 (w1 k) T ∈ A)
    (hA3 : ∀ T ∈ A, secCut C B2 T ∈ map₂ (mulB B2) W2' ⊤)
    (hA4 : ∀ T ∈ A, secCut C B1 T ∈ map₂ (mulB B1) W1' ⊤)
    {c : ℕ} (hc : Bound χ P1 P2 c) :
    Bound χ (A ⊔ map₂ (mulB B1) (span F (Set.range w1)) P1 ⊔
      map₂ (mulB B2) (span F (Set.range w2)) P2) A (c + 6 * B1.card) := by
  intro J hJ
  by_cases hJB : J < B1.card
  · exact exactRel_cone_low hcard hw1B hw2B hAg hJB
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + B1.card := ⟨J - B1.card, by omega⟩
    exact exactRel_coneC hB hBC hcard hw1 hw2 hw1B hw2B hW1' hW2' hd1 hd2 hP1 hP21 hP1g hP2g
      hAg hAc hA1 hA2 hA3 hA4 (hc j (by omega))

/-- Subspace form of `bound_blockC`. -/
theorem bound_blockSpC (hBC : B ⊆ C) {W W' : Submodule F (Ch F α)} (hW : W ≤ dsp B)
    (hW' : W' ≤ inSp B) (hdisj : Disjoint W W')
    {P P' A : Submodule F (Ch F α)} (hP : P ≤ offSp C) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ w ∈ W, ∀ T ∈ P, mulB B (bd χ w) T ∈ A)
    (hA2 : ∀ w ∈ W, ∀ T ∈ P', mulB B w T ∈ A)
    (hA3 : A ≤ (map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) W P').comap (secCut C B))
    {c : ℕ} (hc : Bound χ P P' c) :
    Bound χ (A ⊔ map₂ (mulB B) W P) A (c + 6 * B.card) := by
  classical
  let b := Basis.ofVectorSpace F W
  have : Fintype (Basis.ofVectorSpaceIndex F W) := FiniteDimensional.fintypeBasisIndex b
  have hspan := span_range_subtype_basis b
  have hli : LinearIndependent F fun k ↦ (b k : Ch F α) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hmem : ∀ k, (b k : Ch F α) ∈ W := fun k ↦ (b k).2
  have := bound_blockC (χ := χ) hBC hli (fun k ↦ hW (hmem k)) (W' := W')
    (fun T hT ↦ hW' hT) (by rw [hspan]; exact hdisj) (fun T hT ↦ hP hT) hPP' hPg hAg hAc
    (fun k T hT ↦ hA1 _ (hmem k) T hT) (fun k T hT ↦ hA2 _ (hmem k) T hT)
    (fun T hT ↦ by rw [hspan]; exact hA3 hT) hc
  rwa [hspan] at this

/-- Subspace form of `bound_coneC`. -/
theorem bound_coneSpC (hB : B1 ⊆ B2) (hBC : B2 ⊆ C) (hcard : B2.card = B1.card + 1)
    {W1 W2 W1' W2' : Submodule F (Ch F α)} (hW1 : W1 ≤ dsp B1) (hW2 : W2 ≤ dsp B2)
    (hW1' : W1' ≤ inSp B1) (hW2' : W2' ≤ inSp B2)
    (hd1 : Disjoint W1 W1') (hd2 : Disjoint W2 W2')
    (f : Ch F α →ₗ[F] Ch F α) (hfinj : Disjoint W2 (LinearMap.ker f)) (hfW : W2.map f = W1)
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : P1 ≤ offSp C) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ w ∈ W1, ∀ T ∈ P1, mulB B1 (bd χ w) T ∈ A)
    (hA2 : ∀ w ∈ W2, ∀ T ∈ P2, mulB B2 (bd χ w) T - mulB B1 (f w) T ∈ A)
    (hA3 : A ≤ (map₂ (mulB B2) W2' ⊤).comap (secCut C B2))
    (hA4 : A ≤ (map₂ (mulB B1) W1' ⊤).comap (secCut C B1))
    {c : ℕ} (hc : Bound χ P1 P2 c) :
    Bound χ (A ⊔ map₂ (mulB B1) W1 P1 ⊔ map₂ (mulB B2) W2 P2) A (c + 6 * B1.card) := by
  classical
  let b := Basis.ofVectorSpace F W2
  have : Fintype (Basis.ofVectorSpaceIndex F W2) := FiniteDimensional.fintypeBasisIndex b
  have hspan2 := span_range_subtype_basis b
  have hli2 : LinearIndependent F fun k ↦ (b k : Ch F α) :=
    b.linearIndependent.map' W2.subtype (Submodule.ker_subtype W2)
  have hmem2 : ∀ k, (b k : Ch F α) ∈ W2 := fun k ↦ (b k).2
  have hspan1 : span F (Set.range (f ∘ fun k ↦ (b k : Ch F α))) = W1 := by
    rw [Set.range_comp, Submodule.span_image, hspan2, hfW]
  have hli1 : LinearIndependent F (f ∘ fun k ↦ (b k : Ch F α)) :=
    hli2.map (by rw [hspan2]; exact hfinj)
  have hmem1 : ∀ k, f (b k : Ch F α) ∈ W1 := fun k ↦ hfW ▸ mem_map_of_mem (hmem2 k)
  have := bound_coneC (χ := χ) hB hBC hcard hli1 hli2 (fun k ↦ hW1 (hmem1 k))
    (fun k ↦ hW2 (hmem2 k)) (W1' := W1') (W2' := W2') (fun T hT ↦ hW1' hT)
    (fun T hT ↦ hW2' hT) (by rw [hspan1]; exact hd1) (by rw [hspan2]; exact hd2)
    (fun T hT ↦ hP1 hT) hP21 hP1g hP2g hAg hAc
    (fun k T hT ↦ hA1 _ (hmem1 k) T hT) (fun k T hT ↦ hA2 _ (hmem2 k) T hT)
    (fun T hT ↦ hA3 hT) (fun T hT ↦ hA4 hT) hc
  rwa [hspan1, hspan2] at this

end Block

end CompatibleDecompositions
end GraphPuzzles
