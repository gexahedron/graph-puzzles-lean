module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Two positive rims: the replacement step and Lemma 6.3

* `s6ReplaceStatement`: replacing a common interval of odd size in a minimal counterexample.
* `s6BasicStatement`: no common interval has size `2` or `3`, and none of size at least `2` is
  contained in the even class.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Bas

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {I : Finset ι}

/-- The labels of ratio `1` outside a set of labels. -/
theorem card_sdiff_add_inter (T : Strip ι) (I : Finset ι) :
    (T.ratioClass 1 \ I).card + (I ∩ T.ratioClass 1).card = (T.ratioClass 1).card := by
  rw [Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter _ _

/-- The block and the labels of ratio `1` outside it are at most all labels. -/
theorem card_add_le {p q : ℕ} (hI : T.IsBlockAt I p q) :
    I.card + (T.ratioClass 1 \ I).card ≤ T.len := by
  rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, ← T.card_labels]
  exact Finset.card_le_card (Finset.union_subset hI.subset
    (Finset.sdiff_subset.trans (T.ratioClass_subset 1)))

/-- Deleting labels of ratio `-1` keeps the class of ratio `1`. -/
theorem ratioClass_erase (h : I ∩ T.ratioClass 1 = ∅) :
    (T.erase I).ratioClass 1 = T.ratioClass 1 := by
  ext i
  rw [Strip.mem_ratioClass, Strip.mem_ratioClass, Strip.mem_erase_α, Strip.erase_ρ]
  refine ⟨fun hi ↦ ⟨hi.1.1, hi.2⟩, fun hi ↦ ⟨⟨hi.1, fun hiI ↦ ?_⟩, hi.2⟩⟩
  have : i ∈ I ∩ T.ratioClass 1 := Finset.mem_inter.mpr ⟨hiI, (Strip.mem_ratioClass _).mpr hi⟩
  simp [h] at this

/-- The class of ratio `1` after a replacement by a label of ratio `1`. -/
theorem ratioClass_contract_one {r : ι} (hr : r ∈ I) (hrT : r ∈ T.α) :
    (T.contract I r 1).ratioClass 1 = insert r (T.ratioClass 1 \ I) := by
  ext i
  rw [Strip.mem_ratioClass, T.mem_contract_α hrT, Finset.mem_insert, Finset.mem_sdiff,
    Strip.mem_ratioClass]
  by_cases h : i = r
  · subst h
    simp
  · rw [T.contract_ρ_of_ne I h]
    simp only [h, false_or]
    tauto

/-- The class of ratio `1` after a replacement by a label of ratio `-1`. -/
theorem ratioClass_contract_neg_one {r : ι} (hr : r ∈ I) (hrT : r ∈ T.α) :
    (T.contract I r (-1)).ratioClass 1 = T.ratioClass 1 \ I := by
  ext i
  rw [Strip.mem_ratioClass, T.mem_contract_α hrT, Finset.mem_sdiff, Strip.mem_ratioClass]
  by_cases h : i = r
  · subst h
    simp [hr]
  · rw [T.contract_ρ_of_ne I h]
    simp only [h, false_or]
    tauto

/-- **The replacement step.** -/
theorem s6ReplaceStatement (hColour : S6ColourStatement) (hGlue : GlueStatement) :
    S6ReplaceStatement := by
  intro ι _ T I τ hT hI hodd h3 hcard hext
  obtain ⟨⟨hTodd, h5, hO, hO3, hunc, hncl⟩, hmin⟩ := hT
  obtain ⟨r, hr⟩ := hI.nonempty
  have hrT := hI.mem_α hr
  have hsum := card_sdiff_add_inter T I
  have hle := card_add_le hI
  have hout : I.card + 2 ≤ T.len := by
    split_ifs at hcard <;> omega
  obtain ⟨c1, c2, c3⟩ := (hColour ι T I hTodd hunc hI (by omega)).2 hodd hout r hr τ
  have hcl : ((T.contract I r τ).ratioClass 1).card = (T.ratioClass 1).card := by
    rcases unit_cases τ with rfl | rfl
    · rw [ratioClass_contract_one hr hrT, Finset.card_insert_of_notMem (by simp [hr])]
      simp only [↓reduceIte] at hcard
      omega
    · rw [ratioClass_contract_neg_one hr hrT]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne, ↓reduceIte] at hcard
      omega
  have hlen := hI.len_contract hr τ
  have hclosed : (T.contract I r τ).Closed 1 1 := by
    by_contra hn
    exact hmin _ (by omega) ⟨c1, c2, hcl ▸ hO, hcl ▸ hO3, c3, hn⟩
  obtain ⟨x, y, hcs, hx, hy⟩ := hclosed
  have hj := hcs.isJump ((hI.mem_contract hr τ).mpr (Or.inl rfl))
  rw [Strip.contract_ρ_self, hI.rkA_contract_self hr, hI.rkB_contract_self hr] at hj
  obtain ⟨x', y', hcs', h1, h2, h3', h4⟩ :=
    (hGlue ι T I 0 0 hI).1 r τ x y hr hcs (hext _ _ _ _ hj)
  exact hncl ⟨x', y', hcs', by rw [h1, h2, hx], by rw [h3', h4, hy]⟩

/-- Lemma 6.3 (a) for a block at the first places. -/
theorem card_ne (h5 : 5 ≤ T.len) (hadj : T.NoCommonAdj) (hI : T.IsBlockAt I 0 0) :
    I.card ≠ 2 ∧ I.card ≠ 3 := by
  -- consecutive ranks give neighbours
  have key : ∀ i ∈ I, ∀ j ∈ I, I.card ≤ 3 → T.rkA j = T.rkA i + 1 →
      ¬ (T.rkB j = T.rkB i + 1 ∨ T.rkB i = T.rkB j + 1) := by
    intro i hi j hj hc hA hB
    have hij : i ≠ j := by rintro rfl; omega
    have := hI.rkA_lt hi
    have := hI.rkB_lt hi
    have := hI.rkB_lt hj
    refine hadj i j ⟨(Strip.aAdj_iff _).mpr ⟨hI.mem_α hi, hI.mem_α hj, hij, Or.inl ?_⟩,
      (Strip.bAdj_iff _).mpr ⟨hI.mem_α hi, hI.mem_α hj, hij, ?_⟩⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  constructor <;> intro hc
  · obtain ⟨i, hi, hi'⟩ := hI.exists_rkA (j := 0) (by omega)
    obtain ⟨j, hj, hj'⟩ := hI.exists_rkA (j := 1) (by omega)
    have hB := (Strip.rkB_inj (hI.mem_α hi) (hI.mem_α hj)).not.mpr
      (by rintro rfl; omega)
    have := hI.rkB_lt hi
    have := hI.rkB_lt hj
    exact key i hi j hj (by omega) (by omega) (by omega)
  · obtain ⟨i, hi, hi'⟩ := hI.exists_rkA (j := 0) (by omega)
    obtain ⟨j, hj, hj'⟩ := hI.exists_rkA (j := 1) (by omega)
    obtain ⟨k, hk, hk'⟩ := hI.exists_rkA (j := 2) (by omega)
    have h1 := (Strip.rkB_inj (hI.mem_α hi) (hI.mem_α hj)).not.mpr
      (by rintro rfl; omega)
    have h2 := (Strip.rkB_inj (hI.mem_α hi) (hI.mem_α hk)).not.mpr
      (by rintro rfl; omega)
    have h3 := (Strip.rkB_inj (hI.mem_α hj) (hI.mem_α hk)).not.mpr
      (by rintro rfl; omega)
    have := hI.rkB_lt hi
    have := hI.rkB_lt hj
    have := hI.rkB_lt hk
    have k1 := key i hi j hj (by omega) (by omega)
    have k2 := key j hj k hk (by omega) (by omega)
    omega

/-- Lemma 6.3 (b) for a block at the first places. -/
theorem not_subset (hColour : S6ColourStatement) (hGlue : GlueStatement)
    (hEasyA : EasyAStatement) (hEasyB : EasyBStatement) (hT : T.S6MinCex)
    (hI : T.IsBlockAt I 0 0) (h2 : 2 ≤ I.card) : ¬ I ⊆ T.ratioClass (-1) := by
  intro hsub
  have hdis : I ∩ T.ratioClass 1 = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp
      ((T.ratioClass_disjoint 1).symm.mono_left hsub)
  have hconst : (T.restrict I).IsConstant :=
    ⟨-1, fun i hi ↦ ((Strip.mem_ratioClass _).mp (hsub (hI.mem_restrict.mp hi))).2⟩
  have hneg : (T.restrict I).ratioClass (-1) = I := by
    rw [Strip.ratioClass_restrict, Finset.inter_eq_right.mpr hsub]
  have hpos : (T.restrict I).ratioClass 1 = ∅ := by
    rw [Strip.ratioClass_restrict, Finset.inter_comm, hdis]
  have hlenI := hI.len_restrict
  rcases Nat.even_or_odd I.card with hev | hodd
  · obtain ⟨⟨hTodd, h5, hO, hO3, hunc, hncl⟩, hmin⟩ := hT
    have hsum := card_sdiff_add_inter T I
    have hle := card_add_le hI
    rw [hdis, Finset.card_empty] at hsum
    obtain ⟨c1, c2, c3⟩ := (hColour ι T I hTodd hunc hI h2).1 hev (by omega)
    have hlen := hI.len_erase
    have hcl := ratioClass_erase hdis
    have hclosed : (T.erase I).Closed 1 1 := by
      by_contra hn
      exact hmin _ (by omega) ⟨c1, c2, hcl ▸ hO, hcl ▸ hO3, c3, hn⟩
    obtain ⟨x, y, hcs, hx, hy⟩ := hclosed
    have hne : I ≠ T.labels := by
      intro h
      have := hI.card_eq_len_iff.mpr h
      omega
    obtain ⟨x', y', hcs', h1, h2', h3, h4⟩ := (hGlue ι T I 0 0 hI).2 x y hne hcs
      ((hEasyB ι (T.restrict I) (hlenI ▸ hev) (hlenI ▸ h2) (by simp [hpos])
        (Or.inr hconst)).1 _ _ hcs.x_zero_ne hcs.y_zero_ne)
    exact hncl ⟨x', y', hcs', by rw [h1, h2', hx], by rw [h3, h4, hy]⟩
  · have h3 : 3 ≤ I.card := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    exact s6ReplaceStatement hColour hGlue ι T I (-1) hT hI hodd h3
      (by simp only [hdis, hne, ↓reduceIte, Finset.card_empty])
      (hEasyA ι (T.restrict I) (-1) (hlenI ▸ hodd) (Or.inr hconst) (by rwa [hneg]))

/-- **Lemma 6.3.** -/
theorem s6BasicStatement (hRot : S6RotStatement) (hCexSym : S6CexSymStatement)
    (hColour : S6ColourStatement) (hStructB : StructBStatement) (hGlue : GlueStatement)
    (hEasyA : EasyAStatement) (hEasyB : EasyBStatement) : S6BasicStatement := by
  intro ι _ T I hT hCI
  obtain ⟨a, b, hI⟩ := (hRot ι T).2.2.2.2.2.2.2.1 I hCI
  have hU := (hCexSym ι T hT).1 a b
  have h5 := hU.1.five
  refine ⟨card_ne h5 (hStructB ι _ (by omega) hU.1.uncol).2.2 hI, fun h2 hsub ↦ ?_⟩
  refine not_subset hColour hGlue hEasyA hEasyB hU hI h2 fun i hi ↦ ?_
  exact (Strip.mem_ratioClass _).mpr ⟨hI.mem_α hi, ((Strip.mem_ratioClass _).mp (hsub hi)).2⟩

end S6Bas
end SignedPermutationSnarks
end GraphPuzzles
