module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# A usable step: the selected edges of the path

The bookkeeping for Proposition 10.1 of *Graph Puzzles IV.9*: membership in the two paths, the
labels of the pairs, and the numbers of labels and pairs.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Local

open PM

/-! ### Membership -/

lemma mem_full {a N : ℕ} {z : PM} : z ∈ full a N ↔
    (∃ j, j ≤ a ∧ z = U j) ∨ (∃ j, 1 ≤ j ∧ j ≤ a ∧ z = P j) ∨
      (∃ i, 1 ≤ i ∧ i ≤ N ∧ z = V i) ∨ ∃ i, 1 ≤ i ∧ i ≤ N ∧ z = W i := by
  simp only [full, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff, or_assoc, and_assoc, eq_comm]

@[simp] lemma U_mem {a N j : ℕ} : U j ∈ full a N ↔ j ≤ a := by simp [mem_full]
@[simp] lemma P_mem {a N j : ℕ} : P j ∈ full a N ↔ 1 ≤ j ∧ j ≤ a := by simp [mem_full]
@[simp] lemma V_mem {a N j : ℕ} : V j ∈ full a N ↔ 1 ≤ j ∧ j ≤ N := by simp [mem_full]
@[simp] lemma W_mem {a N j : ℕ} : W j ∈ full a N ↔ 1 ≤ j ∧ j ≤ N := by simp [mem_full]

lemma mem_trim {a N : ℕ} {z : PM} : z ∈ trim a N ↔ z ≠ W N ∧ z ∈ full a N := by
  simp only [trim, Finset.mem_erase]

lemma ok_full {a N : ℕ} {z : PM} (h : z ∈ full a N) : z.Ok := by
  cases z <;> simp_all [PM.Ok]

lemma ok_trim {a N : ℕ} {z : PM} (h : z ∈ trim a N) : z.Ok := ok_full (mem_trim.1 h).2

/-! ### Numbers -/

lemma card_full (a N : ℕ) : (full a N).card = 2 * a + 2 * N + 1 := by
  unfold full
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
  · simp only [Finset.card_range, Nat.card_Icc]
    omega
  all_goals
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_union, Finset.mem_image] at hz hz'
    cases z <;> simp_all

lemma card_trim {a N : ℕ} (hN : 1 ≤ N) : (trim a N).card = 2 * a + 2 * N := by
  rw [trim, Finset.card_erase_of_mem (by simp [hN]), card_full]
  omega

/-- The horizontal pairs. -/
lemma pairCount_H {a N : ℕ} {X : Finset PM} (hX : X = full a N ∨ X = trim a N) :
    pairCount X HPair = a + N := by
  have h : ((X ×ˢ X).filter fun e ↦ HPair e.1 e.2 = true) =
      (Finset.Icc 1 a).image (fun j ↦ (U j, P j)) ∪
        (Finset.Icc 1 N).image (fun i ↦ (rt (i - 1), V i)) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hz⟩, h⟩
      have hy' : y ∈ full a N := by
        rcases hX with rfl | rfl
        exacts [hy, (mem_trim.1 hy).2]
      have hz' : z ∈ full a N := by
        rcases hX with rfl | rfl
        exacts [hz, (mem_trim.1 hz).2]
      cases y <;> cases z <;> simp_all [HPair, rt]
      omega
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · rcases hX with rfl | rfl <;> simp [mem_trim, HPair, hj]
      · by_cases h1 : i = 1
        · subst h1
          rcases hX with rfl | rfl <;> simp [mem_trim, HPair, rt, hi]
        · have h2 : i - 1 ≠ 0 := by omega
          have h3 : 1 ≤ i - 1 := by omega
          have h4 : i - 1 ≤ N := by omega
          have h5 : i - 1 ≠ N := by omega
          have h6 : i = i - 1 + 1 := by omega
          rcases hX with rfl | rfl <;>
            simp only [rt, h2, ↓reduceIte, mem_trim, HPair, W_mem, V_mem, decide_eq_true_eq,
              ne_eq, W.injEq, reduceCtorEq, not_false_eq_true, true_and] <;> omega
  rw [pairCount, h, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using (Prod.mk.inj h).2
  · intro i j h
    simpa using (Prod.mk.inj h).2
  · rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨j, -, rfl⟩ := hz
    obtain ⟨i, -, h⟩ := hz'
    simpa using (Prod.mk.inj h).2

/-- The vertical pairs, for the path with the right vertical pairs `(V_i, W_i)`, `i ≤ N'`. -/
lemma pairCount_V {a N' : ℕ} {X : Finset PM} (hU : ∀ j < a, U j ∈ X)
    (hP : ∀ j, P j ∈ X ↔ 1 ≤ j ∧ j ≤ a) (hW : ∀ i, W i ∈ X ↔ 1 ≤ i ∧ i ≤ N')
    (hV : ∀ i, 1 ≤ i → i ≤ N' → V i ∈ X) : pairCount X VPair = a + N' := by
  have h : ((X ×ˢ X).filter fun e ↦ VPair e.1 e.2 = true) =
      (Finset.range a).image (fun j ↦ (U j, P (j + 1))) ∪
        (Finset.Icc 1 N').image (fun i ↦ (V i, W i)) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hz⟩, h⟩
      cases y <;> cases z <;> simp_all [VPair]
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨⟨hU j hj, (hP _).2 ⟨by omega, by omega⟩⟩, by simp [VPair]⟩
      · exact ⟨⟨hV i hi.1 hi.2, (hW _).2 hi⟩, by simp [VPair, hi.1]⟩
  rw [pairCount, h, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using (Prod.mk.inj h).2
  · intro i j h
    simpa using (Prod.mk.inj h).1
  · rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image] at hz hz'
    obtain ⟨j, -, rfl⟩ := hz
    obtain ⟨i, -, h⟩ := hz'
    simpa using (Prod.mk.inj h).2

/-- The number of selected edges is one less than the number of labels. -/
lemma pairCount_add {a N : ℕ} (hN : 1 ≤ N) {X : Finset PM} (hX : X = full a N ∨ X = trim a N) :
    pairCount X HPair + pairCount X VPair + 1 = X.card := by
  rw [pairCount_H hX]
  rcases hX with rfl | rfl
  · rw [card_full, pairCount_V (a := a) (N' := N) (fun j hj ↦ U_mem.2 hj.le) (fun _ ↦ P_mem)
      (fun _ ↦ W_mem) (fun _ h1 h2 ↦ V_mem.2 ⟨h1, h2⟩)]
    omega
  · rw [card_trim hN, pairCount_V (a := a) (N' := N - 1)]
    · omega
    · intro j hj
      simp [mem_trim, hj.le]
    · simp [mem_trim]
    · intro i
      simp only [mem_trim, W_mem, ne_eq, W.injEq]
      omega
    · intro i h1 h2
      simp only [mem_trim, V_mem, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      omega

/-! ### Pairs -/

lemma HPair_chain (x y z : PM) : ¬ (HPair x y = true ∧ HPair y z = true) := by
  cases x <;> cases y <;> cases z <;> simp [HPair]

lemma VPair_chain (x y z : PM) : ¬ (VPair x y = true ∧ VPair y z = true) := by
  cases x <;> cases y <;> cases z <;> simp [VPair]

variable {n : ℕ} (D : StepData n) (x : Fin n)

lemma lb_H {y z : PM} (h : HPair y z = true) : D.lb x z = D.α (D.lb x y) := by
  cases y <;> cases z <;> simp only [HPair, decide_eq_true_eq, Bool.false_eq_true] at h
  · obtain ⟨h1, rfl⟩ := h
    rename_i j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [StepData.lb, StepData.lU, pow_succ']
  · obtain ⟨rfl, rfl⟩ := h
    simp [StepData.lb, StepData.lU, StepData.lW]
  · obtain ⟨h1, rfl⟩ := h
    simp [StepData.lb]

lemma lb_V {y z : PM} (h : VPair y z = true) : D.lb x z = D.β (D.lb x y) := by
  cases y <;> cases z <;> simp only [VPair, decide_eq_true_eq, Bool.false_eq_true] at h
  · subst h
    simp [StepData.lb]
  · obtain ⟨h1, rfl⟩ := h
    rename_i j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [StepData.lb, StepData.lW, pow_succ']

/-! ### Monotonicity of the staircases -/

lemma Z_mono {i j : ℕ} (h : i ≤ j) : D.Z x i ≤ D.Z x j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma X_mono {i j : ℕ} (h : i ≤ j) : D.X x i ≤ D.X x j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma Y_mono {i j : ℕ} (h : i ≤ j) : D.Y x i ≤ D.Y x j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

end Local
end FrankPermutation
end GraphPuzzles
