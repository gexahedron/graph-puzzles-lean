module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Section 7: the rows of an exceptional strip and the odd quadruples

`s7PentRowsStatement`: in an exceptional strip consecutive labels of the second row differ by
`2` throughout or by `-2` throughout, and the ratios alternate along the second row.
`s7OddQuadStatement`: one of the quadruples `(1,1;1,1)`, `(4,1;1,2)`, `(4,1;3,4)` extends.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Row

variable {ι : Type} [DecidableEq ι]

/-! ## The rows of an exceptional strip -/

/-- Two elements of `Fin 5` that are different and not cyclically adjacent differ by `±2`. -/
theorem diff_two : ∀ a b : Fin 5, a ≠ b → ¬ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) →
    b = a + 2 ∨ b = a - 2 := by decide

/-- A closed walk with steps `±2` through all five elements has a constant step. -/
theorem steps (e a b c d : Fin 5) (h0 : a = e + 2 ∨ a = e - 2) (h1 : b = a + 2 ∨ b = a - 2)
    (n1 : b ≠ e) (h2 : c = b + 2 ∨ c = b - 2) (n2 : c ≠ a) (h3 : d = c + 2 ∨ d = c - 2)
    (n3 : d ≠ b) :
    (a = e + 2 ∧ b = e + 4 ∧ c = e + 1 ∧ d = e + 3) ∨
      (a = e - 2 ∧ b = e - 4 ∧ c = e - 1 ∧ d = e - 3) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> revert e <;> decide

theorem isBreakAt_of_breaks {T : Strip ι} (h : T.breaks = T.len) {k : ℕ} (hk : k < T.len) :
    T.IsBreakAt k := by
  classical
  unfold Strip.breaks at h
  have hs := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset (fun k ↦ T.IsBreakAt k) (Finset.range T.len))
    (by rw [Finset.card_range]; exact h.ge)
  have : k ∈ Finset.range T.len := Finset.mem_range.mpr hk
  rw [← hs] at this
  exact (Finset.mem_filter.mp this).2

/-- The rows and the ratios of an exceptional strip. -/
theorem s7PentRowsStatement : S7PentRowsStatement := by
  intro ι _ T ⟨hlen, hbr, hadj⟩
  have hα : T.α.length = 5 := hlen
  have hβ : T.β.length = 5 := by rw [Strip.length_β]; exact hlen
  let c : Fin 5 → ι := fun i ↦ T.α[i.val]'(by omega)
  let b : Fin 5 → ι := fun i ↦ T.β[i.val]'(by omega)
  have hbmem : ∀ k, b k ∈ T.α := fun k ↦ T.mem_β_iff.mp (List.getElem_mem _)
  have hrB : ∀ k, T.rkB (b k) = k.val := fun k ↦ T.rkB_getElem k.val (by omega)
  have hrA : ∀ k, T.rkA (b k) < 5 := fun k ↦ hlen ▸ Strip.rkA_lt (hbmem k)
  let p : Fin 5 → Fin 5 := fun k ↦ ⟨T.rkA (b k), hrA k⟩
  have hcp : ∀ k, c (p k) = b k := fun k ↦ T.getElem_rkA (by have := hrA k; omega)
  have hcinj : Function.Injective c := by
    intro i j h
    have h1 : T.rkA (c i) = i.val := T.rkA_getElem i.val (by omega)
    have h2 : T.rkA (c j) = j.val := T.rkA_getElem j.val (by omega)
    rw [h, h2] at h1
    exact Fin.ext h1.symm
  have hbinj : ∀ i j, b i = b j → i = j := by
    intro i j h
    have := hrB i
    rw [h, hrB j] at this
    exact Fin.ext this.symm
  have hpinj : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j hij h
    exact hij (hbinj i j (by rw [← hcp i, ← hcp j, h]))
  have hstep : ∀ k : Fin 5, p (k + 1) = p k + 2 ∨ p (k + 1) = p k - 2 := by
    intro k
    have hk : k ≠ k + 1 := by revert k; decide
    have hkv : (k.val + 1) % 5 = (k + 1).val := by revert k; decide
    refine diff_two _ _ (hpinj _ _ hk) fun h ↦ hadj (b k) (b (k + 1)) ⟨?_, ?_⟩
    · rw [Strip.aAdj_iff, hlen]
      exact ⟨hbmem _, hbmem _, fun h ↦ hk (hbinj _ _ h), h⟩
    · rw [Strip.bAdj_iff, hlen, hrB, hrB]
      exact ⟨hbmem _, hbmem _, fun h ↦ hk (hbinj _ _ h), Or.inl hkv⟩
  have hbreak : ∀ k : Fin 5, if k.val + 1 = 5 then T.ρ (b k) = T.ρ (b (k + 1))
      else T.ρ (b k) ≠ T.ρ (b (k + 1)) := by
    intro k
    have hkv : (k.val + 1) % 5 = (k + 1).val := by revert k; decide
    obtain ⟨i, i', h1, h2, h3⟩ :=
      isBreakAt_of_breaks (T := T) (by rw [hbr, hlen]) (k := k.val) (by omega)
    rw [hlen] at h2 h3
    rw [hkv] at h2
    have e1 : b k = i := (List.getElem?_eq_some_iff.mp h1).2
    have e2 : b (k + 1) = i' := (List.getElem?_eq_some_iff.mp h2).2
    rw [e1, e2]
    exact h3
  have r0 : T.ρ (b 0) ≠ T.ρ (b 1) := by simpa using hbreak 0
  have r1 : T.ρ (b 1) ≠ T.ρ (b 2) := by simpa using hbreak 1
  have r2 : T.ρ (b 2) ≠ T.ρ (b 3) := by simpa using hbreak 2
  have r4 : T.ρ (b 4) = T.ρ (b 0) := by simpa using hbreak 4
  have q1 : T.ρ (b 1) = -T.ρ (b 4) := by rw [r4]; exact (unit_ne_iff _ _).mp r0.symm
  have q2 : T.ρ (b 2) = T.ρ (b 4) := by
    rw [(unit_ne_iff _ _).mp r1.symm, q1, neg_neg]
  have q3 : T.ρ (b 3) = -T.ρ (b 4) := by rw [(unit_ne_iff _ _).mp r2.symm, q2]
  have hαeq : T.α = [c 0, c 1, c 2, c 3, c 4] := by
    refine List.ext_getElem (by simpa using hα) fun n h1 h2 ↦ ?_
    have : n < 5 := by omega
    interval_cases n <;> rfl
  have hβeq : T.β = [b 0, b 1, b 2, b 3, b 4] := by
    refine List.ext_getElem (by simpa using hβ) fun n h1 h2 ↦ ?_
    have : n < 5 := by omega
    interval_cases n <;> rfl
  refine ⟨c, p 4, T.ρ (b 4), hcinj, hαeq, ?_⟩
  rcases steps (p 4) (p 0) (p 1) (p 2) (p 3) (hstep 4) (hstep 0) (hpinj _ _ (by decide))
    (hstep 1) (hpinj _ _ (by decide)) (hstep 2) (hpinj _ _ (by decide)) with
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · left
    rw [← h0, ← h1, ← h2, ← h3]
    simp only [hcp]
    exact ⟨hβeq, trivial, q2, r4.symm, q3, q1⟩
  · right
    rw [← h0, ← h1, ← h2, ← h3]
    simp only [hcp]
    exact ⟨hβeq, trivial, q2, r4.symm, q3, q1⟩

/-! ## The quadruples of the odd case -/

/-- An obstruction for a primitive strip and the set of all four ends has no blocks. -/
theorem blocks_empty {T : Strip ι} (hT : T.IsPrimitive) (hlen : 1 ≤ T.len) {t : ι → Bool}
    {𝒥 : Finset (Finset ι)} {sα sβ : ι → Bool}
    (h : T.IsObstruction t true true true true 𝒥 sα sβ) : 𝒥 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun J hJ ↦ ?_
  obtain ⟨hb, h2⟩ := h.blocks J hJ
  have hJl : J = T.labels := by
    rcases hT J hb with h1 | h1
    · omega
    · exact hb.card_eq_len_iff.mp h1
  obtain ⟨i, hi, hi0⟩ := T.exists_rkA_eq (j := 0) (by omega)
  have h1 := h.O3A.1 i (T.head?_α_iff.mpr ⟨hi, hi0⟩)
  have h3 := ((h.O1 J hJ).2 i (by rw [hJl]; exact T.mem_labels.mpr hi)).1
  rw [h1] at h3
  exact Bool.noConfusion h3

/-- One of the three quadruples of (7.1) extends over a primitive or constant strip of odd
length with an odd number of labels of ratio `1`. -/
theorem s7OddQuadStatement (hEnc : EncodeStatement) (hSum : BlockSumStatement)
    (hFour : FourCStatement) (hAlt : AltStatement) (hPos : PosStatement)
    (hThr : OddThroughStatement) : S7OddQuadStatement := by
  intro ι _ T hodd hlen hT hcl
  -- a strip with all ratios `1`
  have hone : (∀ i ∈ T.α, T.ρ i = 1) → T.Extends 1 1 1 1 := fun h ↦
    hThr ι T hodd hlen h 1 (by decide)
  rcases hT with hT | ⟨τ, hτ⟩
  swap
  · left
    refine hone fun i hi ↦ ?_
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcl.pos
    obtain ⟨hr1, hr2⟩ := T.mem_ratioClass.mp hr
    rw [hτ i hi, ← hτ r hr1, hr2]
  let t : ι → Bool := fun i ↦
    decide (Odd (T.rkA i + T.rkB i + if T.ρ i ≠ -1 then 1 else 0))
  have ht : T.HasMult t (-1) := fun i _ ↦ by simp only [t, decide_eq_true_eq]
  have hsum : Strip.tOdd t T.labels := by
    rw [hSum ι T t (-1) T.labels 0 0 ht (T.isBlockAt_labels (by omega))]
    have : (T.labels.filter fun i ↦ T.ρ i ≠ -1) = T.ratioClass 1 := by
      unfold Strip.ratioClass
      exact Finset.filter_congr fun i _ ↦ unit_ne_neg_one_iff _
    rw [this]
    simpa using hcl
  by_cases h1 : T.HasPM t (T.endSet true true true false)
  · right; left
    have := hEnc ι T t 1 (-1) true true true false (by omega) (by decide) ht h1
    rw [hh_zero_true, hh_odd_true hodd, hh_odd_false hodd, sg_neg_one] at this
    exact this
  by_cases h2 : T.HasPM t (T.endSet true true false true)
  · right; right
    have := hEnc ι T t 1 (-1) true true false true (by omega) (by decide) ht h2
    rw [hh_zero_true, hh_zero_false, hh_odd_true hodd, sg_neg_one] at this
    exact this
  left
  obtain ⟨𝒥, sα, sβ, hob⟩ := hFour ι T t (by omega) hsum (Or.inl ⟨h1, h2⟩)
  obtain rfl := blocks_empty hT (by omega) hob
  refine hone fun i hi ↦ ?_
  have hno : ∀ J ∈ (∅ : Finset (Finset ι)), i ∉ J := by simp
  obtain ⟨hA, hB, -, -⟩ := hAlt ι T t _ _ _ _ _ sα sβ (by omega) hob
  obtain ⟨pA, pB⟩ := (hPos ι T ∅ (by simp) (by simp)).1 i hi hno
  simp only [Finset.filter_empty, Finset.card_empty, add_zero] at pA pB
  have h4 := hob.O4 i hi hno
  rw [hA i hi hno, hB i hi hno] at h4
  have hti := ht i hi
  rw [← unit_ne_neg_one_iff]
  intro hρ
  simp only [hρ, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hti
  simp only [Nat.odd_iff, pA, pB] at h4 hti
  rcases Nat.mod_two_eq_zero_or_one (T.rkA i) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (T.rkB i) with b | b <;>
    cases htt : t i <;> simp [a, b, htt, Nat.add_mod] at h4 hti

end S7Row
end SignedPermutationSnarks
end GraphPuzzles
