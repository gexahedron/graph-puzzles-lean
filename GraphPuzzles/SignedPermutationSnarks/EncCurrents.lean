module

public import GraphPuzzles.SignedPermutationSnarks.EncPM

@[expose] public section

/-!
# Lemma 4.1: the two rows fit together
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Enc

variable {ι : Type} [DecidableEq ι]

theorem rkA_lt (T : Strip ι) {i : ι} (hi : i ∈ T.α) : T.rkA i < T.len :=
  List.idxOf_lt_length_iff.mpr hi

theorem rkB_lt (T : Strip ι) {i : ι} (hi : i ∈ T.α) : T.rkB i < T.len := by
  unfold Strip.len
  rw [T.perm.length_eq]
  exact List.idxOf_lt_length_iff.mpr (T.perm.mem_iff.mp hi)

theorem mem_u (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool) (j : ℕ) :
    MV.u j ∈ T.mverts t \ T.endSet c c' e e' ↔ j < T.len ∧ ¬ EndSel T.len c c' j := by
  simp [Strip.mverts, Strip.endSet, EndSel]

theorem mem_v (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool) (j : ℕ) :
    MV.v j ∈ T.mverts t \ T.endSet c c' e e' ↔ j < T.len ∧ ¬ EndSel T.len e e' j := by
  simp [Strip.mverts, Strip.endSet, EndSel]

theorem mem_w (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool) (i : ι) :
    MV.w i ∈ T.mverts t \ T.endSet c c' e e' ↔ i ∈ T.α ∧ t i = true := by
  simp [Strip.mverts, Strip.endSet]

/-- The bits along the two rows given by a perfect matching: no two consecutive ones, and at
every label the numbers `p` of the two row vertices add up to `t i` modulo `2`. -/
theorem bits (T : Strip ι) (t : ι → Bool) (c c' e e' : Bool) (hm : 2 ≤ T.len)
    (hPM : T.HasPM t (T.endSet c c' e e')) :
    ∃ s r : ℕ → Bool, s 0 = c ∧ s T.len = c' ∧ r 0 = e ∧ r T.len = e' ∧ ∀ i ∈ T.α,
      ¬ (s (T.rkA i) = true ∧ s (T.rkA i + 1) = true) ∧
      ¬ (r (T.rkB i) = true ∧ r (T.rkB i + 1) = true) ∧
      ((s (T.rkA i) = true ∨ s (T.rkA i + 1) = true) ↔
        ((r (T.rkB i) = true ∨ r (T.rkB i + 1) = true) ↔ t i = false)) := by
  obtain ⟨f, hf⟩ := hPM
  obtain ⟨s, s0, sm, hs⟩ := row_bits T.len hm c c' (fun j j' ↦ f (.u j) = .u j')
    (fun j a b h1 h2 ↦ by simpa using h1.symm.trans h2)
    (fun j hj hQ j' h ↦ by
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_u T t c c' e e' j).mpr ⟨hj, hQ⟩)
      rw [h] at h1 h2 h3
      obtain ⟨h4, h5⟩ := (mem_u T t c c' e e' j').mp h1
      refine ⟨?_, h4, h5, h3⟩
      rcases madj_u T t h2 with ⟨j'', h6, h7⟩ | ⟨i, -, -, ⟨-, h6⟩ | ⟨-, h6⟩⟩
      · obtain rfl : j' = j'' := by simpa using h6
        exact h7
      · simp at h6
      · simp at h6)
  obtain ⟨r, r0, rm, hr⟩ := row_bits T.len hm e e' (fun j j' ↦ f (.v j) = .v j')
    (fun j a b h1 h2 ↦ by simpa using h1.symm.trans h2)
    (fun j hj hQ j' h ↦ by
      obtain ⟨h1, h2, h3⟩ := hf _ ((mem_v T t c c' e e' j).mpr ⟨hj, hQ⟩)
      rw [h] at h1 h2 h3
      obtain ⟨h4, h5⟩ := (mem_v T t c c' e e' j').mp h1
      refine ⟨?_, h4, h5, h3⟩
      rcases madj_v T t h2 with ⟨j'', h6, h7⟩ | ⟨i, -, -, ⟨-, h6⟩ | ⟨-, h6⟩⟩
      · obtain rfl : j' = j'' := by simpa using h6
        exact h7
      · simp at h6
      · simp at h6)
  refine ⟨s, r, s0, sm, r0, rm, fun i hi ↦ ?_⟩
  have hA := hs _ (rkA_lt T hi)
  have hB := hr _ (rkB_lt T hi)
  refine ⟨hA.1, hB.1, ?_⟩
  rw [hA.2, hB.2]
  -- a row vertex that is not matched along its row is matched along its spoke path
  have keyA : ¬ (EndSel T.len c c' (T.rkA i) ∨ ∃ j', f (.u (T.rkA i)) = .u j') →
      ¬ EndSel T.len c c' (T.rkA i) ∧ f (f (.u (T.rkA i))) = .u (T.rkA i) ∧
      f (.u (T.rkA i)) ∈ T.mverts t \ T.endSet c c' e e' ∧
      ((t i = false ∧ f (.u (T.rkA i)) = .v (T.rkB i)) ∨
        (t i = true ∧ f (.u (T.rkA i)) = .w i)) := by
    intro h
    have hQ : ¬ EndSel T.len c c' (T.rkA i) := fun h' ↦ h (.inl h')
    obtain ⟨h1, h2, h3⟩ := hf _ ((mem_u T t c c' e e' _).mpr ⟨rkA_lt T hi, hQ⟩)
    refine ⟨hQ, h3, h1, ?_⟩
    rcases madj_u T t h2 with ⟨j', h4, -⟩ | ⟨i', hi', h4, h5⟩
    · exact absurd (.inr ⟨j', h4⟩) h
    · obtain rfl := rkA_inj T hi' h4
      exact h5
  have keyB : ¬ (EndSel T.len e e' (T.rkB i) ∨ ∃ j', f (.v (T.rkB i)) = .v j') →
      ¬ EndSel T.len e e' (T.rkB i) ∧ f (f (.v (T.rkB i))) = .v (T.rkB i) ∧
      f (.v (T.rkB i)) ∈ T.mverts t \ T.endSet c c' e e' ∧
      ((t i = false ∧ f (.v (T.rkB i)) = .u (T.rkA i)) ∨
        (t i = true ∧ f (.v (T.rkB i)) = .w i)) := by
    intro h
    have hQ : ¬ EndSel T.len e e' (T.rkB i) := fun h' ↦ h (.inl h')
    obtain ⟨h1, h2, h3⟩ := hf _ ((mem_v T t c c' e e' _).mpr ⟨rkB_lt T hi, hQ⟩)
    refine ⟨hQ, h3, h1, ?_⟩
    rcases madj_v T t h2 with ⟨j', h4, -⟩ | ⟨i', hi', h4, h5⟩
    · exact absurd (.inr ⟨j', h4⟩) h
    · obtain rfl := rkB_inj T hi' h4
      exact h5
  by_cases pA : EndSel T.len c c' (T.rkA i) ∨ ∃ j', f (.u (T.rkA i)) = .u j' <;>
    by_cases pB : EndSel T.len e e' (T.rkB i) ∨ ∃ j', f (.v (T.rkB i)) = .v j'
  · -- both matched along the rows: `t i = false`
    simp only [pA, pB, true_iff]
    by_contra ht
    have ht : t i = true := by simpa using ht
    have hw := (mem_w T t c c' e e' i).mpr ⟨hi, ht⟩
    obtain ⟨h1, h2, h3⟩ := hf _ hw
    rcases madj_w T t h2 with h | h
    · rw [h] at h1 h3
      rcases pA with pA | ⟨j', pA⟩
      · exact ((mem_u T t c c' e e' _).mp h1).2 pA
      · simp [pA] at h3
    · rw [h] at h1 h3
      rcases pB with pB | ⟨j', pB⟩
      · exact ((mem_v T t c c' e e' _).mp h1).2 pB
      · simp [pB] at h3
  · simp only [pA, pB, true_iff, false_iff]
    intro ht
    obtain ⟨-, h1, h2, ⟨-, h3⟩ | ⟨h3, -⟩⟩ := keyB pB
    · rw [h3] at h1 h2
      rcases pA with pA | ⟨j', pA⟩
      · exact ((mem_u T t c c' e e' _).mp h2).2 pA
      · simp [pA] at h1
    · simp [ht] at h3
  · simp only [pA, pB, true_iff, false_iff]
    intro ht
    obtain ⟨-, h1, h2, ⟨-, h3⟩ | ⟨h3, -⟩⟩ := keyA pA
    · rw [h3] at h1 h2
      rcases pB with pB | ⟨j', pB⟩
      · exact ((mem_v T t c c' e e' _).mp h2).2 pB
      · simp [pB] at h1
    · simp [ht] at h3
  · simp only [pA, pB, false_iff, not_not]
    obtain ⟨-, h1, -, ⟨ht, -⟩ | ⟨ht, h2⟩⟩ := keyA pA
    · exact ht
    · obtain ⟨-, h3, -, ⟨ht', -⟩ | ⟨-, h4⟩⟩ := keyB pB
      · simp [ht] at ht'
      · rw [h2] at h1
        rw [h4, h1] at h3
        simp at h3

/-- **Lemma 4.1.** -/
theorem encode : EncodeStatement := by
  intro ι _ T t d lam c c' e e' hm hd hmult hPM
  obtain ⟨s, r, s0, sm, r0, rm, h⟩ := bits T t c c' e e' hm hPM
  have hsd : sg lam * d ≠ 0 := by
    have := sg_ne_zero lam
    revert this hd
    generalize sg lam = a
    revert a d
    decide
  have mul_ne : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  refine ⟨fun j ↦ d * hh j (s j), fun k ↦ sg lam * d * hh k (r k),
    ⟨fun j _ ↦ mul_ne _ _ hd (hh_ne _ _), fun k _ ↦ mul_ne _ _ hsd (hh_ne _ _), ?_, ?_⟩,
    by simp [s0], by simp [sm], by simp [r0], by simp [rm]⟩
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := h i hi
    simp only [← mul_sub]
    rw [hh_incr _ _ _ h1, hh_incr _ _ _ h2]
    have ht := hmult i hi
    generalize T.rkA i = j at *
    generalize T.rkB i = k at *
    generalize s j = a at *
    generalize s (j + 1) = a' at *
    generalize r k = b at *
    generalize r (k + 1) = b' at *
    have par : Odd ((k + b.toNat + b'.toNat) + (j + a.toNat + a'.toNat)) ↔ T.ρ i ≠ lam := by
      have e1 : Odd (a.toNat + a'.toNat + b.toNat + b'.toNat) ↔ t i = true := by
        clear ht
        generalize t i = ti at *
        revert h1 h2 h3
        revert a a' b b' ti
        decide
      rw [ht] at e1
      by_cases hr : T.ρ i = lam
      · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, iff_false,
          Nat.odd_iff] at e1 ⊢
        omega
      · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte, iff_true, Nat.odd_iff] at e1 ⊢
        omega
    by_cases hr : T.ρ i = lam
    · rw [hr, pow_even (Nat.not_odd_iff_even.mp fun h ↦ par.mp h hr)]
      ring
    · rw [pow_odd (par.mpr hr), sg_ne hr]
      ring
  · intro i hi
    obtain ⟨h1, -, -⟩ := h i hi
    rw [← sub_ne_zero, ← mul_sub, hh_incr _ _ _ h1]
    refine mul_ne _ _ hd ?_
    rcases neg_one_pow_eq_or (ZMod 5) (T.rkA i + (s (T.rkA i)).toNat + (s (T.rkA i + 1)).toNat)
      with h | h <;> rw [h] <;> decide

end Enc
end SignedPermutationSnarks
end GraphPuzzles
