module

public import GraphPuzzles.PfaffianPermutation.BasicAgree
public import GraphPuzzles.PfaffianPermutation.BasicMatch

@[expose] public section

/-!
# Lemma 2.2, and the correspondence between supports and perfect matchings
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Basic

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation BergeFulkersonPermutation.Cover

/-- **Lemma 2.2(i).** -/
theorem agreementStatement : AgreementStatement := by
  intro n π hn S hS
  have h : (agreeCount π S + inv π S + S.card.choose 2 +
      (if S.card % 2 = 0 then ∑ x ∈ S, b π x else 0)) % 2 = 0 := count_parity π hn S
  split_ifs at h <;> omega

/-- **Lemma 2.2(ii).** -/
theorem agreementSignStatement : AgreementSignStatement := by
  intro n π hn S hS
  have h := agreementStatement n π hn S hS.1
  obtain ⟨m, hm⟩ : ∃ m, S.card = 2 * m + 1 := ⟨S.card / 2, by have := hS.1; omega⟩
  have hc : S.card.choose 2 = 2 * (m * m) + m := by
    rw [hm, Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.div_eq_of_eq_mul_left (by decide)
    ring
  omega

/-- **Lemma 2.2(iii)**, the triple rule. -/
theorem tripleStatement : TripleStatement := by
  intro n π hn x y z hxy hyz hxz
  have i := π.injective
  rw [off_lt_iff hxy hyz hxz, off_lt_iff (i.ne hxy) (i.ne hyz) (i.ne hxz)]
  have h := count_desc π hn hxy hyz hxz
  have h1 := desc_range hxy hyz hxz
  have h2 := desc_range (i.ne hxy) (i.ne hyz) (i.ne hxz)
  omega

/-- **Lemma 2.2(iv).** -/
theorem noDirectedTriangleStatement : NoDirectedTriangleStatement := by
  rintro n π hn hs ⟨x, y, z, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  have hxy := ne_of_off_odd a1
  have hyz := ne_of_off_odd a2
  have hzx := ne_of_off_odd a3
  have hS : IsSupport π {x, y, z} := by
    refine ⟨?_, altRow_cyclic hn a1 a2 a3, ?_⟩
    · rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hzx.symm, hyz, rfl⟩]
    · simp only [Finset.image_insert, Finset.image_singleton]
      exact altRow_cyclic hn b1 b2 b3
  have h := (agreementSignStatement n π hn _ hS).1 (hs _ hS)
  have g1 : Agree π x y := ⟨hxy, a1.trans b1.symm⟩
  have g2 : Agree π y z := ⟨hyz, a2.trans b2.symm⟩
  have g3 : Agree π z x := ⟨hzx, a3.trans b3.symm⟩
  rw [count_triple π hn hxy hyz hzx.symm] at h
  simp only [g1, g2, g3, ↓reduceIte] at h
  omega

/-- The supports are the sets of spokes of the perfect matchings. -/
theorem supportMatchingStatement : SupportMatchingStatement := by
  classical
  intro n π hn _ S
  have im : ∀ q, q ∈ S.image π ↔ π.symm q ∈ S := by
    intro q
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [Equiv.symm_apply_apply]
    · intro h
      exact ⟨_, h, Equiv.apply_symm_apply _ _⟩
  constructor
  · rintro ⟨hc, hA, hB⟩
    obtain ⟨r, r1, r2⟩ := exists_rim hn S hc hA
    obtain ⟨s, s1, s2⟩ := exists_rim hn (S.image π)
      (by rwa [Finset.card_image_of_injective _ π.injective]) hB
    let M : Finset (PEdge n) := Finset.univ.filter fun e ↦
      match e with
      | .inl (false, q) => r q = 1
      | .inl (true, q) => s q = 1
      | .inr i => i ∈ S
    have m1 : ∀ q, ind M (.inl (false, q)) = r q := by
      intro q
      have := r1 q
      have h : (Sum.inl (false, q) : PEdge n) ∈ M ↔ r q = 1 := by simp [M]
      simp only [ind, h]
      split_ifs <;> omega
    have m2 : ∀ q, ind M (.inl (true, q)) = s q := by
      intro q
      have := s1 q
      have h : (Sum.inl (true, q) : PEdge n) ∈ M ↔ s q = 1 := by simp [M]
      simp only [ind, h]
      split_ifs <;> omega
    have m3 : ∀ i, ind M (.inr i) = if i ∈ S then 1 else 0 := by
      intro i
      have h : (Sum.inr i : PEdge n) ∈ M ↔ i ∈ S := by simp [M]
      simp only [ind, h]
    refine ⟨M, ?_, ?_⟩
    · rintro ⟨b, q⟩
      rw [degreeIn_perm]
      cases b
      · rw [m1, m1, m3]
        exact r2 q
      · rw [m2, m2, m3]
        have h := s2 q
        simp only [im] at h
        exact h
    · ext i
      simp [mem_spokes, M]
  · rintro ⟨M, hM, rfl⟩
    refine ⟨spokes_odd hM hn, ?_, ?_⟩
    · apply altRow_of_rim _ fun q ↦ ind M (.inl (false, q))
      intro q
      have h := hM (false, q)
      rw [degreeIn_perm] at h
      simp only [mem_spokes]
      exact h
    · apply altRow_of_rim _ fun q ↦ ind M (.inl (true, q))
      intro q
      have h := hM (true, q)
      rw [degreeIn_perm] at h
      simp only [im, mem_spokes]
      exact h

end Basic
end PfaffianPermutation
end GraphPuzzles
