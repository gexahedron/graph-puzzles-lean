module

public import GraphPuzzles.SignedPermutationSnarks.SplitRuns
public import GraphPuzzles.SignedPermutationSnarks.SplitCurrents

@[expose] public section

/-!
# Lemma 5.5

A strip of odd length whose second row consists of labels of ratio `1` followed by labels of
ratio `-1`. The proof is that of the paper, by the integral test `NetStatement`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Split

variable {ι : Type}

theorem mem_drop_iff {l : List ι} {X : Finset ι} {j : ℕ}
    (h : ∀ (k : ℕ) (i : ι), l[k]? = some i → (i ∈ X ↔ j ≤ k)) (i : ι) :
    i ∈ l.drop j ↔ i ∈ l ∧ i ∈ X := by
  constructor
  · intro hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    rw [List.getElem?_drop] at hk
    exact ⟨List.mem_of_getElem? hk, (h _ i hk).mpr (by omega)⟩
  · rintro ⟨hi, hX⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have := (h k i hk).mp hX
    refine List.mem_iff_getElem?.mpr ⟨k - j, ?_⟩
    rw [List.getElem?_drop, show j + (k - j) = k by omega, hk]

theorem mem_take_iff {l : List ι} {X : Finset ι} {q : ℕ}
    (h : ∀ (k : ℕ) (i : ι), l[k]? = some i → (i ∈ X ↔ k < q)) (i : ι) :
    i ∈ l.take q ↔ i ∈ l ∧ i ∈ X := by
  constructor
  · intro hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    rw [List.getElem?_take] at hk
    split_ifs at hk with hkq
    exact ⟨List.mem_of_getElem? hk, (h _ i hk).mpr hkq⟩
  · rintro ⟨hi, hX⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have := (h k i hk).mp hX
    refine List.mem_iff_getElem?.mpr ⟨k, ?_⟩
    rw [List.getElem?_take]
    simp only [this, ↓reduceIte, hk]

variable [DecidableEq ι]

/-- The segment problem of Lemma 5.5. -/
def problem (L R B₁ B₂ : List ι) (a : ℕ) : SegProblem ι where
  row1 := [⟨1, L, 1 + a⟩, ⟨3 + a, R, 3⟩]
  row2 := [⟨1, B₁, 2⟩, ⟨3, B₂, 2⟩]

theorem problem_valid (L R B₁ B₂ : List ι) (a : ℕ) (hL : L.length % 2 = a) (hR : R.length % 2 = a)
    (h₁ : B₁.length % 2 = 1) (h₂ : B₂.length % 2 = 1) (hnd : (L ++ R).Nodup)
    (hp : (L ++ R).Perm (B₁ ++ B₂)) : (problem L R B₁ B₂ a).Valid (L ++ R).toFinset := by
  refine ⟨?_, ?_, by simpa [problem] using hnd, by simp [problem],
    by simpa [problem] using hp.nodup_iff.mp hnd, ?_, by simp [problem]⟩
  · intro s hs
    simp only [problem, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨by simp, by simp, by simp only; omega, by simp only; omega, by simp only; omega, ?_⟩
      rintro h
      dsimp only at h
      simp only [h, List.length_nil] at hL
      simp only
      omega
    · refine ⟨by simp only; omega, by simp only; omega, by simp, by simp, by simp only; omega, ?_⟩
      rintro h
      dsimp only at h
      simp only [h, List.length_nil] at hR
      simp only
      omega
  · intro s hs
    simp only [problem, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨by simp, by simp, by simp, by simp, by simp only; omega, ?_⟩
      rintro h
      dsimp only at h
      simp [h] at h₁
    · refine ⟨by simp, by simp, by simp, by simp, by simp only; omega, ?_⟩
      rintro h
      dsimp only at h
      simp [h] at h₂
  · simp only [problem, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (List.toFinset_eq_of_perm _ _ hp).symm

/-- The block in the second alternative. -/
theorem block_of_sets (T : Strip ι) (r : ι) (L R B₁ B₂ : List ι) (X : Finset ι) (j q q' : ℕ)
    (hα : T.α = L ++ r :: R) (hβ : T.β = r :: (B₁ ++ B₂)) (hj : j ≤ L.length)
    (hq : q ≤ B₁.length) (hXI : X ⊆ (L ++ R).toFinset) (hXI' : X ⊆ (B₁ ++ B₂).toFinset)
    (hL : ∀ (k : ℕ) (i : ι), L[k]? = some i → (i ∈ X ↔ j ≤ k))
    (hR : ∀ (k : ℕ) (i : ι), R[k]? = some i → (i ∈ X ↔ k < q'))
    (hB₁ : ∀ (k : ℕ) (i : ι), B₁[k]? = some i → (i ∈ X ↔ k < q))
    (hB₂ : ∀ (k : ℕ) (i : ι), B₂[k]? = some i → i ∉ X) :
    T.IsBlockAt (T.β.take (q + 1)).toFinset j 0 := by
  have hnd := T.nodup
  have hnd' := T.perm.nodup_iff.mp T.nodup
  have hsplit : T.α.drop j = (L.drop j ++ r :: R.take q') ++ R.drop q' := by
    rw [hα, List.drop_append_of_le_length hj]
    simp
  have hWnd : (L.drop j ++ r :: R.take q').Nodup :=
    (List.nodup_append.mp (hsplit ▸ hnd.sublist (List.drop_sublist j _))).1
  have hW : (L.drop j ++ r :: R.take q').toFinset = (T.β.take (q + 1)).toFinset := by
    ext i
    rw [hβ, List.take_succ_cons, List.take_append_of_le_length hq]
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_drop_iff hL, mem_take_iff hR,
      mem_take_iff hB₁]
    constructor
    · intro h
      by_cases hir : i = r
      · exact Or.inl hir
      · have hX : i ∈ X := by tauto
        have := hXI' hX
        simp only [List.mem_toFinset, List.mem_append] at this
        rcases this with h1 | h1
        · exact Or.inr ⟨h1, hX⟩
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h1
          exact absurd hX (hB₂ k i hk)
    · rintro (h | ⟨-, hX⟩)
      · exact Or.inr (Or.inl h)
      · have := hXI hX
        simp only [List.mem_toFinset, List.mem_append] at this
        tauto
  have hcard : (T.β.take (q + 1)).toFinset.card = (L.drop j ++ r :: R.take q').length := by
    rw [← hW, List.toFinset_card_of_nodup hWnd]
  have hcard' : (T.β.take (q + 1)).toFinset.card = q + 1 := by
    rw [List.toFinset_card_of_nodup (hnd'.sublist (List.take_sublist _ _)), List.length_take, hβ]
    simp only [List.length_cons, List.length_append]
    omega
  have hlen : T.len = B₁.length + B₂.length + 1 := by
    rw [Strip.len, T.perm.length_eq, hβ]; simp
  have hlen' : (T.α.drop j).length = T.len - j := by simp [Strip.len]
  have hjT : j < T.len := by simp only [Strip.len, hα, List.length_append, List.length_cons]; omega
  refine ⟨Finset.card_pos.mp (by omega), ?_, by omega, ?_, ?_⟩
  · rw [hsplit, List.length_append, ← hcard] at hlen'
    omega
  · rw [Strip.segA, hcard, hsplit, List.take_left, hW]
  · rw [Strip.segB, hcard', List.drop_zero]

/-- **Lemma 5.5.** -/
theorem splitStatement (hN : NetStatement) : SplitStatement := by
  intro ι _ T p hodd hp1 hpm hpe hρ
  have hβlen : T.β.length = T.len := T.perm.length_eq.symm
  obtain ⟨r, B, hβ⟩ : ∃ r B, T.β = r :: B := by
    cases h : T.β with
    | nil => rw [h] at hβlen; simp only [List.length_nil] at hβlen; omega
    | cons r B => exact ⟨r, B, rfl⟩
  obtain ⟨L, R, hα⟩ : ∃ L R, T.α = L ++ r :: R :=
    List.append_of_mem (T.perm.mem_iff.mpr (by rw [hβ]; simp))
  have hBlen : B.length + 1 = T.len := by rw [← hβlen, hβ]; simp
  have hαlen : L.length + R.length + 1 = T.len := by
    simp only [Strip.len, hα, List.length_append, List.length_cons]; omega
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at hpe
  set B₁ := B.take (p - 1) with hB₁
  set B₂ := B.drop (p - 1) with hB₂
  have hB : B = B₁ ++ B₂ := (List.take_append_drop (p - 1) B).symm
  have hl₁ : B₁.length = p - 1 := by rw [hB₁, List.length_take]; omega
  have hl₂ : B₂.length = T.len - p := by rw [hB₂, List.length_drop]; omega
  have hβ' : T.β = r :: (B₁ ++ B₂) := by rw [hβ, ← hB]
  have hr : T.ρ r = 1 := by
    have := hρ 0 r (by rw [hβ]; rfl)
    simpa [show 0 < p by omega] using this
  have h₁ : ∀ i ∈ B₁, T.ρ i = 1 := by
    intro i hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    have := hρ (k + 1) i (by
      rw [hβ', List.getElem?_cons_succ, List.getElem?_append_left hkl, hk])
    simpa only [show k + 1 < p by omega, ↓reduceIte] using this
  have h₂ : ∀ i ∈ B₂, T.ρ i = -1 := by
    intro i hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have := hρ (B₁.length + k + 1) i (by
      rw [hβ', List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, hk])
    simpa only [show ¬ B₁.length + k + 1 < p by omega, ↓reduceIte] using this
  have hperm : (L ++ R).Perm (B₁ ++ B₂) := by
    have := T.perm
    rw [hα, hβ'] at this
    exact (List.perm_middle.symm.trans this).cons_inv
  have hnd : (L ++ R).Nodup := by
    have := T.nodup
    rw [hα] at this
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp this)).2
  obtain ⟨a, ha⟩ : ∃ a, a = L.length % 2 := ⟨_, rfl⟩
  have ha1 : a ≤ 1 := by omega
  have hodd₁ : B₁.length % 2 = 1 := by omega
  have hv := problem_valid L R B₁ B₂ a ha.symm (by omega) hodd₁ (by omega) hnd hperm
  by_cases hsol : ∃ ε, (problem L R B₁ B₂ a).IsSolution ε
  · obtain ⟨ε, h0, h1, h2⟩ := hsol
    exact Or.inl (extends_of_solution T r L R B₁ B₂ a hα hβ' hr h₁ h₂ ε h0
      (h1 _ (by simp [problem])) (h1 _ (by simp [problem])) (h2 _ (by simp [problem]))
      (h2 _ (by simp [problem])))
  · obtain ⟨X, Y, hX, hY, hXY⟩ := hN ι _ _ hv hsol
    have eL := segL L a ha X
    have eR := segR R a ha1 X
    have e1 := segS1 B₁ hodd₁ Y
    have e2 := segS2 B₂ Y
    have hM : (problem L R B₁ B₂ a).M X =
        (Seg.mk 1 L (1 + a)).maxGain X + (Seg.mk (3 + a) R 3).maxGain X := by
      simp [SegProblem.M, problem]
    have hm : (problem L R B₁ B₂ a).m Y =
        (Seg.mk 1 B₁ 2).minGain Y + (Seg.mk 3 B₂ 2).minGain Y := by
      simp [SegProblem.m, problem]
    rw [hM, hm] at hXY
    have hc0 : (0 : ℤ) ≤ ((X \ Y) ∪ (Y \ X)).card := Int.natCast_nonneg _
    have gL : (Seg.mk 1 L (1 + a)).maxGain X = (a : ℤ) - 1 := by
      linarith [eL.1, eR.1, e1.1, e2.1]
    have gR : (Seg.mk (3 + a) R 3).maxGain X = -(a : ℤ) := by linarith [eL.1, eR.1, e1.1, e2.1]
    have g1 : (Seg.mk 1 B₁ 2).minGain Y = 1 := by linarith [eL.1, eR.1, e1.1, e2.1]
    have g2 : (Seg.mk 3 B₂ 2).minGain Y = 0 := by linarith [eL.1, eR.1, e1.1, e2.1]
    have hXYe : X = Y := by
      have hc : (((X \ Y) ∪ (Y \ X)).card : ℤ) = 0 := by linarith
      have : ((X \ Y) ∪ (Y \ X)) = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hc)
      rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
        Finset.sdiff_eq_empty_iff_subset] at this
      exact this.1.antisymm this.2
    subst hXYe
    obtain ⟨j, hj, hjo, hLX⟩ := eL.2 gL
    obtain ⟨q', -, hRX⟩ := eR.2 gR
    obtain ⟨q, hq, hqo, h1X⟩ := e1.2 g1
    have h2X := e2.2 g2
    rw [Nat.odd_iff] at hqo
    refine Or.inr ⟨q + 1, j, Nat.even_iff.mpr (by omega), by omega, by omega, hjo, ?_⟩
    exact block_of_sets T r L R B₁ B₂ X j q q' hα hβ' hj hq hX
      (by rwa [← List.toFinset_eq_of_perm _ _ hperm]) hLX hRX h1X h2X

end Split
end SignedPermutationSnarks
end GraphPuzzles
