module

public import GraphPuzzles.FrankPermutation.SignsLoopLink

@[expose] public section

/-!
# Signed prefix sums

The equations (`bm:eq:prefix1`) and (`bm:eq:prefix2`) for a set `T` of ordinary labels that is
closed under the links.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

open PM

/-- The indicator of a set of labels. -/
def ind (T : Finset PM) (x : PM) : ℤ := if x ∈ T then 1 else 0

/-- `Γ_i` of Section 11.5. -/
def Gam (T : Finset PM) (N i : ℕ) : ℤ := ∑ k ∈ Finset.Ico i N, (ind T (V (k + 1)) - ind T (W k))

/-- `Λ_j` of Section 11.5. -/
def Lam (T : Finset PM) (a j : ℕ) : ℤ := ∑ k ∈ Finset.Ico j a, (ind T (U k) - ind T (P (k + 1)))

variable {a N : ℕ} {r : PM → ℤ} {cut : Prop} {T : Finset PM} {f : PM → PM}

theorem sum_from {b l u : ℕ} (hl : b ≤ l) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.Ico b u, (if l ≤ k then g k else 0) = ∑ k ∈ Finset.Ico l u, g k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

theorem sum_until {b l u : ℕ} (hl : b ≤ l) (hu : l ≤ u) (g : ℕ → ℤ) :
    ∑ k ∈ Finset.Ico b u, (if k < l then g k else 0) =
      ∑ k ∈ Finset.Ico b u, g k - ∑ k ∈ Finset.Ico l u, g k := by
  rw [← Finset.sum_filter, ← Finset.sum_Ico_consecutive g hl hu, add_sub_cancel_right]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- The sum of `h` over a prefix of the first list. -/
theorem A_prefix_sum (h : ListA a N (trim a N) r) (hN : 1 ≤ N) (hT : T ⊆ ord a N) {j c : ℕ}
    (hj : 1 ≤ j) (hja : j ≤ a) (hc : 1 ≤ c) (hcut : ∀ i < N, i < c ↔ r (U j) < r (rt i)) :
    ∑ x ∈ T with r x ≤ r (U j), (hs x : ℤ) = Lam T a j - Gam T N c := by
  have hU : U j ∈ trim a N := by simp [hja]
  rw [sum_part a N T hT, sum_ord, Lam, Gam, ← sum_from (Nat.zero_le j), ← sum_from hc,
    ← Finset.range_eq_Ico, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have e1 : r (U k) ≤ r (U j) ↔ j ≤ k := by
      constructor
      · intro hle
        by_contra hlt
        rw [not_le] at hlt
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e
          have := A_lt_U0 h hN hU (by simp; omega) (by simp)
          omega
        · have := A_left_anti h e hlt hja
          omega
      · intro hle
        rcases Nat.eq_or_lt_of_le hle with e | e
        · rw [e]
        · exact (A_left_anti h hj e hk.le).le
    have hn := A_next h (x := U (k + 1)) (y := P (k + 1)) (by simp; omega) (by simp; omega)
      (by simp [HPair])
    have e2 : r (P (k + 1)) ≤ r (U j) ↔ j ≤ k := by
      constructor
      · intro hle
        by_contra hlt
        have h1 := hn.2.2.1
        rcases Nat.eq_or_lt_of_le (show j ≥ k + 1 by omega) with e | e
        · rw [← e] at hle
          omega
        · have := A_left_anti h (by omega) e hja
          omega
      · intro hle
        rw [hn.le_iff h.inj hU (by simp; omega)]
        exact (A_left_anti h hj (by omega) (by omega)).le
    simp only [e1, e2, ind, hs]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have e1 : r (W k) ≤ r (U j) ↔ c ≤ k := by
      have := hcut k hk.2
      simp only [rt, show k ≠ 0 by omega, ↓reduceIte] at this
      omega
    have hn := A_next h (x := W k) (y := V (k + 1)) (by simp; omega) (by simp; omega)
      (by simp [HPair]; omega)
    have e2 : r (V (k + 1)) ≤ r (U j) ↔ c ≤ k := by
      rw [hn.le_iff h.inj hU (by simp), e1]
    simp only [e1, e2, ind, hs]
    split_ifs <;> simp

/-- The sum of `t` over a prefix of the second list. -/
theorem B_prefix_sum (h : ListB a N (trim a N) r) (hT : T ⊆ ord a N) {i c : ℕ}
    (hi : 1 ≤ i) (hiN : i ≤ N) (hcut : ∀ j < a, j < c ↔ r (V i) < r (U j)) :
    ∑ x ∈ T with r x ≤ r (V i), (ts x : ℤ) = Lam T a c + (Gam T N 1 - Gam T N i) := by
  have hV : V i ∈ trim a N := by simp; omega
  rw [sum_part a N T hT, sum_ord, Lam, Gam, Gam, ← sum_from (Nat.zero_le c), ← sum_until hi hiN,
    ← Finset.range_eq_Ico]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have e1 : r (U k) ≤ r (V i) ↔ c ≤ k := by
      have := hcut k hk
      omega
    have hn := B_next h (x := U k) (y := P (k + 1)) (by simp; omega) (by simp; omega)
      (by simp [VPair])
    have e2 : r (P (k + 1)) ≤ r (V i) ↔ c ≤ k := by
      rw [hn.le_iff h.inj hV (by simp), e1]
    simp only [e1, e2, ind, ts]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hn := B_next h (x := V k) (y := W k) (by simp; omega) (by simp; omega)
      (by simp [VPair]; omega)
    have e1 : r (V (k + 1)) ≤ r (V i) ↔ k < i := by
      constructor
      · intro hle
        by_contra hlt
        have := B_right_mono h hi (show i < k + 1 by omega) (by omega)
        omega
      · intro hlt
        rcases Nat.eq_or_lt_of_le (show k + 1 ≤ i by omega) with e | e
        · rw [e]
        · exact (B_right_mono h (by omega) e hiN).le
    have e2 : r (W k) ≤ r (V i) ↔ k < i := by
      constructor
      · intro hle
        by_contra hlt
        have h1 := hn.2.2.1
        rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with e | e
        · rw [← e] at hle h1
          omega
        · have := B_right_mono h hi e (by omega)
          omega
      · intro hlt
        rw [hn.le_iff h.inj hV (by simp; omega)]
        exact (B_right_mono h hk.1 hlt hiN).le
    simp only [e1, e2, ind, ts]
    split_ifs <;> simp

/-- The sums over the whole set. -/
theorem total_sum (hT : T ⊆ ord a N) :
    ∑ x ∈ T, (hs x : ℤ) = Lam T a 0 - Gam T N 1 ∧
      ∑ x ∈ T, (ts x : ℤ) = Lam T a 0 + Gam T N 1 := by
  have key : ∀ s : PM → ℤˣ, ∑ x ∈ T, (s x : ℤ) =
      ∑ x ∈ ord a N, if x ∈ T then (s x : ℤ) else 0 := by
    intro s
    have := sum_part a N T hT (fun _ ↦ True) s
    simpa using this
  constructor
  · rw [key, sum_ord, Lam, Gam, ← Finset.range_eq_Ico, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> simp only [ind, hs] <;>
      split_ifs <;> simp
  · rw [key, sum_ord, Lam, Gam, ← Finset.range_eq_Ico]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;> simp only [ind, ts] <;>
      split_ifs <;> simp

/-- Every requirement of the first list lies in the prefix that ends with `U j`. -/
theorem A_prefix_total (h : ListA a N (trim a N) r) (hN : 1 ≤ N) (hf : IsInv (ord a N) (RA a N r) f)
    (hT : T ⊆ ord a N) (hTf : ∀ x ∈ T, f x ∈ T) {j : ℕ} (hj : 1 ≤ j) (hja : j ≤ a) :
    ∑ x ∈ T with r x ≤ r (U j), (hs x : ℤ) = ∑ x ∈ T, (hs x : ℤ) := by
  have hL := isLink_RA (a := a) (N := N) h.inj
  rw [sum_prefix hf hL (fun hR ↦ hR.1) hT hTf (by simp [hja]) rfl h.inj, sum_closed hf hL T hT hTf]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter]
  refine ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, ?_, hx.2⟩⟩
  have h1 := A_fixed_le h hN (hT hx.1) (hf.not_link hL hx.2)
  rcases Nat.eq_or_lt_of_le hja with e | e
  · rw [e]
    exact h1
  · exact h1.trans (A_left_anti h hj e le_rfl).le

/-- The requirements of the second list that do not come after `V N`. -/
theorem B_prefix_fixed (h : ListB a N (trim a N) r) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, r (U a) ≤ r z) (hf : IsInv (ord a N) (RB a N r cut) f)
    (hT : T ⊆ ord a N) (hTf : ∀ x ∈ T, f x ∈ T) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) :
    (i < N → ∑ x ∈ T with r x ≤ r (V i), (ts x : ℤ) = 0) ∧
      (¬ cut → ∑ x ∈ T with r x ≤ r (V i), (ts x : ℤ) = 0) ∧
      |∑ x ∈ T with r x ≤ r (V i), (ts x : ℤ)| ≤ 1 := by
  have hL := isLink_RB (a := a) (N := N) (cut := cut) h.inj
  have hle : r (V i) ≤ r (V N) := by
    rcases Nat.eq_or_lt_of_le hiN with e | e
    · rw [e]
    · exact (B_right_mono h hi e le_rfl).le
  rw [sum_prefix hf hL (fun hR ↦ hR.1) hT hTf (by simp; omega) rfl h.inj]
  have key : ∀ x ∈ T.filter (fun x ↦ r x ≤ r (V i) ∧ f x = x),
      x ∈ ord a N ∧ r x ≤ r (V i) ∧ cut ∧ (x = V N ∨ Next (trim a N) r x (V N)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hT hx.1, hx.2.1, B_fixed_le h hN hU (hT hx.1) (hf.not_link hL hx.2.2)
      (hx.2.1.trans hle)⟩
  refine ⟨fun hlt ↦ ?_, fun hc ↦ ?_, ?_⟩
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    exfalso
    obtain ⟨-, h1, -, h2⟩ := key x hx
    have h3 := B_right_mono h hi hlt le_rfl
    rcases h2 with rfl | h2
    · omega
    · have hVi : V i ∈ trim a N := by simp; omega
      have h4 := h2.2.2.2 _ hVi
      have h5 : x = V i := h.inj h2.1 hVi (by omega)
      subst h5
      have hn := B_next h (x := V i) (y := W i) hVi (by simp; omega) (by simp [VPair]; omega)
      exact absurd (h2.right_unique h.inj hn) (by simp)
  · exact Finset.sum_eq_zero fun x hx ↦ absurd (key x hx).2.2.1 hc
  · generalize T.filter (fun x ↦ r x ≤ r (V i) ∧ f x = x) = F at key ⊢
    by_cases hQ : ∃ q ∈ F, q ≠ V N
    · obtain ⟨q, hq, hqN⟩ := hQ
      obtain ⟨h1, -, -, h2⟩ := key q hq
      have h2 := h2.resolve_left hqN
      have hqs : ts q = -1 := ((B_next_single h hN hU h2 (by cases q <;> rfl)
        ((mem_ord q).1 h1).2.1).2 hqN).2
      have hF : F ⊆ {V N, q} := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact (key x hx).2.2.2.imp id fun h3 ↦ h3.left_unique h.inj h2
      by_cases hv : V N ∈ F
      · have : F = {V N, q} := Finset.Subset.antisymm hF (by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        rw [this, Finset.sum_pair hqN.symm, hqs]
        simp [ts]
      · have : F = {q} := Finset.Subset.antisymm (by
          intro x hx
          have := hF hx
          rw [Finset.mem_insert, Finset.mem_singleton] at this
          rw [Finset.mem_singleton]
          rcases this with rfl | h3
          · exact absurd hx hv
          · exact h3) (by simpa using hq)
        rw [this, Finset.sum_singleton, hqs]
        simp
    · push Not at hQ
      have hF : F ⊆ {V N} := fun x hx ↦ Finset.mem_singleton.2 (hQ x hx)
      rcases Finset.subset_singleton_iff.1 hF with e | e
      · simp [e]
      · simp [e, ts]

end SignsLoop
end FrankPermutation
end GraphPuzzles
