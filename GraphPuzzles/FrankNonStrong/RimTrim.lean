module

public import GraphPuzzles.FrankNonStrong.Shared
public import GraphPuzzles.Core.Tactics
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Compression of a holed matching

The combinatorial part of Lemma 5.6. A holed matching on `1, …, 2 M + 3` that satisfies the path
test for all odd marks `j ≤ 2 k + 1 ≤ 2 M + 1` is replaced by one on `1, …, 2 M + 1`: the pair
`{2 M + 2, 2 M + 3}`, which belongs to every matching `T_j`, is removed from all paths. After all
steps the matching on `1, …, 2 k + 1` passes the path test.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

/-- The path test on `1, …, 2 K + 1` for the marks `j ≤ 2 k + 1`. -/
def Test (k K : ℕ) (μ : ℕ → ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (2 * k + 1), j % 2 = 1 → ∃ p : ℕ → ℕ, p 0 = j ∧
    IsAltPath (Finset.Icc 1 (2 * K + 1)) μ (ivPartner j) p ∧ μ (p (2 * K)) = p (2 * K) ∧
    (1 < j → EvenOn p (2 * K + 1) (j - 1)) ∧ (j < 2 * k + 1 → EvenOn p (2 * K + 1) (j + 1))

theorem altPath_Icc {n : ℕ} {D T p : ℕ → ℕ} : IsAltPath (Finset.Icc 1 n) D T p ↔
    (Finset.range n).image p = Finset.Icc 1 n ∧
      (∀ i, 2 * i + 1 < n → D (p (2 * i)) = p (2 * i + 1)) ∧
      ∀ i, 2 * i + 2 < n → T (p (2 * i + 1)) = p (2 * i + 2) := by
  unfold IsAltPath
  simp only [Nat.card_Icc, Nat.add_sub_cancel]

theorem inj_of_image {n : ℕ} {p : ℕ → ℕ} (h : (Finset.range n).image p = Finset.Icc 1 n) :
    ∀ i < n, ∀ j < n, p i = p j → i = j := by
  have h1 : Set.InjOn p (Finset.range n) := by
    rw [← Finset.card_image_iff, h, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
  exact fun i hi j hj hij ↦ h1 (by simpa using hi) (by simpa using hj) hij

/-- Remove the pair `{u, v}` and join the partners of `u` and `v`. -/
def trim (u v : ℕ) (μ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if μ x = u then (if μ v = v then x else μ v)
  else if μ x = v then (if μ u = u then x else μ u) else μ x

theorem trim_comm {u v : ℕ} (h : u ≠ v) (μ : ℕ → ℕ) (x : ℕ) : trim u v μ x = trim v u μ x := by
  unfold trim
  by_cases h1 : μ x = u
  · have h2 : μ x ≠ v := fun h2 ↦ h (h1.symm.trans h2)
    simp only [h1, h, ↓reduceIte]
  · by_cases h2 : μ x = v
    · simp only [h2, h.symm, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

theorem trim_of_ne {u v : ℕ} {μ : ℕ → ℕ} {x : ℕ} (h1 : μ x ≠ u) (h2 : μ x ≠ v) :
    trim u v μ x = μ x := by
  simp only [trim, h1, h2, ↓reduceIte]

/-- The path without the pair at the places `2 i + 1`, `2 i + 2`. -/
def cutPath (i : ℕ) (p : ℕ → ℕ) (t : ℕ) : ℕ := if t ≤ 2 * i then p t else p (t + 2)

theorem cutPath_low {i t : ℕ} (p : ℕ → ℕ) (h : t ≤ 2 * i) : cutPath i p t = p t := by
  simp only [cutPath, h, ↓reduceIte]

theorem cutPath_high {i t : ℕ} (p : ℕ → ℕ) (h : 2 * i < t) : cutPath i p t = p (t + 2) := by
  simp only [cutPath, not_le.2 h, ↓reduceIte]

/-- Removal of a pair of `T` from an alternating path. -/
theorem cut_step {M i a b : ℕ} {μ T p : ℕ → ℕ} (hi : i ≤ M)
    (hab : (a = 2 * M + 2 ∧ b = 2 * M + 3) ∨ (a = 2 * M + 3 ∧ b = 2 * M + 2))
    (hp : IsAltPath (Finset.Icc 1 (2 * M + 3)) μ T p) (hl : μ (p (2 * M + 2)) = p (2 * M + 2))
    (ha : p (2 * i + 1) = a) (hb : p (2 * i + 2) = b) :
    IsAltPath (Finset.Icc 1 (2 * M + 1)) (trim a b μ) T (cutPath i p) ∧
      trim a b μ (cutPath i p (2 * M)) = cutPath i p (2 * M) ∧
      ∀ y ∈ Finset.Icc 1 (2 * M + 1), EvenOn p (2 * M + 3) y →
        EvenOn (cutPath i p) (2 * M + 1) y := by
  obtain ⟨him, hD, hT⟩ := altPath_Icc.1 hp
  have hinj := inj_of_image him
  have hmem : ∀ t < 2 * M + 3, 1 ≤ p t ∧ p t ≤ 2 * M + 3 := fun t ht ↦ by
    have h : p t ∈ Finset.Icc 1 (2 * M + 3) := him ▸ Finset.mem_image_of_mem _ (by simpa using ht)
    simpa using h
  have hna : ∀ t < 2 * M + 3, t ≠ 2 * i + 1 → p t ≠ a := fun t ht h h1 ↦
    h (hinj _ ht _ (by omega) (h1.trans ha.symm))
  have hnb : ∀ t < 2 * M + 3, t ≠ 2 * i + 2 → p t ≠ b := fun t ht h h1 ↦
    h (hinj _ ht _ (by omega) (h1.trans hb.symm))
  have hn : ∀ t < 2 * M + 3, t ≠ 2 * i + 1 → t ≠ 2 * i + 2 → 1 ≤ p t ∧ p t ≤ 2 * M + 1 :=
    fun t ht h1 h2 ↦ by
      have h3 := hmem t ht
      have h4 := hna t ht h1
      have h5 := hnb t ht h2
      omega
  have hback : ∀ y ∈ Finset.Icc 1 (2 * M + 1), ∀ t < 2 * M + 3, p t = y →
      t ≠ 2 * i + 1 ∧ t ≠ 2 * i + 2 := by
    intro y hy t _ hty
    rw [Finset.mem_Icc] at hy
    constructor
    · rintro rfl; omega
    · rintro rfl; omega
  refine ⟨altPath_Icc.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Icc]
      by_cases h : t ≤ 2 * i
      · rw [cutPath_low p h]
        exact hn t (by omega) (by omega) (by omega)
      · rw [cutPath_high p (by omega)]
        exact hn _ (by omega) (by omega) (by omega)
    · intro hx
      have hx' : x ∈ (Finset.range (2 * M + 3)).image p := by
        rw [him]
        rw [Finset.mem_Icc] at hx ⊢
        omega
      obtain ⟨t, ht, htx⟩ := Finset.mem_image.1 hx'
      rw [Finset.mem_range] at ht
      have h1 := hback x hx t ht htx
      by_cases h : t ≤ 2 * i
      · exact ⟨t, by rw [Finset.mem_range]; omega, by rw [cutPath_low p h, htx]⟩
      · refine ⟨t - 2, by rw [Finset.mem_range]; omega, ?_⟩
        rw [cutPath_high p (by omega), Nat.sub_add_cancel (by omega), htx]
  · intro t ht
    rcases lt_trichotomy t i with h | rfl | h
    · rw [cutPath_low p (by omega), cutPath_low p (by omega)]
      have h1 := hD t (by omega)
      rw [trim_of_ne, h1]
      · rw [h1]; exact hna _ (by omega) (by omega)
      · rw [h1]; exact hnb _ (by omega) (by omega)
    · rw [cutPath_low p le_rfl, cutPath_high p (by omega)]
      have h1 : μ (p (2 * t)) = a := by rw [hD t (by omega), ha]
      have h2 := hD (t + 1) (by omega)
      rw [show 2 * (t + 1) = 2 * t + 2 by ring, hb] at h2
      have h3 : μ b ≠ b := by rw [h2]; exact hnb _ (by omega) (by omega)
      simp only [trim, h1, h3, ↓reduceIte]
      exact h2
    · rw [cutPath_high p (by omega), cutPath_high p (by omega)]
      have h1 := hD (t + 1) (by omega)
      rw [show 2 * (t + 1) = 2 * t + 2 by ring] at h1
      rw [trim_of_ne, h1]
      · rw [h1]; exact hna _ (by omega) (by omega)
      · rw [h1]; exact hnb _ (by omega) (by omega)
  · intro t ht
    by_cases h : t < i
    · rw [cutPath_low p (by omega), cutPath_low p (by omega), hT t (by omega)]
    · rw [cutPath_high p (by omega), cutPath_high p (by omega)]
      exact hT (t + 1) (by omega)
  · by_cases h : i = M
    · subst h
      rw [cutPath_low p le_rfl]
      have h1 : μ (p (2 * i)) = a := by rw [hD i (by omega), ha]
      rw [hb] at hl
      simp only [trim, h1, hl, ↓reduceIte]
    · rw [cutPath_high p (by omega), trim_of_ne, hl]
      · rw [hl]; exact hna _ (by omega) (by omega)
      · rw [hl]; exact hnb _ (by omega) (by omega)
  · rintro y hy ⟨t, ht, hty⟩
    have h1 := hback y hy _ ht hty
    by_cases h : t ≤ i
    · exact ⟨t, by omega, by rw [cutPath_low p (by omega), hty]⟩
    · refine ⟨t - 1, by omega, ?_⟩
      rw [cutPath_high p (by omega), show 2 * (t - 1) + 2 = 2 * t by omega, hty]

/-- The place of the last pair on the path of the mark `j`. -/
theorem find_pair {M j : ℕ} {μ p : ℕ → ℕ} (hj : j ≤ 2 * M + 1) (hj' : j % 2 = 1)
    (hp : IsAltPath (Finset.Icc 1 (2 * M + 3)) μ (ivPartner j) p) (h0 : p 0 = j) :
    ∃ i ≤ M, (p (2 * i + 1) = 2 * M + 2 ∧ p (2 * i + 2) = 2 * M + 3) ∨
      (p (2 * i + 1) = 2 * M + 3 ∧ p (2 * i + 2) = 2 * M + 2) := by
  obtain ⟨him, -, hT⟩ := altPath_Icc.1 hp
  have h1 : 2 * M + 2 ∈ (Finset.range (2 * M + 3)).image p := by
    rw [him, Finset.mem_Icc]; omega
  obtain ⟨m, hm, hmu⟩ := Finset.mem_image.1 h1
  rw [Finset.mem_range] at hm
  have hm0 : m ≠ 0 := by rintro rfl; omega
  rcases Nat.even_or_odd' m with ⟨c, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
    refine ⟨i, by omega, .inr ⟨?_, hmu⟩⟩
    have h2 := hT i (by omega)
    rw [show 2 * i + 2 = 2 * (i + 1) by ring, hmu] at h2
    unfold ivPartner at h2
    split_ifs at h2 <;> omega
  · refine ⟨c, by omega, .inl ⟨hmu, ?_⟩⟩
    rw [← hT c (by omega), hmu]
    unfold ivPartner
    split_ifs <;> omega

/-- The trimmed matching is a holed matching. -/
theorem holed_step {M h : ℕ} {μ : ℕ → ℕ} (hμ : IsHoled (M + 1) μ h)
    (huv : μ (2 * M + 2) ≠ 2 * M + 3) :
    ∃ h', IsHoled M (trim (2 * M + 2) (2 * M + 3) μ) h' := by
  obtain ⟨h1, h2⟩ := hμ
  have hu : 2 * M + 2 ∈ Finset.Icc 1 (2 * (M + 1) + 1) := by rw [Finset.mem_Icc]; omega
  have hv : 2 * M + 3 ∈ Finset.Icc 1 (2 * (M + 1) + 1) := by rw [Finset.mem_Icc]; omega
  have hvu : μ (2 * M + 3) ≠ 2 * M + 2 := fun h ↦ huv (by rw [← h]; exact (h1 _ hv).2)
  -- one of the two symmetric cases
  have key : ∀ a b, a ∈ Finset.Icc 1 (2 * (M + 1) + 1) → b ∈ Finset.Icc 1 (2 * (M + 1) + 1) →
      a ≠ b → μ b ≠ a → ∀ x ∈ Finset.Icc 1 (2 * (M + 1) + 1), x ≠ a → x ≠ b → μ x = a →
      (μ b = b ∧ trim a b μ x = x ∧ μ a = x) ∨
      (μ b ≠ b ∧ trim a b μ x = μ b ∧ μ b ≠ x ∧ μ b ≠ a ∧ trim a b μ (μ b) = x ∧ μ a = x) := by
    intro a b ha hb hab hba x hx hxa hxb hxu
    have h3 : μ a = x := by rw [← hxu]; exact (h1 x hx).2
    have h4 : μ (μ b) = b := (h1 b hb).2
    by_cases h5 : μ b = b
    · exact .inl ⟨h5, by simp only [trim, hxu, h5, ↓reduceIte], h3⟩
    · refine .inr ⟨h5, by simp only [trim, hxu, h5, ↓reduceIte], ?_, hba, ?_, h3⟩
      · intro h6
        rw [h6, hxu] at h4
        exact hab h4
      · have h7 : μ a ≠ a := by rw [h3]; exact hxa
        simp only [trim, h4, hab.symm, h7, ↓reduceIte]
        exact h3
  have hne : 2 * M + 2 ≠ 2 * M + 3 := by omega
  have hbig : ∀ x ∈ Finset.Icc 1 (2 * M + 1), x ∈ Finset.Icc 1 (2 * (M + 1) + 1) ∧
      x ≠ 2 * M + 2 ∧ x ≠ 2 * M + 3 := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx ⊢; omega
  have hsmall : ∀ x ∈ Finset.Icc 1 (2 * (M + 1) + 1), x ≠ 2 * M + 2 → x ≠ 2 * M + 3 →
      x ∈ Finset.Icc 1 (2 * M + 1) := fun x hx _ _ ↦ by
    rw [Finset.mem_Icc] at hx ⊢; omega
  have hh2 : μ (2 * M + 2) = 2 * M + 2 ↔ 2 * M + 2 = h := h2 _ hu
  have hh3 : μ (2 * M + 3) = 2 * M + 3 ↔ 2 * M + 3 = h := h2 _ hv
  refine ⟨if h = 2 * M + 3 then μ (2 * M + 2) else if h = 2 * M + 2 then μ (2 * M + 3) else h,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hx1, hx2, hx3⟩ := hbig x hx
    by_cases ha : μ x = 2 * M + 2
    · rcases key _ _ hu hv hne hvu x hx1 hx2 hx3 ha with ⟨-, h4, -⟩ | ⟨h3, h4, -, h5, h6, -⟩
      · rw [h4, h4]; exact ⟨hx, rfl⟩
      · rw [h4, h6]
        exact ⟨hsmall _ (h1 _ hv).1 h5 h3, rfl⟩
    · by_cases hb : μ x = 2 * M + 3
      · rcases key _ _ hv hu hne.symm huv x hx1 hx3 hx2 hb with
          ⟨-, h4, -⟩ | ⟨h3, h4, -, h5, h6, -⟩
        · rw [trim_comm hne, h4, trim_comm hne, h4]; exact ⟨hx, rfl⟩
        · rw [trim_comm hne, h4, trim_comm hne, h6]
          exact ⟨hsmall _ (h1 _ hu).1 h3 h5, rfl⟩
      · have h3 := h1 x hx1
        rw [trim_of_ne ha hb, trim_of_ne (by rw [h3.2]; exact hx2) (by rw [h3.2]; exact hx3), h3.2]
        exact ⟨hsmall _ h3.1 ha hb, rfl⟩
  · obtain ⟨hx1, hx2, hx3⟩ := hbig x hx
    have hxh := h2 x hx1
    by_cases ha : μ x = 2 * M + 2
    · have hxh' : x ≠ h := fun h' ↦ hx2 (by rw [← hxh.2 h', ha])
      rcases key _ _ hu hv hne hvu x hx1 hx2 hx3 ha with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, -, -, h6⟩
      · have h7 := hh3.1 h3
        simp only [h4, ← h7, h5, ↓reduceIte]
      · have h7 : h ≠ 2 * M + 3 := fun h' ↦ h3 (hh3.2 h'.symm)
        have h8 : h ≠ 2 * M + 2 := fun h' ↦ hx2 (by rw [← h6, hh2.2 h'.symm])
        simp only [h4, h5, h7, h8, hxh', ↓reduceIte]
    · by_cases hb : μ x = 2 * M + 3
      · have hxh' : x ≠ h := fun h' ↦ hx3 (by rw [← hxh.2 h', hb])
        rw [trim_comm hne]
        rcases key _ _ hv hu hne.symm huv x hx1 hx3 hx2 hb with
          ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, -, -, h6⟩
        · have h7 := hh2.1 h3
          simp only [h4, ← h7, h5, hne, ↓reduceIte]
        · have h7 : h ≠ 2 * M + 2 := fun h' ↦ h3 (hh2.2 h'.symm)
          have h8 : h ≠ 2 * M + 3 := fun h' ↦ hx3 (by rw [← h6, hh3.2 h'.symm])
          simp only [h4, h5, h7, h8, hxh', ↓reduceIte]
      · rw [trim_of_ne ha hb, hxh]
        by_cases h7 : h = 2 * M + 3
        · have h8 : x ≠ μ (2 * M + 2) := fun h' ↦ ha (by rw [h']; exact (h1 _ hu).2)
          simp only [h7, hx3, h8, ↓reduceIte]
        · by_cases h9 : h = 2 * M + 2
          · have h8 : x ≠ μ (2 * M + 3) := fun h' ↦ hb (by rw [h']; exact (h1 _ hv).2)
            simp only [h9, hx2, h8, hne, ↓reduceIte]
          · simp only [h7, h9, ↓reduceIte]

/-- One step of the compression. -/
theorem trim_step {k M h : ℕ} {μ : ℕ → ℕ} (hk : k ≤ M) (hμ : IsHoled (M + 1) μ h)
    (ht : Test k (M + 1) μ) :
    ∃ μ' h', IsHoled M μ' h' ∧ Test k M μ' ∧
      ∀ x ∈ Finset.Icc 1 (2 * M + 1), μ x ∈ Finset.Icc 1 (2 * M + 1) → μ' x = μ x := by
  have hne : 2 * M + 2 ≠ 2 * M + 3 := by omega
  have huv : μ (2 * M + 2) ≠ 2 * M + 3 := by
    obtain ⟨p, h0, hp, hl, -, -⟩ := ht 1 (by simp) rfl
    obtain ⟨i, hi, h1⟩ := find_pair (by omega) rfl hp h0
    obtain ⟨him, hD, -⟩ := altPath_Icc.1 hp
    have hinj := inj_of_image him
    intro h2
    have h2' : μ (2 * M + 3) = 2 * M + 2 := by
      rw [← h2]
      exact (hμ.1 _ (by rw [Finset.mem_Icc]; omega)).2
    -- the partner of `p (2 i + 2)` would be `p (2 i + 1)`
    have h3 : μ (p (2 * i + 2)) = p (2 * i + 1) := by
      rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> assumption
    by_cases h4 : i = M
    · subst h4
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, h3] at hl
      have := hinj _ (by omega) _ (by omega) hl
      omega
    · have h5 := hD (i + 1) (by omega)
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, h3] at h5
      have := hinj _ (by omega) _ (by omega) h5
      omega
  obtain ⟨h', hh'⟩ := holed_step hμ huv
  refine ⟨_, h', hh', ?_, fun x _ hx' ↦ ?_⟩
  · intro j hj hjo
    obtain ⟨p, h0, hp, hl, h1, h2⟩ := ht j hj hjo
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, hi, h3⟩ := find_pair (by omega) hjo hp h0
    have h4 : ∃ a b, ((a = 2 * M + 2 ∧ b = 2 * M + 3) ∨ (a = 2 * M + 3 ∧ b = 2 * M + 2)) ∧
        p (2 * i + 1) = a ∧ p (2 * i + 2) = b := by
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h3, h4⟩
      · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h3, h4⟩
    obtain ⟨a, b, hab, ha, hb⟩ := h4
    have h5 : trim (2 * M + 2) (2 * M + 3) μ = trim a b μ := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact funext (trim_comm hne μ)
    obtain ⟨h6, h7, h8⟩ := cut_step hi hab hp hl ha hb
    rw [h5]
    refine ⟨cutPath i p, by rw [cutPath_low p (by omega), h0], h6, h7, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact h8 _ (by rw [Finset.mem_Icc]; omega) (h1 h)
    · exact h8 _ (by rw [Finset.mem_Icc]; omega) (h2 h)
  · rw [Finset.mem_Icc] at hx'
    exact trim_of_ne (by omega) (by omega)

/-- **The compression.** A holed matching on `1, …, 2 K + 1` with the path test for the marks up to
`2 k + 1` gives a holed matching on `1, …, 2 k + 1` that passes the path test and keeps all pairs
inside this set. -/
theorem compress_nat {k K : ℕ} (hk : k ≤ K) : ∀ {μ : ℕ → ℕ} {h : ℕ}, IsHoled K μ h → Test k K μ →
    ∃ μ' h', IsHoled k μ' h' ∧ PassesPathTest k μ' ∧
      ∀ x ∈ Finset.Icc 1 (2 * k + 1), μ x ∈ Finset.Icc 1 (2 * k + 1) → μ' x = μ x := by
  induction K, hk using Nat.le_induction with
  | base => exact fun hμ ht ↦ ⟨_, _, hμ, ht, fun _ _ _ ↦ rfl⟩
  | succ M hM ih =>
    intro μ h hμ ht
    obtain ⟨μ₁, h₁, h2, h3, h4⟩ := trim_step hM hμ ht
    obtain ⟨μ₂, h₂, h5, h6, h7⟩ := ih h2 h3
    refine ⟨μ₂, h₂, h5, h6, fun x hx hx' ↦ ?_⟩
    have h8 : ∀ y ∈ Finset.Icc 1 (2 * k + 1), y ∈ Finset.Icc 1 (2 * M + 1) := fun y hy ↦ by
      rw [Finset.mem_Icc] at hy ⊢; omega
    have h9 := h4 x (h8 _ hx) (h8 _ hx')
    rw [h7 x hx (by rw [h9]; exact hx'), h9]

/-- In a matching that passes the path test no pair belongs to a matching `T_j`. -/
theorem no_common {k j x : ℕ} {μ : ℕ → ℕ} (hh : ∃ h, IsHoled k μ h) (hp : PassesPathTest k μ)
    (hj : j ∈ Finset.Icc 1 (2 * k + 1)) (hjo : j % 2 = 1) (hx : x ∈ Finset.Icc 1 (2 * k + 1))
    (hxj : x ≠ j) : μ x ≠ ivPartner j x := by
  intro h1
  obtain ⟨h, hh1, -⟩ := hh
  obtain ⟨p, h0, hpa, hl, -, -⟩ := hp j hj hjo
  obtain ⟨him, hD, hT⟩ := altPath_Icc.1 hpa
  have hinj := inj_of_image him
  have hx' := hx
  rw [← him] at hx'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx'
  rw [Finset.mem_range] at hm
  have hinv : ivPartner j (ivPartner j (p m)) = p m := by
    rw [Finset.mem_Icc] at hx
    unfold ivPartner
    split_ifs <;> omega
  rcases Nat.even_or_odd' m with ⟨c, rfl | rfl⟩
  · by_cases hc : c = 0
    · subst hc; exact hxj h0
    obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
    have h2 := hT i (by omega)
    rw [show 2 * i + 2 = 2 * (i + 1) by ring] at h2
    have hmem : p (2 * i + 1) ∈ Finset.Icc 1 (2 * k + 1) :=
      him ▸ Finset.mem_image_of_mem _ (by rw [Finset.mem_range]; omega)
    have h3 : ivPartner j (p (2 * (i + 1))) = p (2 * i + 1) := by
      rw [← h2]
      rw [Finset.mem_Icc] at hmem
      unfold ivPartner
      split_ifs <;> omega
    rw [h3] at h1
    by_cases h4 : 2 * (i + 1) = 2 * k
    · rw [h4] at h1
      have := hinj _ (by omega) _ (by omega) (hl.symm.trans h1)
      omega
    · have := hinj _ (by omega) _ (by omega) ((hD (i + 1) (by omega)).symm.trans h1)
      omega
  · have h2 := hT c (by omega)
    have h3 := hD c (by omega)
    have h4 : μ (p (2 * c + 1)) = p (2 * c) := by
      rw [← h3]
      exact (hh1 _ (him ▸ Finset.mem_image_of_mem _ (by rw [Finset.mem_range]; omega))).2
    rw [h2, h4] at h1
    have := hinj _ (by omega) _ (by omega) h1
    omega

/-- The hole is even. -/
theorem hole_even {k h : ℕ} {μ : ℕ → ℕ} (hk : 1 ≤ k) (hh : IsHoled k μ h)
    (hmem : h ∈ Finset.Icc 1 (2 * k + 1)) (hp : PassesPathTest k μ) : Even h := by
  by_contra h1
  obtain ⟨p, h0, hpa, -, -, -⟩ := hp h hmem (Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h1))
  obtain ⟨him, hD, -⟩ := altPath_Icc.1 hpa
  have h2 := hD 0 (by omega)
  rw [mul_zero, h0, (hh.2 h hmem).2 rfl, ← h0] at h2
  have := inj_of_image him _ (by omega) _ (by omega) h2
  omega

/-- The hole exists among the positions. -/
theorem hole_mem {k h : ℕ} {μ : ℕ → ℕ} (hh : IsHoled k μ h) (hp : PassesPathTest k μ) :
    h ∈ Finset.Icc 1 (2 * k + 1) := by
  obtain ⟨p, -, hpa, hl, -, -⟩ := hp 1 (by simp) rfl
  obtain ⟨him, -, -⟩ := altPath_Icc.1 hpa
  have h1 : p (2 * k) ∈ Finset.Icc 1 (2 * k + 1) :=
    him ▸ Finset.mem_image_of_mem _ (by rw [Finset.mem_range]; omega)
  rw [← (hh.2 _ h1).1 hl]
  exact h1

end Rim
end FrankNonStrong
end GraphPuzzles
