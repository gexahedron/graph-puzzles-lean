module

public import GraphPuzzles.EvenCycles.Subcubic
public import GraphPuzzles.EvenCycles.Compose

@[expose] public section

/-!
# Lemma 3.1: the cyclic structure of the `2`-edge cuts

The proof of Lemma 3.1 cuts `K` along an edge `e₀` of a `2`-edge cut and all edges forming a
`2`-edge cut with `e₀`. The result is a cyclic sequence of parts `B₁, …, B_m` (`m ≥ 2`), the
part `B_k` being left by exactly two edges, which join it to `B_{k-1}` and `B_{k+1}`. Each
part is connected and bridgeless (as a graph with two vertices of degree `2`), and the two
edges leaving it have distinct ends in it.

`CycDec F m X a b` records such a sequence: `X k` is the vertex set of the `k`-th part, and
`a k`, `b k` are the darts by which it is left, with `mate (b k) = a (k + 1)` cyclically.
We obtain the required properties from a cyclic decomposition with the largest number of parts
(`CycDec.open_bridgeless`): a bridge of a part would refine the decomposition. This is a
different derivation of the structure used in the paper; the structure itself is the paper's.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- A cyclic decomposition of the frame along `2`-edge cuts. -/
structure CycDec (F : Frame V) (m : ℕ) (X : ℕ → Finset V) (a b : ℕ → Dart V) : Prop where
  two_le : 2 ≤ m
  sub : ∀ k < m, X k ⊆ F.vs
  disj : ∀ k < m, ∀ l < m, k ≠ l → Disjoint (X k) (X l)
  cover : ∀ x ∈ F.vs, ∃ k < m, x ∈ X k
  memA : ∀ k < m, (a k).1 ∈ X k
  memB : ∀ k < m, (b k).1 ∈ X k
  ab : ∀ k < m, a k ≠ b k
  cut : ∀ k < m, F.cut (X k) = {a k, b k}
  link : ∀ k, k + 1 < m → F.mate (b k) = a (k + 1)
  close : F.mate (b (m - 1)) = a 0

theorem cut_compl {X : Finset V} (hX : X ⊆ F.vs) :
    F.cut (F.vs \ X) = (F.cut X).image F.mate := by
  ext d
  simp only [mem_cut, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdv, hdX⟩, hnd, hout⟩
    have hmv := F.mate_vs d hdv
    refine ⟨F.mate d, ⟨by tauto, F.mate_ne_self_of_mate hnd, by rw [F.mate_mate]; exact hdX⟩,
      F.mate_mate d⟩
  · rintro ⟨d', ⟨hd'X, hnd', hout'⟩, rfl⟩
    refine ⟨⟨F.mate_vs _ (hX hd'X), hout'⟩, F.mate_ne_self_of_mate hnd', ?_⟩
    rw [F.mate_mate]; exact fun h ↦ h.2 hd'X

theorem CycDec.m_le {m : ℕ} {X : ℕ → Finset V} {a b : ℕ → Dart V} (h : F.CycDec m X a b) :
    m ≤ F.vs.card := by
  have := Finset.card_le_card_of_injOn (s := Finset.range m) (t := F.vs) (fun k ↦ (a k).1)
    (fun k hk ↦ h.sub k (Finset.mem_range.mp hk) (h.memA k (Finset.mem_range.mp hk)))
    (fun k hk l hl he ↦ by
      by_contra hne
      have hk' := Finset.mem_range.mp hk; have hl' := Finset.mem_range.mp hl
      exact Finset.disjoint_left.mp (h.disj k hk' l hl' hne) (h.memA k hk')
        (by simp only at he; rw [he]; exact h.memA l hl'))
  simpa using this

theorem exists_cycDec {X : Finset V} (hX : X ⊆ F.vs) (hcut : (F.cut X).card = 2) :
    ∃ X' a b, F.CycDec 2 X' a b := by
  obtain ⟨d, d', hdd', he⟩ := Finset.card_eq_two.mp hcut
  have hd : d ∈ F.cut X := by rw [he]; simp
  have hd' : d' ∈ F.cut X := by rw [he]; simp
  rw [mem_cut] at hd hd'
  refine ⟨fun k ↦ if k = 0 then X else F.vs \ X, fun k ↦ if k = 0 then d else F.mate d',
    fun k ↦ if k = 0 then d' else F.mate d, ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk; split_ifs; exacts [hX, Finset.sdiff_subset]
  · intro k hk l hl hkl
    interval_cases k <;> interval_cases l <;> simp_all [Finset.disjoint_sdiff, Finset.sdiff_disjoint]
  · intro x hx
    by_cases hxX : x ∈ X
    · exact ⟨0, by omega, by simpa using hxX⟩
    · exact ⟨1, by omega, by simp [hx, hxX]⟩
  · intro k hk
    interval_cases k
    · simpa using hd.1
    · simp only [one_ne_zero, ite_false, Finset.mem_sdiff]
      exact ⟨F.mate_vs _ (hX hd'.1), hd'.2.2⟩
  · intro k hk
    interval_cases k
    · simpa using hd'.1
    · simp only [one_ne_zero, ite_false, Finset.mem_sdiff]
      exact ⟨F.mate_vs _ (hX hd.1), hd.2.2⟩
  · intro k hk
    interval_cases k
    · simpa using hdd'
    · simp only [one_ne_zero, ite_false]
      exact fun e ↦ hdd' (F.mate_injective e).symm
  · intro k hk
    interval_cases k
    · simpa using he
    · simp only [one_ne_zero, ite_false]
      rw [cut_compl hX, he, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  · intro k hk
    have : k = 0 := by omega
    subst this; simp
  · simp [F.mate_mate]

/-! ### Inserting a part -/

/-- Insert two entries `y, z` at positions `i, i + 1` in place of the `i`-th entry. -/
def ins {β : Type*} (i : ℕ) (f : ℕ → β) (y z : β) (k : ℕ) : β :=
  if k < i then f k else if k = i then y else if k = i + 1 then z else f (k - 1)

section ins
variable {β : Type*} {i k : ℕ} {f : ℕ → β} {y z : β}
theorem ins_lt (hk : k < i) : ins i f y z k = f k := by simp [ins, hk]
theorem ins_self : ins i f y z i = y := by simp [ins]
theorem ins_succ : ins i f y z (i + 1) = z := by simp [ins]
theorem ins_gt (hk : i + 1 < k) : ins i f y z k = f (k - 1) := by
  simp only [ins]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
end ins

/-- **Refinement.** If the `i`-th part splits into `Y₁ ∋ a i` and `Y₂ ∋ b i` joined by one edge
`g, mate g`, the decomposition gets one more part. -/
theorem CycDec.refine {m : ℕ} {X : ℕ → Finset V} {a b : ℕ → Dart V} (h : F.CycDec m X a b)
    {i : ℕ} (hi : i < m) {Y₁ Y₂ : Finset V} {g : Dart V} (hY₁ : Y₁ ⊆ X i)
    (hY₂ : Y₂ = X i \ Y₁) (hc₁ : F.cut Y₁ = {a i, g}) (hc₂ : F.cut Y₂ = {F.mate g, b i})
    (ha : (a i).1 ∈ Y₁) (hg : g.1 ∈ Y₁) (hg' : (F.mate g).1 ∈ Y₂) (hb : (b i).1 ∈ Y₂)
    (hag : a i ≠ g) (hgb : F.mate g ≠ b i) :
    F.CycDec (m + 1) (ins i X Y₁ Y₂) (ins i a (a i) (F.mate g)) (ins i b g (b i)) := by
  have hY₂s : Y₂ ⊆ X i := by rw [hY₂]; exact Finset.sdiff_subset
  -- every new part lies in an old part
  have hsub : ∀ k < m + 1, ins i X Y₁ Y₂ k ⊆ X (if k ≤ i then k else k - 1) := by
    intro k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [ins_lt hki, ite_eq_left hki.le]
    · rw [ins_self, ite_eq_left le_rfl]; exact hY₁
    · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
      · rw [ins_gt hki', ite_eq_right (by omega)]
      · have : k = i + 1 := by omega
        subst this; rw [ins_succ, ite_eq_right (by omega), show i + 1 - 1 = i by omega]; exact hY₂s
  have hlt : ∀ k < m + 1, (if k ≤ i then k else k - 1) < m := by
    intro k hk; split_ifs <;> omega
  refine ⟨by have := h.two_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (hsub k hk).trans (h.sub _ (hlt k hk))
  · intro k hk l hl hkl
    by_cases hkl' : (if k ≤ i then k else k - 1) = (if l ≤ i then l else l - 1)
    · have hkl'' : (k = i ∧ l = i + 1) ∨ (k = i + 1 ∧ l = i) := by
        split_ifs at hkl' <;> omega
      rcases hkl'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ins_self, ins_succ, hY₂]; exact Finset.disjoint_sdiff
      · rw [ins_self, ins_succ, hY₂]; exact Finset.disjoint_sdiff.symm
    · exact Finset.disjoint_of_subset_left (hsub k hk) (Finset.disjoint_of_subset_right (hsub l hl)
        (h.disj _ (hlt k hk) _ (hlt l hl) hkl'))
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := h.cover x hx
    rcases lt_trichotomy k i with hki | rfl | hki
    · exact ⟨k, by omega, by rw [ins_lt hki]; exact hxk⟩
    · by_cases hx1 : x ∈ Y₁
      · exact ⟨k, by omega, by rw [ins_self]; exact hx1⟩
      · exact ⟨k + 1, by omega, by rw [ins_succ, hY₂]; exact Finset.mem_sdiff.mpr ⟨hxk, hx1⟩⟩
    · exact ⟨k + 1, by omega, by rw [ins_gt (by omega)]; simpa using hxk⟩
  · intro k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [ins_lt hki, ins_lt hki]; exact h.memA k (by omega)
    · rw [ins_self, ins_self]; exact ha
    · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
      · rw [ins_gt hki', ins_gt hki']; exact h.memA _ (by omega)
      · have : k = i + 1 := by omega
        subst this; rw [ins_succ, ins_succ]; exact hg'
  · intro k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [ins_lt hki, ins_lt hki]; exact h.memB k (by omega)
    · rw [ins_self, ins_self]; exact hg
    · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
      · rw [ins_gt hki', ins_gt hki']; exact h.memB _ (by omega)
      · have : k = i + 1 := by omega
        subst this; rw [ins_succ, ins_succ]; exact hb
  · intro k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [ins_lt hki, ins_lt hki]; exact h.ab k (by omega)
    · rw [ins_self, ins_self]; exact hag
    · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
      · rw [ins_gt hki', ins_gt hki']; exact h.ab _ (by omega)
      · have : k = i + 1 := by omega
        subst this; rw [ins_succ, ins_succ]; exact hgb
  · intro k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [ins_lt hki, ins_lt hki, ins_lt hki]; exact h.cut k (by omega)
    · rw [ins_self, ins_self, ins_self]; exact hc₁
    · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
      · rw [ins_gt hki', ins_gt hki', ins_gt hki']; exact h.cut _ (by omega)
      · have : k = i + 1 := by omega
        subst this; rw [ins_succ, ins_succ, ins_succ]; exact hc₂
  · intro k hk
    rcases lt_trichotomy (k + 1) i with hki | hki | hki
    · rw [ins_lt (by omega), ins_lt hki]; exact h.link k (by omega)
    · subst hki
      rw [ins_lt (by omega : k < k + 1), ins_self]
      exact h.link k (by omega)
    · rcases lt_trichotomy k i with hk' | rfl | hk'
      · omega
      · rw [ins_self, ins_succ]
      · rcases Nat.lt_or_ge (i + 1) k with hki' | hki'
        · rw [ins_gt hki', ins_gt (by omega)]
          have := h.link (k - 1) (by omega)
          rwa [show k - 1 + 1 = k + 1 - 1 by omega] at this
        · have : k = i + 1 := by omega
          subst this
          rw [ins_succ, ins_gt (by omega), show i + 1 + 1 - 1 = i + 1 by omega]
          exact h.link i (by omega)
  · have hm := h.two_le
    rcases Nat.lt_or_ge i (m - 1) with hi' | hi'
    · rw [show m + 1 - 1 = m by omega, ins_gt (by omega)]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [ins_self]; exact h.close
      · rw [ins_lt hi0]; exact h.close
    · have : i = m - 1 := by omega
      subst this
      rw [show m + 1 - 1 = m - 1 + 1 by omega, ins_succ]
      rcases Nat.eq_zero_or_pos (m - 1) with h0 | hi0
      · omega
      · rw [ins_lt hi0]; exact h.close

end Frame

end GraphPuzzles.EvenCycles
