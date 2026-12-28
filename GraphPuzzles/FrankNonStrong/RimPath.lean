module

public import GraphPuzzles.FrankNonStrong.RimFlow
public import GraphPuzzles.FrankPermutation.OddnessMain

@[expose] public section

/-!
# The Hamilton path test

Lemma 5.2 of *Graph Puzzles IV.10*, with its first paragraph as a separate statement.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A Hamilton path of a snark with `N` vertices, with its edges `p i` from `q i` to `q (i + 1)`. -/
structure HP (G : LoopMultigraph V E) (q : ℕ → V) (p : ℕ → E) (N : ℕ) : Prop where
  card : N = Fintype.card V
  even : Even N
  six : 6 ≤ N
  inj : ∀ i < N, ∀ j < N, q i = q j → i = j
  surj : ∀ x, ∃ i < N, q i = x
  joins : ∀ i, i + 1 < N → G.Joins (p i) (q i) (q (i + 1))

theorem exists_HP (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) {q : ℕ → V}
    (hq : IsHamiltonPath G q) : ∃ p, HP G q p (Fintype.card V) := by
  obtain ⟨h1, h2⟩ := six_le hB hG
  obtain ⟨h3, h4⟩ := hq
  have h5 : ∀ i, ∃ e, i + 1 < Fintype.card V → G.Joins e (q i) (q (i + 1)) := by
    intro i
    by_cases h : i + 1 < Fintype.card V
    · obtain ⟨e, he⟩ := h4 i h
      exact ⟨e, fun _ ↦ he⟩
    · obtain ⟨e, -⟩ := h4 0 (by omega)
      exact ⟨e, fun h' ↦ absurd h' h⟩
  choose p hp using h5
  refine ⟨p, rfl, h1, h2, ?_, ?_, hp⟩
  · have h6 : Set.InjOn q (Finset.range (Fintype.card V)) := by
      rw [← Finset.card_image_iff, h3, Finset.card_univ, Finset.card_range]
    intro i hi j hj h
    exact h6 (by simpa using hi) (by simpa using hj) h
  · intro x
    have h7 := Finset.mem_univ x
    rw [← h3] at h7
    simpa using h7

namespace HP

variable {q : ℕ → V} {p : ℕ → E} {N : ℕ}

/-- The edges of the path at `q k`. -/
theorem at_path (c : HP G q p N) {i k : ℕ} (hi : i + 1 < N) (hk : k < N) :
    AtVertex G (p i) (q k) ↔ k = i ∨ k = i + 1 := by
  rw [at_joins (c.joins i hi)]
  constructor
  · rintro (h | h)
    · exact .inl (c.inj _ hk _ (by omega) h)
    · exact .inr (c.inj _ hk _ hi h)
  · rintro (rfl | rfl) <;> simp

theorem p_inj (c : HP G q p N) {i j : ℕ} (hi : i + 1 < N) (hj : j + 1 < N) (h : p i = p j) :
    i = j := by
  have h1 := (c.at_path hi (by omega : i < N)).2 (.inl rfl)
  have h2 := (c.at_path hi hi).2 (.inr rfl)
  rw [h, c.at_path hj (by omega)] at h1 h2
  omega

theorem eq_p (hs : G.IsSimple) (c : HP G q p N) {i : ℕ} (hi : i + 1 < N) {e : E}
    (h : G.Joins e (q i) (q (i + 1))) : e = p i := joins_inj hs h (c.joins i hi)

/-- The degree in a set of path edges with indices satisfying `Q`. -/
theorem deg_path (hs : G.IsSimple) (c : HP G q p N) (Q : ℕ → Prop) [DecidablePred Q] (F : Finset E)
    (hF : ∀ e, e ∈ F ↔ ∃ i, i + 1 < N ∧ Q i ∧ e = p i) {k : ℕ} (hk : k < N) :
    G.degreeIn F (q k) = (if k + 1 < N ∧ Q k then 1 else 0) +
      if 0 < k ∧ Q (k - 1) then 1 else 0 := by
  have h1 : F.filter (fun e ↦ AtVertex G e (q k)) =
      (if k + 1 < N ∧ Q k then {p k} else ∅) ∪ if 0 < k ∧ Q (k - 1) then {p (k - 1)} else ∅ := by
    ext e
    rw [Finset.mem_filter, hF, Finset.mem_union]
    constructor
    · rintro ⟨⟨i, hi, hQ, rfl⟩, h⟩
      rcases (c.at_path hi hk).1 h with rfl | rfl
      · left; simp [hi, hQ]
      · right; simp [hQ]
    · rintro (h | h)
      · split_ifs at h with h2
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨⟨k, h2.1, h2.2, rfl⟩, (c.at_path h2.1 hk).2 (.inl rfl)⟩
        · simp at h
      · split_ifs at h with h2
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨⟨k - 1, by omega, h2.2, rfl⟩, (c.at_path (by omega) hk).2 (.inr (by omega))⟩
        · simp at h
  rw [degIn_eq hs, h1, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with h2 h3 <;> simp
    exact fun h ↦ by have := c.p_inj h2.1 (by omega) h; omega

end HP

/-- **Proof of Lemma 5.2, first paragraph.** -/
theorem hamPathFactor_core (hB : SnarkBasicStatement.{u, v}) :
    HamPathFactorStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG q hq
  have hs := hG.simple
  obtain ⟨p, c⟩ := exists_HP hB hG hq
  obtain ⟨m, hm⟩ := c.even
  have h6 := c.six
  set N := Fintype.card V with hN
  let J : Finset E := Finset.univ.filter fun e ↦ ∃ i, i + 1 < N ∧ Even i ∧ e = p i
  let T : Finset E := Finset.univ.filter fun e ↦ ∃ i, i + 1 < N ∧ Odd i ∧ e = p i
  have hJ : ∀ e, e ∈ J ↔ ∃ i, i + 1 < N ∧ Even i ∧ e = p i := fun e ↦ by simp [J]
  have hT : ∀ e, e ∈ T ↔ ∃ i, i + 1 < N ∧ Odd i ∧ e = p i := fun e ↦ by simp [T]
  have hJd : ∀ x, G.degreeIn J x = 1 := by
    intro x
    obtain ⟨k, hk, rfl⟩ := c.surj x
    rw [c.deg_path hs Even J hJ hk]
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ (0 < k ∧ Even (k - 1)) := by
        rintro ⟨h1, a, ha⟩; obtain ⟨b, hb⟩ := h; omega
      have h2 : k + 1 < N := by obtain ⟨b, hb⟩ := h; omega
      simp [h1, h2, h]
    · have h1 : ¬ (k + 1 < N ∧ Even k) := fun h1 ↦ (Nat.not_even_iff_odd.2 h) h1.2
      have h2 : 0 < k ∧ Even (k - 1) := by
        obtain ⟨b, rfl⟩ := h; exact ⟨by omega, b, by omega⟩
      simp only [h1, h2, ↓reduceIte, and_self, zero_add]
  have hTd : ∀ k < N, G.degreeIn T (q k) = if k = 0 ∨ k = N - 1 then 0 else 1 := by
    intro k hk
    rw [c.deg_path hs Odd T hT hk]
    rcases Nat.even_or_odd k with h | h
    · have h1 : ¬ (k + 1 < N ∧ Odd k) := fun h1 ↦ (Nat.not_odd_iff_even.2 h) h1.2
      obtain ⟨b, hb⟩ := h
      by_cases h0 : k = 0
      · subst h0; simp
      · have h2 : 0 < k ∧ Odd (k - 1) := ⟨by omega, b - 1, by omega⟩
        have h3 : ¬ (k = 0 ∨ k = N - 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, and_self, zero_add]
    · have h1 : ¬ (0 < k ∧ Odd (k - 1)) := by
        rintro ⟨h1, a, ha⟩; obtain ⟨b, hb⟩ := h; omega
      obtain ⟨b, hb⟩ := h
      by_cases h0 : k = N - 1
      · have h2 : ¬ (k + 1 < N ∧ Odd k) := by omega
        have h3 : k = 0 ∨ k = N - 1 := .inr h0
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · have h2 : k + 1 < N ∧ Odd k := ⟨by omega, b, hb⟩
        have h3 : ¬ (k = 0 ∨ k = N - 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, and_self, add_zero]
  have hmiss : missed G T = {q 0, q (N - 1)} := by
    ext x
    obtain ⟨k, hk, rfl⟩ := c.surj x
    simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, hTd k hk, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      split_ifs at h with h1
      rcases h1 with rfl | rfl <;> simp
    · rintro (h | h)
      · have := c.inj _ hk _ (by omega) h
        simp [this]
      · have := c.inj _ hk _ (by omega) h
        simp [this]
  have hne : q 0 ≠ q (N - 1) := fun h ↦ by
    have := c.inj _ (by omega) _ (by omega) h
    omega
  have hTm : IsMatching G T := by
    intro x
    obtain ⟨k, hk, rfl⟩ := c.surj x
    rw [hTd k hk]
    split_ifs <;> omega
  have hcard : 2 * T.card + 2 = Fintype.card V := by
    have := Oddness.card_missed hTm
    rwa [hmiss, Finset.card_pair hne] at this
  have hdis : Disjoint T J := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨i, hi, hio, rfl⟩ := (hT e).1 h1
    obtain ⟨j, hj, hje, h⟩ := (hJ _).1 h2
    rw [c.p_inj hi hj h] at hio
    exact (Nat.not_even_iff_odd.2 hio) hje
  obtain ⟨-, h2, h3⟩ := Oddness.two_odd hG.cubic hG.uncolourable hTm hcard hdis hJd
  refine ⟨J, ?_, hJd, ?_, ?_⟩
  · intro e
    rw [hJ]
    constructor
    · rintro ⟨i, hi, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, by omega, ?_⟩
      rw [two_mul]
      exact c.joins _ hi
    · rintro ⟨i, hi, h⟩
      exact ⟨2 * i, hi, ⟨i, by omega⟩, c.eq_p hs hi h⟩
  · intro x
    have h4 := Iso.degreeIn_add_compl G J x
    rw [hJd, hG.cubic] at h4
    omega
  · obtain ⟨K, K', hKK, hodd⟩ := Finset.card_eq_two.1 h2
    have hK : K ∈ oddComponents G Jᶜ := by rw [hodd]; simp
    have hK' : K' ∈ oddComponents G Jᶜ := by rw [hodd]; simp
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (h3 K hK)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (h3 K' hK')
    have hxm : x ∈ K ∩ missed G T := by rw [hx]; simp
    have hym : y ∈ K' ∩ missed G T := by rw [hy]; simp
    rw [hmiss] at hxm hym
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hxm hym
    have hxy : x ≠ y := by
      rintro rfl
      refine hKK ?_
      rw [← (Fact.comp_eq_iff (Finset.mem_filter.1 hK).1 x).2 hxm.1,
        (Fact.comp_eq_iff (Finset.mem_filter.1 hK').1 x).2 hym.1]
    obtain ⟨hxK, rfl | rfl⟩ := hxm
    · refine ⟨K, K', hKK, hodd, hxK, ?_⟩
      obtain ⟨hyK, rfl | rfl⟩ := hym
      · exact absurd rfl hxy
      · exact hyK
    · refine ⟨K', K, hKK.symm, by rw [hodd, Finset.pair_comm], ?_, hxK⟩
      obtain ⟨hyK, rfl | rfl⟩ := hym
      · exact hyK
      · exact absurd rfl hxy

/-- The unit assignment that directs the path. -/
def pathU (G : LoopMultigraph V E) (q : ℕ → V) (p : ℕ → E) (N : ℕ) : E → ℤ :=
  fun e ↦ ∑ i ∈ Finset.range (N - 1), unitAt G (p i) (q i) e

namespace HP

variable {q : ℕ → V} {p : ℕ → E} {N : ℕ}

theorem div_pathU (hs : G.IsSimple) (c : HP G q p N) (v : V) :
    divergence G (pathU G q p N) v = (if v = q 0 then 1 else 0) - if v = q (N - 1) then 1 else 0 := by
  unfold pathU
  rw [div_sum hs, ← Finset.sum_range_sub' (fun i ↦ if v = q i then (1 : ℤ) else 0) (N - 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact div_unit hs (c.joins i (by omega)) v

theorem pathU_off {e : E} (he : ∀ i, i + 1 < N → e ≠ p i) :
    pathU G q p N e = 0 := by
  unfold pathU
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have := he i (by omega)
  simp [unitAt, this]

theorem value_pathU (hs : G.IsSimple) (c : HP G q p N) {i : ℕ} (hi : i + 1 < N) (v : V) :
    valueAt G (pathU G q p N) (p i) v =
      (if v = q i then 1 else 0) - if v = q (i + 1) then 1 else 0 := by
  unfold pathU
  rw [value_sum, Finset.sum_eq_single i, value_unit hs (c.joins i hi)]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    exact value_unit_ne _ (fun h ↦ hji (c.p_inj hi (by omega) h).symm) v
  · intro h
    rw [Finset.mem_range] at h
    omega

theorem pathU_on (hs : G.IsSimple) (c : HP G q p N) {i : ℕ} (hi : i + 1 < N) :
    pathU G q p N (p i) = 1 ∨ pathU G q p N (p i) = -1 := by
  have h1 := c.value_pathU hs hi (q i)
  have h2 : q i ≠ q (i + 1) := joins_ne hs (c.joins i hi)
  simp only [↓reduceIte, h2, sub_zero] at h1
  rcases value_abs (G := G) (at_iff.2 ⟨_, c.joins i hi⟩) (pathU G q p N) with h | h <;> omega

end HP

end Rim
end FrankNonStrong
end GraphPuzzles
