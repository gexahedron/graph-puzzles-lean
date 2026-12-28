module

public import GraphPuzzles.FrankNonStrong.RepairHexOmit

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Types of the vertices of a rim

A vertex of the rim that is not an anchor has exactly one type; mates have different types; and
reversing the direction exchanges the types.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The reversed reading: `ρ i = r k` exactly if `i + k` is a multiple of `n`. -/
theorem Frame.rev_eq {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) (i k : ℕ) : r (n - i % n) = r k ↔ (i + k) % n = 0 := by
  have hn : 0 < n := by have := F.three; omega
  have h1 := Nat.mod_lt i hn
  rw [F.inj]
  have h2 : (i + k) % n = (i % n + k) % n := (Nat.mod_add_mod i n k).symm
  rw [h2]
  constructor
  · intro h
    have h3 : i % n + (n - i % n) ≡ i % n + k [MOD n] := Nat.ModEq.add_left _ h
    rw [show i % n + (n - i % n) = n by omega] at h3
    have h4 : n % n = (i % n + k) % n := h3
    rw [← h4, Nat.mod_self]
  · intro h
    refine Nat.ModEq.add_left_cancel' (i % n) ?_
    change (i % n + (n - i % n)) % n = (i % n + k) % n
    rw [show i % n + (n - i % n) = n by omega, h, Nat.mod_self]

namespace Frame

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}

theorem card_sub (F : Frame G w C r n ed ou) : Fintype.card V - 1 = n := by rw [F.card]; rfl

/-- An odd distance to the mate. -/
theorem odd_of (F : Frame G w C r n ed ou) {i d : ℕ} (hd : d < n) (ho : Odd d)
    (hm : IsMate G w C (r i) (r (i + d))) : OddType G w C r i := by
  obtain ⟨l, rfl⟩ := ho
  exact ⟨l, by rw [F.card_sub]; exact hd, hm⟩

theorem even_of (F : Frame G w C r n ed ou) {i d : ℕ} (hd : d < n) (he : Even d)
    (hm : IsMate G w C (r i) (r (i + d))) : EvenType G w C r i := by
  obtain ⟨l, rfl⟩ := he
  refine ⟨l, ?_, by rw [F.card_sub]; omega, by rwa [two_mul]⟩
  by_contra h
  have : l = 0 := by omega
  subst this
  exact nbr_ne F.simple (mate_nbr hm) rfl

theorem exists_odd (F : Frame G w C r n ed ou) {i : ℕ} (h : OddType G w C r i) :
    ∃ d < n, Odd d ∧ IsMate G w C (r i) (r (i + d)) := by
  obtain ⟨l, hl, hm⟩ := h
  exact ⟨2 * l + 1, by rwa [F.card_sub] at hl, ⟨l, rfl⟩, hm⟩

theorem exists_even (F : Frame G w C r n ed ou) {i : ℕ} (h : EvenType G w C r i) :
    ∃ d < n, Even d ∧ 0 < d ∧ IsMate G w C (r i) (r (i + d)) := by
  obtain ⟨l, h0, hl, hm⟩ := h
  exact ⟨2 * l, by rwa [F.card_sub] at hl, even_two_mul l, by omega, hm⟩

theorem not_both (F : Frame G w C r n ed ou) {i : ℕ} (h : OddType G w C r i) :
    ¬ EvenType G w C r i := by
  intro h'
  obtain ⟨d, hd, ho, hm⟩ := F.exists_odd h
  obtain ⟨d', hd', he, -, hm'⟩ := F.exists_even h'
  have h1 := (F.inj _ _).mp (F.mate_unique hm hm')
  have h2 : d % n = d' % n := Nat.ModEq.add_left_cancel' i h1
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h2
  exact Nat.not_odd_iff_even.mpr he (h2 ▸ ho)

theorem odd_or_even (F : Frame G w C r n ed ou) {i : ℕ} (h : ¬ IsAnchor G w (r i)) :
    OddType G w C r i ∨ EvenType G w C r i := by
  have h3 := F.three
  obtain ⟨y, hy⟩ := F.exists_mate (F.ne i) h
  obtain ⟨k, hk, rfl⟩ := F.surj y hy.2.1
  have h1 : r k = r (i + (k + n - i % n) % n) := by
    rw [F.inj]
    have := Nat.mod_lt i (by omega : 0 < n)
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show i % n + (k + n - i % n) = k + n by omega,
      Nat.add_mod_right]
  have h2 := Nat.mod_lt (k + n - i % n) (by omega : 0 < n)
  rw [h1] at hy
  rcases Nat.even_or_odd ((k + n - i % n) % n) with h4 | h4
  · exact .inr (F.even_of h2 h4 hy)
  · exact .inl (F.odd_of h2 h4 hy)

theorem odd_congr (F : Frame G w C r n ed ou) {i k : ℕ} (h : r i = r k)
    (ho : OddType G w C r i) : OddType G w C r k := by
  obtain ⟨d, hd, ho, hm⟩ := F.exists_odd ho
  rw [h, F.add_congr h d] at hm
  exact F.odd_of hd ho hm

theorem even_congr (F : Frame G w C r n ed ou) {i k : ℕ} (h : r i = r k)
    (he : EvenType G w C r i) : EvenType G w C r k := by
  obtain ⟨d, hd, he, -, hm⟩ := F.exists_even he
  rw [h, F.add_congr h d] at hm
  exact F.even_of hd he hm

/-- Mates have different types. -/
theorem even_mate (F : Frame G w C r n ed ou) {i k : ℕ} (h : OddType G w C r i)
    (hm : IsMate G w C (r i) (r k)) : EvenType G w C r k := by
  obtain ⟨no, hno⟩ := F.odd
  obtain ⟨d, hd, ⟨l, hl⟩, hm'⟩ := F.exists_odd h
  have h1 := F.mate_unique hm hm'
  refine F.even_of (d := n - d) (by omega) ⟨no - l, by omega⟩ ?_
  rw [F.add_congr h1, show i + d + (n - d) = i + n by omega, F.per]
  exact mate_symm hm

theorem odd_mate (F : Frame G w C r n ed ou) {i k : ℕ} (h : EvenType G w C r i)
    (hm : IsMate G w C (r i) (r k)) : OddType G w C r k := by
  obtain ⟨no, hno⟩ := F.odd
  obtain ⟨d, hd, ⟨l, hl⟩, h0, hm'⟩ := F.exists_even h
  have h1 := F.mate_unique hm hm'
  refine F.odd_of (d := n - d) (by omega) ⟨no - l, by omega⟩ ?_
  rw [F.add_congr h1, show i + d + (n - d) = i + n by omega, F.per]
  exact mate_symm hm

/-- Two readings of the same rim in the same direction. -/
theorem odd_shift (F : Frame G w C r n ed ou) {ρ : ℕ → V} {i k : ℕ}
    (h : ∀ d < n, ρ (i + d) = r (k + d)) : OddType G w C ρ i ↔ OddType G w C r k := by
  have h3 := F.three
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  unfold OddType
  rw [F.card_sub]
  constructor <;> rintro ⟨l, hl, hm⟩ <;> refine ⟨l, hl, ?_⟩
  · rwa [h0, h _ hl] at hm
  · rwa [h0, h _ hl]

theorem even_shift (F : Frame G w C r n ed ou) {ρ : ℕ → V} {i k : ℕ}
    (h : ∀ d < n, ρ (i + d) = r (k + d)) : EvenType G w C ρ i ↔ EvenType G w C r k := by
  have h3 := F.three
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  unfold EvenType
  rw [F.card_sub]
  constructor <;> rintro ⟨l, hl0, hl, hm⟩ <;> refine ⟨l, hl0, hl, ?_⟩
  · rwa [h0, h _ hl] at hm
  · rwa [h0, h _ hl]

/-- Reversing the direction exchanges the types: here `ρ (i + d) = r (k + (n - d))`. -/
theorem rev_types (F : Frame G w C r n ed ou) {ρ : ℕ → V} {i k : ℕ}
    (h : ∀ d ≤ n, ρ (i + d) = r (k + (n - d))) :
    (OddType G w C r k → EvenType G w C ρ i) ∧ (EvenType G w C r k → OddType G w C ρ i) := by
  obtain ⟨no, hno⟩ := F.odd
  have h0 := h 0 (by omega)
  rw [Nat.add_zero, Nat.sub_zero, F.per] at h0
  constructor
  · intro ho
    obtain ⟨d, hd, ⟨l, hl⟩, hm⟩ := F.exists_odd ho
    refine ⟨no - l, by omega, by rw [F.card_sub]; omega, ?_⟩
    rw [h0, h _ (by omega), show n - 2 * (no - l) = d by omega]
    exact hm
  · intro he
    obtain ⟨d, hd, ⟨l, hl⟩, hd0, hm⟩ := F.exists_even he
    refine ⟨no - l, by rw [F.card_sub]; omega, ?_⟩
    rw [h0, h _ (by omega), show n - (2 * (no - l) + 1) = d by omega]
    exact hm

end Frame

end Repair
end FrankNonStrong
end GraphPuzzles
