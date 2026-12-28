module

public import GraphPuzzles.FrankNonStrong.RimOdd
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Two circuits of the same odd length joined by a perfect matching

The arithmetic at the end of the proof of Theorem 5.1 of *Graph Puzzles IV.10*.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- `a` and `b` read two disjoint circuits of length `k`; `M` is the relation "joined by an edge of
the perfect matching"; every odd circuit has length at least `k`, and none has length four. -/
structure TwoCyc (G : LoopMultigraph V E) (M : V → V → Prop) (a b : ℕ → V) (k : ℕ) : Prop where
  odd : Odd k
  big : 19 ≤ k
  ia : ∀ i j, a i = a j ↔ i % k = j % k
  ib : ∀ i j, b i = b j ↔ i % k = j % k
  ab : ∀ i j, a i ≠ b j
  sa : ∀ i, IsNbr G (a i) (a (i + 1))
  sb : ∀ i, IsNbr G (b i) (b (i + 1))
  ma : ∀ i, ∃ j, M (a i) (b j)
  mb : ∀ j, ∃ i, M (b j) (a i)
  nbr : ∀ x y, M x y → IsNbr G x y
  symm : ∀ x y, M x y → M y x
  uniq : ∀ x y z, M x y → M x z → y = z
  long : ∀ (L : ℕ) (s : ℕ → V), CycSeq G s L → Odd L → k ≤ L
  four : ∀ x y z t : V, x ≠ z → y ≠ t → IsNbr G x y → IsNbr G y z → IsNbr G z t → IsNbr G t x →
    False

namespace TwoCyc

variable {M : V → V → Prop} {a b : ℕ → V} {k : ℕ}

theorem swap (p : TwoCyc G M a b k) : TwoCyc G M b a k :=
  ⟨p.odd, p.big, p.ib, p.ia, fun i j h ↦ p.ab j i h.symm, p.sb, p.sa, p.mb, p.ma, p.nbr, p.symm,
    p.uniq, p.long, p.four⟩

theorem ia' (p : TwoCyc G M a b k) (i j : ℕ) : a i = a j ↔ (i : ZMod k) = j := by
  rw [p.ia, ZMod.natCast_eq_natCast_iff']

theorem ib' (p : TwoCyc G M a b k) (i j : ℕ) : b i = b j ↔ (i : ZMod k) = j := by
  rw [p.ib, ZMod.natCast_eq_natCast_iff']

/-- The circuit that an even path of `b`, two edges of the matching and an edge form. -/
theorem core (p : TwoCyc G M a b k) {x y : V} (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (hxy : IsNbr G x y) (hne : x ≠ y) {j m : ℕ} (h1 : M x (b j)) (h2 : M y (b (j + m)))
    (hm : Even m) (hmk : m < k) : k ≤ m + 3 := by
  let s : ℕ → V := fun t ↦ if t ≤ m then b (j + t) else if t = m + 1 then y else x
  have s1 : ∀ t ≤ m, s t = b (j + t) := fun t ht ↦ by simp only [s, ht, ↓reduceIte]
  have s2 : s (m + 1) = y := by
    simp only [s, show ¬ m + 1 ≤ m by omega, ↓reduceIte]
  have s3 : s (m + 2) = x := by
    simp only [s, show ¬ m + 2 ≤ m by omega, show ¬ m + 2 = m + 1 by omega, ↓reduceIte]
  have hinj : ∀ t ≤ m, ∀ t' ≤ m, b (j + t) = b (j + t') → t = t' := by
    intro t ht t' ht' h
    have h3 := Nat.ModEq.add_left_cancel' j ((p.ib _ _).1 h)
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  refine p.long (m + 3) s ⟨by omega, ?_, ?_, ?_⟩ ?_
  · intro t ht t' ht' h
    have c1 : t ≤ m ∨ t = m + 1 ∨ t = m + 2 := by omega
    have c2 : t' ≤ m ∨ t' = m + 1 ∨ t' = m + 2 := by omega
    rcases c1 with h3 | rfl | rfl <;> rcases c2 with h4 | rfl | rfl
    · rw [s1 t h3, s1 t' h4] at h
      exact hinj t h3 t' h4 h
    · rw [s1 t h3, s2] at h
      exact absurd h.symm (hy _)
    · rw [s1 t h3, s3] at h
      exact absurd h.symm (hx _)
    · rw [s1 t' h4, s2] at h
      exact absurd h (hy _)
    · rfl
    · rw [s2, s3] at h
      exact absurd h.symm hne
    · rw [s1 t' h4, s3] at h
      exact absurd h (hx _)
    · rw [s2, s3] at h
      exact absurd h hne
    · rfl
  · intro i hi
    have c1 : i < m ∨ i = m ∨ i = m + 1 := by omega
    rcases c1 with h3 | rfl | rfl
    · rw [s1 i (by omega), s1 (i + 1) (by omega), ← add_assoc]
      exact p.sb _
    · rw [s1 i le_rfl, s2]
      exact p.nbr _ _ (p.symm _ _ h2)
    · rw [s2, s3]
      exact anchor_symm hxy
  · rw [show m + 3 - 1 = m + 2 by omega, s3, s1 0 (by omega), add_zero]
    exact p.nbr _ _ h1
  · obtain ⟨l, rfl⟩ := hm
    exact ⟨l + 1, by omega⟩

/-- The vertices matched with adjacent vertices have distance three. -/
theorem step3 (p : TwoCyc G M a b k) {i j j' : ℕ} (h : M (a i) (b j))
    (h' : M (a (i + 1)) (b j')) : (j' : ZMod k) = j + 3 ∨ (j' : ZMod k) = j - 3 := by
  have hk := p.big
  have hk0 : NeZero k := ⟨by omega⟩
  have hne : a i ≠ a (i + 1) := by
    intro h1
    have h3 := Nat.ModEq.add_left_cancel' i ((p.ia (i + 0) (i + 1)).1 h1)
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega
  have hbne : b j ≠ b j' := fun h1 ↦ by
    rw [← h1] at h'
    exact hne (p.uniq _ _ _ (p.symm _ _ h) (p.symm _ _ h'))
  obtain ⟨d, hdk, hd⟩ : ∃ d < k, (d : ZMod k) = j' - j :=
    ⟨((j' : ZMod k) - j).val, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    refine hbne ((p.ib' _ _).2 ?_)
    rw [Nat.cast_zero] at hd
    exact (sub_eq_zero.1 hd.symm).symm
  have e1 : b (j + d) = b j' := by
    rw [p.ib', Nat.cast_add, hd]; ring
  have e2 : b (j' + (k - d)) = b j := by
    rw [p.ib', Nat.cast_add, Nat.cast_sub hdk.le, hd, ZMod.natCast_self]; ring
  have hfour : ∀ {u u' : V}, IsNbr G u u' → ∀ q, M u (b q) → M u' (b (q + 1)) →
      (∀ t, u ≠ b t) → (∀ t, u' ≠ b t) → False := by
    intro u u' huu q h1 h2 h3 h4
    exact p.four u u' (b (q + 1)) (b q) (h3 _) (h4 _) huu (p.nbr _ _ h2) (anchor_symm (p.sb q))
      (anchor_symm (p.nbr _ _ h1))
  obtain ⟨K, hK⟩ := p.odd
  rcases Nat.even_or_odd d with he | ho
  · have h1 := p.core (p.ab i) (p.ab (i + 1)) (p.sa i) hne h (by rwa [e1]) he hdk
    obtain ⟨c, hc⟩ := he
    have h2 : k - d = 1 ∨ k - d = 3 := by omega
    rcases h2 with h2 | h2
    · exfalso
      rw [h2] at e2
      exact hfour (anchor_symm (p.sa i)) j' h' (by rwa [e2]) (p.ab _) (p.ab _)
    · right
      have h3 : ((d + 3 : ℕ) : ZMod k) = 0 := by
        rw [show d + 3 = k by omega, ZMod.natCast_self]
      push_cast at h3
      rw [hd] at h3
      linear_combination h3
  · obtain ⟨c, hc⟩ := ho
    have h1 := p.core (p.ab (i + 1)) (p.ab i) (anchor_symm (p.sa i)) hne.symm h'
      (m := k - d) (by rwa [e2]) ⟨K - c, by omega⟩ (by omega)
    have h2 : d = 1 ∨ d = 3 := by omega
    rcases h2 with rfl | rfl
    · exact (hfour (p.sa i) j h (by rwa [e1]) (p.ab _) (p.ab _)).elim
    · left
      push_cast at hd
      linear_combination -hd

/-- Three steps on `a` move the partner by nine. -/
theorem step9 (p : TwoCyc G M a b k) {i j j' : ℕ} (h : M (a i) (b j)) (h' : M (a (i + 3)) (b j')) :
    (j' : ZMod k) = j + 9 ∨ (j' : ZMod k) = j - 9 := by
  have hk := p.big
  have hne2 : ∀ i, a i ≠ a (i + 2) := by
    intro i h1
    have h3 := Nat.ModEq.add_left_cancel' i ((p.ia (i + 0) (i + 2)).1 h1)
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega
  have hback : ∀ i j j', M (a i) (b j) → M (a (i + 2)) (b j') → (j : ZMod k) ≠ j' := by
    intro i j j' h1 h2 h3
    rw [← (p.ib' _ _).2 h3] at h2
    exact hne2 i (p.uniq _ _ _ (p.symm _ _ h1) (p.symm _ _ h2))
  obtain ⟨j₁, h1⟩ := p.ma (i + 1)
  obtain ⟨j₂, h2⟩ := p.ma (i + 2)
  have b1 := hback i _ _ h h2
  have b2 := hback (i + 1) _ _ h1 h'
  rcases p.step3 h h1 with e1 | e1 <;> rcases p.step3 h1 h2 with e2 | e2 <;>
    rcases p.step3 h2 h' with e3 | e3
  · left; rw [e3, e2, e1]; ring
  · exact (b2 (by rw [e3, e2]; ring)).elim
  · exact (b1 (by rw [e2, e1]; ring)).elim
  · exact (b1 (by rw [e2, e1]; ring)).elim
  · exact (b1 (by rw [e2, e1]; ring)).elim
  · exact (b1 (by rw [e2, e1]; ring)).elim
  · exact (b2 (by rw [e3, e2]; ring)).elim
  · right; rw [e3, e2, e1]; ring

theorem false (p : TwoCyc G M a b k) : False := by
  have hk := p.big
  have hsmall : ∀ m : ℕ, 0 < m → m < k → ((m : ℕ) : ZMod k) ≠ 0 := by
    intro m h1 h2 h3
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd h1 h3) (by omega)
  have h8 : (8 : ZMod k) ≠ 0 := by exact_mod_cast hsmall 8 (by omega) (by omega)
  have h10 : (10 : ZMod k) ≠ 0 := by exact_mod_cast hsmall 10 (by omega) (by omega)
  obtain ⟨j, h0⟩ := p.ma 0
  obtain ⟨i, h1⟩ := p.mb (j + 1)
  have h1' := p.symm _ _ h1
  rcases p.swap.step3 (p.symm _ _ h0) h1 with h2 | h2
  · have h3 : a i = a (0 + 3) := by
      rw [p.ia', h2]; push_cast; ring
    rw [h3] at h1'
    rcases p.step9 h0 h1' with h4 | h4
    · push_cast at h4
      exact h8 (by linear_combination -h4)
    · push_cast at h4
      exact h10 (by linear_combination h4)
  · have h3 : a (i + 3) = a 0 := by
      rw [p.ia', Nat.cast_add, h2]; push_cast; ring
    rcases p.step9 h1' (by rw [h3]; exact h0) with h4 | h4
    · push_cast at h4
      exact h10 (by linear_combination -h4)
    · push_cast at h4
      exact h8 (by linear_combination h4)

end TwoCyc

end Rim
end FrankNonStrong
end GraphPuzzles
