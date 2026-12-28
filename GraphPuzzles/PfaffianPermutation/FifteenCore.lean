module

public import GraphPuzzles.PfaffianPermutation.FifteenBasic

@[expose] public section

/-!
# The fifteen types: emptying the gaps

The combinatorial part of the proof of Lemma 8.1, for the positions `u x`, `v x` of the labels on
the two rows cut at the anchor `0`. The anchors have the positions `A 0, …, A 8` and
`B 0, …, B 8`, and `A 9 = B 9 = n`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Fifteen

variable {n : ℕ}

/-- The label at the position `a` of row `A` and `b` of row `B` lies in the gap between `A j` and
`A j'` with the position parity `s`, and in the gap between `B k` and `B k'` with the parity
`t`. -/
def Ty (A B : ℕ → ℕ) (j j' s k k' t a b : ℕ) : Prop :=
  A j < a ∧ a < A j' ∧ a % 2 = s ∧ B k < b ∧ b < B k' ∧ b % 2 = t

/-- The fifteen types of Table 1, in the order `p, P, d, q, e, Q, f, r, j, R, k, s, z, S, y`. -/
def Fif (A B : ℕ → ℕ) (a b : ℕ) : Prop :=
  Ty A B 3 4 0 6 7 1 a b ∨ Ty A B 3 4 1 6 7 0 a b ∨ Ty A B 6 7 1 4 5 1 a b ∨
  Ty A B 6 7 1 5 6 0 a b ∨ Ty A B 6 7 1 5 6 1 a b ∨ Ty A B 6 7 0 5 6 1 a b ∨
  Ty A B 6 7 0 6 7 0 a b ∨ Ty A B 7 8 0 4 5 1 a b ∨ Ty A B 7 8 1 4 5 1 a b ∨
  Ty A B 7 8 1 4 5 0 a b ∨ Ty A B 7 8 1 5 6 1 a b ∨ Ty A B 8 9 1 1 2 0 a b ∨
  Ty A B 8 9 1 6 7 1 a b ∨ Ty A B 8 9 0 1 2 1 a b ∨ Ty A B 8 9 0 4 5 0 a b

/-- The anchors on a row: increasing positions that alternate in parity. -/
def Anch (n : ℕ) (A : ℕ → ℕ) : Prop :=
  (A 0 = 0 ∧ A 9 = n) ∧
  (A 0 < A 1 ∧ A 1 < A 2 ∧ A 2 < A 3 ∧ A 3 < A 4 ∧ A 4 < A 5 ∧ A 5 < A 6 ∧ A 6 < A 7 ∧
    A 7 < A 8 ∧ A 8 < A 9) ∧
  (A 1 % 2 = 1 ∧ A 2 % 2 = 0 ∧ A 3 % 2 = 1 ∧ A 4 % 2 = 0 ∧ A 5 % 2 = 1 ∧ A 6 % 2 = 0 ∧
    A 7 % 2 = 1 ∧ A 8 % 2 = 0 ∧ A 9 % 2 = 1)

/-- The position `a` is the position of an anchor. -/
def At (A : ℕ → ℕ) (a : ℕ) : Prop :=
  a = A 0 ∨ a = A 1 ∨ a = A 2 ∨ a = A 3 ∨ a = A 4 ∨ a = A 5 ∨ a = A 6 ∨ a = A 7 ∨ a = A 8

/-- No label of the first type precedes a label of the second type on both rows. -/
def NoPair (A B : ℕ → ℕ) (u v : Fin n → ℕ) (j j' k k' : ℕ) (s t : ℕ) : Prop :=
  ∀ x x' : Fin n, Ty A B j j' s k k' t (u x) (v x) →
    Ty A B j j' (1 - s) k k' (1 - t) (u x') (v x') → u x < u x' → v x < v x' → False

/-- The hypotheses of the emptying argument. -/
structure Setup (A B : ℕ → ℕ) (u v : Fin n → ℕ) : Prop where
  hA : Anch n A
  hB : Anch n B
  uinj : ∀ x y, u x = u y → x = y
  vinj : ∀ x y, v x = v y → x = y
  usurj : ∀ k, k < n → ∃ x, u x = k
  vsurj : ∀ k, k < n → ∃ x, v x = k
  tyA : ∀ x, ¬ At A (u x) → Fif A B (u x) (v x)
  tyB : ∀ x, ¬ At B (v x) → Fif A B (u x) (v x)
  noP : NoPair A B u v 3 4 6 7 0 1
  noQ : NoPair A B u v 6 7 5 6 1 0
  noR : NoPair A B u v 7 8 4 5 0 1
  noS : NoPair A B u v 8 9 1 2 1 0
  noFZY : ∀ x₁ x₂ x₃ : Fin n, Ty A B 6 7 0 6 7 0 (u x₁) (v x₁) →
    Ty A B 8 9 1 6 7 1 (u x₂) (v x₂) → Ty A B 8 9 0 4 5 0 (u x₃) (v x₃) →
    v x₂ < v x₁ → u x₂ < u x₃ → False

variable {A B : ℕ → ℕ} {u v : Fin n → ℕ}

/-- No label has the type `y`. -/
theorem no_y (S : Setup A B u v) (x : Fin n) (hx : Ty A B 8 9 0 4 5 0 (u x) (v x)) : False := by
  obtain ⟨hA, hB, uinj, vinj, usurj, vsurj, tyA, tyB, noP, -, -, noS, noFZY⟩ := S
  unfold Anch at hA hB
  unfold At at tyA tyB
  obtain ⟨x0, h0⟩ := usurj (A 8 + 1) (by unfold Ty at hx; omega)
  have hux : u x0 < u x := by unfold Ty at hx; omega
  have t0 := tyA x0 (by unfold Ty at hx; omega)
  have hz : Ty A B 8 9 1 6 7 1 (u x0) (v x0) := by
    by_contra hz
    have hs : Ty A B 8 9 1 1 2 0 (u x0) (v x0) := by
      unfold Fif Ty at *; omega
    obtain ⟨w, hw⟩ := vsurj (v x0 + 1) (by unfold Ty at hs; omega)
    have hne : u w ≠ u x0 := fun e ↦ by rw [uinj _ _ e] at hw; omega
    have tw := tyB w (by unfold Ty at hs; omega)
    have hS : Ty A B 8 9 0 1 2 1 (u w) (v w) := by
      clear hz t0 hx tyA tyB
      unfold Fif Ty at *; omega
    exact noS x0 w hs hS (by unfold Ty at hS; omega) (by omega)
  clear t0
  obtain ⟨w, hw⟩ := vsurj (B 7 - 1) (by omega)
  have hwz : v x0 < v w := by unfold Ty at hz; omega
  have tw := tyB w (by unfold Ty at hz; omega)
  have hc : Ty A B 6 7 0 6 7 0 (u w) (v w) ∨ Ty A B 3 4 1 6 7 0 (u w) (v w) := by
    clear tyA tyB hx
    unfold Fif Ty at *; omega
  rcases hc with hf | hP
  · exact noFZY w x0 x hf hz hx hwz hux
  · obtain ⟨y, hy⟩ := usurj (u w - 1) (by unfold Ty at hP; omega)
    have ty := tyA y (by unfold Ty at hP; omega)
    have hne : v y ≠ v w := fun e ↦ by
      rw [vinj _ _ e] at hy; unfold Ty at hP; omega
    have hp : Ty A B 3 4 0 6 7 1 (u y) (v y) := by
      clear tyA tyB hx tw hz
      unfold Fif Ty at *; omega
    exact noP y w hp hP (by unfold Ty at hP; omega) (by unfold Ty at hp; omega)

/-- There are no outside labels. -/
theorem all_anchors (S : Setup A B u v) (x : Fin n) : At A (u x) := by
  have ny : ∀ y, ¬ Ty A B 8 9 0 4 5 0 (u y) (v y) := no_y S
  obtain ⟨hA, hB, uinj, vinj, usurj, vsurj, tyA, tyB, noP, noQ, noR, noS, -⟩ := S
  unfold Anch at hA hB
  unfold At at tyA tyB
  -- the gap `A8`
  have a8 : A 8 = A 7 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := usurj (A 7 + 1) (by omega)
    have tx := tyA x (by omega)
    have hr : Ty A B 7 8 0 4 5 1 (u x) (v x) := by unfold Fif Ty at *; omega
    obtain ⟨y, hy⟩ := vsurj (v x + 1) (by unfold Ty at hr; omega)
    have ty := tyB y (by unfold Ty at hr; omega)
    have hyx : u y ≠ u x := fun e ↦ by rw [uinj _ _ e] at hy; omega
    have := ny y
    have hR : Ty A B 7 8 1 4 5 0 (u y) (v y) := by
      clear tx tyA tyB ny
      unfold Fif Ty at *; omega
    exact noR x y hr hR (by unfold Ty at hR; omega) (by omega)
  -- the gap `B5`
  have b5 : B 5 = B 4 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := vsurj (B 4 + 2) (by omega)
    have tx := tyB x (by omega)
    have := ny x
    clear tyA tyB ny
    unfold Fif Ty at *; omega
  -- the gap `B2`
  have b2 : B 2 = B 1 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := vsurj (B 1 + 1) (by omega)
    have tx := tyB x (by omega)
    have hs : Ty A B 8 9 1 1 2 0 (u x) (v x) := by unfold Fif Ty at *; omega
    obtain ⟨y, hy⟩ := usurj (u x + 1) (by unfold Ty at hs; omega)
    have ty := tyA y (by unfold Ty at hs; omega)
    have hyx : v y ≠ v x := fun e ↦ by rw [vinj _ _ e] at hy; omega
    have hS : Ty A B 8 9 0 1 2 1 (u y) (v y) := by
      clear tx tyA tyB ny
      unfold Fif Ty at *; omega
    exact noS x y hs hS (by omega) (by unfold Ty at hS; omega)
  -- the gap `A9`
  have a9 : A 9 = A 8 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := usurj (A 8 + 2) (by omega)
    have tx := tyA x (by omega)
    clear tyA tyB ny
    unfold Fif Ty at *; omega
  -- the gap `B7`
  have b7 : B 7 = B 6 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := vsurj (B 6 + 1) (by omega)
    have tx := tyB x (by omega)
    have hp : Ty A B 3 4 0 6 7 1 (u x) (v x) := by unfold Fif Ty at *; omega
    obtain ⟨y, hy⟩ := usurj (u x + 1) (by unfold Ty at hp; omega)
    have ty := tyA y (by unfold Ty at hp; omega)
    have hyx : v y ≠ v x := fun e ↦ by rw [vinj _ _ e] at hy; omega
    have hP : Ty A B 3 4 1 6 7 0 (u y) (v y) := by
      clear tx tyA tyB ny
      unfold Fif Ty at *; omega
    exact noP x y hp hP (by omega) (by unfold Ty at hP; omega)
  -- the gap `B6`
  have b6 : B 6 = B 5 + 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := vsurj (B 5 + 1) (by omega)
    have tx := tyB x (by omega)
    have hq : Ty A B 6 7 1 5 6 0 (u x) (v x) := by unfold Fif Ty at *; omega
    obtain ⟨y, hy⟩ := usurj (u x + 1) (by unfold Ty at hq; omega)
    have ty := tyA y (by unfold Ty at hq; omega)
    have hyx : v y ≠ v x := fun e ↦ by rw [vinj _ _ e] at hy; omega
    have hQ : Ty A B 6 7 0 5 6 1 (u y) (v y) := by
      clear tx tyA tyB ny
      unfold Fif Ty at *; omega
    exact noQ x y hq hQ (by omega) (by unfold Ty at hQ; omega)
  by_contra hx
  have tx := tyA x hx
  unfold Fif Ty at tx
  omega

end Fifteen
end PfaffianPermutation
end GraphPuzzles
