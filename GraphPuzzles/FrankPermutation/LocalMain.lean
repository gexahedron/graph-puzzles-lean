module

public import GraphPuzzles.FrankPermutation.LocalBasic

@[expose] public section

/-!
# A usable step gives a matching

Proposition 10.1 of *Graph Puzzles IV.9* (`bm:prop:local`), assembled from the lists of the path
(Section 10), the corrections (Section 11), Lemma 8.3 and the path rule.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Local

open PM

/-- The path rule for one of the two paths with corrected signs. -/
lemma hasMatching_of (hRule : RuleStatement) (hLists : ListsStatement) {n : ℕ}
    {π : Equiv.Perm (Fin n)} {D : StepData n} (hn : 3 ≤ n) (hR : Rims π D.α D.β) (hD : D.IsGrid)
    (x : Fin n) {a N : ℕ} (hN : 1 ≤ N) {X : Finset PM} (hX : X = full a N ∨ X = trim a N)
    (hinj : Set.InjOn (D.lb x) X) {eA eB : PM → ℤ} {δ : PM → ℤˣ}
    (hA : ∀ z, eA z = -1 ∨ eA z = 0 ∨ eA z = 1) (hB : ∀ z, eB z = -1 ∨ eB z = 0 ∨ eB z = 1)
    (wA : D.WinA x X (D.repA x eA)) (wB : D.WinB x X (D.repB x eB))
    (lA : ListOK X (D.repA x eA) HPair (eff eA δ))
    (lB : ListOK X (D.repB x eB) VPair (eff eB δ)) : HasMatching π := by
  have hok : ∀ z ∈ X, z.Ok := by
    rcases hX with rfl | rfl
    exacts [fun z ↦ ok_full, fun z ↦ ok_trim]
  have hcard : 2 ≤ X.card := by
    rcases hX with rfl | rfl
    · rw [card_full]; omega
    · rw [card_trim hN]; omega
  have hm : D.HH * D.p + 1 ≤ (D.m : ℤ) := by
    simp only [StepData.HH, StepData.m]
    push_cast
    nlinarith [Int.natCast_nonneg D.q]
  obtain ⟨rA, rB⟩ := hLists n D hD x X hok hcard hinj eA eB δ hA hB
    ⟨(D.hl x : ℤ) - D.HH * D.p - 1, fun z hz ↦ by
      have := wA z hz
      constructor <;> linarith [this.1, this.2]⟩
    ⟨D.Z x 1, fun z hz ↦ wB z hz⟩ lA lB
  exact hRule PM n π D.α D.β hn hR X (D.lb x) HPair VPair _ hinj
    (fun _ _ _ _ h ↦ lb_H D x h) (fun _ _ _ _ h ↦ lb_V D x h)
    (fun y _ z _ w _ ↦ HPair_chain y z w) (fun y _ z _ w _ ↦ VPair_chain y z w)
    (pairCount_add hN hX) rA rB

lemma noShift_mem (z : PM) : noShift z = -1 ∨ noShift z = 0 ∨ noShift z = 1 := by
  simp [noShift]

lemma leftShift_mem (z : PM) : leftShift z = -1 ∨ leftShift z = 0 ∨ leftShift z = 1 := by
  unfold leftShift
  split_ifs <;> simp

lemma leftShiftV_mem (k : ℕ) (z : PM) :
    leftShiftV k z = -1 ∨ leftShiftV k z = 0 ∨ leftShiftV k z = 1 := by
  unfold leftShiftV
  split_ifs <;> simp

lemma lastShift_mem (k : ℕ) (z : PM) :
    lastShift k z = -1 ∨ lastShift k z = 0 ∨ lastShift k z = 1 := by
  unfold lastShift
  split_ifs <;> simp

/-- The left staircase has at least one step. -/
lemma one_le_a {n : ℕ} {D : StepData n} (hD : D.IsGrid) {x : Fin n} {a : ℕ}
    (h : D.LeftShort x a) : 1 ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · have h1 := h.stop
    have h2 := hD.valid.hl_le x
    simp only [StepData.leftW, StepData.dd, Finset.range_zero, Finset.sum_empty] at h1
    omega
  · exact h0

/-- The abscissas of the path are at most `q`. -/
lemma px_le {n : ℕ} {D : StepData n} {x : Fin n} {a N : ℕ} (h : D.X x N ≤ D.q) :
    ∀ z ∈ full a N, D.px x z ≤ D.q := by
  intro z hz
  cases z <;> simp only [StepData.px, V_mem, W_mem] at hz ⊢
  · omega
  · omega
  · have := X_mono D x hz.2
    omega
  · have := X_mono D x hz.2
    omega

/-- The ordinates of the full path. -/
lemma py_full {n : ℕ} {D : StepData n} {x : Fin n} {a N c : ℕ} (hZ : D.Z x a ≤ c)
    (hY : D.Y x N ≤ c) : ∀ z ∈ full a N, D.py x z ≤ c := by
  intro z hz
  cases z <;> simp only [StepData.py, U_mem, P_mem, V_mem, W_mem] at hz ⊢
  · have := Z_mono D x hz
    omega
  · have := Z_mono D x hz.2
    omega
  · rename_i i
    have := Y_mono D x (show i - 1 ≤ N by omega)
    omega
  · have := Y_mono D x hz.2
    omega

/-- The ordinates of the path that ends with `V_N`. -/
lemma py_trim {n : ℕ} {D : StepData n} {x : Fin n} {a N c : ℕ} (hZ : D.Z x a ≤ c)
    (hY : D.Y x (N - 1) ≤ c) : ∀ z ∈ trim a N, D.py x z ≤ c := by
  intro z hz
  rw [mem_trim] at hz
  cases z <;> simp only [StepData.py, U_mem, P_mem, V_mem, W_mem, ne_eq, W.injEq] at hz ⊢
  · have := Z_mono D x hz.2
    omega
  · have := Z_mono D x hz.2.2
    omega
  · rename_i i
    have := Y_mono D x (show i - 1 ≤ N - 1 by omega)
    omega
  · rename_i i
    have := Y_mono D x (show i ≤ N - 1 by omega)
    omega

/-- The condition `Φ(N) = N` does not depend on the shift of `W_N`. -/
lemma phiFixed_shift {n : ℕ} {D : StepData n} {x : Fin n} {a N : ℕ} {rB : PM → ℤ}
    (h : PhiFixed a N (D.repA x noShift) rB) : PhiFixed a N (D.repA x (lastShift N)) rB := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j, h1, h2, h3, fun i hi ↦ ?_⟩
  have e1 : D.repA x (lastShift N) (U j) = D.repA x noShift (U j) := by
    simp [StepData.repA, lastShift, noShift]
  have e2 : D.repA x (lastShift N) (rt i) = D.repA x noShift (rt i) := by
    have : rt i ≠ W N := by
      unfold rt
      split_ifs
      · simp
      · simp only [ne_eq, W.injEq]
        omega
    simp [StepData.repA, lastShift, noShift, this]
  rw [e1, e2]
  exact h4 i hi

/-- **Proposition 10.1** (`bm:prop:local`). -/
theorem localStatement (hRule : RuleStatement) (hLists : ListsStatement)
    (hInit : PathInitialStatement) (hHor : PathHorizontalStatement)
    (hVer : PathVerticalStatement) (hOne : SignsOneStatement) (hTwo : SignsTwoStatement)
    (hFixed : SignsFixedStatement) (hTrim : SignsTrimmedStatement) : LocalStatement := by
  intro n π D hn hR hD x ⟨a, k, hu⟩
  rcases hu with ⟨hL, hS, hY⟩ | hu | hu
  · -- case (i): the initial path
    have ha := one_le_a hD hL
    have hN : 1 ≤ k - 1 := by
      by_contra h0
      have h1 : k - 1 = 0 := by omega
      simp [h1, StepData.Y] at hY
    have hb : D.X x (k - 1) ≤ D.q ∧ D.Y x (k - 1) ≤ D.p := by
      rcases hS with h | h
      · exact ⟨h.width_before, h.rise_before⟩
      · exact ⟨(X_mono D x (Nat.sub_le k 1)).trans h.width, h.rise_before⟩
    obtain ⟨inj, wA, wB, lA, lB, fB, -, fA⟩ := hInit n D hD x a (k - 1) _ hL hN (Or.inl rfl)
      (px_le hb.1) (py_full hL.rise.le hb.2)
    obtain ⟨δ, dA, dB⟩ := hOne a (k - 1) _ _ ha hN lA (fA rfl hY) lB fB
    exact hasMatching_of hRule hLists hn hR hD x hN (Or.inl rfl) inj noShift_mem leftShift_mem
      wA wB dA dB
  · -- case (ii): the initial path followed by `V_k`
    have ha := one_le_a hD hu.1
    obtain ⟨hk, inj, wA, wB, lA, lB, fA, h1, h2⟩ := hHor n D hD x a k hu
    obtain ⟨δ, dA, dB⟩ := hTwo a k _ _ ha hk lA fA lB h1 h2
    exact hasMatching_of hRule hLists hn hR hD x (by omega) (Or.inr rfl) inj noShift_mem
      (leftShiftV_mem k) wA wB dA dB
  · -- case (iii)
    have ha := one_le_a hD hu.1
    obtain ⟨hk, inj, wA, wB, lA, lB, fA, fB, h1, h2⟩ := hVer n D hD x a k hu
    by_cases hphi : PhiFixed a k (D.repA x (lastShift k)) (D.repB x leftShift)
    · obtain ⟨δ, dA, dB⟩ := hFixed a k _ _ ha hk lA fA h1 h2 lB fB hphi
      exact hasMatching_of hRule hLists hn hR hD x (by omega) (Or.inl rfl) inj (lastShift_mem k)
        leftShift_mem wA wB dA dB
    · obtain ⟨hL, hS, hY⟩ := hu
      obtain ⟨inj, wA, wB, lA, lB, fB, fA, -⟩ := hInit n D hD x a k (trim a k) hL (by omega)
        (Or.inr ⟨hk, rfl⟩) (fun z hz ↦ px_le hS.width z (mem_trim.1 hz).2)
        (py_trim hL.rise.le hS.rise_before)
      obtain ⟨δ, dA, dB⟩ := hTrim a k _ _ ha hk lA (fA (py_trim le_rfl hY)) lB fB
        (fun h ↦ hphi (phiFixed_shift h))
      exact hasMatching_of hRule hLists hn hR hD x (by omega) (Or.inr rfl) inj noShift_mem
        leftShift_mem wA wB dA dB

end Local
end FrankPermutation
end GraphPuzzles
