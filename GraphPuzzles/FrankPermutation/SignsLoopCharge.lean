module

public import GraphPuzzles.FrankPermutation.SignsLoopPrefix

@[expose] public section

/-!
# The charges vanish

For a set of ordinary labels closed under the links of both lists the sum of the charges is zero,
by `LoopStatement`; so `ChargeStatement` gives the signs `ξ`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

open PM

variable {a N : ℕ} {rA rB : PM → ℤ} {cut : Prop}

/-- The numbers `π(j)` of (`bm:eq:pitau`). -/
theorem exists_pi (h : ListA a N (trim a N) rA) (hN : 1 ≤ N) (j : ℕ) :
    ∃ c, 1 ≤ j → j ≤ a → 1 ≤ c ∧ c ≤ N ∧ ∀ i < N, i < c ↔ rA (U j) < rA (rt i) := by
  obtain ⟨c, hc, hcut⟩ := exists_cut N (fun i ↦ rA (U j) < rA (rt i))
    fun i hi hlt ↦ hlt.trans (h.right i hi)
  refine ⟨c, fun hj hja ↦ ⟨?_, hc, hcut⟩⟩
  exact (hcut 0 hN).2 (A_lt_U0 h hN (by simp [hja]) (by simp; omega) (by simp))

/-- The numbers `τ(i)` of (`bm:eq:pitau`). -/
theorem exists_tau (h : ListB a N (trim a N) rB) (ha : 1 ≤ a) (i : ℕ) :
    ∃ c, 1 ≤ i → i ≤ N → 1 ≤ c ∧ c ≤ a ∧ ∀ j < a, j < c ↔ rB (V i) < rB (U j) := by
  obtain ⟨c, hc, hcut⟩ := exists_cut a (fun j ↦ rB (V i) < rB (U j))
    fun j hj hlt ↦ hlt.trans (h.left j hj)
  refine ⟨c, fun hi hiN ↦ ⟨?_, hc, hcut⟩⟩
  have hV : V i ∈ trim a N := by simp; omega
  have hP : P 1 ∈ trim a N := by simp [ha]
  have hn := B_next h (x := U 0) (y := P 1) (by simp) hP rfl
  refine (hcut 0 ha).2 ?_
  have h1 := lt_of_le_ne h.inj hV hP (h.last _ hV) (by simp)
  have h2 := hn.2.2.2 _ hV
  exact lt_of_le_ne h.inj hV hn.1 (by omega) (by simp)

/-- The sum of the charges of a closed set is zero. -/
theorem charge_zero (hL : LoopStatement) (hA : ListA a N (trim a N) rA)
    (hB : ListB a N (trim a N) rB) (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, rB (U a) ≤ rB z) (hcut : cut → ¬ PhiFixed a N rA rB) {fA fB : PM → PM}
    (hfA : IsInv (ord a N) (RA a N rA) fA) (hfB : IsInv (ord a N) (RB a N rB cut) fB)
    {T : Finset PM} (hT : T ⊆ ord a N) (hTA : ∀ x ∈ T, fA x ∈ T) (hTB : ∀ x ∈ T, fB x ∈ T) :
    ∑ x ∈ T, (hs x : ℤ) + ∑ x ∈ T, (ts x : ℤ) = 0 := by
  choose ϖ hϖ using exists_pi hA hN
  choose τ hτ using exists_tau hB ha
  have key := hL a N (Gam T N) (Lam T a) ϖ τ (∑ x ∈ T, (hs x : ℤ))
    (∑ x ∈ T with rB x ≤ rB (V N), (ts x : ℤ)) hN
    (fun j h1 h2 ↦ ⟨(hϖ j h1 h2).1, (hϖ j h1 h2).2.1⟩)
    (fun i h1 h2 ↦ ⟨(hτ i h1 h2).1, (hτ i h1 h2).2.1⟩)
    (fun j h1 h2 ↦ by
      rw [← A_prefix_total hA hN hfA hT hTA h1 h2,
        A_prefix_sum hA hN hT h1 h2 (hϖ j h1 h2).1 (hϖ j h1 h2).2.2])
    (fun i h1 h2 ↦ by
      have e := B_prefix_sum hB hT h1 h2 (hτ i h1 h2).2.2
      split_ifs with hi
      · subst hi
        linarith
      · have := (B_prefix_fixed hB hN hU hfB hT hTB h1 h2).1 (by omega)
        linarith)
    (by
      obtain ⟨-, h2, h3⟩ := B_prefix_fixed hB hN hU hfB hT hTB hN le_rfl
      by_cases hc : cut
      · refine Or.inr ⟨fun e ↦ hcut hc ?_, h3⟩
        obtain ⟨t1, t2, t3⟩ := hτ N hN le_rfl
        refine ⟨τ N, t1, t2, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · have h4 := t3 j hj
          have h5 : rB (U j) ≠ rB (V N) := fun e ↦ by
            have := hB.inj (show U j ∈ trim a N by simp; omega)
              (show V N ∈ trim a N by simp [hN]) e
            cases this
          omega
        · exact ((hϖ _ t1 t2).2.2 i hi).1 (by omega)
      · exact Or.inl (h2 hc))
  obtain ⟨e1, e2⟩ := total_sum hT
  linarith

/-- The signs `ξ`. A label without a link in the first list has the requirement `ξ = h`, and a
label without a link in the second list has the requirement `ξ = -t`. -/
theorem exists_xi (hC : ChargeStatement) (hL : LoopStatement) (hA : ListA a N (trim a N) rA)
    (hB : ListB a N (trim a N) rB) (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, rB (U a) ≤ rB z) (hcut : cut → ¬ PhiFixed a N rA rB) :
    ∃ ξ : PM → ℤˣ, (∀ x y, RA a N rA x y → ξ y = -ξ x) ∧
      (∀ x ∈ ord a N, (∀ y, ¬ RA a N rA x y ∧ ¬ RA a N rA y x) → ξ x = hs x) ∧
      (∀ x y, RB a N rB cut x y → ξ y = -ξ x) ∧
      ∀ x ∈ ord a N, (∀ y, ¬ RB a N rB cut x y ∧ ¬ RB a N rB cut y x) → ξ x = -ts x := by
  have lA := isLink_RA (a := a) (N := N) hA.inj
  have lB := isLink_RB (a := a) (N := N) (cut := cut) hB.inj
  obtain ⟨fA, hfA⟩ := lA.exists_inv
  obtain ⟨fB, hfB⟩ := lB.exists_inv
  obtain ⟨ξ, hξ⟩ := hC PM (ord a N) fA fB hs (fun x ↦ -ts x) hfA.mem hfB.mem (by
    intro T hT hc
    have h1 := charge_zero hL hA hB ha hN hU hcut hfA hfB hT (fun x hx ↦ (hc x hx).1)
      (fun x hx ↦ (hc x hx).2)
    rw [sum_closed hfA lA T hT fun x hx ↦ (hc x hx).1,
      sum_closed hfB lB T hT fun x hx ↦ (hc x hx).2] at h1
    simp only [Units.val_neg, Finset.sum_neg_distrib]
    linarith)
  refine ⟨ξ, fun x y hR ↦ ?_, fun x hx hR ↦ ?_, fun x y hR ↦ ?_, fun x hx hR ↦ ?_⟩
  · have e := (hfA.of_link hR).1
    have hne : fA x ≠ x := by
      rw [e]
      exact ne_of_sign (s := hs) hR.2.2.2 hR.2.1.2
    rw [← e]
    exact (hξ x hR.2.1.1).1 hne
  · refine (hξ x hx).2.1 ?_
    by_contra hne
    exact (hfA.link x hne).elim (hR _).1 (hR _).2
  · have e := (hfB.of_link hR).1
    have hne : fB x ≠ x := by
      rw [e]
      exact ne_of_sign (s := ts) hR.2.2.1.2 hR.2.1.2
    rw [← e]
    exact (hξ x hR.2.1.1).2.2.1 hne
  · refine (hξ x hx).2.2.2 ?_
    by_contra hne
    exact (hfB.link x hne).elim (hR _).1 (hR _).2

end SignsLoop
end FrankPermutation
end GraphPuzzles
