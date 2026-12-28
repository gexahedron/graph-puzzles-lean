module

public import GraphPuzzles.FrankPermutation.FAddBasic

@[expose] public section

/-!
# One and two added spokes

Lemma 4.1 (`fr:one`) and Lemma 5.1 (`fr:pivot`) of *Graph Puzzles IV.9*, by Lemma 3.4 in the form
`FAdd.pair_of_ranks`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FAdd

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ}

/-- Lemma 4.1 (`fr:one`), one added spoke. -/
theorem oneStatement (hP : ParityStatement) : OneStatement := by
  intro n π hS r hE hl
  obtain ⟨hn, h7, hadj⟩ := hS
  have n1 : 1 < n := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = up π r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sh d 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sh r 1 := ⟨_, rfl⟩
  rw [← hd] at hE hl
  rw [← hx] at hl
  have pd : π d = sh (π r) 1 := by rw [hd, pi_up]
  -- the ranks
  have Bd : off (π r) (π d) = 1 := by rw [pd, Cover.off_sh _ n1]
  have As : off r s = 1 := by rw [hs, Cover.off_sh _ n1]
  have E0 : off r d ≠ 0 := by
    intro h
    rw [← off_self r, off_inj] at h
    rw [h, off_self] at Bd
    omega
  have E1 : off r d ≠ n - 1 := by
    intro h
    have e : finRotate n d = r := by
      rw [Cover.finRotate_eq_sh, ← off_inj r, off_step _ _ (by omega), off_self]
      split_ifs <;> omega
    apply (hadj d).2
    rw [e, Cover.finRotate_eq_sh, pd]
  have El := off_lt r d
  have Ax : off r x = off r d + 1 := by
    rw [hx, off_step _ _ (by omega)]
    split_ifs <;> omega
  have x0 : off (π d) (π x) ≠ 0 := by
    intro h
    rw [← off_self (π d), off_inj, π.injective.eq_iff] at h
    rw [h] at Ax
    omega
  have Bx := off_add (π r) (π d) (π x)
  have xl := off_lt (π d) (π x)
  have Bx0 : off (π r) (π x) ≠ 0 := by
    intro h
    rw [← off_self (π r), off_inj, π.injective.eq_iff] at h
    rw [h, off_self] at Ax
    omega
  have Bxo : off (π r) (π x) % 2 = 1 := by omega
  have eqA : ∀ u v : Fin n, u = v ↔ off r u = off r v := fun u v ↦ (off_inj r).symm
  have eqB : ∀ u v : Fin n, u = v ↔ off (π r) (π u) = off (π r) (π v) := fun u v ↦ by
    rw [off_inj, π.injective.eq_iff]
  refine pair_of_ranks hP π r hn (by omega) (fun k ↦ k = 0 ∨ k = off r d) (fun k ↦ k = 0)
    (fun u ↦ u = d) (fun k ↦ if k = 0 then 0 else if k ≤ off r d then k else k + 1)
    (fun k ↦ if k = 0 then 1 else k) (false, x) (false, s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl rfl
    exact E0 (off_self _)
  · intro u
    have := off_lt r u
    simp only [rimDeg, Prod.mk.injEq, true_and, eqA u, As, Ax]
    generalize off r u = k at *
    split_ifs <;> omega
  · intro u
    have := off_lt (π r) (π u)
    simp only [rimDeg, Prod.mk.injEq, reduceCtorEq, false_and, or_self, ↓reduceIte, eqB u, Bd]
    generalize off (π r) (π u) = k at *
    split_ifs <;> omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;>
      first | contradiction | omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;>
      first | contradiction | omega
  · simp
  · rintro u rfl
    rw [Bd]
    split_ifs <;> omega
  · simp only [rank, Bool.false_eq_true, ↓reduceIte, Ax]
    split_ifs <;> omega
  · simp only [rank, Bool.false_eq_true, ↓reduceIte, As]
    split_ifs <;> omega
  · refine ⟨(true, π x), ?_, spoke_joins' π ?_⟩
    · simp only [rank, ↓reduceIte, Bx0, Bxo]
    · rintro rfl
      rw [off_self] at Ax
      omega
  · refine ⟨(false, r), by simp [rank, off_self], .inl (false, r), ?_, Or.inr ⟨rfl, ?_⟩⟩
    · simp [KSet, QSet, rank, off_self]
    · rw [hs, ← Cover.finRotate_eq_sh]
      rfl

/-- Lemma 5.1 (`fr:pivot`), two added spokes. -/
theorem pivotStatement (hP : ParityStatement) (hR : RangeStatement) : PivotStatement := by
  intro n π hS hev r hH hsum
  have range := hR n π hS hev
  obtain ⟨hn, h7, -⟩ := hS
  have n1 : 1 < n := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = up π r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sh d 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sh r 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = up π x := ⟨_, rfl⟩
  rw [← hd] at hH hsum
  rw [← hx] at hsum
  have rr := range r
  have rd := range d
  have rx := range x
  have er := hev r
  have ed := hev d
  have ex := hev x
  simp only [eD, hD, ← hd, ← hx, ← hs, ← ht] at hH hsum rr rd rx er ed ex
  have pd : π d = sh (π r) 1 := by rw [hd, pi_up]
  have pt : π t = sh (π x) 1 := by rw [ht, pi_up]
  -- the ranks
  have Bd : off (π r) (π d) = 1 := by rw [pd, Cover.off_sh _ n1]
  have As : off r s = 1 := by rw [hs, Cover.off_sh _ n1]
  have Ax : off r x = off r d + 1 := by
    rw [hx, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Bx : off (π r) (π x) + off (π x) (π d) = n + 1 := by
    have h := off_add (π r) (π x) (π d)
    have := off_lt (π r) (π x)
    omega
  have Bt : off (π r) (π t) = off (π r) (π x) + 1 := by
    rw [pt, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Bs : off (π r) (π s) + off (π s) (π r) = n := by
    have h := off_add (π r) (π s) (π r)
    rw [off_self] at h
    omega
  have eqA : ∀ u v : Fin n, u = v ↔ off r u = off r v := fun u v ↦ (off_inj r).symm
  have eqB : ∀ u v : Fin n, u = v ↔ off (π r) (π u) = off (π r) (π v) := fun u v ↦ by
    rw [off_inj, π.injective.eq_iff]
  have tr : t ≠ r := by
    rw [Ne, eqB, Bt, off_self]
    omega
  have At : off r t = off r d + 1 + off x t := by
    have h := off_add r x t
    have h0 : off r t ≠ 0 := by
      rw [← off_self r, Ne, off_inj]
      exact tr
    omega
  have Atl := off_lt r t
  have ts : off (π r) (π t) ≠ off (π r) (π s) := by
    rw [Ne, ← eqB, eqA, At, As]
    omega
  refine pair_of_ranks hP π r hn (by omega) (fun k ↦ k = 0 ∨ k = off r d)
    (fun k ↦ k = 0 ∨ k = off (π r) (π x)) (fun u ↦ u = d ∨ u = x)
    (fun k ↦ if k = 0 then 1 else k)
    (fun k ↦ if k = 0 then 0 else if k ≤ off (π r) (π x) then k else k + 1)
    (true, π t) (false, s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u (rfl | rfl) rfl
    · rw [off_self] at rr
      omega
    · rw [off_self] at Ax
      omega
  · intro u
    have := off_lt r u
    simp only [rimDeg, Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and, eqA u, As, Ax]
    generalize off r u = k at *
    split_ifs <;> omega
  · intro u
    have := off_lt (π r) (π u)
    simp only [rimDeg, Prod.mk.injEq, reduceCtorEq, false_and, or_false, true_and,
      π.injective.eq_iff, eqB u, Bd, Bt]
    generalize off (π r) (π u) = k at *
    split_ifs <;> omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;>
      first | contradiction | omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;>
      first | contradiction | omega
  · simp
  · rintro u (rfl | rfl)
    · rw [Bd]
      split_ifs <;> first | contradiction | omega
    · rw [Ax]
      split_ifs <;> omega
  · simp only [rank, ↓reduceIte, Bt]
    split_ifs <;> omega
  · simp only [rank, Bool.false_eq_true, ↓reduceIte, As]
    split_ifs <;> omega
  · refine ⟨(false, t), ?_, spoke_joins π tr⟩
    simp only [rank, Bool.false_eq_true, ↓reduceIte, At]
    split_ifs <;> omega
  · refine ⟨(true, π s), ?_, spoke_joins π ?_⟩
    · simp only [rank, ↓reduceIte]
      split_ifs <;> omega
    · rintro rfl
      rw [off_self] at As
      omega

end FAdd
end FrankPermutation
end GraphPuzzles
