module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Frank number of cycle permutation graphs: the end of the proof of Theorem 1.2

The proof of Proposition 5.4 (`fr:two`) of *Graph Puzzles IV.9* from the lemmas of Sections 3 to 5,
and Theorem 1.2 for the model.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FEnd

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-! ### Labels -/

theorem sh_pred_succ (i : Fin n) : sh (sh i (n - 1)) 1 = i := by
  have hi := i.isLt
  rw [Cover.sh_sh, Nat.sub_add_cancel (by omega)]
  apply Fin.ext
  simp only [sh, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem sh_succ_pred (i : Fin n) : sh (sh i 1) (n - 1) = i := by
  rw [Cover.sh_sh, Nat.add_comm, ← Cover.sh_sh, sh_pred_succ]

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem off_succ_succ (i j : Fin n) : off (sh i 1) (sh j 1) = off i j := by
  have h : sh j 1 = sh (sh i 1) (off i j) := by
    conv_lhs => rw [← Cover.sh_off i j]
    rw [Cover.sh_sh, Cover.sh_sh, Nat.add_comm]
  rw [h, Cover.off_sh _ (off_lt i j)]

theorem map_up (u : Fin n) : π (up π u) = sh (π u) 1 := by simp [up]

theorem dn_up (u : Fin n) : dn π (up π u) = u := by
  rw [dn, map_up, sh_succ_pred, Equiv.symm_apply_apply]

/-- If `e(Ar) = e(r)`, then `h(Br) = h(r)`. -/
theorem hD_up_of_eD_eq {r : Fin n} (h : eD π (sh r 1) = eD π r) : hD π (up π r) = hD π r := by
  have h1 : up π (sh r 1) = sh (up π r) 1 := by
    rw [← Cover.sh_off (sh r 1) (up π (sh r 1)), ← Cover.sh_off r (up π r)]
    change sh (sh r 1) (eD π (sh r 1)) = sh (sh r (eD π r)) 1
    rw [h, Cover.sh_sh, Cover.sh_sh, Nat.add_comm]
  rw [hD, ← h1, map_up, map_up, off_succ_succ, hD]

theorem hD_ne_zero (hn : 2 ≤ n) (u : Fin n) : hD π u ≠ 0 := by
  intro h
  have h1 := Cover.sh_off (π (sh u 1)) (π u)
  rw [show off (π (sh u 1)) (π u) = 0 from h, Cover.sh_zero] at h1
  have h2 : sh u 1 = sh u 0 := (π.injective h1).trans (Cover.sh_zero u).symm
  rw [Cover.sh_inj u (by omega) (by omega)] at h2
  omega

/-! ### Even pairs without a Frank pair -/

/-- An even pair of orders under the standing assumption, of a graph without a Frank pair. -/
structure Bad (π : Equiv.Perm (Fin n)) : Prop where
  standing : Standing π
  even : EvenPair π
  none : ¬ HasPair (permGraph π)

theorem Bad.two_le (h : Bad π) : 2 ≤ n := by
  have := h.standing.2.1
  omega

theorem blocked (hB : BlockStatement) (h : Bad π) (r : Fin n) : Blocked π r := by
  by_contra hr
  exact h.none (hB n π r h.standing.1 (by have := h.standing.2.1; omega) hr)

/-- `(A', B') = (B, A⁻¹)`. -/
theorem Bad.turn₁ (hG : TurnGraphStatement) (hT : TurnTableStatement) (h : Bad π) :
    Bad (Fin.revPerm * π⁻¹) := by
  have h1 := hG n π π⁻¹ (.inr (.inr rfl))
  have h2 := hG n π⁻¹ (Fin.revPerm * π⁻¹) (.inl rfl)
  exact ⟨h2.2 (h1.2 h.standing), (hT n π h.two_le).1.2 h.even, fun p ↦ h.none (h1.1 (h2.1 p))⟩

/-- `(A', B') = (B⁻¹, A)`. -/
theorem Bad.turn₂ (hG : TurnGraphStatement) (hT : TurnTableStatement) (h : Bad π) :
    Bad (π⁻¹ * Fin.revPerm) := by
  have h1 := hG n π π⁻¹ (.inr (.inr rfl))
  have h2 := hG n π⁻¹ (π⁻¹ * Fin.revPerm) (.inr (.inl rfl))
  exact ⟨h2.2 (h1.2 h.standing), (hT n π h.two_le).2.1.2 h.even, fun p ↦ h.none (h1.1 (h2.1 p))⟩

/-- `(A', B') = (A⁻¹, B⁻¹)`. -/
theorem Bad.turn₃ (hG : TurnGraphStatement) (hT : TurnTableStatement) (h : Bad π) :
    Bad (Fin.revPerm * π * Fin.revPerm) := by
  have h1 := hG n π (Fin.revPerm * π) (.inl rfl)
  have h2 := hG n (Fin.revPerm * π) (Fin.revPerm * π * Fin.revPerm) (.inr (.inl rfl))
  exact ⟨h2.2 (h1.2 h.standing), (hT n π h.two_le).2.2.2 h.even, fun p ↦ h.none (h1.1 (h2.1 p))⟩

/-- The first inequality of (12) (`fr:sums`). -/
theorem sum_eD (hB : BlockStatement) (hS : TwoStepStatement) (h : Bad π) (u : Fin n) :
    eD π u + eD π (up π u) ≤ n - 1 := by
  by_contra hu
  exact h.none (hS n π h.standing h.even u (by omega) (blocked hB h u) (blocked hB h _))

/-- The second inequality of (12) (`fr:sums`). -/
theorem sum_hD (hB : BlockStatement) (hS : TwoStepStatement) (hG : TurnGraphStatement)
    (hT : TurnTableStatement) (h : Bad π) (u : Fin n) :
    hD π u + hD π (sh u 1) ≤ n - 1 := by
  have h1 := sum_eD hB hS (h.turn₂ hG hT) (Fin.rev (π u))
  have t := (hT n π h.two_le).2.1.1
  rwa [(t u).2.1, (t u).2.2.1, (t (sh u 1)).2.2.1] at h1

/-- The inequality (13) (`fr:Hsmall`). -/
theorem hD_up_le (hB : BlockStatement) (hS : TwoStepStatement) (hG : TurnGraphStatement)
    (hT : TurnTableStatement) (hP : PivotStatement) (h : Bad π) {r : Fin n}
    (hr : ∀ u, eD π u ≤ eD π r) : hD π (up π r) ≤ hD π r := by
  by_contra hlt
  have hlt : hD π r < hD π (up π r) := by omega
  have hne : eD π (sh r 1) ≠ eD π r := fun e ↦ by
    have := hD_up_of_eD_eq e
    omega
  have he : eD π (sh r 1) < eD π r := lt_of_le_of_ne (hr _) hne
  have h' := h.turn₁ hG hT
  have t := (hT n π h.two_le).1.1
  have hs := sum_hD hB hS hG hT h (sh (up π r) (n - 1))
  rw [sh_pred_succ] at hs
  have hu : up (Fin.revPerm * π⁻¹) (π (sh r 1)) = π r := by rw [(t _).2.1, sh_succ_pred]
  refine h'.none (hP n _ h'.standing h'.even (π (sh r 1)) ?_ ?_)
  · rw [hu, (t _).2.2.2, (t _).2.2.2]
    exact he
  · rw [hu, (t r).1, (t _).2.2.1, (t _).2.2.1, sh_succ_pred]
    omega

/-- For an even pair of orders without a Frank pair, `h(Br) = 2` if `e(r)` is maximum. -/
theorem hD_up_eq_two (hB : BlockStatement) (hS : TwoStepStatement) (hG : TurnGraphStatement)
    (hT : TurnTableStatement) (hP : PivotStatement) (hM : ShiftStatement) (h : Bad π) {r : Fin n}
    (hr : ∀ u, eD π u ≤ eD π r) : hD π (up π r) = 2 := by
  have h1 := hD_up_le hB hS hG hT hP h hr
  have h2 := sum_hD hB hS hG hT h (sh r (n - 1))
  rw [sh_pred_succ] at h2
  have h3 : ¬ 4 ≤ hD π (up π r) := fun h4 ↦
    h.none (hM n π h.standing h.even r hr h4 (by omega))
  have h4 := hD_ne_zero (π := π) h.two_le (up π r)
  have h5 := (h.even (up π r)).2
  omega

/-- No even pair of orders under the standing assumption is without a Frank pair. -/
theorem not_bad (hB : BlockStatement) (hS : TwoStepStatement) (hG : TurnGraphStatement)
    (hT : TurnTableStatement) (hP : PivotStatement) (hM : ShiftStatement) (hL : LastStatement)
    (h : Bad π) : False := by
  have hn := h.two_le
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (eD π) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hr : ∀ u, eD π u ≤ eD π r := fun u ↦ hr u (Finset.mem_univ u)
  have h1 := hD_up_eq_two hB hS hG hT hP hM h hr
  have t := (hT n π hn).2.2.1
  have h2 := hD_up_eq_two hB hS hG hT hP hM (h.turn₃ hG hT) (r := Fin.rev (up π r)) (by
    intro u
    obtain ⟨u, rfl⟩ := Fin.rev_surjective u
    rw [(t _).2.2.1, (t _).2.2.1, dn_up]
    exact hr _)
  rw [(t _).2.1, dn_up, (t _).2.2.2] at h2
  exact hL n π h.standing h.even r hr h1 h2 (blocked hB h _)

/-! ### The contract theorems -/

/-- Proposition 5.4 (`fr:two`). -/
theorem standingPairStatement (hB : BlockStatement) (hS : TwoStepStatement)
    (hG : TurnGraphStatement) (hT : TurnTableStatement) (hE : EvenStatement)
    (hP : PivotStatement) (hM : ShiftStatement) (hL : LastStatement) : StandingPairStatement := by
  intro n π hst
  by_contra hno
  rcases hE n π hst hno with he | he
  · exact not_bad hB hS hG hT hP hM hL ⟨hst, he, hno⟩
  · have h1 := hG n π (π * Fin.revPerm) (.inr (.inl rfl))
    exact not_bad hB hS hG hT hP hM hL ⟨h1.2 hst, he, fun p ↦ hno (h1.1 p)⟩

/-- Theorem 1.2 for the model. -/
theorem modelFrankStatement (hB : BlockStatement) (hS : TwoStepStatement)
    (hG : TurnGraphStatement) (hT : TurnTableStatement) (hE : EvenStatement)
    (hP : PivotStatement) (hM : ShiftStatement) (hL : LastStatement)
    (hK : SnarkModelStatement) (hC : ColourStatement.{0, 0}) (hX : ModelCutsStatement) :
    ModelFrankStatement := by
  intro n π hn hnp
  by_cases hc : IsColourable (permGraph π)
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨⟨F, U, hF, hU, dF, dU⟩, h⟩ :=
      hC _ _ (permGraph π) (fun v ↦ Path.degree_perm v) (hX n π hn).2.1 c hc
    exact ⟨_, _, (h F U hF hU dF dU).1⟩
  · obtain ⟨hodd, hadj, h7 | hp⟩ := hK n π hn hc
    · exact standingPairStatement hB hS hG hT hE hP hM hL n π ⟨hodd, h7, hadj⟩
    · exact absurd hnp hp

end FEnd
end FrankPermutation
end GraphPuzzles
