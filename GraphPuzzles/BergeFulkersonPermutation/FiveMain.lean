module

public import GraphPuzzles.BergeFulkersonPermutation.FiveTrial

@[expose] public section

/-!
# The five-step test

`FiveStatement` (Lemma 7.1): the contacts of `0` and `5` (`contact_first`, `contact_forms`), a
doubled contact of an end with an interior label (`end_pos`, `end_rules`), a doubled contact
strictly inside (`inner_pos`, `inner_rules`), and `RulesStatement` in the remaining case.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Five

variable {n : ℕ}

/-- The displacements inside the block in terms of the steps. -/
theorem chain {F : Frame n} (A : FrameApi F) (j k : ℕ) :
    F.D j (k + 1) = F.D j k + F.x k ∨ F.D j (k + 1) = F.D j k + F.x k + 2 * n ∨
      F.D j (k + 1) = F.D j k + F.x k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain j k (k + 1)
  change _ = _ + F.x k + _ at e
  rcases hq with rfl | rfl | rfl <;> omega

/-- The displacement `[1, k]` in terms of `[0, k]`. -/
theorem chain' {F : Frame n} (A : FrameApi F) (k : ℕ) :
    F.D 0 k = F.x 0 + F.D 1 k ∨ F.D 0 k = F.x 0 + F.D 1 k + 2 * n ∨
      F.D 0 k = F.x 0 + F.D 1 k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain 0 1 k
  change _ = F.x 0 + _ + _ at e
  rcases hq with rfl | rfl | rfl <;> omega

theorem ne_zero {F : Frame n} (A : FrameApi F) {j k : ℕ} (hj : j < n) (hk : k < n) (h : j ≠ k) :
    F.D j k ≠ 0 := fun e ↦ by
  have := (A.D_eq_zero j k).1 e
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact h this

/-! ### A contact of `0` and `5` -/

/-- A contact `0⁻ = 5` with a negative first step. -/
theorem contact_first (hA : AdjStatement) (hS : SsStatement) {F : Frame n} (S : Std F)
    (hm : F.m 0 = 5) (hx : F.x 0 < 0) :
    F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4 ∧
      -F.x 1 - F.x 3 - F.x 2 = n + 1 ∧ F.x 4 = -F.x 0 + 2 := by
  have A := S.api
  have hn := S.nine
  have hp := (hA n F S.hyp).2.2.2 hx
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have h2 : F.p 1 ≠ 2 := fun e ↦ by
    have : F.x 1 = _ := (p_eq A (by omega)).1 e
    omega
  have h34 : F.p 1 = 3 ∨ F.p 1 = 4 := by omega
  rcases h34 with e | e
  · exfalso
    have d := (p_eq A (by omega)).1 e
    have c := (S.neg 1).c2 (by rw [A.flip_D]; simp only [Nat.reduceAdd]; omega)
    have l := (S.neg 1).large
    have f := (S.neg 0).mpp
    have g := (S.neg 0).ppp
    simp only [A.flip_x, Nat.reduceAdd, Nat.zero_add] at c l f g
    have l' := l (by omega) (by omega) (by omega)
    have small : -F.x 0 + -F.x 1 < n := by
      by_contra hc
      have := (S.neg 0).large
      simp only [A.flip_x, Nat.zero_add] at this
      have := this (by omega) (by omega) (by omega)
      omega
    have s := (hS n F.flip S.hyp (by rw [A.flip_x]; omega) (by rw [A.flip_x]; omega)
      (by rw [A.flip_x]; omega)).2 (by rw [A.flip_x, A.flip_x]; exact small)
      (by rw [A.flip_m]; exact e)
    rw [A.flip_m, A.flip_p, hm] at s
    have d' := (p_eq A (i := 2) (j := 4) (by omega)).1 (by omega)
    have c' := (S.neg 2).c2 (by rw [A.flip_D]; simp only [Nat.reduceAdd]; omega)
    simp only [A.flip_x, Nat.reduceAdd] at c'
    omega
  · have d := (p_eq A (by omega)).1 e
    have c := (S.neg 1).c3 (by rw [A.flip_D]; simp only [Nat.reduceAdd]; omega)
    simp only [A.flip_x, Nat.reduceAdd] at c
    have t := (m_eq A (by omega)).1 hm
    have k1 := chain' A 4
    have k2 := chain A 0 4
    have l := A.D_lt 0 4
    simp only [Nat.reduceAdd] at k2
    have : F.x 4 = -F.x 0 + 2 := by omega
    omega

/-- The forms of a contact `0⁻ = 5`. -/
theorem contact_forms (hA : AdjStatement) (hE : DirectStatement)
    (hS : SsStatement) (hStd : ∀ F : Frame n, Hyp F → Std F) {F : Frame n} (h : Hyp F)
    (hm : F.m 0 = 5) :
    (0 < F.x 0 ∧ 0 < F.x 4 ∧ F.D 1 4 < 0 ∧ F.x 0 + F.D 1 4 + F.x 4 = n + 1) ∨
      (F.x 0 < 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4 ∧
        -F.x 1 - F.x 3 - F.x 2 = n + 1 ∧ F.x 4 = -F.x 0 + 2) ∨
      (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ F.x 4 < 0 ∧
        -F.x 1 - F.x 3 - F.x 2 = n + 1 ∧ F.x 0 = -F.x 4 + 2) := by
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b4 := S.step 4
  by_cases h0 : F.x 0 < 0
  · exact Or.inr (Or.inl ⟨h0, contact_first hA hS S hm h0⟩)
  by_cases h4 : F.x 4 < 0
  · have hp : F.p 5 = 0 := by
      have := (A.p_m 5 0).2 (by rw [hm, Nat.mod_eq_of_lt (by omega)])
      rwa [Nat.zero_mod] at this
    have R (k : ℕ) (hk : k < 5) := A.rev_x 5 k hk
    have := contact_first hA hS (hStd (F.rev 5) h) (by
      rw [A.rev_m 5 0 (by omega) (by omega), Nat.sub_zero, hp]
      simp [revnum]) (by rw [R 0 (by omega)]; exact h4)
    rw [R 0 (by omega), R 1 (by omega), R 2 (by omega), R 3 (by omega), R 4 (by omega)] at this
    simp only [Nat.reduceSub] at this
    exact Or.inr (Or.inr (by omega))
  · left
    have t := (m_eq A (by omega)).1 hm
    have e := (hE n F 5 h (by omega) (by omega)).2 hm
    simp only [Nat.reduceSub] at e
    have k1 := chain' A 4
    have k2 := chain A 0 4
    simp only [Nat.reduceAdd] at k2
    have l := A.D_lt 0 4
    have l' := A.D_lt 1 4
    have x0 : F.x 0 = F.D 0 1 := rfl
    have f1 := fd_pos A (j := 1) (by omega) (by omega) (by omega)
    have f4 := fd_pos A (j := 4) (by omega) (by omega) (by omega)
    change F.fd (F.lab 1) < F.fd (F.lab 4) at e
    omega

/-! ### A doubled contact of an end with an interior label -/

/-- The label after `5` is exterior unless there is a further contact. -/
theorem ext_five {F : Frame n} (S : Std F) (h05 : F.D 0 5 ≠ 1 - n)
    (hh : ¬ (0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4)) (h1 : ¬ (0 < F.x 1 ∧ F.x 2 < 0))
    (h3 : ¬ (0 < F.x 3 ∧ 0 < F.x 4)) : 5 < F.p 5 := by
  have A := S.api
  have hn := S.nine
  have b4 := S.step 4
  refine p_ext S.api hn fun j hj hj5 e ↦ ?_
  rw [A.D_anti j 5] at e
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · omega
  · have := (S.pos 1).c4 (by simp only [Nat.reduceAdd]; omega)
    simp only [Nat.reduceAdd] at this
    omega
  · have := (S.pos 2).c3 (by simp only [Nat.reduceAdd]; omega)
    simp only [Nat.reduceAdd] at this
    omega
  · have := (S.pos 3).c2 (by simp only [Nat.reduceAdd]; omega)
    simp only [Nat.reduceAdd] at this
    omega
  · have : F.x 4 = F.D 4 5 := rfl
    omega

/-- The contact `02` with a negative displacement `[0, 5]`: the trial succeeds. -/
theorem end_two (hD : DAdjStatement) (g4 : GenFourStatement) {F : Frame n} (S : Std F)
    (h05 : F.D 0 5 ≠ 1 - n) (hx : 0 < F.x 0) (hτ : F.D 0 5 < 0) (hm : F.m 0 = 2) : False := by
  have A := S.api
  have hn := S.nine
  have h := S.hyp
  have hodd := h.1
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have x0 : F.x 0 = F.D 0 1 := rfl
  have lt := A.D_lt 0 5
  have k5 := chain A 0 4
  have k4 := chain A 0 3
  have k3 := chain A 0 2
  have k2 := chain A 0 1
  simp only [Nat.reduceAdd] at k2 k3 k4 k5
  have l2 := A.D_lt 0 2
  have l3 := A.D_lt 0 3
  have l4 := A.D_lt 0 4
  obtain ⟨-, -, s2, s3, e23⟩ := paths hD A hodd hn
  have f1 := fd_pos A (j := 1) (by omega) (by omega) (by omega)
  have t := (m_eq A (by omega)).1 hm
  have c := (S.pos 0).c2 t
  have la := (S.pos 0).large
  have q1 := (S.pos 2).pmp
  have q2 := (S.neg 2).mpp
  simp only [A.flip_x, Nat.reduceAdd, Nat.zero_add] at c la q1 q2
  have la' := la (by omega) (by omega) (by omega)
  have x4 : F.x 4 < 0 := by
    by_contra x4
    have := q1 (by omega) (by omega) (by omega)
    omega
  have q2' := q2 (by omega) (by omega) (by omega)
  have z25 := ne_zero A (j := 0) (k := 2) (by omega) (by omega) (by omega)
  have t3 : F.D 0 3 = 1 - n + F.x 2 := by omega
  have t4 : F.D 0 4 = 1 - n + F.x 2 + F.x 3 ∨
      F.D 0 4 = 1 - n + F.x 2 + F.x 3 + 2 * n := by omega
  -- `[2, 5]` is not zero
  have z : F.x 2 + F.x 3 + F.x 4 ≠ 0 := fun z ↦ by
    have k := A.D_chain 0 2 5
    have z' := ne_zero A (j := 2) (k := 5) (by omega) (by omega) (by omega)
    have l' := A.D_lt 2 5
    obtain ⟨q, hq, k⟩ := k
    rcases hq with rfl | rfl | rfl <;> omega
  have big : 0 < F.x 2 + F.x 3 + F.x 4 := by omega
  have t5 : F.D 0 5 = 1 - n + F.x 2 + F.x 3 + F.x 4 := by omega
  have t4 : F.D 0 4 = 1 - n + F.x 2 + F.x 3 := by omega
  have f3 := fd_neg A (j := 3) (by omega) (by omega) (by omega)
  have f4 := fd_neg A (j := 4) (by omega) (by omega) (by omega)
  exact word_trial hD g4 A h hn hτ (ext_five S h05 (by omega) (by omega) (by omega)) (k := 3)
    (by omega) (by omega)
    ((((Relation.ReflTransGen.single (edge_dn hD A hodd hn hτ hm (Or.inl rfl))).tail
      (dAdj_symm s2)).tail e23).tail s3) (by omega) (by omega) (by omega)

/-- The contact `03` with a negative displacement `[0, 5]`: the trial succeeds. -/
theorem end_three (hD : DAdjStatement) (g2 : GenTwoStatement) (g4 : GenFourStatement)
    {F : Frame n} (S : Std F) (h05 : F.D 0 5 ≠ 1 - n) (hx : 0 < F.x 0) (hτ : F.D 0 5 < 0)
    (hm : F.m 0 = 3) : False := by
  have A := S.api
  have hn := S.nine
  have h := S.hyp
  have hodd := h.1
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have x0 : F.x 0 = F.D 0 1 := rfl
  have lt := A.D_lt 0 5
  have k5 := chain A 0 4
  have k4 := chain A 0 3
  have k3 := chain A 0 2
  have k2 := chain A 0 1
  simp only [Nat.reduceAdd] at k2 k3 k4 k5
  have l2 := A.D_lt 0 2
  have l3 := A.D_lt 0 3
  have l4 := A.D_lt 0 4
  obtain ⟨-, -, s2, s3, e23⟩ := paths hD A hodd hn
  have f1 := fd_pos A (j := 1) (by omega) (by omega) (by omega)
  have t := (m_eq A (by omega)).1 hm
  have c := (S.pos 0).c3 t
  simp only [Nat.zero_add] at c
  have t2 : F.D 0 2 = F.x 0 + F.x 1 := by omega
  clear k2 k3
  have f2 := fd_pos A (j := 2) (by omega) (by omega) (by omega)
  have path : DJoin F.π (F.mult 5) (F.vv 0) (F.vv 2) :=
    (((Relation.ReflTransGen.single (edge_dn hD A hodd hn hτ hm (Or.inl rfl))).tail
      (dAdj_symm s3)).tail (dAdj_symm e23)).tail s2
  rcases b3.1 with x3 | x3
  · have q1 : F.x 2 + F.x 3 < n := (S.pos 1).mpp c.2.1 c.2.2.1 (by simp only [Nat.reduceAdd]; omega)
    have t4 : F.D 0 4 = 1 - n + F.x 3 := by clear k5; omega
    clear k4
    have x4 : F.x 4 < 0 := by
      by_contra x4
      have q4 := (S.pos 2).ppp c.2.2.1 (by simp only [Nat.reduceAdd]; omega)
        (by simp only [Nat.reduceAdd]; omega)
      simp only [Nat.reduceAdd] at q4
      omega
    have t5 : F.D 0 5 = 1 - n + F.x 3 + F.x 4 := by omega
    clear k5
    have f4 := fd_neg A (j := 4) (by omega) (by omega) (by omega)
    have z : F.x 3 + F.x 4 ≠ 0 := fun z ↦ h05 (by omega)
    exact word_trial hD g4 A h hn hτ (ext_five S h05 (by omega) (by omega) (by omega)) (k := 2)
      (by omega) (by omega) path (by omega) (by omega) (by omega)
  · have t4 : F.D 0 4 = n + 1 + F.x 3 := by clear k5; omega
    clear k4
    have x4 : 0 < F.x 4 := by
      by_contra x4
      have q3 := (S.neg 2).mpp
      simp only [A.flip_x, Nat.reduceAdd] at q3
      have := q3 (by omega) (by omega) (by omega)
      clear q3
      omega
    have t5 : F.D 0 5 = 1 - n + F.x 3 + F.x 4 := by omega
    clear k5
    have q2 : F.x 2 + F.x 3 + F.x 4 = n + 1 := by
      have := (S.pos 2).pmp c.2.2.1 (by simp only [Nat.reduceAdd]; omega) x4
      simp only [Nat.reduceAdd] at this
      omega
    have q5 : -F.x 1 + -F.x 3 < F.x 2 := by
      have := (S.neg 1).pmp
      simp only [A.flip_x, Nat.reduceAdd] at this
      have := this (by omega) (by omega) (by omega)
      omega
    have f4 := fd_pos A (j := 4) (by omega) (by omega) (by omega)
    have h25 : F.m 2 = 5 := by
      rw [m_eq A (by omega)]
      obtain ⟨q, hq, k⟩ := A.D_chain 0 2 5
      have := A.D_lt 2 5
      rcases hq with rfl | rfl | rfl <;> omega
    exact odd_trial hD g2 A h hn hτ hm h25 (by omega) (by omega) (by omega)

/-- The label `0` meets an interior label by a doubled edge, for a positive first step. -/
theorem end_pos (hD : DAdjStatement) (g2 : GenTwoStatement) (g4 : GenFourStatement)
    {F : Frame n} (S : Std F) (hp5 : F.p 0 ≠ 5) (hm5 : F.m 0 ≠ 5) (hx : 0 < F.x 0)
    (hc : (0 < F.D 0 5 ∧ F.p 0 ≤ 5) ∨ (F.D 0 5 < 0 ∧ F.m 0 ≤ 5)) :
    Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b4 := S.step 4
  have z0 := (A.D_eq_zero 0 0).2 rfl
  have x0 : F.x 0 = F.D 0 1 := rfl
  have lt := A.D_lt 0 5
  have hτ : F.D 0 5 < 0 ∧ (F.m 0 = 2 ∨ F.m 0 = 3 ∨ F.m 0 = 4) := by
    rcases hc with ⟨-, hc⟩ | ⟨hc, hc'⟩
    · exfalso
      have e := (p_eq A (A.p_lt 0)).1 rfl
      have c2 := (S.neg 0).c2
      have c3 := (S.neg 0).c3
      have c4 := (S.neg 0).c4
      simp only [A.flip_D, A.flip_x, Nat.zero_add] at c2 c3 c4
      have : F.p 0 = 0 ∨ F.p 0 = 1 ∨ F.p 0 = 2 ∨ F.p 0 = 3 ∨ F.p 0 = 4 := by omega
      rcases this with r | r | r | r | r <;> rw [r] at e
      · omega
      · omega
      · have := c2 (by omega); omega
      · have := c3 (by omega); omega
      · have := c4 (by omega); omega
    · refine ⟨hc, ?_⟩
      have e := (m_eq A (A.m_lt 0)).1 rfl
      have : F.m 0 ≠ 0 := fun r ↦ by rw [r] at e; omega
      have : F.m 0 ≠ 1 := fun r ↦ by rw [r] at e; omega
      omega
  obtain ⟨hτ, hm⟩ := hτ
  have h05 : F.D 0 5 ≠ 1 - n := fun e ↦ hm5 ((m_eq A (by omega)).2 e)
  have k5 := chain A 0 4
  simp only [Nat.reduceAdd] at k5
  rcases hm with hm | hm | hm
  · exact (end_two hD g4 S h05 hx hτ hm).elim
  · exact (end_three hD g2 g4 S h05 hx hτ hm).elim
  · -- the contact `04`
    have t := (m_eq A (by omega)).1 hm
    have k := chain' A 4
    have l := A.D_lt 1 4
    have r : F.D 1 4 = n + 1 - F.x 0 := by omega
    have x4 : 0 < F.x 4 := by omega
    refine ⟨fun _ _ _ ↦ by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- A doubled edge joins `0` to a label of the block. -/
def EndDbl (F : Frame n) : Prop := (0 < F.D 0 5 ∧ F.p 0 ≤ 5) ∨ (F.D 0 5 < 0 ∧ F.m 0 ≤ 5)

/-- The rules when a doubled edge joins `0` to an interior label. -/
theorem end_rules (hF : FrameStatement) (hD : DAdjStatement) (g2 : GenTwoStatement)
    (g4 : GenFourStatement) {F : Frame n} (S : Std F) (hp5 : F.p 0 ≠ 5) (hm5 : F.m 0 ≠ 5)
    (hc : EndDbl F) : Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
  by_cases hx : 0 < F.x 0
  · exact end_pos hD g2 g4 S hp5 hm5 hx hc
  · have A := S.api
    have b0 := S.step 0
    have := end_pos hD g2 g4 (S.flip hF) (by rwa [A.flip_p]) (by rwa [A.flip_m])
      (by rw [A.flip_x]; omega) (by
        rw [A.flip_D, A.flip_p, A.flip_m]
        exact hc.symm.imp (fun h ↦ ⟨by omega, h.2⟩) fun h ↦ ⟨by omega, h.2⟩)
    rw [A.flip_x, A.flip_D, A.flip_x] at this
    exact rules_neg this

/-! ### A doubled contact strictly inside -/

/-- The label `1` lies on the selected arc and meets a label of the block by a doubled edge, for
a positive first step. -/
theorem inner_pos {F : Frame n} (S : Std F) (hx : 0 < F.x 0) (hX : F.Xext 5) (hm : F.m 1 ≤ 5) :
    Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b1 := S.step 1
  have b4 := S.step 4
  have lt := A.D_lt 0 5
  have k5 := chain A 1 4
  have k := chain' A 5
  have l4 := A.D_lt 1 4
  have l5 := A.D_lt 1 5
  simp only [Nat.reduceAdd] at k5
  have e := (m_eq A (A.m_lt 1)).1 rfl
  have hX' : (0 < F.D 0 5 ∧ F.D 0 5 < F.x 0) ∨ (F.D 0 5 < 0 ∧ -F.D 0 5 < n - F.x 0) := by
    unfold Frame.Xext at hX
    omega
  have : F.m 1 = 0 ∨ F.m 1 = 1 ∨ F.m 1 = 2 ∨ F.m 1 = 3 ∨ F.m 1 = 4 ∨ F.m 1 = 5 := by omega
  rcases this with r | r | r | r | r | r <;> rw [r] at e
  · have := A.D_anti 0 1
    have x0 : F.x 0 = F.D 0 1 := rfl
    omega
  · have := (A.D_eq_zero 1 1).2 rfl
    omega
  · change F.x 1 = _ at e
    omega
  · -- the contact `13`
    have c := (S.pos 1).c2 e
    have la := (S.pos 1).large
    simp only [Nat.reduceAdd] at c la
    have la' := la (by omega) (by omega) (by omega)
    have b3 := S.step 3
    have k4 := chain A 1 3
    simp only [Nat.reduceAdd] at k4
    have r : F.D 1 4 = 1 - n + F.x 3 := by omega
    have key : -F.x 4 ≤ F.x 3 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · -- the contact `14`
    have x4 : 0 < F.x 4 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · -- the contact `15`
    have c := (S.pos 1).c4 e
    simp only [Nat.reduceAdd] at c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- The label `1` lies on the selected arc and meets a label of the block by a doubled edge. -/
theorem inner_rules (hF : FrameStatement) {F : Frame n} (S : Std F) (hX : F.Xext 5)
    (hm : F.mX ≤ 5) : Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
  unfold Frame.mX at hm
  split_ifs at hm with hx
  · exact inner_pos S hx hX hm
  · have A := S.api
    have b0 := S.step 0
    have := inner_pos (S.flip hF) (by rw [A.flip_x]; omega) (by
        unfold Frame.Xext at hX ⊢
        rw [A.flip_D, A.flip_x]
        omega) (by rwa [A.flip_m])
    rw [A.flip_x, A.flip_D, A.flip_x] at this
    exact rules_neg this

/-- **Lemma 7.1 (five steps with contacts).** -/
theorem fiveStatement (hF : FrameStatement) (hD : DAdjStatement) (g2 : GenTwoStatement)
    (g4 : GenFourStatement) (hA : AdjStatement) (hE : DirectStatement) (hR : RulesStatement)
    (hT : ThreeStatement) (hS : SsStatement) (hN : SmallStatement) (hC : FourContactStatement)
    (hU : RunsStatement) (hV : RunFiveStatement) : FiveStatement := by
  intro n F h
  have hStd : ∀ F : Frame n, Hyp F → Std F := std hF hA hT hN hC hU hV
  refine ⟨fun hp5 hm5 ↦ ?_, contact_forms hA hE hS hStd h⟩
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  have S' := hStd (F.rev 5) h
  have m5 : 5 % n = 5 := Nat.mod_eq_of_lt (by omega)
  have m0 : 0 % n = 0 := Nat.zero_mod n
  -- the reversed block
  have R0 : (F.rev 5).x 0 = F.x 4 := A.rev_x 5 0 (by omega)
  have R4 : (F.rev 5).x 4 = F.x 0 := A.rev_x 5 4 (by omega)
  have RD : (F.rev 5).D 0 5 = F.D 0 5 := A.rev_D 5 0 5 (by omega) (by omega)
  have Rρ : (F.rev 5).D 1 4 = F.D 1 4 := A.rev_D 5 1 4 (by omega) (by omega)
  have P0 : (F.rev 5).p 0 = revnum n 5 (F.m 5) := A.rev_p 5 0 (by omega) (by omega)
  have M0 : (F.rev 5).m 0 = revnum n 5 (F.p 5) := A.rev_m 5 0 (by omega) (by omega)
  have P1 : (F.rev 5).p 1 = revnum n 5 (F.m 4) := A.rev_p 5 1 (by omega) (by omega)
  have M1 : (F.rev 5).m 1 = revnum n 5 (F.p 4) := A.rev_m 5 1 (by omega) (by omega)
  have small : ∀ a, a ≤ 5 → revnum n 5 a = 5 - a := fun a ha ↦ by simp [revnum, ha]
  have back : ∀ a, a < n → revnum n 5 a = 5 → a = 0 := fun a ha e ↦ by
    unfold revnum at e
    split_ifs at e <;> omega
  have lp := A.p_lt 5
  have lm := A.m_lt 5
  have hp5' : (F.rev 5).p 0 ≠ 5 := fun e ↦ hm5 (by
    have := back _ lm (P0 ▸ e)
    have := (A.p_m 0 5).2 (by omega)
    have := (A.D_anti 0 5)
    have := (m_eq A (i := 5) (j := 0) (by omega)).1 (by omega)
    omega)
  have hm5' : (F.rev 5).m 0 ≠ 5 := fun e ↦ hm5 (by
    have := back _ lp (M0 ▸ e)
    have := (A.p_m 5 0).1 (by omega)
    omega)
  have fin' (H : Rules n ((F.rev 5).x 0) ((F.rev 5).D 1 4) ((F.rev 5).x 4)) :
      Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
    rw [R0, R4, Rρ] at H
    exact rules_rev H
  by_cases c1 : EndDbl F
  · exact end_rules hF hD g2 g4 S hp5 hm5 c1
  by_cases c2 : EndDbl (F.rev 5)
  · exact fin' (end_rules hF hD g2 g4 S' hp5' hm5' c2)
  by_cases c3 : F.Xext 5 ∧ F.mX ≤ 5
  · exact inner_rules hF S c3.1 c3.2
  by_cases c4 : (F.rev 5).Xext 5 ∧ (F.rev 5).mX ≤ 5
  · exact fin' (inner_rules hF S' c4.1 c4.2)
  have hτ := ne_zero A (j := 0) (k := 5) (by omega) (by omega) (by omega)
  unfold EndDbl at c1 c2
  rw [RD, P0, M0] at c2
  refine hR n F 5 h (by omega) (by omega) ⟨?_, ?_, fun hX ↦ ?_, fun hY ↦ ?_⟩
  · unfold Frame.mA
    split_ifs <;> omega
  · by_contra hc
    unfold Frame.mB at hc
    split_ifs at hc with hpos
    · exact c2 (Or.inl ⟨hpos, by rw [small _ (by omega)]; omega⟩)
    · exact c2 (Or.inr ⟨by omega, by rw [small _ (by omega)]; omega⟩)
  · by_contra hc
    exact c3 ⟨hX, by omega⟩
  · by_contra hc
    refine c4 ⟨?_, ?_⟩
    · unfold Frame.Xext
      unfold Frame.Yext at hY
      rw [RD, R0]
      exact hY
    · unfold Frame.mX
      unfold Frame.mY at hc
      simp only [Nat.reduceSub] at hc
      rw [R0, P1, M1]
      split_ifs at hc ⊢ <;> rw [small _ (by omega)] <;> omega

end Five
end BergeFulkersonPermutation
end GraphPuzzles
