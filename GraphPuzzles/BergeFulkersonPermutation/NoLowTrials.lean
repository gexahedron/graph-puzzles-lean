module

public import GraphPuzzles.BergeFulkersonPermutation.NoLowBase

@[expose] public section

/-!
# No low singleton: the three trials

* `doublet_case`: the trial on the steps `-u, -x, a, b, -h, w, -k`;
* `bound_case`: the trial on the steps `-x, a, b, -h, w, -k, c` gives `x < a + b`;
* `triple_case`: the trial on the first five of the steps `-z, u, -x, a, b, -h, w, -k`.

In all cases `w` is low, `h + k - w = n + 1`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoLow

variable {n : ℕ}

/-- A doublet `-u, -x` before `a, b, -h, w`: the comparisons of Lemma 9.2. The steps are
`y, -u, -x, a, b, -h, w`. -/
theorem doublet_bounds (hF : FrameStatement) (hD : DoubletsStatement) (hM : SmallerDoubletStatement)
    (h5 : NoFiveStatement) {F : Frame n} (S : Std F)
    (s0 : 0 < F.x 0) (s1 : F.x 1 < 0) (s2 : F.x 2 < 0) (s3 : 0 < F.x 3) (s4 : 0 < F.x 4)
    (s5 : F.x 5 < 0) (s6 : 0 < F.x 6) :
    -F.x 1 - F.x 2 < F.x 3 ∧ -F.x 2 - F.x 5 < F.x 3 + F.x 4 := by
  have A := S.api
  have r := A.rev_x 6
  have e1 := (hD n F.flip S.hyp)
  have e2 := (hM n F.flip S.hyp)
  have e3 := (hD n (F.rev 6) S.hyp)
  simp only [A.flip_x] at e1 e2
  rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega),
    r 5 (by omega)] at e3
  simp only [Nat.reduceSub, Nat.sub_zero] at e3
  have c1 := (e1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have c2 : ¬ (-(-F.x 3) - -F.x 4 < -F.x 1 + -F.x 2) := fun e ↦ by
    have := e2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e
    omega
  have cJ : -F.x 1 - F.x 2 < F.x 3 + F.x 4 := by omega
  obtain ⟨g1, g2⟩ := (e3 s5 s4 s3 s2 s1 s0).2 (by omega)
  refine ⟨?_, by omega⟩
  rcases g2 with g | g
  · omega
  · -- the contact at distance five in the reversed block
    exfalso
    have := (h5 n ((F.rev 6).shift 1) S.hyp).1
    rw [(hF n (F.rev 6) S.hyp.1 S.hyp.2.1).shift_m, g.2.2,
      Nat.mod_eq_of_lt (by have := S.nine; omega)] at this
    exact this (by simp [rel])

/-- The trial on seven steps `-u, -x, a, b, -h, w, -k` with `w` low succeeds, if
`u + x < a` and `x + h < a + b`. -/
theorem doublet_case (hRu : RulesStatement) {F : Frame n} (S : Std F)
    (s0 : F.x 0 < 0) (s1 : F.x 1 < 0) (s2 : 0 < F.x 2) (s3 : 0 < F.x 3) (s4 : F.x 4 < 0)
    (s5 : 0 < F.x 5) (s6 : F.x 6 < 0) (hw : -F.x 4 - F.x 6 - F.x 5 = n + 1)
    (hJ : -F.x 0 - F.x 1 < F.x 2) (hx : -F.x 1 - F.x 4 < F.x 2 + F.x 3) : False := by
  have A := S.api
  have hn := S.nine
  have b0 : F.D 0 1 = F.x 0 := rfl
  have b1 : F.D 1 2 = F.x 1 := rfl
  have b2 : F.D 2 3 = F.x 2 := rfl
  have b3 : F.D 3 4 = F.x 3 := rfl
  have b4 : F.D 4 5 = F.x 4 := rfl
  have b5 : F.D 5 6 = F.x 5 := rfl
  have b6 : F.D 6 7 = F.x 6 := rfl
  have t0 := S.step 0
  have t1 := S.step 1
  have t2 := S.step 2
  have t3 := S.step 3
  have t4 := S.step 4
  have t5 := S.step 5
  have t6 := S.step 6
  have pr := (S.pos 2).pair s2 s3
  simp only [Nat.reduceAdd] at pr
  have d24 := (red A 2 3 4).1 (by omega) (by omega)
  have d14 := (red A 1 2 4).1 (by omega) (by omega)
  have d15 := (red A 1 4 5).1 (by omega) (by omega)
  have d16 := (red A 1 5 6).1 (by omega) (by omega)
  have d17 := (red A 1 6 7).1 (by omega) (by omega)
  have d06 := (red A 0 1 6).1 (by omega) (by omega)
  have d07 := (red A 0 6 7).1 (by omega) (by omega)
  have N := noDbl7 S (by omega)
    (fun _ ↦ ⟨fun e ↦ by
        have := (S.pos 0).c3 e
        simp only [Nat.zero_add] at this
        omega,
      fun e ↦ by
        have := (S.pos 0).c4 e
        simp only [Nat.zero_add] at this
        omega, by omega, by omega⟩)
    (by omega)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.pos 3).c4 e
        simp only [Nat.reduceAdd] at this
        omega,
      fun e ↦ by
        have := (S.pos 4).c3 e
        simp only [Nat.reduceAdd] at this
        omega⟩)
    (by omega)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.plus 1).2.2.1 e
        simp only [Nat.reduceAdd] at this
        omega, by omega⟩)
    (by omega)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.plus 2).2.2.1 e
        simp only [Nat.reduceAdd] at this
        omega,
      fun e ↦ by
        have := (S.plus 3).2.1 e
        simp only [Nat.reduceAdd] at this
        omega⟩)
  have r := (hRu n F 7 S.hyp (by omega) (by omega) N).2.2.2.1
  simp only [Nat.reduceSub] at r
  have := r s0 (by omega) s6
  omega

/-- The bound `x < a + b` for the steps `-x, a, b, -h, w, -k, c` with `w` low. -/
theorem bound_case (hA : AdjStatement) (hRu : RulesStatement) (h5 : NoFiveStatement)
    {F : Frame n} (S : Std F)
    (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s2 : 0 < F.x 2) (s3 : F.x 3 < 0) (s4 : 0 < F.x 4)
    (s5 : F.x 5 < 0) (s6 : 0 < F.x 6) (hw : -F.x 3 - F.x 5 - F.x 4 = n + 1) :
    -F.x 0 < F.x 1 + F.x 2 := by
  have A := S.api
  have hn := S.nine
  have b0 : F.D 0 1 = F.x 0 := rfl
  have b1 : F.D 1 2 = F.x 1 := rfl
  have b2 : F.D 2 3 = F.x 2 := rfl
  have b3 : F.D 3 4 = F.x 3 := rfl
  have b4 : F.D 4 5 = F.x 4 := rfl
  have b5 : F.D 5 6 = F.x 5 := rfl
  have b6 : F.D 6 7 = F.x 6 := rfl
  have t0 := S.step 0
  have t1 := S.step 1
  have t2 := S.step 2
  have t3 := S.step 3
  have t4 := S.step 4
  have t5 := S.step 5
  have t6 := S.step 6
  have md (j : ℕ) (hj : j ≤ 7) : j % n = j := Nat.mod_eq_of_lt (by omega)
  have pr := (S.pos 1).pair s1 s2
  simp only [Nat.reduceAdd] at pr
  have d13 := (red A 1 2 3).1 (by omega) (by omega)
  have d14 := (red A 1 3 4).1 (by omega) (by omega)
  have d15 := (red A 1 4 5).1 (by omega) (by omega)
  have d16 := (red A 1 5 6).1 (by omega) (by omega)
  have d17 := (red A 1 6 7).1 (by omega) (by omega)
  have d03 := (red A 0 1 3).1 (by omega) (by omega)
  have z3 : F.D 0 3 ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 3).1 e
    rw [md 0 (by omega), md 3 (by omega)] at this
    omega
  by_contra hcon
  have d06 := (red A 0 1 6).2.2 (by omega)
  -- the last conjunct: no contact across `-x, a, b, -h`
  have rr := (h5 n F S.hyp).2.2.2.2.2.2.2.1 s0
  -- `07` is not a contact
  have n1 : F.D 0 7 ≠ 1 - n := fun e ↦ by
    have hm : F.m 0 = 7 := (m_eq A (by omega)).2 e
    have key := (hA n F S.hyp).2.2.2 s0
    rw [hm] at key
    have hp (j : ℕ) (hj : j ≤ 6) (e : F.p 1 = j) : F.D 1 j = n - 1 := (p_eq A (by omega)).1 e
    have hc : F.p 1 = 2 ∨ F.p 1 = 3 ∨ F.p 1 = 4 ∨ F.p 1 = 5 ∨ F.p 1 = 6 := by omega
    rcases hc with e | e | e | e | e <;> have := hp _ (by omega) e <;> omega
  have n2 : F.D 0 7 ≠ n - 1 := fun e ↦ by
    have hp : F.p 0 = 7 := (p_eq A (by omega)).2 e
    have hm : F.m 7 = 0 := by
      have := (A.p_m 0 7).1 (by rw [md 7 (by omega), hp])
      rwa [md 0 (by omega)] at this
    have key := (hA n (F.shift 6) S.hyp).2.2.1 (by rw [A.shift_x]; exact s6)
    rw [A.shift_m, A.shift_p, md 6 (by omega)] at key
    simp only [Nat.reduceAdd, Nat.add_zero, hm] at key
    have hpl := A.p_lt 6
    have hr : 1 ≤ F.p 6 ∧ F.p 6 ≤ 5 := by
      unfold rel at key
      split_ifs at key <;> omega
    have hq (j : ℕ) (hj : j ≤ 5) (e : F.p 6 = j) : F.D j 6 = 1 - n := by
      have := (p_eq A (i := 6) (j := j) (by omega)).1 e
      have := A.D_anti 6 j
      omega
    have hc : F.p 6 = 1 ∨ F.p 6 = 2 ∨ F.p 6 = 3 ∨ F.p 6 = 4 ∨ F.p 6 = 5 := by omega
    rcases hc with e | e | e | e | e <;> have t := hq _ (by omega) e
    · omega
    · have := (S.pos 2).c4 t; simp only [Nat.reduceAdd] at this; omega
    · have := (S.pos 3).c3 t; simp only [Nat.reduceAdd] at this; omega
    · exact (S.pos 4).c2 t
    · omega
  have N := noDbl7 S
    (fun _ ↦ ⟨fun e ↦ by
        have := (S.plus 0).2.1 e
        simp only [Nat.zero_add] at this
        omega,
      fun e ↦ by
        have := (S.plus 0).2.2.1 e
        simp only [Nat.zero_add] at this
        omega,
      by omega, n2⟩)
    (fun _ ↦ ⟨fun e ↦ by
        have := (S.pos 0).c3 e
        simp only [Nat.zero_add] at this
        omega,
      fun e ↦ by
        have := (S.pos 0).c4 e
        simp only [Nat.zero_add] at this
        omega, by omega, n1⟩)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.plus 3).2.2.1 e
        simp only [Nat.reduceAdd] at this
        omega,
      fun e ↦ by
        have := (S.plus 4).2.1 e
        simp only [Nat.reduceAdd] at this
        omega⟩)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.pos 3).c4 e
        simp only [Nat.reduceAdd] at this
        omega,
      fun e ↦ by
        have := (S.pos 4).c3 e
        simp only [Nat.reduceAdd] at this
        omega⟩)
    (by omega)
    (fun _ ↦ ⟨by omega, by omega, by omega⟩)
    (fun _ ↦ ⟨by omega,
      fun e ↦ by
        have := (S.pos 2).c4 e
        simp only [Nat.reduceAdd] at this
        omega,
      fun e ↦ by
        have := (S.pos 3).c3 e
        simp only [Nat.reduceAdd] at this
        omega⟩)
    (by omega)
  have r := (hRu n F 7 S.hyp (by omega) (by omega) N).2.2.2.2.2.1
  simp only [Nat.reduceSub] at r
  have := r s0 (by omega) s6
  omega

/-- The trial on the first five of the steps `-z, u, -x, a, b, -h, w, -k` with `u`, `w` low,
`x < a + b`: the second mark of `B` is first on the exterior. -/
theorem triple_case (hA : AdjStatement) (hFi : FirstStatement) {F : Frame n} (S : Std F)
    (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s3 : 0 < F.x 3) (s4 : 0 < F.x 4)
    (s6 : 0 < F.x 6) (s7 : F.x 7 < 0)
    (hu : -F.x 0 - F.x 2 - F.x 1 = n + 1) (hw : -F.x 5 - F.x 7 - F.x 6 = n + 1)
    (hx : -F.x 2 < F.x 3 + F.x 4) : False := by
  have A := S.api
  have hn := S.nine
  have b0 : F.D 0 1 = F.x 0 := rfl
  have b1 : F.D 1 2 = F.x 1 := rfl
  have b2 : F.D 2 3 = F.x 2 := rfl
  have b3 : F.D 3 4 = F.x 3 := rfl
  have b4 : F.D 4 5 = F.x 4 := rfl
  have b5 : F.D 5 6 = F.x 5 := rfl
  have b6 : F.D 6 7 = F.x 6 := rfl
  have b7 : F.D 7 8 = F.x 7 := rfl
  have t0 := S.step 0
  have t1 := S.step 1
  have t2 := S.step 2
  have t3 := S.step 3
  have t4 := S.step 4
  have t5 := S.step 5
  have t6 := S.step 6
  have t7 := S.step 7
  have pr := (S.pos 3).pair s3 s4
  simp only [Nat.reduceAdd] at pr
  have d13 := (red A 1 2 3).1 (by omega) (by omega)
  have d14 := (red A 1 3 4).1 (by omega) (by omega)
  have d15 := (red A 1 4 5).1 (by omega) (by omega)
  have d05 := (red A 0 1 5).1 (by omega) (by omega)
  have d16 := (red A 1 5 6).1 (by omega) (by omega)
  have d17 := (red A 1 6 7).1 (by omega) (by omega)
  have d57 := (red A 5 6 7).1 (by omega) (by omega)
  have d58 := (red A 5 7 8).2.2 (by omega)
  obtain ⟨⟨a01, b01⟩, ⟨a02, b02⟩, a05, b05⟩ := S.near 0
  obtain ⟨⟨a12, b12⟩, ⟨a13, b13⟩, a16, b16⟩ := S.near 1
  obtain ⟨-, ⟨a24, b24⟩, -⟩ := S.near 2
  obtain ⟨⟨a34, b34⟩, -⟩ := S.near 3
  obtain ⟨⟨a45, b45⟩, ⟨a46, b46⟩, -⟩ := S.near 4
  have p5 : F.p 5 = 8 := (p_eq A (by omega)).2 (by omega)
  have ne8 (i : ℕ) (hi : i < 5) : F.p i ≠ 8 := fun e ↦ by
    have := A.p_inj i 5 (by omega)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have q1 : 7 < F.p 1 := by
    refine p_ext A (by omega) fun j hj hne ↦ ?_
    interval_cases j
    exacts [anti_p A b01, absurd rfl hne, a12, a13, by omega, by omega, a16, by omega]
  have q4 : 7 < F.p 4 := by
    refine p_ext A (by omega) fun j hj hne ↦ ?_
    interval_cases j
    · exact anti_p A fun e ↦ by
        have := (S.pos 0).c4 e
        simp only [Nat.zero_add] at this
        omega
    · exact anti_p A (by omega)
    · exact anti_p A b24
    · exact anti_p A b34
    · exact absurd rfl hne
    · exact a45
    · exact a46
    · exact fun e ↦ by
        have := (S.plus 4).2.1 e
        simp only [Nat.reduceAdd] at this
        omega
  have q0 := ((hA n F S.hyp).2.2.2 s0).2
  have e1 := ne8 1 (by omega)
  have e4 := ne8 4 (by omega)
  have hτ : ¬ 0 < F.D 0 5 := by omega
  have h0' : ¬ 0 < F.x 0 := by omega
  have hmA : F.mA 5 = F.m 0 := by simp only [Frame.mA, hτ, ↓reduceIte]
  have hmB : F.mB 5 = 8 := by simp only [Frame.mB, hτ, ↓reduceIte, p5]
  have hmX : F.mX = F.p 1 := by simp only [Frame.mX, h0', ↓reduceIte]
  have hmY : F.mY 5 = F.p 4 := by simp only [Frame.mY, Nat.reduceSub, s4, ↓reduceIte]
  refine hFi n F 5 S.hyp (by omega) (by omega) ?_ (by omega) ?_
  · refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega
  · refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> omega

end NoLow
end BergeFulkersonPermutation
end GraphPuzzles
