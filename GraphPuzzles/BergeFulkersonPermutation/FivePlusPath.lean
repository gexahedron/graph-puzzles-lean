module

public import GraphPuzzles.BergeFulkersonPermutation.FivePlusWord

@[expose] public section

/-!
# Five consecutive positive steps: the paths of the trial on `0, 5`

The comparisons of the shorter trials at the labels `s, …`, the exclusion of a contact of `0` and
`5`, and the path of doubled edges starting at `X = u_0` for a sum of the five steps between `2n`
and `3n`; the path starting at `Y = u_5` is obtained by reversal.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace FivePlus

variable {n : ℕ}

/-- The adjacent test at the labels `s, s + 1`. -/
theorem adj_at (hF : FrameStatement) (hA : AdjStatement) {F : Frame n} (G : Good F) (s : ℕ)
    (hs : s < 5) : 2 ≤ rel n s (F.m (s + 1)) ∧ rel n s (F.m (s + 1)) < rel n s (F.p s) := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have := (hA n (F.shift s) G.hyp).2.2.1
  simp only [A.shift_x, A.shift_m, A.shift_p, Nat.add_zero,
    Nat.mod_eq_of_lt (show s < n by omega)] at this
  exact this (by have := G.step s hs; omega)

/-- The comparisons of Lemma 5.3 at the labels `s, …, s + 3`. -/
theorem ss_at (hF : FrameStatement) (hS : SsStatement) {F : Frame n} (G : Good F) (s : ℕ)
    (hs : s + 3 ≤ 5) :
    (n < F.x s + F.x (s + 1) → n < F.x (s + 1) + F.x (s + 2) →
      (F.D s (s + 2) ≠ 1 - n → F.D (s + 1) (s + 3) ≠ 1 - n →
        3 < rel n s (F.p (s + 3)) ∧ rel n s (F.p (s + 3)) < rel n s (F.m s)) ∧
      (F.D s (s + 2) = 1 - n →
        3 < rel n s (F.p (s + 3)) ∧ rel n s (F.p (s + 3)) < rel n s (F.m (s + 1))) ∧
      (F.D (s + 1) (s + 3) = 1 - n →
        3 < rel n s (F.p (s + 2)) ∧ rel n s (F.p (s + 2)) < rel n s (F.m s))) ∧
    (F.x s + F.x (s + 1) < n → F.D (s + 1) (s + 3) = 1 - n →
      3 < rel n s (F.m (s + 2)) ∧ rel n s (F.m (s + 2)) < rel n s (F.p s)) := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have B := hF n (F.shift s) G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have := hS n (F.shift s) G.hyp
  simp only [Ne, m_eq B (show 2 < n by omega), m_eq B (show 3 < n by omega)] at this
  simp only [A.shift_x, A.shift_D, A.shift_m, A.shift_p, Nat.add_zero,
    Nat.mod_eq_of_lt (show s < n by omega)] at this
  have a := G.step s (by omega)
  have b := G.step (s + 1) (by omega)
  have c := G.step (s + 2) (by omega)
  have t := this (by omega) (by omega) (by omega)
  exact ⟨fun u v ↦ (t.1 u v).2, t.2⟩

/-- **The ends cannot be adjacent.** -/
theorem no_contact (hF : FrameStatement) (hA : AdjStatement) (hS : SsStatement) {F : Frame n}
    (G : Good F) (h2 : 2 * n < F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4) :
    F.D 0 5 ≠ n - 1 ∧ F.D 0 5 ≠ 1 - n := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  obtain ⟨-, q, hq, e5⟩ := G.disp A
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have t0 := (G.three 0 (by omega)).2
  have t1 := G.three 1 (by omega)
  have t2 := (G.three 2 (by omega)).2
  simp only [Nat.zero_add, Nat.reduceAdd] at t0 t1 t2
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · -- `0⁺ = 5` forces `1⁻ = 3` and `4⁺ = 2`
    have p0 : F.p 0 = 5 := (p_eq A (by omega)).2 e
    have m5 : F.m 5 = 0 := (m_eq A (by omega)).2 (by rw [A.D_anti 0 5]; omega)
    have a0 := adj_at hF hA G 0 (by omega)
    have a4 := adj_at hF hA G 4 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd] at a0 a4
    rw [p0] at a0
    rw [m5] at a4
    have m1 : F.D 1 (F.m 1) = 1 - n := (m_eq A (A.m_lt 1)).1 rfl
    have p4 : F.D 4 (F.p 4) = n - 1 := (p_eq A (A.p_lt 4)).1 rfl
    have p4l := A.p_lt 4
    simp only [rel] at a0 a4
    have m1' : F.m 1 = 3 := by
      by_contra hc
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at a0
      exact G.cm 1 (F.m 1) (by omega) (by omega) (by omega) (by omega) m1
    have p4b : 0 < F.p 4 ∧ F.p 4 < 4 := by
      split_ifs at a4 <;> omega
    have p4' : F.p 4 = 2 := by
      by_contra hc
      rw [A.D_anti (F.p 4) 4] at p4
      exact G.cm (F.p 4) 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [m1'] at m1
    rw [p4', A.D_anti 2 4] at p4
    exact G.both 1 (by omega) ⟨m1, by simp only [Nat.reduceAdd]; omega⟩
  · -- `0⁻ = 5`: the comparisons across a large pair have no room
    have m0 : F.m 0 = 5 := (m_eq A (by omega)).2 e
    have p5 : F.p 5 = 0 := (p_eq A (by omega)).2 (by rw [A.D_anti 0 5]; omega)
    have hs : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 = 3 * n + 1 := by
      rcases hq with rfl | rfl | rfl <;> omega
    rcases t1.1 with c | c
    · have s := (ss_at hF hS G 0 (by omega)).1 (by simp only [Nat.zero_add]; omega)
        (by simp only [Nat.zero_add]; omega)
      simp only [Nat.zero_add, m0, rel, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at s
      have h02 : F.D 0 2 ≠ 1 - n := fun e' ↦ by
        have := G.two 0 (by omega) (by simpa using e')
        simp only [Nat.zero_add] at this
        omega
      by_cases h13 : F.D 1 3 = 1 - n
      · have := s.2.2 h13
        exact G.cp 2 4 (by omega) (by omega) (by omega) ((p_eq A (by omega)).1 (by omega))
      · have := s.1 h02 h13
        exact G.cp 3 4 (by omega) (by omega) (by omega) ((p_eq A (by omega)).1 (by omega))
    · have s := (ss_at hF hS G 2 (by omega)).1 (by simp only [Nat.reduceAdd]; omega)
        (by simp only [Nat.reduceAdd]; omega)
      simp only [Nat.reduceAdd, p5, rel] at s
      have h35 : F.D 3 5 ≠ 1 - n := fun e' ↦ by
        have := G.two 3 (by omega) e'
        simp only [Nat.reduceAdd] at this
        omega
      have back : ∀ i j, j < i → i ≤ 5 → i ≠ j + 5 → F.m i ≠ j := fun i j hji hi h5 e' ↦ by
        have := (m_eq A (by omega)).1 e'
        rw [A.D_anti j i] at this
        exact G.cp j i hji hi h5 (by omega)
      by_cases h24 : F.D 2 4 = 1 - n
      · have r := s.2.1 h24
        have b0 := back 3 0 (by omega) (by omega) (by omega)
        have b1 := back 3 1 (by omega) (by omega) (by omega)
        have := A.m_lt 3
        split_ifs at r <;> omega
      · have r := s.1 h24 h35
        have b0 := back 2 0 (by omega) (by omega) (by omega)
        have b1 := back 2 1 (by omega) (by omega) (by omega)
        have := A.m_lt 2
        split_ifs at r <;> omega

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

/-- Doubled edges on the forward selected arc: from a label at odd distance from `0` to the label
before it, and on across its spoke. -/
theorem back_step {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1)
    (hn : 9 ≤ n) {j : ℕ} (h0 : 0 < F.D 0 5) (hj : (F.fd (F.lab j) : ℤ) ≤ n - F.D 0 5)
    (ho : F.fd (F.lab j) % 2 = 1) (m0 : F.m j ≠ 0) (m5 : F.m j ≠ 5) :
    DJoin F.π (F.mult 5) (F.vv j) (F.uv (F.m j)) := by
  obtain ⟨d1, -, d3, -⟩ := hD n F 5 hodd (by omega) (by omega)
  have lm : F.lab (F.m j) = F.dn (F.lab j) := A.lab_num _
  have gl := A.fd_lt (F.lab j)
  have ml := A.m_lt j
  have fm : F.fd (F.lab (F.m j)) = F.fd (F.lab j) - 1 := by
    rw [lm, A.fd_dn]
    have : F.fd (F.lab j) + (n - 1) = (F.fd (F.lab j) - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have um : F.up (F.lab (F.m j)) = F.lab j := by
    apply A.fd_inj
    rw [A.fd_up, fm, Nat.mod_eq_of_lt (by omega)]
    omega
  have e1 := d3 (F.lab (F.m j)) h0 (by rw [fm]; omega) (by rw [fm]; omega)
  rw [um] at e1
  exact (Relation.ReflTransGen.single (dAdj_symm e1)).tail
    (dAdj_symm (d1 _ (lab_ne A ml (by omega) m0) (lab_ne A ml (by omega) m5)))

/-- The path starting at `X = u_0`, for a sum of the five steps between `2n` and `3n`. -/
theorem xpath (hF : FrameStatement) (hD : DAdjStatement) (hA : AdjStatement) (hS : SsStatement)
    {F : Frame n} (G : Good F) (h2 : 2 * n < F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4)
    (h3 : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 3 * n) :
    (∃ j, (j = 1 ∨ j = 2) ∧ F.onH 5 (F.vv j) ∧ DJoin F.π (F.mult 5) (F.uv 0) (F.vv j)) ∨
    ∃ w : Fin n, DJoin F.π (F.mult 5) (F.uv 0) (false, w) ∧ 5 < F.num w ∧ F.num w < F.p 0 ∧
      F.x 1 + F.x 2 + F.x 3 + F.x 4 < 2 * n ∧ (F.m 1 ≠ 3 → F.num w = F.m 1) ∧
      (F.m 1 = 3 → F.num w = F.m 2) := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have hodd := G.hyp.1
  obtain ⟨e2, q, hq, e5⟩ := G.disp A
  obtain ⟨d1, d2, -, -⟩ := hD n F 5 hodd (by omega) (by omega)
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have s2 := G.step 2 (by omega)
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have t2 := (G.three 2 (by omega)).2
  simp only [Nat.reduceAdd] at t2
  have hτ : F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 - 2 * n := by
    have := A.D_lt 0 5
    rcases hq with rfl | rfl | rfl <;> omega
  have g5 := fd_five A hn
  have hτ0 : 0 < F.D 0 5 := by omega
  simp only [show ¬ F.D 0 5 < 0 by omega, ↓reduceIte] at g5
  have ne := fun a b ha hb hab ↦ lab_ne A (a := a) (b := b) ha hb hab
  have g1 : (F.fd (F.lab 1) : ℤ) = n - F.x 0 := by
    have := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change _ = if F.x 0 < 0 then -F.x 0 else n - F.x 0 at this
    simp only [show ¬ F.x 0 < 0 by omega, ↓reduceIte] at this
    exact this
  have ne15 : F.fd (F.lab 1) ≠ F.fd (F.lab 5) := fun e ↦
    ne 1 5 (by omega) (by omega) (by omega) (A.fd_inj _ _ e)
  have ne25 : F.fd (F.lab 2) ≠ F.fd (F.lab 5) := fun e ↦
    ne 2 5 (by omega) (by omega) (by omega) (A.fd_inj _ _ e)
  have onv (j : ℕ) (hj : (n : ℤ) - F.fd (F.lab j) ≤ F.D 0 5) : F.onH 5 (F.vv j) :=
    Or.inr (Or.inl ⟨hτ0, by rw [Equiv.symm_apply_apply]; exact hj⟩)
  have j1 : DJoin F.π (F.mult 5) (F.uv 0) (F.vv 1) :=
    (Relation.ReflTransGen.single (d2 0 (by omega))).tail
      (d1 _ (ne 1 0 (by omega) (by omega) (by omega)) (ne 1 5 (by omega) (by omega) (by omega)))
  by_cases c1 : (n : ℤ) - F.fd (F.lab 1) ≤ F.D 0 5
  · exact Or.inl ⟨1, Or.inl rfl, onv 1 c1, j1⟩
  have back : ∀ i j, j < i → i ≤ 5 → i ≠ j + 5 → F.m i ≠ j := fun i j hji hi h5 e' ↦ by
    have := (m_eq A (by omega)).1 e'
    rw [A.D_anti j i] at this
    exact G.cp j i hji hi h5 (by omega)
  have fwd : ∀ i j, i < j → j ≤ 5 → j ≠ i + 5 → j ≠ i + 2 → F.m i ≠ j :=
    fun i j hij hj h5 h2 e' ↦ G.cm i j hij hj h5 h2 ((m_eq A (by omega)).1 e')
  have k1 := j1.trans (back_step A hD hodd hn hτ0 (j := 1) (by omega) (by omega)
    (back 1 0 (by omega) (by omega) (by omega)) (fwd 1 5 (by omega) (by omega) (by omega)
      (by omega)))
  have num (i : ℕ) (hi : i < n) : F.num (F.lab i) = i := by
    rw [A.num_lab, Nat.mod_eq_of_lt hi]
  by_cases c13 : F.m 1 = 3
  · have e13 := (m_eq A (by omega)).1 c13
    have w13 := G.two 1 (by omega) e13
    simp only [Nat.reduceAdd] at w13
    rw [c13] at k1
    have j2 : DJoin F.π (F.mult 5) (F.uv 0) (F.vv 2) :=
      (k1.tail (dAdj_symm (d2 1 (by omega)))).tail
        (d1 _ (ne 2 0 (by omega) (by omega) (by omega))
          (ne 2 5 (by omega) (by omega) (by omega)))
    have g2 := A.fdn_eq 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change (F.fd (F.lab 2) : ℤ) = _ at g2
    by_cases c2 : (n : ℤ) - F.fd (F.lab 2) ≤ F.D 0 5
    · exact Or.inl ⟨2, Or.inr rfl, onv 2 c2, j2⟩
    have l02 := A.D_lt 0 2
    have small : F.x 0 + F.x 1 < n ∧ F.D 0 2 = F.x 0 + F.x 1 := by
      split_ifs at g2 <;> omega
    simp only [show ¬ F.D 0 2 < 0 by omega, ↓reduceIte] at g2
    have m24 : F.m 2 ≠ 4 := fun e' ↦
      G.both 1 (by omega) ⟨e13, (m_eq A (by omega)).1 e'⟩
    have m25 := fwd 2 5 (by omega) (by omega) (by omega) (by omega)
    have k2 := j2.trans (back_step A hD hodd hn hτ0 (j := 2) (by omega) (by omega)
      (back 2 0 (by omega) (by omega) (by omega)) m25)
    have s := (ss_at hF hS G 0 (by omega)).2 (by simpa using small.1) (by simpa using e13)
    simp only [Nat.zero_add, rel, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at s
    refine Or.inr ⟨F.lab (F.m 2), k2, ?_⟩
    rw [num _ (A.m_lt 2)]
    exact ⟨by omega, by omega, by omega, fun c ↦ absurd c13 c, fun _ ↦ rfl⟩
  · have s := adj_at hF hA G 0 (by omega)
    simp only [Nat.zero_add, rel, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at s
    have m12 : F.m 1 ≠ 2 := fun e' ↦ by
      have : F.x 1 = 1 - n := (m_eq A (by omega)).1 e'
      omega
    have m14 := fwd 1 4 (by omega) (by omega) (by omega) (by omega)
    have m15 := fwd 1 5 (by omega) (by omega) (by omega) (by omega)
    refine Or.inr ⟨F.lab (F.m 1), k1, ?_⟩
    rw [num _ (A.m_lt 1)]
    exact ⟨by omega, by omega, by omega, fun _ ↦ rfl, fun c ↦ absurd c c13⟩

/-- Reversal does not change the trial. -/
theorem rev_mult {F : Frame n} (A : FrameApi F) : (F.rev 5).mult 5 = F.mult 5 := by
  have e : (F.rev 5).lab 5 = F.lab 0 := A.rev_lab 5 5 le_rfl
  have e0 : F.fwdU = true → F.lab 0 = F.i := fun h ↦ by
    unfold Frame.lab sh
    simp [h, Nat.mod_eq_of_lt F.i.isLt]
  unfold Frame.mult
  rw [e]
  cases h : F.fwdU
  · simp [Frame.rev, h]
  · simp [Frame.rev, h, e0 h]

/-- The path starting at `Y = u_5`, for a sum of the five steps between `2n` and `3n`. -/
theorem ypath (hF : FrameStatement) (hTr : TravStatement) (hD : DAdjStatement)
    (hA : AdjStatement) (hS : SsStatement) {F : Frame n} (G : Good F) (G' : Good (F.rev 5))
    (h2 : 2 * n < F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4)
    (h3 : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 3 * n) :
    (∃ j, (j = 3 ∨ j = 4) ∧ F.onH 5 (F.vv j) ∧ DJoin F.π (F.mult 5) (F.uv 5) (F.vv j)) ∨
    ∃ w : Fin n, DJoin F.π (F.mult 5) (F.uv 5) (false, w) ∧ 5 < F.num w ∧ F.m 5 < F.num w ∧
      F.x 0 + F.x 1 + F.x 2 + F.x 3 < 2 * n ∧ (F.m 2 ≠ 4 → F.num w = F.p 4) ∧
      (F.m 2 = 4 → F.num w = F.p 3) := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have x0 : (F.rev 5).x 0 = F.x 4 := A.rev_x 5 0 (by omega)
  have x1 : (F.rev 5).x 1 = F.x 3 := A.rev_x 5 1 (by omega)
  have x2 : (F.rev 5).x 2 = F.x 2 := A.rev_x 5 2 (by omega)
  have x3 : (F.rev 5).x 3 = F.x 1 := A.rev_x 5 3 (by omega)
  have x4 : (F.rev 5).x 4 = F.x 0 := A.rev_x 5 4 (by omega)
  have key := xpath hF hD hA hS G' (by omega) (by omega)
  have u0 : (F.rev 5).uv 0 = F.uv 5 := by
    rw [Frame.uv, A.rev_lab 5 0 (by omega)]; rfl
  have hv (j : ℕ) (hj : j ≤ 5) : (F.rev 5).vv j = F.vv (5 - j) := by
    rw [Frame.vv, A.rev_lab 5 j hj]; rfl
  have hon (v : Bool × Fin n) : (F.rev 5).onH 5 v ↔ F.onH 5 v := by
    rw [← (hTr n F 5 G.hyp.1 (by omega) (by omega) (by omega)).2.1 v,
      ← (hTr n (F.rev 5) 5 G.hyp.1 (by omega) (by omega) (by omega)).2.1 v, rev_mult A]
    rfl
  have p0 : (F.rev 5).p 0 = revnum n 5 (F.m 5) := A.rev_p 5 0 (by omega) (by omega)
  have m1 : (F.rev 5).m 1 = revnum n 5 (F.p 4) := A.rev_m 5 1 (by omega) (by omega)
  have m2 : (F.rev 5).m 2 = revnum n 5 (F.p 3) := A.rev_m 5 2 (by omega) (by omega)
  have pm : F.p 4 = 2 ↔ F.m 2 = 4 := by
    have := A.p_m 4 2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [rev_mult A, u0, p0, m1, m2, x1, x2, x3, x4] at key
  have hπ : (F.rev 5).π = F.π := rfl
  rw [hπ] at key
  rcases key with ⟨j, hj, h, d⟩ | ⟨w, d, k1, k2, k3, k4, k5⟩
  · rw [hon, hv j (by omega)] at h
    rw [hv j (by omega)] at d
    exact Or.inl ⟨5 - j, by omega, h, d⟩
  · rw [A.rev_num 5 w (by omega)] at k1 k2 k4 k5
    have l1 := A.num_lt w
    have l2 := A.m_lt 5
    have l3 := A.p_lt 4
    have l4 := A.p_lt 3
    refine Or.inr ⟨w, d, ?_⟩
    have inj (a b : ℕ) (ha : a < n) (hb : b < n) (e : revnum n 5 a = revnum n 5 b) : a = b := by
      unfold revnum at e
      split_ifs at e <;> omega
    have r3 : revnum n 5 (F.p 4) = 3 ↔ F.p 4 = 2 := by
      unfold revnum
      split_ifs <;> omega
    rw [Ne, r3, pm] at k4
    rw [r3, pm] at k5
    refine ⟨?_, ?_, by omega, fun c ↦ inj _ _ l1 l3 (k4 c), fun c ↦ inj _ _ l1 l4 (k5 c)⟩
    · unfold revnum at k1
      split_ifs at k1 <;> omega
    · unfold revnum at k1 k2
      split_ifs at k1 k2 <;> omega

end FivePlus
end BergeFulkersonPermutation
end GraphPuzzles
