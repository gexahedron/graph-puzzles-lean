module

public import GraphPuzzles.BergeFulkersonPermutation.TableBasic

@[expose] public section

/-!
# The three word tests

`TableStatement`: under `Frame.NoDbl` the eight marks of the trial on `0, ℓ` are those of the
table; since the trial fails, their word does not pass the test. The statement is proved for a
positive full displacement and transferred by `Frame.flip`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Table

variable {n : ℕ}

/-- The positions of the eight marks, for the length `t` of the even arc of `V` and the
positions `q` of the second marks. -/
def pos8 (t : ℕ) (q : Fin 4 → ℕ) : Fin 8 → ℕ :=
  ![0, 1, 1 + t, 2 + t, q 0, q 1, q 2, q 3]

/-- The word of the letters of the marks in the order `o`. -/
def word8 (o : Fin 8 → Fin 8) : List (Fin 4) :=
  List.ofFn fun k ↦ (⟨(o k).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)

/-- The word of the eight marks of a failing trial does not pass the test. -/
theorem word_bad {F : Frame n} (A : FrameApi F) (h4 : GenFourStatement) (h : Hyp F) {ℓ : ℕ}
    (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (mk : Fin 4 → Bool × Fin n)
    (q : Fin 4 → ℕ) (hJ : ∀ k, DJoin F.π (F.mult ℓ) (F.start ℓ k) (mk k))
    (hM : ∀ k, Mark F ℓ (mk k) (q k)) (o : Fin 8 → Fin 8)
    (ho : ∀ k : Fin 7, pos8 (F.D 0 ℓ).natAbs q (o k.castSucc) <
      pos8 (F.D 0 ℓ).natAbs q (o k.succ)) : goodWord (word8 o) = false := by
  by_contra hg
  have l0 := lab_ne A ℓ 0 hn (by omega) (by omega)
  have fl : (F.fd (F.lab ℓ) : ℤ) = n - F.D 0 ℓ := by
    have h1 := A.fdn_eq ℓ (by rw [Nat.mod_eq_of_lt hn]; omega)
    have h2 : F.fdn ℓ = F.fd (F.lab ℓ) := rfl
    split_ifs at h1 <;> omega
  have hB : F.hpos ℓ (true, F.π (F.lab ℓ)) = 1 + (F.D 0 ℓ).natAbs := by
    have : F.hpos ℓ (true, F.π (F.lab ℓ)) = 1 + (n - F.fd (F.lab ℓ)) := by
      simp [Frame.hpos, l0, hτ]
    omega
  have hY : F.hpos ℓ (false, F.lab ℓ) = 2 + (F.D 0 ℓ).natAbs := by
    simp [Frame.hpos, l0, A.num_lab, Nat.mod_eq_of_lt hn]
  have hp : ∀ k, F.hpos ℓ (F.marks8 ℓ mk k) = pos8 (F.D 0 ℓ).natAbs q k := by
    intro k
    fin_cases k
    · simp [Frame.marks8, Frame.start, Frame.uv, Frame.hpos, pos8]
    · simp [Frame.marks8, Frame.start, Frame.vv, Frame.hpos, pos8]
    · exact hB
    · exact hY
    · exact (hM 0).2.2
    · exact (hM 1).2.2
    · exact (hM 2).2.2
    · exact (hM 3).2.2
  exact not_succeeds h (Or.inr hℓ) hn (h4 n F ℓ h.1 (Or.inr hℓ) hn mk hJ (fun k ↦ (hM k).1)
    (fun k ↦ (hM k).2.1) o (fun k ↦ by rw [hp, hp]; exact ho k) (by simpa [word8] using hg))

/-- The facts used by the word tests, for a positive full displacement and the length `t` of
the even arc of `V`. -/
structure Ctx (F : Frame n) (ℓ t : ℕ) : Prop where
  A : FrameApi F
  h3 : 3 ≤ ℓ
  hn : ℓ < n
  hτ : 0 < F.D 0 ℓ
  ht : (F.D 0 ℓ).natAbs = t
  hN : F.NoDbl ℓ
  jA : DJoin F.π (F.mult ℓ) (F.start ℓ 1) (false, F.lab (F.mA ℓ))
  jB : DJoin F.π (F.mult ℓ) (F.start ℓ 2) (false, F.lab (F.mB ℓ))
  jX : F.Xext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 0) (false, F.lab F.mX)
  jX' : ¬ F.Xext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 0) (true, F.π (F.lab 1)) ∧
    (n : ℤ) - F.D 0 ℓ < F.fdn 1
  jY : F.Yext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 3) (false, F.lab (F.mY ℓ))
  jY' : ¬ F.Yext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 3) (true, F.π (F.lab (ℓ - 1))) ∧
    (n : ℤ) - F.D 0 ℓ < F.fdn (ℓ - 1)
  ext : ∀ e, ℓ < e → e < n → Mark F ℓ (false, F.lab e) (2 + t + (e - ℓ))
  lA : F.mA ℓ < n
  lB : F.mB ℓ < n
  lX : F.mX < n
  lY : F.mY ℓ < n
  f1 : F.fdn 1 < n
  f2 : F.fdn (ℓ - 1) < n
  key : ∀ (mk : Fin 4 → Bool × Fin n) (q : Fin 4 → ℕ),
    (∀ k, DJoin F.π (F.mult ℓ) (F.start ℓ k) (mk k)) → (∀ k, Mark F ℓ (mk k) (q k)) →
    ∀ o : Fin 8 → Fin 8, (∀ k : Fin 7, pos8 t q (o k.castSucc) < pos8 t q (o k.succ)) →
    goodWord (word8 o) = false

/-- The facts of `Ctx` hold for a failing trial with positive full displacement. -/
theorem ctx (hF : FrameStatement) (hD : DAdjStatement) (h4 : GenFourStatement)
    (F : Frame n) (ℓ : ℕ) (h : Hyp F) (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hn : ℓ < n)
    (hN : F.NoDbl ℓ) (hτ : 0 < F.D 0 ℓ) : Ctx F ℓ (F.D 0 ℓ).natAbs := by
  have hodd := h.1
  have A := hF n F hodd h.2.1
  have hlo : ℓ % 2 = 1 := by omega
  have h3 : 3 ≤ ℓ := by omega
  obtain ⟨jX, jX'⟩ := row_X A hD hodd hlo h3 hn hτ hN
  obtain ⟨jY, jY'⟩ := row_Y A hD hodd hlo h3 hn hτ hN
  exact {
    A := A, h3 := h3, hn := hn, hτ := hτ, ht := rfl, hN := hN
    jA := row_A A hD hodd hlo hn hτ hN
    jB := row_B A hD hodd hlo hn hτ hN
    jX := jX, jX' := jX', jY := jY, jY' := jY'
    ext := fun _ he hen ↦ mark_ext A he hen
    lA := by simp only [Frame.mA, hτ, ↓reduceIte]; exact A.p_lt _
    lB := by simp only [Frame.mB, hτ, ↓reduceIte]; exact A.m_lt _
    lX := by unfold Frame.mX; split_ifs; exacts [A.m_lt _, A.p_lt _]
    lY := by unfold Frame.mY; split_ifs; exacts [A.p_lt _, A.m_lt _]
    f1 := A.fd_lt _
    f2 := A.fd_lt _
    key := word_bad A h4 h hℓ hn hτ }

/-- The second marks of `X` and `Y` are not both fixed. -/
theorem ext_or {F : Frame n} {ℓ t : ℕ} (C : Ctx F ℓ t) :
    F.Xext ℓ ∨ F.Yext ℓ := by
  obtain ⟨A, h3, hn, hτ, ht, ⟨nA, nB, nX, nY⟩, jA, jB, jX, jX', jY, jY', ext, lA, lB, lX, lY,
    f1, f2, key⟩ := C
  have mA := ext _ nA lA
  have mB := ext _ nB lB
  by_contra hc
  obtain ⟨hX, hY⟩ := not_or.1 hc
  obtain ⟨jX, gX⟩ := jX' hX
  obtain ⟨jY, gY⟩ := jY' hY
  have mX := mark_fix A hτ (by omega) (by omega) hn gX
  have mY := mark_fix A hτ (by omega) (by omega) hn gY
  have hab : F.mA ℓ ≠ F.mB ℓ := by
    simp only [Frame.mA, Frame.mB, hτ, ↓reduceIte]
    intro e
    have hc := A.p_lt 0
    have c1 := (A.p_iff 0 (F.p 0)).1 (Nat.mod_eq_of_lt hc).symm
    have c2 := (A.m_iff ℓ (F.p 0)).1 (by rw [Nat.mod_eq_of_lt hc, e])
    have c3 := A.D_anti ℓ (F.p 0)
    obtain ⟨q, hq, hh⟩ := A.D_chain 0 (F.p 0) ℓ
    have := A.D_lt 0 ℓ
    rcases hq with rfl | rfl | rfl <;> omega
  have hxy : F.fdn 1 ≠ F.fdn (ℓ - 1) := fun e ↦
    lab_ne A 1 (ℓ - 1) (by omega) (by omega) (by omega) (A.fd_inj _ _ e)
  have k0 := key ![_, _, _, _] ![_, _, _, _]
    (by intro k; fin_cases k; exacts [jX, jA, jB, jY])
    (by intro k; fin_cases k; exacts [mX, mA, mB, mY])
  have a1 : 1 < 1 + (n - F.fdn 1) := by omega
  have a2 : 1 < 1 + (n - F.fdn (ℓ - 1)) := by omega
  have a3 : 1 + (n - F.fdn 1) < 1 + t := by omega
  have a4 : 1 + (n - F.fdn (ℓ - 1)) < 1 + t := by omega
  have a5 : 1 + t < 2 + t := by omega
  have a6 : 2 + t < 2 + t + (F.mA ℓ - ℓ) := by omega
  have a7 : 2 + t < 2 + t + (F.mB ℓ - ℓ) := by omega
  rcases lt_or_gt_of_ne hxy with c | c <;> rcases lt_or_gt_of_ne hab with d | d
  · have a8 : 1 + (n - F.fdn (ℓ - 1)) < 1 + (n - F.fdn 1) := by omega
    have a9 : 2 + t + (F.mA ℓ - ℓ) < 2 + t + (F.mB ℓ - ℓ) := by omega
    have := k0 ![0, 1, 7, 4, 2, 3, 5, 6]
      (by intro k; fin_cases k; exacts [Nat.zero_lt_one, a2, a8, a3, a5, a6, a9])
    revert this; decide
  · have a8 : 1 + (n - F.fdn (ℓ - 1)) < 1 + (n - F.fdn 1) := by omega
    have a9 : 2 + t + (F.mB ℓ - ℓ) < 2 + t + (F.mA ℓ - ℓ) := by omega
    have := k0 ![0, 1, 7, 4, 2, 3, 6, 5]
      (by intro k; fin_cases k; exacts [Nat.zero_lt_one, a2, a8, a3, a5, a7, a9])
    revert this; decide
  · have a8 : 1 + (n - F.fdn 1) < 1 + (n - F.fdn (ℓ - 1)) := by omega
    have a9 : 2 + t + (F.mA ℓ - ℓ) < 2 + t + (F.mB ℓ - ℓ) := by omega
    have := k0 ![0, 1, 4, 7, 2, 3, 5, 6]
      (by intro k; fin_cases k; exacts [Nat.zero_lt_one, a1, a8, a4, a5, a6, a9])
    revert this; decide
  · have a8 : 1 + (n - F.fdn 1) < 1 + (n - F.fdn (ℓ - 1)) := by omega
    have a9 : 2 + t + (F.mB ℓ - ℓ) < 2 + t + (F.mA ℓ - ℓ) := by omega
    have := k0 ![0, 1, 4, 7, 2, 3, 6, 5]
      (by intro k; fin_cases k; exacts [Nat.zero_lt_one, a1, a8, a4, a5, a7, a9])
    revert this; decide

/-- The word test when only the second mark of `X` is fixed. -/
theorem test_X_fixed {F : Frame n} {ℓ t : ℕ} (C : Ctx F ℓ t) :
    ¬ F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 0, 2, 3] ++ List.ofFn fun k ↦ (![1, 2, 3] : Fin 3 → Fin 4) (o k)) =
        false := by
  obtain ⟨A, h3, hn, hτ, ht, ⟨nA, nB, nX, nY⟩, jA, jB, jX, jX', jY, jY', ext, lA, lB, lX, lY,
    f1, f2, key⟩ := C
  have mA := ext _ nA lA
  have mB := ext _ nB lB
  intro hX hY o ho
  obtain ⟨jX, gX⟩ := jX' hX
  have mX := mark_fix A hτ (by omega) (by omega) hn gX
  have nY := nY hY
  have mY := ext _ nY lY
  have k0 := key ![_, _, _, _] ![_, _, _, _]
    (by intro k; fin_cases k; exacts [jX, jA, jB, jY hY])
    (by intro k; fin_cases k; exacts [mX, mA, mB, mY])
  have a1 : 1 < 1 + (n - F.fdn 1) := by omega
  have a3 : 1 + (n - F.fdn 1) < 1 + t := by omega
  have a5 : 1 + t < 2 + t := by omega
  have o0 := ho 0
  have o1 := ho 1
  have hM : ∀ i, ℓ < (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) i := by
    intro i; fin_cases i; exacts [nA, nB, nY]
  have hP : ∀ i, pos8 t ![1 + (n - F.fdn 1), 2 + t + (F.mA ℓ - ℓ), 2 + t + (F.mB ℓ - ℓ),
      2 + t + (F.mY ℓ - ℓ)] ((![5, 6, 7] : Fin 3 → Fin 8) i) =
      2 + t + ((![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) i - ℓ) := by
    intro i; fin_cases i <;> rfl
  have w : ∀ a b c : Fin 3, word8 ![0, 1, 4, 2, 3, (![5, 6, 7] : Fin 3 → Fin 8) a,
      (![5, 6, 7] : Fin 3 → Fin 8) b, (![5, 6, 7] : Fin 3 → Fin 8) c] =
      [0, 1, 0, 2, 3] ++ [(![1, 2, 3] : Fin 3 → Fin 4) a, (![1, 2, 3] : Fin 3 → Fin 4) b,
        (![1, 2, 3] : Fin 3 → Fin 4) c] := by decide
  have := k0 ![0, 1, 4, 2, 3, (![5, 6, 7] : Fin 3 → Fin 8) (o 0),
      (![5, 6, 7] : Fin 3 → Fin 8) (o 1), (![5, 6, 7] : Fin 3 → Fin 8) (o 2)] (by
    have b0 := hM (o 0)
    have b1 := hM (o 1)
    intro k; fin_cases k
    exacts [Nat.zero_lt_one, a1, a3, a5,
      lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt b0)) (hP (o 0)).symm,
      lt_of_eq_of_lt (hP (o 0)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b0.le o0) _) (hP (o 1)).symm),
      lt_of_eq_of_lt (hP (o 1)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b1.le o1) _) (hP (o 2)).symm)])
  rw [w] at this
  exact this

/-- The word test when only the second mark of `Y` is fixed. -/
theorem test_Y_fixed {F : Frame n} {ℓ t : ℕ} (C : Ctx F ℓ t) :
    F.Xext ℓ → ¬ F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 3, 2, 3] ++ List.ofFn fun k ↦ (![0, 1, 2] : Fin 3 → Fin 4) (o k)) =
        false := by
  obtain ⟨A, h3, hn, hτ, ht, ⟨nA, nB, nX, nY⟩, jA, jB, jX, jX', jY, jY', ext, lA, lB, lX, lY,
    f1, f2, key⟩ := C
  have mA := ext _ nA lA
  have mB := ext _ nB lB
  intro hX hY o ho
  obtain ⟨jY, gY⟩ := jY' hY
  have mY := mark_fix A hτ (by omega) (by omega) hn gY
  have nX := nX hX
  have mX := ext _ nX lX
  have k0 := key ![_, _, _, _] ![_, _, _, _]
    (by intro k; fin_cases k; exacts [jX hX, jA, jB, jY])
    (by intro k; fin_cases k; exacts [mX, mA, mB, mY])
  have a1 : 1 < 1 + (n - F.fdn (ℓ - 1)) := by omega
  have a3 : 1 + (n - F.fdn (ℓ - 1)) < 1 + t := by omega
  have a5 : 1 + t < 2 + t := by omega
  have o0 := ho 0
  have o1 := ho 1
  have hM : ∀ i, ℓ < (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) i := by
    intro i; fin_cases i; exacts [nX, nA, nB]
  have hP : ∀ i, pos8 t ![2 + t + (F.mX - ℓ), 2 + t + (F.mA ℓ - ℓ), 2 + t + (F.mB ℓ - ℓ),
      1 + (n - F.fdn (ℓ - 1))] ((![4, 5, 6] : Fin 3 → Fin 8) i) =
      2 + t + ((![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) i - ℓ) := by
    intro i; fin_cases i <;> rfl
  have w : ∀ a b c : Fin 3, word8 ![0, 1, 7, 2, 3, (![4, 5, 6] : Fin 3 → Fin 8) a,
      (![4, 5, 6] : Fin 3 → Fin 8) b, (![4, 5, 6] : Fin 3 → Fin 8) c] =
      [0, 1, 3, 2, 3] ++ [(![0, 1, 2] : Fin 3 → Fin 4) a, (![0, 1, 2] : Fin 3 → Fin 4) b,
        (![0, 1, 2] : Fin 3 → Fin 4) c] := by decide
  have := k0 ![0, 1, 7, 2, 3, (![4, 5, 6] : Fin 3 → Fin 8) (o 0),
      (![4, 5, 6] : Fin 3 → Fin 8) (o 1), (![4, 5, 6] : Fin 3 → Fin 8) (o 2)] (by
    have b0 := hM (o 0)
    have b1 := hM (o 1)
    intro k; fin_cases k
    exacts [Nat.zero_lt_one, a1, a3, a5,
      lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt b0)) (hP (o 0)).symm,
      lt_of_eq_of_lt (hP (o 0)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b0.le o0) _) (hP (o 1)).symm),
      lt_of_eq_of_lt (hP (o 1)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b1.le o1) _) (hP (o 2)).symm)])
  rw [w] at this
  exact this

/-- The word test when all second marks are exterior. -/
theorem test_ext {F : Frame n} {ℓ t : ℕ} (C : Ctx F ℓ t) :
    F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 4 → Fin 4,
      (∀ k : Fin 3, (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 2, 3] ++ List.ofFn fun k ↦ o k) = false := by
  obtain ⟨A, h3, hn, hτ, ht, ⟨nA, nB, nX, nY⟩, jA, jB, jX, jX', jY, jY', ext, lA, lB, lX, lY,
    f1, f2, key⟩ := C
  have mA := ext _ nA lA
  have mB := ext _ nB lB
  intro hX hY o ho
  have nX := nX hX
  have nY := nY hY
  have mX := ext _ nX lX
  have mY := ext _ nY lY
  have k0 := key ![_, _, _, _] ![_, _, _, _]
    (by intro k; fin_cases k; exacts [jX hX, jA, jB, jY hY])
    (by intro k; fin_cases k; exacts [mX, mA, mB, mY])
  have a3 : 1 < 1 + t := by omega
  have a5 : 1 + t < 2 + t := by omega
  have o0 := ho 0
  have o1 := ho 1
  have o2 := ho 2
  have hM : ∀ i, ℓ < (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) i := by
    intro i; fin_cases i; exacts [nX, nA, nB, nY]
  have hP : ∀ i, pos8 t ![2 + t + (F.mX - ℓ), 2 + t + (F.mA ℓ - ℓ), 2 + t + (F.mB ℓ - ℓ),
      2 + t + (F.mY ℓ - ℓ)] ((![4, 5, 6, 7] : Fin 4 → Fin 8) i) =
      2 + t + ((![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) i - ℓ) := by
    intro i; fin_cases i <;> rfl
  have v : ∀ a : Fin 4, (⟨((![4, 5, 6, 7] : Fin 4 → Fin 8) a).val % 4,
      Nat.mod_lt _ (by decide)⟩ : Fin 4) = a := by decide
  have w : ∀ a b c d : Fin 4, word8 ![0, 1, 2, 3, (![4, 5, 6, 7] : Fin 4 → Fin 8) a,
      (![4, 5, 6, 7] : Fin 4 → Fin 8) b, (![4, 5, 6, 7] : Fin 4 → Fin 8) c,
      (![4, 5, 6, 7] : Fin 4 → Fin 8) d] = [0, 1, 2, 3] ++ [a, b, c, d] := by
    intro a b c d
    have : word8 ![0, 1, 2, 3, (![4, 5, 6, 7] : Fin 4 → Fin 8) a,
      (![4, 5, 6, 7] : Fin 4 → Fin 8) b, (![4, 5, 6, 7] : Fin 4 → Fin 8) c,
      (![4, 5, 6, 7] : Fin 4 → Fin 8) d] = [0, 1, 2, 3,
        ⟨((![4, 5, 6, 7] : Fin 4 → Fin 8) a).val % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨((![4, 5, 6, 7] : Fin 4 → Fin 8) b).val % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨((![4, 5, 6, 7] : Fin 4 → Fin 8) c).val % 4, Nat.mod_lt _ (by decide)⟩,
        ⟨((![4, 5, 6, 7] : Fin 4 → Fin 8) d).val % 4, Nat.mod_lt _ (by decide)⟩] := rfl
    rw [this, v, v, v, v]
    rfl
  have := k0 ![0, 1, 2, 3, (![4, 5, 6, 7] : Fin 4 → Fin 8) (o 0),
      (![4, 5, 6, 7] : Fin 4 → Fin 8) (o 1), (![4, 5, 6, 7] : Fin 4 → Fin 8) (o 2),
      (![4, 5, 6, 7] : Fin 4 → Fin 8) (o 3)] (by
    have b0 := hM (o 0)
    have b1 := hM (o 1)
    have b2 := hM (o 2)
    intro k; fin_cases k
    exacts [Nat.zero_lt_one, a3, a5,
      lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt b0)) (hP (o 0)).symm,
      lt_of_eq_of_lt (hP (o 0)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b0.le o0) _) (hP (o 1)).symm),
      lt_of_eq_of_lt (hP (o 1)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b1.le o1) _) (hP (o 2)).symm),
      lt_of_eq_of_lt (hP (o 2)) (lt_of_lt_of_eq
        (Nat.add_lt_add_left (Nat.sub_lt_sub_right b2.le o2) _) (hP (o 3)).symm)])
  rw [w] at this
  exact this

/-- The three word tests for a positive full displacement. -/
theorem table_pos (hF : FrameStatement) (hD : DAdjStatement) (h4 : GenFourStatement)
    (F : Frame n) (ℓ : ℕ) (h : Hyp F) (hℓ : ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) (hn : ℓ < n)
    (hN : F.NoDbl ℓ) (hτ : 0 < F.D 0 ℓ) :
    (F.Xext ℓ ∨ F.Yext ℓ) ∧
    (¬ F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 0, 2, 3] ++ List.ofFn fun k ↦ (![1, 2, 3] : Fin 3 → Fin 4) (o k)) =
        false) ∧
    (F.Xext ℓ → ¬ F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 3, 2, 3] ++ List.ofFn fun k ↦ (![0, 1, 2] : Fin 3 → Fin 4) (o k)) =
        false) ∧
    (F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 4 → Fin 4,
      (∀ k : Fin 3, (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 2, 3] ++ List.ofFn fun k ↦ o k) = false) :=
  have C := ctx hF hD h4 F ℓ h hℓ hn hN hτ
  ⟨ext_or C, test_X_fixed C, test_Y_fixed C, test_ext C⟩

/-- **The three word tests.** -/
theorem tableStatement (hF : FrameStatement) (hD : DAdjStatement) (h4 : GenFourStatement) :
    TableStatement := by
  intro n F ℓ h hℓ hn hN
  have A := hF n F h.1 h.2.1
  have nz (j k : ℕ) (hj : j < n) (hk : k < n) (hjk : j ≠ k) : F.D j k ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero j k).1 e
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
    exact hjk this
  have zτ := nz 0 ℓ (by omega) hn (by omega)
  rcases lt_or_gt_of_ne zτ with hτ | hτ
  · have z0 : F.x 0 ≠ 0 := nz 0 1 (by omega) (by omega) (by omega)
    have z1 : F.x (ℓ - 1) ≠ 0 := nz (ℓ - 1) (ℓ - 1 + 1) (by omega) (by omega) (by omega)
    have eX : F.flip.Xext ℓ ↔ F.Xext ℓ := by
      unfold Frame.Xext
      rw [A.flip_D, A.flip_x]
      omega
    have eY : F.flip.Yext ℓ ↔ F.Yext ℓ := by
      unfold Frame.Yext
      rw [A.flip_D, A.flip_x]
      omega
    have qX : F.flip.mX = F.mX := by
      unfold Frame.mX
      rw [A.flip_x, A.flip_m, A.flip_p]
      split_ifs <;> first | rfl | omega
    have qY : F.flip.mY ℓ = F.mY ℓ := by
      unfold Frame.mY
      rw [A.flip_x, A.flip_m, A.flip_p]
      split_ifs <;> first | rfl | omega
    have qA : F.flip.mA ℓ = F.mA ℓ := by
      unfold Frame.mA
      rw [A.flip_D, A.flip_m, A.flip_p]
      split_ifs <;> first | rfl | omega
    have qB : F.flip.mB ℓ = F.mB ℓ := by
      unfold Frame.mB
      rw [A.flip_D, A.flip_m, A.flip_p]
      split_ifs <;> first | rfl | omega
    have hN' : F.flip.NoDbl ℓ := by
      unfold Frame.NoDbl
      rw [eX, eY, qX, qY, qA, qB]
      exact hN
    have := table_pos hF hD h4 F.flip ℓ h hℓ hn hN' (by rw [A.flip_D]; omega)
    rw [eX, eY, qX, qY, qA, qB] at this
    exact this
  · exact table_pos hF hD h4 F ℓ h hℓ hn hN hτ

end Table
end BergeFulkersonPermutation
end GraphPuzzles
