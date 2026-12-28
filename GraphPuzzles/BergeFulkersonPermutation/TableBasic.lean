module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The table of second marks (Lemma 4.2): the four even paths

For a two-label trial with positive full displacement: the doubled edges at the vertices of the
selected arc of `V`, the even paths from the four starts, and the positions of the second marks
on the circuit `H`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Table

variable {n : ℕ}

/-- The trial of a frame fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) {ℓ : ℕ} (hℓ : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7)
    (hn : ℓ < n) : ¬ Succeeds F.π (F.mult ℓ) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ ℓ hℓ hn
  · exact h.2.2.1 _ ℓ hℓ hn

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

/-- A vertex whose label is neither `0` nor `ℓ` is not a start. -/
theorem ne_start {F : Frame n} {ℓ : ℕ} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab ℓ)
    (k : Fin 4) : (false, j) ≠ F.start ℓ k ∧ (true, F.π j) ≠ F.start ℓ k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

theorem lab_ne {F : Frame n} (A : FrameApi F) (a b : ℕ) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : F.lab a ≠ F.lab b := fun e ↦ by
  have := (A.lab_inj a b).1 e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- The vertex `v` can be a second mark: it is on `H`, it is not a start, and its position
is `q`. -/
def Mark (F : Frame n) (ℓ : ℕ) (v : Bool × Fin n) (q : ℕ) : Prop :=
  F.onH ℓ v ∧ (∀ k, v ≠ F.start ℓ k) ∧ F.hpos ℓ v = q

/-- An exterior vertex of `U` as a second mark. -/
theorem mark_ext {F : Frame n} (A : FrameApi F) {ℓ e : ℕ} (he : ℓ < e) (hn : e < n) :
    Mark F ℓ (false, F.lab e) (2 + (F.D 0 ℓ).natAbs + (e - ℓ)) := by
  have h0 := lab_ne A e 0 hn (by omega) (by omega)
  have hl := lab_ne A e ℓ hn (by omega) (by omega)
  have ne : F.num (F.lab e) = e := by rw [A.num_lab, Nat.mod_eq_of_lt hn]
  exact ⟨Or.inr (by rw [ne]; omega), fun k ↦ (ne_start h0 hl k).1, by simp [Frame.hpos, h0, ne]⟩

/-- A vertex inside the even arc of `V` as a second mark. -/
theorem mark_fix {F : Frame n} (A : FrameApi F) {ℓ k : ℕ} (hτ : 0 < F.D 0 ℓ) (hk : 0 < k)
    (hkl : k < ℓ) (hn : ℓ < n) (hf : (n : ℤ) - F.D 0 ℓ < F.fdn k) :
    Mark F ℓ (true, F.π (F.lab k)) (1 + (n - F.fdn k)) := by
  have h0 := lab_ne A k 0 (by omega) (by omega) (by omega)
  have hl := lab_ne A k ℓ (by omega) hn (by omega)
  have hf' : (n : ℤ) - F.D 0 ℓ < F.fd (F.lab k) := hf
  exact ⟨Or.inr (Or.inl ⟨hτ, by rw [Equiv.symm_apply_apply]; omega⟩),
    fun k ↦ (ne_start h0 hl k).2, by simp [Frame.hpos, h0, hτ, Frame.fdn]⟩

/-- The path from a vertex of the selected arc at even distance from `v_0`: the doubled edge
goes forwards. -/
theorem join_up {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (k : ℕ)
    (hf : (F.fdn k : ℤ) < n - F.D 0 ℓ) (he : F.fdn k % 2 = 0) (hp : ℓ < F.p k) :
    DJoin F.π (F.mult ℓ) (F.vv k) (false, F.lab (F.p k)) := by
  obtain ⟨d1, -, d3, -⟩ := hD n F ℓ hodd ho hn
  have e := d3 (F.lab k) hτ hf he
  have lp : F.lab (F.p k) = F.up (F.lab k) := A.lab_num _
  rw [← lp] at e
  have hl := A.p_lt k
  exact (Relation.ReflTransGen.single e).tail (dAdj_symm (d1 _
    (lab_ne A _ 0 hl (by omega) (by omega)) (lab_ne A _ ℓ hl hn (by omega))))

/-- The path from a vertex of the selected arc at odd distance from `v_0`: the doubled edge
goes backwards. -/
theorem join_dn {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (k : ℕ)
    (hf : (F.fdn k : ℤ) ≤ n - F.D 0 ℓ) (he : F.fdn k % 2 = 1) (hp : ℓ < F.m k) :
    DJoin F.π (F.mult ℓ) (F.vv k) (false, F.lab (F.m k)) := by
  obtain ⟨d1, -, d3, -⟩ := hD n F ℓ hodd ho hn
  have lm : F.lab (F.m k) = F.dn (F.lab k) := A.lab_num _
  have hlt := A.fd_lt (F.lab k)
  unfold Frame.fdn at hf he
  have fm : F.fd (F.lab (F.m k)) = F.fd (F.lab k) - 1 := by
    rw [lm, A.fd_dn]
    have : F.fd (F.lab k) + (n - 1) = (F.fd (F.lab k) - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have um : F.up (F.lab (F.m k)) = F.lab k := by
    apply A.fd_inj
    rw [A.fd_up, fm, Nat.mod_eq_of_lt (by omega)]
    omega
  have e := d3 (F.lab (F.m k)) hτ (by rw [fm]; omega) (by rw [fm]; omega)
  rw [um] at e
  have hl := A.m_lt k
  exact (Relation.ReflTransGen.single (dAdj_symm e)).tail (dAdj_symm (d1 _
    (lab_ne A _ 0 hl (by omega) (by omega)) (lab_ne A _ ℓ hl hn (by omega))))

/-- The row `A` of the table. -/
theorem row_A {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (hN : F.NoDbl ℓ) :
    DJoin F.π (F.mult ℓ) (F.start ℓ 1) (false, F.lab (F.mA ℓ)) := by
  have h := hN.1
  simp only [Frame.mA, hτ, ↓reduceIte] at h ⊢
  have := A.D_lt 0 ℓ
  exact join_up A hD hodd ho hn hτ 0 (by rw [A.fdn_zero]; omega) (by rw [A.fdn_zero]) h

/-- The row `B` of the table. -/
theorem row_B {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (hN : F.NoDbl ℓ) :
    DJoin F.π (F.mult ℓ) (F.start ℓ 2) (false, F.lab (F.mB ℓ)) := by
  have h := hN.2.1
  simp only [Frame.mB, hτ, ↓reduceIte] at h ⊢
  have h1 := A.fdn_eq ℓ (by rw [Nat.mod_eq_of_lt hn]; omega)
  have h2 := A.D_even 0 ℓ
  have h3 := A.D_lt 0 ℓ
  split_ifs at h1
  · omega
  · exact join_dn A hD hodd ho hn hτ ℓ (by omega) (by omega) h

/-- The row `X` of the table. -/
theorem row_X {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (h3 : 3 ≤ ℓ) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (hN : F.NoDbl ℓ) :
    (F.Xext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 0) (false, F.lab F.mX)) ∧
    (¬ F.Xext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 0) (true, F.π (F.lab 1)) ∧
      (n : ℤ) - F.D 0 ℓ < F.fdn 1) := by
  obtain ⟨d1, d2, -, -⟩ := hD n F ℓ hodd ho hn
  have m1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hn
  have h1 := A.fdn_eq 1 (by omega)
  have e1 := A.D_even 0 1
  have eτ := A.D_even 0 ℓ
  have l1 := A.D_lt 0 1
  have hx : F.x 0 = F.D 0 1 := rfl
  have z1 : F.D 0 1 ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 1).1 e
    rw [Nat.zero_mod] at this
    omega
  have zl : F.D 0 1 ≠ F.D 0 ℓ := fun e ↦ by
    obtain ⟨q, hq, h⟩ := A.D_chain 0 1 ℓ
    have b := A.D_lt 1 ℓ
    have : F.D 1 ℓ = 0 := by rcases hq with rfl | rfl | rfl <;> omega
    have := (A.D_eq_zero 1 ℓ).1 this
    omega
  have j1 : DJoin F.π (F.mult ℓ) (F.start ℓ 0) (F.vv 1) :=
    (Relation.ReflTransGen.single (d2 0 (by omega))).tail (d1 _
      (lab_ne A 1 0 (by omega) (by omega) (by omega)) (lab_ne A 1 ℓ (by omega) hn (by omega)))
  have hX := hN.2.2.1
  refine ⟨fun h ↦ j1.trans ?_, fun h ↦ ⟨j1, ?_⟩⟩
  · replace hX := hX h
    unfold Frame.Xext at h
    unfold Frame.mX at hX ⊢
    split_ifs at h1 hX ⊢
    · omega
    · exact join_dn A hD hodd ho hn hτ 1 (by omega) (by omega) hX
    · exact join_up A hD hodd ho hn hτ 1 (by omega) (by omega) hX
    · omega
  · unfold Frame.Xext at h
    split_ifs at h1 <;> omega

/-- The row `Y` of the table. -/
theorem row_Y {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1) {ℓ : ℕ}
    (ho : ℓ % 2 = 1) (h3 : 3 ≤ ℓ) (hn : ℓ < n) (hτ : 0 < F.D 0 ℓ) (hN : F.NoDbl ℓ) :
    (F.Yext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 3) (false, F.lab (F.mY ℓ))) ∧
    (¬ F.Yext ℓ → DJoin F.π (F.mult ℓ) (F.start ℓ 3) (true, F.π (F.lab (ℓ - 1))) ∧
      (n : ℤ) - F.D 0 ℓ < F.fdn (ℓ - 1)) := by
  obtain ⟨d1, d2, -, -⟩ := hD n F ℓ hodd ho hn
  have mk : (ℓ - 1) % n = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
  have ml : ℓ % n = ℓ := Nat.mod_eq_of_lt hn
  have h1 := A.fdn_eq (ℓ - 1) (by omega)
  have eτ := A.D_even 0 ℓ
  have lτ := A.D_lt 0 ℓ
  have l1 := A.D_lt 0 (ℓ - 1)
  have r2 : ℓ - 1 + 1 = ℓ := by omega
  have hx : F.x (ℓ - 1) = F.D (ℓ - 1) ℓ := by unfold Frame.x; rw [r2]
  have ex := A.D_even (ℓ - 1) ℓ
  have lx := A.D_lt (ℓ - 1) ℓ
  have z0 : F.D 0 (ℓ - 1) ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 (ℓ - 1)).1 e
    rw [Nat.zero_mod] at this
    omega
  have z1 : F.D (ℓ - 1) ℓ ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero (ℓ - 1) ℓ).1 e
    omega
  obtain ⟨q, hq, hc⟩ := A.D_chain 0 (ℓ - 1) ℓ
  have eY := d2 ((ℓ - 1) / 2) (by omega)
  have r1 : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by omega
  rw [r1, r2] at eY
  have j1 : DJoin F.π (F.mult ℓ) (F.start ℓ 3) (F.vv (ℓ - 1)) :=
    (Relation.ReflTransGen.single (dAdj_symm eY)).tail (d1 _
      (lab_ne A _ 0 (by omega) (by omega) (by omega)) (lab_ne A _ ℓ (by omega) hn (by omega)))
  have hY := hN.2.2.2
  refine ⟨fun h ↦ j1.trans ?_, fun h ↦ ⟨j1, ?_⟩⟩
  · replace hY := hY h
    unfold Frame.Yext at h
    rw [hx] at h
    unfold Frame.mY at hY ⊢
    rw [hx] at hY ⊢
    split_ifs at hY ⊢
    · have : (F.fdn (ℓ - 1) : ℤ) = F.D (ℓ - 1) ℓ - F.D 0 ℓ := by
        rcases hq with rfl | rfl | rfl <;> split_ifs at h1 <;> omega
      exact join_up A hD hodd ho hn hτ _ (by omega) (by omega) hY
    · have : (F.fdn (ℓ - 1) : ℤ) = n + F.D (ℓ - 1) ℓ - F.D 0 ℓ := by
        rcases hq with rfl | rfl | rfl <;> split_ifs at h1 <;> omega
      exact join_dn A hD hodd ho hn hτ _ (by omega) (by omega) hY
  · unfold Frame.Yext at h
    rw [hx] at h
    rcases hq with rfl | rfl | rfl <;> split_ifs at h1 <;> omega

end Table
end BergeFulkersonPermutation
end GraphPuzzles
