module

public import GraphPuzzles.BergeFulkersonPermutation.RunFiveBasic

@[expose] public section

/-!
# The trial on the labels `0, 7` with the contact `0⁺ = 5`

The second marks of `X, Y, B` are `v_1`, `v_6` and the exterior label `7⁻`. The path from `A`
runs through `v_5, u_5, u_4, v_4`. It stops there if `4` is on the unselected arc, and continues
to the exterior label `4⁻` otherwise. The word test succeeds in both cases.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace RunFive

variable {n : ℕ}

/-- The trial of a frame on the labels `0, 7` fails under the standing hypothesis. -/
theorem not_succeeds {F : Frame n} (h : Hyp F) (hn : 7 < n) : ¬ Succeeds F.π (F.mult 7) := by
  unfold Frame.mult
  split_ifs
  · exact h.2.2.1 _ 7 (by omega) hn
  · exact h.2.2.1 _ 7 (by omega) hn

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

/-- A vertex whose label is neither `0` nor `ℓ` is not a start. -/
theorem ne_start {F : Frame n} {ℓ : ℕ} {j : Fin n} (h0 : j ≠ F.lab 0) (hl : j ≠ F.lab ℓ)
    (k : Fin 4) : (false, j) ≠ F.start ℓ k ∧ (true, F.π j) ≠ F.start ℓ k := by
  fin_cases k <;> simp [Frame.start, Frame.uv, Frame.vv, h0, hl]

theorem lab_ne {F : Frame n} (A : FrameApi F) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : F.lab a ≠ F.lab b := fun e ↦ by
  have := (A.lab_inj a b).1 e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- Positions on the second rim, for the contact `0⁺ = 5`. -/
structure Pos (F : Frame n) : Prop where
  hn : 9 ≤ n
  hτ : 0 < F.D 0 7
  even : F.D 0 7 % 2 = 0
  f0 : F.fd (F.lab 0) = 0
  f4 : (F.fd (F.lab 4) : ℤ) = 1 + F.x 4
  f7 : (F.fd (F.lab 7) : ℤ) = n - F.D 0 7
  odd4 : F.fd (F.lab 4) % 2 = 1
  lt41 : F.fd (F.lab 4) < F.fd (F.lab 1)
  lt16 : F.fd (F.lab 1) < F.fd (F.lab 6)
  lt71 : F.fd (F.lab 7) < F.fd (F.lab 1)
  ne47 : F.fd (F.lab 4) ≠ F.fd (F.lab 7)

theorem pos {F : Frame n} (A : FrameApi F) (hodd : n % 2 = 1) (hs : Signs F) (B : Bounds F)
    (h0 : -F.x 0 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n)
    (h6 : -F.x 6 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n)
    (hτ : 0 < F.D 0 7) (hp : F.p 0 = 5) : Pos F := by
  obtain ⟨-, -, -, -, d15, -⟩ := disp A hs B
  obtain ⟨d06, d07⟩ := disp_far A hs B h0
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have md (j : ℕ) (hj : j ≤ 7) : j % n = j := Nat.mod_eq_of_lt (by omega)
  have e0 : F.D 0 1 = F.x 0 := rfl
  have e4 : F.D 4 5 = F.x 4 := rfl
  have v4 := A.D_even 4 5
  have t5 : F.D 0 5 = n - 1 := (A.p_iff 0 5).1 (by rw [md 5 (by omega), hp])
  have t4 : F.D 0 4 = n - 1 - F.x 4 := by
    obtain ⟨q, hq, e⟩ := A.D_chain 0 4 5
    have := A.D_lt 0 4
    rcases hq with rfl | rfl | rfl <;> omega
  have hsum : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 = n - 1 := by
    obtain ⟨q, hq, e⟩ := A.D_chain 0 1 5
    rcases hq with rfl | rfl | rfl <;> omega
  have f1 : (F.fd (F.lab 1) : ℤ) = -F.D 0 1 := by
    have := A.fdn_eq 1 (by rw [md 1 (by omega)]; omega)
    rwa [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at this
  have f4 : (F.fd (F.lab 4) : ℤ) = n - F.D 0 4 := by
    have := A.fdn_eq 4 (by rw [md 4 (by omega)]; omega)
    rwa [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this
  have f6 : (F.fd (F.lab 6) : ℤ) = -F.D 0 6 := by
    have := A.fdn_eq 6 (by rw [md 6 (by omega)]; omega)
    rwa [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at this
  have f7 : (F.fd (F.lab 7) : ℤ) = n - F.D 0 7 := by
    have := A.fdn_eq 7 (by rw [md 7 (by omega)]; omega)
    rwa [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this
  exact ⟨hn, hτ, A.D_even 0 7, A.fdn_zero, by omega, f7, by omega, by omega, by omega, by omega,
    fun e ↦ lab_ne A (by omega) (by omega) (by omega : (4 : ℕ) ≠ 7) (A.fd_inj _ _ e)⟩

/-- The doubled edge arriving at `v_k`, for a label `k` of the selected arc at odd distance
from `v_0`. -/
theorem back {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1)
    (P : Pos F) (k : ℕ) (hk : F.fd (F.lab k) % 2 = 1)
    (hk' : F.fd (F.lab k) ≤ F.fd (F.lab 7)) :
    DAdj F.π (F.mult 7) (true, F.π (F.lab k)) (true, F.π (F.lab (F.m k))) := by
  have hn := P.hn
  have f7 := P.f7
  obtain ⟨-, -, d3, -⟩ := hD n F 7 hodd (by omega) (by omega)
  have lm : F.lab (F.m k) = F.dn (F.lab k) := A.lab_num _
  have hl := A.fd_lt (F.lab k)
  have fm : F.fd (F.lab (F.m k)) = F.fd (F.lab k) - 1 := by
    rw [lm, A.fd_dn]
    have : F.fd (F.lab k) + (n - 1) = (F.fd (F.lab k) - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have um : F.up (F.lab (F.m k)) = F.lab k := by
    apply A.fd_inj
    rw [A.fd_up, fm, Nat.mod_eq_of_lt (by omega)]
    omega
  have e := d3 (F.lab (F.m k)) P.hτ (by rw [fm]; omega) (by rw [fm]; omega)
  rw [um] at e
  exact dAdj_symm e

/-- The path from `A` through the block. -/
theorem path_A {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (hodd : n % 2 = 1)
    (P : Pos F) (hp : F.p 0 = 5) :
    DJoin F.π (F.mult 7) (F.start 7 1) (true, F.π (F.lab 4)) := by
  have hn := P.hn
  have f7 := P.f7
  have hl := A.D_lt 0 7
  obtain ⟨d1, d2, d3, -⟩ := hD n F 7 hodd (by omega) (by omega)
  have lp : F.lab (F.p 0) = F.up (F.lab 0) := A.lab_num _
  have a0 := d3 (F.lab 0) P.hτ (by rw [P.f0]; omega) (by rw [P.f0])
  rw [← lp, hp] at a0
  exact (((Relation.ReflTransGen.single a0).tail (dAdj_symm (d1 _
    (lab_ne A (by omega) (by omega) (by omega)) (lab_ne A (by omega) (by omega) (by omega))))).tail
      (dAdj_symm (d2 2 (by omega)))).tail (d1 _ (lab_ne A (by omega) (by omega) (by omega))
        (lab_ne A (by omega) (by omega) (by omega)))

/-- The positions on `H` of the eight marks, for the second mark of `A` at the position `a`. -/
def posH (F : Frame n) (a : ℕ) : Fin 8 → ℕ :=
  ![0, 1, 1 + (n - F.fd (F.lab 7)), 2 + (F.D 0 7).natAbs, 1 + (n - F.fd (F.lab 1)), a,
    2 + (F.D 0 7).natAbs + (F.m 7 - 7), 1 + (n - F.fd (F.lab 6))]

theorem hpos_V {F : Frame n} (hτ : 0 < F.D 0 7) {k : ℕ} (hk : F.lab k ≠ F.lab 0) :
    F.hpos 7 (true, F.π (F.lab k)) = 1 + (n - F.fd (F.lab k)) := by
  simp [Frame.hpos, hk, hτ]

theorem hpos_U {F : Frame n} (A : FrameApi F) {k : ℕ} (hk : F.lab k ≠ F.lab 0) (hl : k < n) :
    F.hpos 7 (false, F.lab k) = 2 + (F.D 0 7).natAbs + (k - 7) := by
  simp [Frame.hpos, hk, A.num_lab, Nat.mod_eq_of_lt hl]

/-- The trial on `0, 7` succeeds when the second mark `w` of `A`, at the position `a` of `H`,
gives a word passing the test. -/
theorem trial {F : Frame n} (A : FrameApi F) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hodd : n % 2 = 1) (P : Pos F) (hm7 : 7 < F.m 7) {w : Bool × Fin n} {a : ℕ}
    (hw : DJoin F.π (F.mult 7) (F.start 7 1) w) (hH : F.onH 7 w)
    (hs : ∀ k, w ≠ F.start 7 k) (ha : F.hpos 7 w = a) (o : Fin 8 → Fin 8)
    (ho : ∀ k : Fin 7, posH F a (o k.castSucc) < posH F a (o k.succ))
    (hg : goodWord (List.ofFn fun k ↦ (⟨(o k).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) =
      true) : Succeeds F.π (F.mult 7) := by
  have hn := P.hn
  have f7 := P.f7
  have hτ := P.hτ
  have o1 := P.lt71
  have o2 := P.lt16
  have hev := P.even
  obtain ⟨d1, d2, -, -⟩ := hD n F 7 hodd (by omega) (by omega)
  have hml := A.m_lt 7
  have l10 : F.lab 1 ≠ F.lab 0 := lab_ne A (by omega) (by omega) (by omega)
  have l17 : F.lab 1 ≠ F.lab 7 := lab_ne A (by omega) (by omega) (by omega)
  have l60 : F.lab 6 ≠ F.lab 0 := lab_ne A (by omega) (by omega) (by omega)
  have l67 : F.lab 6 ≠ F.lab 7 := lab_ne A (by omega) (by omega) (by omega)
  have l70 : F.lab 7 ≠ F.lab 0 := lab_ne A (by omega) (by omega) (by omega)
  have m70 : F.lab (F.m 7) ≠ F.lab 0 := lab_ne A hml (by omega) (by omega)
  have m77 : F.lab (F.m 7) ≠ F.lab 7 := lab_ne A hml (by omega) (by omega)
  have pX : DJoin F.π (F.mult 7) (F.start 7 0) (true, F.π (F.lab 1)) :=
    (Relation.ReflTransGen.single (d2 0 (by omega))).tail (d1 _ l10 l17)
  have pY : DJoin F.π (F.mult 7) (F.start 7 3) (true, F.π (F.lab 6)) :=
    (Relation.ReflTransGen.single (dAdj_symm (d2 3 (by omega)))).tail (d1 _ l60 l67)
  have pB : DJoin F.π (F.mult 7) (F.start 7 2) (false, F.lab (F.m 7)) :=
    (Relation.ReflTransGen.single (back A hD hodd P 7 (by omega) le_rfl)).tail
      (dAdj_symm (d1 _ m70 m77))
  have hX : F.hpos 7 (F.start 7 0) = 0 := by simp [Frame.start, Frame.uv, Frame.hpos]
  have hA : F.hpos 7 (F.start 7 1) = 1 := by simp [Frame.start, Frame.vv, Frame.hpos]
  have hY : F.hpos 7 (F.start 7 3) = 2 + (F.D 0 7).natAbs := by
    have := hpos_U A l70 (by omega)
    rwa [Nat.sub_self, Nat.add_zero] at this
  have onV (k : ℕ) (hk : F.fd (F.lab 7) ≤ F.fd (F.lab k)) :
      F.onH 7 (true, F.π (F.lab k)) :=
    Or.inr (Or.inl ⟨hτ, by rw [Equiv.symm_apply_apply]; omega⟩)
  have on7 : F.onH 7 (false, F.lab (F.m 7)) :=
    Or.inr (by rw [A.num_lab, Nat.mod_eq_of_lt hml]; omega)
  have val : ∀ k : Fin 8, F.hpos 7 (F.marks8 7 ![(true, F.π (F.lab 1)), w,
      (false, F.lab (F.m 7)), (true, F.π (F.lab 6))] k) = posH F a k := by
    intro k
    fin_cases k
    exacts [hX, hA, hpos_V hτ l70, hY, hpos_V hτ l10, ha, hpos_U A m70 hml, hpos_V hτ l60]
  refine g4 n F 7 hodd (by omega) (by omega)
    ![(true, F.π (F.lab 1)), w, (false, F.lab (F.m 7)), (true, F.π (F.lab 6))] ?_ ?_ ?_ o ?_ hg
  · intro k
    fin_cases k
    exacts [pX, hw, pB, pY]
  · intro k
    fin_cases k
    exacts [onV 1 (by omega), hH, on7, onV 6 (by omega)]
  · intro k k'
    fin_cases k
    exacts [(ne_start l10 l17 k').2, hs k', (ne_start m70 m77 k').1, (ne_start l60 l67 k').2]
  · intro k
    rw [val, val]
    exact ho k

/-- The label before `4` on the second rim is exterior to `0, …, 7`. -/
theorem m_four (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    {F : Frame n} (h : Hyp F) (hs : Signs F) (B : Bounds F) (h05 : F.p 0 = 5) (hm2 : F.m 2 = 4) : 7 < F.m 4 := by
  have A := hF n F h.1 h.2.1
  obtain ⟨-, -, -, d14, -, -, -, -, d46⟩ := disp A hs B
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have md (j : ℕ) (hj : j ≤ 7) : j % n = j := Nat.mod_eq_of_lt (by omega)
  have e3 : F.D 3 4 = F.x 3 := rfl
  have e4 : F.D 4 5 = F.x 4 := rfl
  have hc (j : ℕ) (hj : j ≤ 7) (e : F.m 4 = j) : F.D 4 j = 1 - n :=
    (A.m_iff 4 j).1 (by rw [md j hj, e])
  by_contra hcon
  have hc' : F.m 4 = 0 ∨ F.m 4 = 1 ∨ F.m 4 = 2 ∨ F.m 4 = 3 ∨ F.m 4 = 4 ∨ F.m 4 = 5 ∨
    F.m 4 = 6 ∨ F.m 4 = 7 := by omega
  rcases hc' with e | e | e | e | e | e | e | e <;> have t := hc _ (by omega) e
  · have := (A.p_m 0 4).2 (by rw [e, Nat.zero_mod])
    rw [md 4 (by omega)] at this
    omega
  · have := A.D_anti 1 4
    have := A.D_lt 3 4
    omega
  · have := (A.m_iff 2 4).1 (by rw [md 4 (by omega), hm2])
    have := A.D_anti 2 4
    omega
  · have := A.D_anti 3 4
    have := (step_bound hF hA h 3).2
    rw [abs_of_pos s3] at this
    omega
  · have := (A.D_eq_zero 4 4).2 rfl
    omega
  · omega
  · omega
  · have := three_neg hF hT h hn 4 t
    simp only [Nat.reduceAdd] at this
    omega

/-- The trial on `0, 7` with the contact `0⁺ = 5` and without a contact at `7` succeeds. -/
theorem contact_false (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hT : ThreeStatement) {F : Frame n} (h : Hyp F) (hs : Signs F)
    (B : Bounds F) (h0 : -F.x 0 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n)
    (h6 : -F.x 6 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n)
    (hτ : 0 < F.D 0 7) (hp : F.p 0 = 5) (hm2 : F.m 2 = 4) (hm7 : 7 < F.m 7) : False := by
  have hodd := h.1
  have A := hF n F hodd h.2.1
  have P := pos A hodd hs B h0 h6 hτ hp
  have hn := P.hn
  have f7 := P.f7
  have o1 := P.lt71
  have o2 := P.lt16
  have o3 := P.lt41
  have l6 := A.fd_lt (F.lab 6)
  have hdt := A.D_lt 0 7
  refine not_succeeds h (by omega) ?_
  have pA := path_A A hD hodd P hp
  have l40 : F.lab 4 ≠ F.lab 0 := lab_ne A (by omega) (by omega) (by omega)
  have l47 : F.lab 4 ≠ F.lab 7 := lab_ne A (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne P.ne47 with hlt | hgt
  · -- `4` is on the selected arc: the path from `A` continues to the exterior label `4⁻`
    have q4 := m_four hF hA hT h hs B hp hm2
    have hl4 := A.m_lt 4
    have m40 : F.lab (F.m 4) ≠ F.lab 0 := lab_ne A hl4 (by omega) (by omega)
    have m47 : F.lab (F.m 4) ≠ F.lab 7 := lab_ne A hl4 (by omega) (by omega)
    obtain ⟨d1, -⟩ := hD n F 7 hodd (by omega) (by omega)
    have pA' := (pA.tail (back A hD hodd P 4 P.odd4 hlt.le)).tail (dAdj_symm (d1 _ m40 m47))
    have hne : F.m 4 ≠ F.m 7 := fun e ↦ by
      have := A.m_inj 4 7 e
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have on4 : F.onH 7 (false, F.lab (F.m 4)) :=
      Or.inr (by rw [A.num_lab, Nat.mod_eq_of_lt hl4]; omega)
    have fin := trial A hD g4 hodd P hm7 pA' on4 (fun k ↦ (ne_start m40 m47 k).1)
      (hpos_U A m40 hl4)
    rcases lt_or_gt_of_ne hne with hh | hh
    · refine fin ![0, 1, 7, 4, 2, 3, 5, 6] ?_ (by decide)
      intro k
      fin_cases k <;> simp [posH] <;> omega
    · refine fin ![0, 1, 7, 4, 2, 3, 6, 5] ?_ (by decide)
      intro k
      fin_cases k <;> simp [posH] <;> omega
  · -- `4` is on the unselected arc: the path from `A` ends at `v_4`
    refine trial A hD g4 hodd P hm7 pA
      (Or.inr (Or.inl ⟨hτ, by rw [Equiv.symm_apply_apply]; omega⟩))
      (fun k ↦ (ne_start l40 l47 k).2) (hpos_V hτ l40) ![0, 1, 7, 4, 5, 2, 3, 6] ?_ (by decide)
    intro k
    fin_cases k <;> simp [posH] <;> omega

end RunFive
end BergeFulkersonPermutation
end GraphPuzzles
