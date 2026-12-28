module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Three consecutive steps

`ThreeStatement`: the sign patterns of three consecutive steps and the contacts at distances two
and three. `Block F` collects the arithmetic of the labels `0, 1, 2, 3` of a frame and the three
adjacent tests. The contacts are treated first (`contact_two`, `contact_three`), then the
patterns `+ + -`, `+ - +`, `+ + +`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Three

variable {n : ℕ}

/-- The arithmetic of the labels `0, 1, 2, 3`: bounds and parities of the steps, the
displacements up to `2n`, the contacts, and the three adjacent tests. -/
structure Block (F : Frame n) : Prop where
  five : 5 ≤ n
  odd : n % 2 = 1
  even0 : F.x 0 % 2 = 0
  even1 : F.x 1 % 2 = 0
  even2 : F.x 2 % 2 = 0
  lo0 : 2 ≤ F.x 0 ∨ F.x 0 ≤ -2
  lo1 : 2 ≤ F.x 1 ∨ F.x 1 ≤ -2
  lo2 : 2 ≤ F.x 2 ∨ F.x 2 ≤ -2
  hi0 : F.x 0 ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x 0
  hi1 : F.x 1 ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x 1
  hi2 : F.x 2 ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x 2
  d02 : F.D 0 2 = F.x 0 + F.x 1 ∨ F.D 0 2 = F.x 0 + F.x 1 + 2 * n ∨
    F.D 0 2 = F.x 0 + F.x 1 - 2 * n
  d03 : F.D 0 3 = F.D 0 2 + F.x 2 ∨ F.D 0 3 = F.D 0 2 + F.x 2 + 2 * n ∨
    F.D 0 3 = F.D 0 2 + F.x 2 - 2 * n
  lt02 : -(n : ℤ) < F.D 0 2 ∧ F.D 0 2 < n ∧ F.D 0 2 ≠ 0
  lt03 : -(n : ℤ) < F.D 0 3 ∧ F.D 0 3 < n ∧ F.D 0 3 ≠ 0
  m02 : F.m 0 = 2 ↔ F.D 0 2 = 1 - n
  m03 : F.m 0 = 3 ↔ F.D 0 3 = 1 - n
  pm20 : F.p 2 = 0 ↔ F.m 0 = 2
  pm30 : F.p 3 = 0 ↔ F.m 0 = 3
  mp20 : F.p 0 = 2 ↔ F.m 2 = 0
  mp30 : F.p 0 = 3 ↔ F.m 3 = 0
  pm31 : F.p 3 = 1 ↔ F.m 1 = 3
  mp31 : F.p 1 = 3 ↔ F.m 3 = 1
  p0 : F.p 0 ≠ 0 ∧ F.p 0 ≠ 1 ∧ F.p 0 < n
  p1 : F.p 1 ≠ 0 ∧ F.p 1 ≠ 1 ∧ F.p 1 ≠ 2 ∧ F.p 1 < n
  p2 : F.p 2 ≠ 1 ∧ F.p 2 ≠ 2 ∧ F.p 2 ≠ 3 ∧ F.p 2 < n
  p3 : F.p 3 ≠ 2 ∧ F.p 3 ≠ 3 ∧ F.p 3 < n
  m0 : F.m 0 ≠ 0 ∧ F.m 0 ≠ 1 ∧ F.m 0 < n
  m1 : F.m 1 ≠ 0 ∧ F.m 1 ≠ 1 ∧ F.m 1 ≠ 2 ∧ F.m 1 < n
  m2 : F.m 2 ≠ 1 ∧ F.m 2 ≠ 2 ∧ F.m 2 ≠ 3 ∧ F.m 2 < n
  m3 : F.m 3 ≠ 2 ∧ F.m 3 ≠ 3 ∧ F.m 3 < n
  pm0 : F.p 0 ≠ F.m 0
  pm2 : F.p 2 ≠ F.m 2
  adj0 : (0 < F.x 0 → F.m 1 < F.p 0) ∧ (F.x 0 < 0 → F.p 1 < F.m 0)
  adj1 : (0 < F.x 1 → rel n 1 (F.m 2) < rel n 1 (F.p 1)) ∧
    (F.x 1 < 0 → rel n 1 (F.p 2) < rel n 1 (F.m 1))
  adj2 : (0 < F.x 2 → rel n 2 (F.m 3) < rel n 2 (F.p 2)) ∧
    (F.x 2 < 0 → rel n 2 (F.p 3) < rel n 2 (F.m 2))

/-- The adjacent test at the labels `s, s + 1`. -/
theorem adj_at (hF : FrameStatement) (hA : AdjStatement) (F : Frame n) (h : Hyp F) (s : ℕ)
    (hs : s < n) : 2 ≤ |F.x s| ∧ |F.x s| ≤ (n : ℤ) - 3 ∧
      (0 < F.x s → rel n s (F.m (s + 1)) < rel n s (F.p s)) ∧
      (F.x s < 0 → rel n s (F.p (s + 1)) < rel n s (F.m s)) := by
  have A := hF n F h.1 h.2.1
  have a := hA n (F.shift s) h
  simp only [A.shift_x, A.shift_p, A.shift_m, Nat.mod_eq_of_lt hs, Nat.add_zero] at a
  exact ⟨a.1, a.2.1, fun e ↦ (a.2.2.1 e).2, fun e ↦ (a.2.2.2 e).2⟩

/-- Consecutive labels are not adjacent on the second rim. -/
theorem no_contact (hF : FrameStatement) (F : Frame n) (h : Hyp F) (s : ℕ) (hs : s + 1 < n)
    (hx : |F.x s| ≤ (n : ℤ) - 3) :
    F.p s ≠ s + 1 ∧ F.m s ≠ s + 1 ∧ F.p (s + 1) ≠ s ∧ F.m (s + 1) ≠ s := by
  have A := hF n F h.1 h.2.1
  have e : F.x s = F.D s (s + 1) := rfl
  have e' := A.D_anti s (s + 1)
  have r : (s + 1) % n = s + 1 := Nat.mod_eq_of_lt hs
  have r' : s % n = s := Nat.mod_eq_of_lt (by omega)
  have a := A.p_iff s (s + 1)
  have b := A.m_iff s (s + 1)
  have c := A.p_iff (s + 1) s
  have d := A.m_iff (s + 1) s
  rw [r] at a b
  rw [r'] at c d
  have := abs_le.1 hx
  rw [ne_eq, ne_eq, ne_eq, ne_eq, a, b, c, d]
  omega

/-- A label is not adjacent to itself. -/
theorem no_self (hF : FrameStatement) (F : Frame n) (h : Hyp F) (s : ℕ) (hs : s < n) :
    F.p s ≠ s ∧ F.m s ≠ s := by
  have A := hF n F h.1 h.2.1
  have r : s % n = s := Nat.mod_eq_of_lt hs
  have a := A.p_iff s s
  have b := A.m_iff s s
  have := (A.D_eq_zero s s).2 rfl
  have := h.2.1
  rw [r] at a b
  rw [ne_eq, ne_eq, a, b]
  omega

theorem block (hF : FrameStatement) (hA : AdjStatement) (F : Frame n) (h : Hyp F) :
    Block F := by
  have hodd := h.1
  have h3 := h.2.1
  have A := hF n F hodd h3
  obtain ⟨l0, u0, a0⟩ := adj_at hF hA F h 0 (by omega)
  obtain ⟨l1, u1, a1⟩ := adj_at hF hA F h 1 (by omega)
  obtain ⟨l2, u2, a2⟩ := adj_at hF hA F h 2 (by omega)
  have h5 : 5 ≤ n := by omega
  have r0 : 0 % n = 0 := Nat.zero_mod n
  have r1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have r2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  have r3 : 3 % n = 3 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨c1, c2, c3, c4⟩ := no_contact hF F h 0 (by omega) u0
  obtain ⟨c5, c6, c7, c8⟩ := no_contact hF F h 1 (by omega) u1
  obtain ⟨c9, c10, c11, c12⟩ := no_contact hF F h 2 (by omega) u2
  obtain ⟨s0, t0⟩ := no_self hF F h 0 (by omega)
  obtain ⟨s1, t1⟩ := no_self hF F h 1 (by omega)
  obtain ⟨s2, t2⟩ := no_self hF F h 2 (by omega)
  obtain ⟨s3, t3⟩ := no_self hF F h 3 (by omega)
  have pm (j k : ℕ) (hj : j % n = j) (hk : k % n = k) : F.p j = k ↔ F.m k = j := by
    have := A.p_m j k
    rwa [hj, hk] at this
  have mi (j k : ℕ) (hk : k % n = k) : F.m j = k ↔ F.D j k = 1 - n := by
    have := A.m_iff j k
    rwa [hk] at this
  have b0 := abs_le.1 u0
  have b1 := abs_le.1 u1
  have b2 := abs_le.1 u2
  have z2 : F.D 0 2 ≠ 0 := fun e ↦ by have := (A.D_eq_zero 0 2).1 e; omega
  have z3 : F.D 0 3 ≠ 0 := fun e ↦ by have := (A.D_eq_zero 0 3).1 e; omega
  have g0 := le_abs.1 l0
  have g1 := le_abs.1 l1
  have g2 := le_abs.1 l2
  constructor
  case five => exact h5
  case odd => exact hodd
  case even0 => exact A.D_even 0 1
  case even1 => exact A.D_even 1 2
  case even2 => exact A.D_even 2 3
  case d02 =>
    obtain ⟨q, hq, e⟩ := A.D_chain 0 1 2
    change F.D 0 2 = F.x 0 + F.x 1 + 2 * n * q at e
    rcases hq with rfl | rfl | rfl <;> omega
  case d03 =>
    obtain ⟨q, hq, e⟩ := A.D_chain 0 2 3
    change F.D 0 3 = F.D 0 2 + F.x 2 + 2 * n * q at e
    rcases hq with rfl | rfl | rfl <;> omega
  case lt02 => exact ⟨(A.D_lt 0 2).1, (A.D_lt 0 2).2, z2⟩
  case lt03 => exact ⟨(A.D_lt 0 3).1, (A.D_lt 0 3).2, z3⟩
  case m02 => exact mi 0 2 r2
  case m03 => exact mi 0 3 r3
  case pm20 => exact pm 2 0 r2 r0
  case pm30 => exact pm 3 0 r3 r0
  case mp20 => exact pm 0 2 r0 r2
  case mp30 => exact pm 0 3 r0 r3
  case pm31 => exact pm 3 1 r3 r1
  case mp31 => exact pm 1 3 r1 r3
  case p0 => exact ⟨s0, c1, A.p_lt 0⟩
  case p1 => exact ⟨c3, s1, c5, A.p_lt 1⟩
  case p2 => exact ⟨c7, s2, c9, A.p_lt 2⟩
  case p3 => exact ⟨c11, s3, A.p_lt 3⟩
  case m0 => exact ⟨t0, c2, A.m_lt 0⟩
  case m1 => exact ⟨c4, t1, c6, A.m_lt 1⟩
  case m2 => exact ⟨c8, t2, c10, A.m_lt 2⟩
  case m3 => exact ⟨c12, t3, A.m_lt 3⟩
  case pm0 => exact A.p_ne_m 0
  case pm2 => exact A.p_ne_m 2
  case adj0 => simpa [rel] using a0
  case adj1 => exact a1
  case adj2 => exact a2
  all_goals omega

/-- A contact `0⁻ = 2` crosses a positive pair of sum `n + 1`. -/
theorem contact_two {F : Frame n} (B : Block F) (hm : F.m 0 = 2) :
    0 < F.x 0 ∧ 0 < F.x 1 ∧ F.x 0 + F.x 1 = n + 1 := by
  obtain ⟨h5, hodd, -, -, -, l0, l1, -, u0, u1, -, d2, -, -, -, m02, -, pm20, -, -, -, -, -, -,
    p1, -, -, -, m1, -, -, -, -, a0, a1, -⟩ := B
  have hp := pm20.2 hm
  have hD := m02.1 hm
  have hx0 : 0 < F.x 0 := by
    by_contra hc
    have := a0.2 (by omega)
    omega
  have hx1 : 0 < F.x 1 := by
    by_contra hc
    have := a1.2 (by omega)
    unfold rel at this
    split_ifs at this <;> omega
  omega

/-- A contact `0⁻ = 3` has the sign pattern `+ - +` and the sum `n + 1`. -/
theorem contact_three (hF : FrameStatement) (hC : DirectStatement) {F : Frame n} (h : Hyp F)
    (B : Block F) (hm : F.m 0 = 3) :
    0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 0 + F.x 1 + F.x 2 = n + 1 := by
  have A := hF n F h.1 h.2.1
  have hdir := (hC n F 3 h (Or.inl rfl) (by have := B.five; omega)).2 hm
  obtain ⟨h5, hodd, -, -, -, l0, l1, l2, u0, u1, u2, d2, d3, b2, b3, -, m03, -, pm30, -, -, -, -,
    -, p1, -, -, -, -, m2, -, -, -, a0, -, a2⟩ := B
  have hp := pm30.2 hm
  have hD := m03.1 hm
  have hx0 : 0 < F.x 0 := by
    by_contra hc
    have := a0.2 (by omega)
    omega
  have hx2 : 0 < F.x 2 := by
    by_contra hc
    have := a2.2 (by omega)
    unfold rel at this
    split_ifs at this <;> omega
  have hs : F.x 0 + F.x 1 + F.x 2 = n + 1 := by omega
  refine ⟨hx0, ?_, hx2, hs⟩
  by_contra hc
  have f1 := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have f2 := A.fdn_eq 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  change (F.fdn 1 : ℤ) = if F.x 0 < 0 then -F.x 0 else n - F.x 0 at f1
  change F.fdn 1 < F.fdn 2 at hdir
  split_ifs at f1 f2 <;> omega

/-- The contacts at distances two and three, in all positions of the block and for both
orientations. -/
theorem contacts (hF : FrameStatement) (hA : AdjStatement) (hC : DirectStatement) (F : Frame n)
    (h : Hyp F) :
    (F.m 0 = 2 → 0 < F.x 0 ∧ 0 < F.x 1 ∧ F.x 0 + F.x 1 = n + 1) ∧
    (F.p 0 = 2 → F.x 0 < 0 ∧ F.x 1 < 0 ∧ F.x 0 + F.x 1 = -n - 1) ∧
    (F.m 1 = 3 → 0 < F.x 1 ∧ 0 < F.x 2 ∧ F.x 1 + F.x 2 = n + 1) ∧
    (F.p 1 = 3 → F.x 1 < 0 ∧ F.x 2 < 0 ∧ F.x 1 + F.x 2 = -n - 1) ∧
    (F.m 0 = 3 → 0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 0 + F.x 1 + F.x 2 = n + 1) ∧
    (F.p 0 = 3 → F.x 0 < 0 ∧ 0 < F.x 1 ∧ F.x 2 < 0 ∧ F.x 0 + F.x 1 + F.x 2 = -n - 1) := by
  have A := hF n F h.1 h.2.1
  have B := block hF hA F h
  have h5 := B.five
  have r1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have A1 := hF n (F.shift 1) h.1 h.2.1
  have c2 := contact_two (block hF hA F.flip h)
  have c3 := contact_two (block hF hA (F.shift 1) h)
  have c4 := contact_two (block hF hA (F.shift 1).flip h)
  have c6 := contact_three hF hC (F := F.flip) h (block hF hA F.flip h)
  simp only [A.flip_x, A.flip_m] at c2 c6
  simp only [A1.flip_x, A1.flip_m, A.shift_x, A.shift_m, A.shift_p, r1, Nat.add_zero,
    Nat.reduceAdd] at c3 c4
  refine ⟨contact_two B, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, contact_three hF hC h B, fun e ↦ ?_⟩
  · have := c2 e
    omega
  · exact c3 (by rw [e]; rfl)
  · have := c4 (by rw [e]; rfl)
    omega
  · have := c6 e
    omega

/-- With `0 < τ < min(α, β)` all second marks are exterior. -/
theorem forced (hO : ForcedStatement) {F : Frame n} (h : Hyp F) (B : Block F)
    (hN : F.NoDbl 3) (hτ : 0 < F.D 0 3) (h0 : F.D 0 3 < F.x 0) (h2 : F.D 0 3 < F.x 2)
    (hm3 : 3 < F.m 3) (hp2 : 3 < F.p 2) : F.p 0 < F.m 3 := by
  have h5 := B.five
  have x0 : 0 < F.x 0 := by omega
  have x2 : 0 < F.x 2 := by omega
  have a0 := B.adj0.1 x0
  have a2 := B.adj2.1 x2
  have := hO n F 3 h (Or.inl rfl) (by omega) hN (Or.inl ⟨hτ, x0, h0⟩) (Or.inl ⟨hτ, x2, h2⟩)
  simp only [Frame.mX, Frame.mA, Frame.mB, Frame.mY, Nat.add_one_sub_one, x0, x2, hτ,
    ↓reduceIte] at this
  refine this a0 ?_
  unfold rel at a2
  split_ifs at a2 <;> omega

/-- Without contacts at distances two and three all neighbours are exterior. -/
theorem exterior {F : Frame n} (B : Block F) (c1 : F.m 0 ≠ 2) (c2 : F.p 0 ≠ 2) (c3 : F.m 1 ≠ 3)
    (c4 : F.p 1 ≠ 3) (c5 : F.m 0 ≠ 3) (c6 : F.p 0 ≠ 3) :
    (3 < F.p 0 ∧ 3 < F.p 1 ∧ 3 < F.p 2 ∧ 3 < F.p 3) ∧
      3 < F.m 0 ∧ 3 < F.m 1 ∧ 3 < F.m 2 ∧ 3 < F.m 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pm20, pm30, mp20, mp30, pm31, mp31,
    p0, p1, p2, p3, m0, m1, m2, m3, -, -, -, -, -⟩ := B
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Without contacts at distances two and three the four doubled neighbours are exterior. -/
theorem noDbl {F : Frame n} (B : Block F) (c1 : F.m 0 ≠ 2) (c2 : F.p 0 ≠ 2) (c3 : F.m 1 ≠ 3)
    (c4 : F.p 1 ≠ 3) (c5 : F.m 0 ≠ 3) (c6 : F.p 0 ≠ 3) : F.NoDbl 3 := by
  obtain ⟨⟨q0, q1, q2, q3⟩, r0, r1, r2, r3⟩ := exterior B c1 c2 c3 c4 c5 c6
  simp only [Frame.NoDbl, Frame.mX, Frame.mA, Frame.mB, Frame.mY, Nat.add_one_sub_one]
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> split_ifs <;> assumption

/-- The displacements for the pattern `+ - +` with `α + β > -ρ`. -/
theorem disp_alt {F : Frame n} (B : Block F) (x0 : 0 < F.x 0) (x1 : F.x 1 < 0) (x2 : 0 < F.x 2)
    (hc : -F.x 1 ≤ F.x 0 + F.x 2) (h0 : F.x 0 < -F.x 1) :
    0 < F.D 0 3 ∧ F.D 0 3 = F.x 0 + F.x 1 + F.x 2 := by
  have := B.d02
  have := B.d03
  have := B.lt02
  have := B.lt03
  have := B.hi1
  have := B.hi2
  omega

/-- The displacements for the pattern `+ + +` with sum at least `2n`. -/
theorem disp_pos {F : Frame n} (B : Block F) (hc : 2 * n ≤ F.x 0 + F.x 1 + F.x 2) :
    F.D 0 2 = F.x 0 + F.x 1 - 2 * n ∧ F.D 0 3 = F.x 0 + F.x 1 + F.x 2 - 2 * n ∧
      F.D 0 2 < 0 ∧ 0 < F.D 0 3 := by
  have := B.d02
  have := B.d03
  have := B.lt02
  have := B.lt03
  have := B.hi0
  have := B.hi1
  have := B.hi2
  omega

/-- The rule table for three steps. -/
theorem rules (hR : RulesStatement) {F : Frame n} (h : Hyp F) (B : Block F) (hN : F.NoDbl 3) :
    Rules n (F.x 0) (F.x 1) (F.x 2) :=
  hR n F 3 h (Or.inl rfl) (by have := B.five; omega) hN

/-- The pattern `+ + -`. -/
theorem pos_pos_neg (hF : FrameStatement) (hA : AdjStatement) (hC : DirectStatement)
    (hR : RulesStatement) (F : Frame n) (h : Hyp F) (x0 : 0 < F.x 0) (x1 : 0 < F.x 1)
    (x2 : F.x 2 < 0) : F.x 0 + F.x 1 < n := by
  have B := block hF hA F h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := contacts hF hA hC F h
  refine (rules hR h B ?_).2.1 x0 x1 x2
  have c2 : F.p 0 ≠ 2 := fun e ↦ by have := k2 e; omega
  have c3 : F.m 1 ≠ 3 := fun e ↦ by have := k3 e; omega
  have c4 : F.p 1 ≠ 3 := fun e ↦ by have := k4 e; omega
  have c5 : F.m 0 ≠ 3 := fun e ↦ by have := k5 e; omega
  have c6 : F.p 0 ≠ 3 := fun e ↦ by have := k6 e; omega
  by_cases c1 : F.m 0 = 2
  · -- the contact `0⁻ = 2` is not on the selected arc
    have hτ : 0 < F.D 0 3 := by
      have := k1 c1
      have := B.d02
      have := B.d03
      have := B.lt02
      have := B.lt03
      have := B.hi2
      omega
    have x2' : ¬ 0 < F.x 2 := by omega
    have := B.p0
    have := B.m1
    have := B.m2
    have := B.m3
    have := B.pm20
    have := B.mp30
    have := B.mp31
    have := B.pm2
    simp only [Frame.NoDbl, Frame.mX, Frame.mA, Frame.mB, Frame.mY, Nat.add_one_sub_one, x0, x2',
      hτ, ↓reduceIte]
    exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  · exact noDbl B c1 c2 c3 c4 c5 c6

/-- The pattern `+ - +` without the contact `0⁻ = 3`. -/
theorem pos_neg_pos (hF : FrameStatement) (hA : AdjStatement) (hC : DirectStatement)
    (hO : ForcedStatement) (hR : RulesStatement) (F : Frame n) (h : Hyp F) (x0 : 0 < F.x 0)
    (x1 : F.x 1 < 0) (x2 : 0 < F.x 2) (c : F.m 0 ≠ 3) : F.x 0 + F.x 2 < -F.x 1 := by
  have B := block hF hA F h
  obtain ⟨k1, k2, k3, k4, -, k6⟩ := contacts hF hA hC F h
  have c1 : F.m 0 ≠ 2 := fun e ↦ by have := k1 e; omega
  have c2 : F.p 0 ≠ 2 := fun e ↦ by have := k2 e; omega
  have c3 : F.m 1 ≠ 3 := fun e ↦ by have := k3 e; omega
  have c4 : F.p 1 ≠ 3 := fun e ↦ by have := k4 e; omega
  have c6 : F.p 0 ≠ 3 := fun e ↦ by have := k6 e; omega
  have hN := noDbl B c1 c2 c3 c4 c c6
  have hb := max_lt_iff.1 ((rules hR h B hN).2.2.2.2.2.2.2 x0 x1 x2)
  obtain ⟨⟨-, -, hp2, -⟩, -, hm1, -, hm3⟩ := exterior B c1 c2 c3 c4 c c6
  by_contra hc
  obtain ⟨hτ, e⟩ := disp_alt B x0 x1 x2 (by omega) hb.1
  have := forced hO h B hN hτ (by omega) (by omega) hm3 hp2
  have t0 := B.adj0.1 x0
  have t1 := B.adj1.2 x1
  have t2 := B.adj2.1 x2
  clear k1 k2 k3 k4 k6 B
  unfold rel at t1 t2
  split_ifs at t1 t2 <;> omega

/-- The pattern `+ + +`: one pair is large. -/
theorem pos_large (hF : FrameStatement) (hA : AdjStatement) (hC : DirectStatement)
    (hR : RulesStatement) (F : Frame n) (h : Hyp F) (x0 : 0 < F.x 0) (x1 : 0 < F.x 1)
    (x2 : 0 < F.x 2) : n < F.x 0 + F.x 1 ∨ n < F.x 1 + F.x 2 := by
  have B := block hF hA F h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := contacts hF hA hC F h
  by_contra hc
  have hN := noDbl B (fun e ↦ by have := k1 e; omega) (fun e ↦ by have := k2 e; omega)
    (fun e ↦ by have := k3 e; omega) (fun e ↦ by have := k4 e; omega)
    (fun e ↦ by have := k5 e; omega) (fun e ↦ by have := k6 e; omega)
  have := (rules hR h B hN).1 x0 x1 x2
  rcases max_choice (F.x 0) (F.x 2) with e | e <;> rw [e] at this <;> omega

/-- The pattern `+ + +`: the sum is less than `2n`. -/
theorem pos_sum (hF : FrameStatement) (h4 : FourCmpAStatement) (hA : AdjStatement)
    (hC : DirectStatement) (hO : ForcedStatement) (F : Frame n) (h : Hyp F) (x0 : 0 < F.x 0)
    (x1 : 0 < F.x 1) : F.x 0 + F.x 1 + F.x 2 < 2 * n := by
  have A := hF n F h.1 h.2.1
  have B := block hF hA F h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := contacts hF hA hC F h
  have h5 := B.five
  have f1 := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have f2 := A.fdn_eq 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have f3 := A.fdn_eq 3 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  change (F.fdn 1 : ℤ) = if F.x 0 < 0 then -F.x 0 else n - F.x 0 at f1
  by_contra hc
  have u0 := B.hi0
  have u1 := B.hi1
  have u2 := B.hi2
  have c1 : F.m 0 ≠ 2 := fun e ↦ by have := k1 e; omega
  have c2 : F.p 0 ≠ 2 := fun e ↦ by have := k2 e; omega
  have c3 : F.m 1 ≠ 3 := fun e ↦ by have := k3 e; omega
  have c4 : F.p 1 ≠ 3 := fun e ↦ by have := k4 e; omega
  have c5 : F.m 0 ≠ 3 := fun e ↦ by have := k5 e; omega
  have c6 : F.p 0 ≠ 3 := fun e ↦ by have := k6 e; omega
  clear k1 k2 k3 k4 k5 k6
  have hN := noDbl B c1 c2 c3 c4 c5 c6
  obtain ⟨⟨-, -, hp2, -⟩, -, -, -, hm3⟩ := exterior B c1 c2 c3 c4 c5 c6
  obtain ⟨g2, g3, n2, n3⟩ := disp_pos B (by omega)
  have hAB := forced hO h B hN n3 (by omega) (by omega) hm3 hp2
  have hodd := B.odd
  have e0 := B.even0
  have e1 := B.even1
  have e2 := B.even2
  clear B A hN c1 c2 c3 c4 c5 c6
  have w1 : (F.fdn 1 : ℤ) = n - F.x 0 := by split_ifs at f1 <;> omega
  have w2 : (F.fdn 2 : ℤ) = 2 * n - F.x 0 - F.x 1 := by split_ifs at f2; omega
  have w3 : (F.fdn 3 : ℤ) = 3 * n - F.x 0 - F.x 1 - F.x 2 := by split_ifs at f3 <;> omega
  clear f1 f2 f3
  have := h4 n F h h5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  omega

/-- **Lemma 5.2 (three steps)** and the contacts at distances two and three. -/
theorem threeStatement (hF : FrameStatement) (h4 : FourCmpAStatement) (hA : AdjStatement)
    (hC : DirectStatement) (hO : ForcedStatement) (hR : RulesStatement) : ThreeStatement := by
  intro n F h
  obtain ⟨k1, -, -, -, k5, -⟩ := contacts hF hA hC F h
  refine ⟨fun x0 x1 x2 ↦ ?_, pos_pos_neg hF hA hC hR F h, fun x0 x1 x2 ↦ ?_, k1, k5⟩
  · have := pos_large hF hA hC hR F h x0 x1 x2
    exact ⟨this, by omega, pos_sum hF h4 hA hC hO F h x0 x1⟩
  · by_cases c : F.m 0 = 3
    · exact Or.inr ⟨(k5 c).2.2.2, c⟩
    · exact Or.inl (pos_neg_pos hF hA hC hO hR F h x0 x1 x2 c)

end Three
end BergeFulkersonPermutation
end GraphPuzzles
