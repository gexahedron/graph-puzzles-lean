module

public import GraphPuzzles.SignedFlowSix.PieceFlows

@[expose] public section

/-!
# Flows of rings and of the pieces `D_d`

Lemma 2.2 and Lemmas 3.2–3.5 of *Graph Puzzles V.7*. The proofs of Lemmas 2.2, 3.2 and 3.3 are
in `PieceFlows`.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Piece

open LoopMultigraph

/-- Lemma 2.2. -/
theorem ringFlow : RingFlowStatement := ringFlow_parts

/-- Lemma 3.2. -/
theorem digon : DigonStatement := digon_iff

/-- Lemma 3.3. -/
theorem frame : FrameStatement := frame_iff

/-- The flow of the digon from `x` to `y`. -/
noncomputable def digonFlow (x y : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![(x + y) / 2, -((x + y) / 2)], ![(x - y) / 2, (x - y) / 2]]

theorem digonFlow_isFlow (x y : ℝ) :
    SignedFlowSix.digon.IsFlowFromTo x y (digonFlow x y) :=
  (digon_iff x y _).2 ⟨rfl, rfl, rfl, rfl⟩

/-- The function on a frame with the contributions `a j` of the new edges at their ends `0`,
and `α`, `β` on the two parts. -/
def frameFlow {P Q : TT} (a : Fin 7 → ℝ) (α : P.S.E → Fin 2 → ℝ) (β : Q.S.E → Fin 2 → ℝ) :
    Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ
  | .inl j, i => if i = 0 then a j else if j = 0 then a j else -(a j)
  | .inr (.inl e), i => α e i
  | .inr (.inr e), i => β e i

theorem frameFlow_isFlow {P Q : TT} {x y : ℝ} (a : Fin 7 → ℝ) {α : P.S.E → Fin 2 → ℝ}
    {β : Q.S.E → Fin 2 → ℝ} (hα : P.IsFlowFromTo (a 4) (a 5) α)
    (hβ : Q.IsFlowFromTo (a 5) (a 6) β) (h1 : x = a 0 + a 1) (h2 : a 2 = -a 0 - a 4)
    (h3 : a 3 = a 1 + a 6) (h4 : y = a 2 + a 3) :
    (SignedFlowSix.frame P Q).IsFlowFromTo x y (frameFlow a α β) := by
  refine (frame_iff P Q x y _).2 ⟨?_, hα, hβ, h1, h2, h3, h4⟩
  rintro (j | e | e)
  · by_cases hj : j = 0
    · subst hj
      rw [frame_sgn_zero]
      simp [frameFlow]
    · rw [frame_sgn_new P Q j hj]
      simp [frameFlow, hj]
  · exact hα.1 e
  · exact hβ.1 e

theorem neg_isFlow {P : TT} {x y : ℝ} {φ : P.S.E → Fin 2 → ℝ} (h : P.IsFlowFromTo x y φ) :
    P.IsFlowFromTo (-x) (-y) (fun e i ↦ -φ e i) := by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · have := h.1 e
    simp only [this]; ring
  · have h' := h.2 v
    have : P.S.sumAt (fun e i ↦ -φ e i) v = -P.S.sumAt φ v := by
      simp [SG.sumAt]
    rw [this, h']
    split_ifs <;> ring

/-- Lemma 3.4 for the digon. -/
theorem digon_symmetry (x y : ℝ) (φ : Fin 2 → Fin 2 → ℝ)
    (hφ : SignedFlowSix.digon.IsFlowFromTo x y φ) :
    ∃ ψ : Fin 2 → Fin 2 → ℝ, SignedFlowSix.digon.IsFlowFromTo y x ψ ∧
      (∀ B : Set ℝ, (∀ e, |φ e 0| ∈ B) → ∀ e, |ψ e 0| ∈ B) ∧
      ((∀ e, ∃ z : ℤ, φ e 0 = z) → ∀ e, ∃ z : ℤ, ψ e 0 = z) := by
  obtain ⟨a, -, b, -⟩ := (digon_iff x y φ).1 hφ
  have p0 : digonFlow y x 0 0 = φ 0 0 := by rw [a, add_comm x y]; rfl
  have p1 : digonFlow y x 1 0 = -φ 1 0 := by
    rw [b]; change (y - x) / 2 = _; ring
  refine ⟨digonFlow y x, digonFlow_isFlow y x, fun B hB ↦ ?_, fun hz ↦ ?_⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [p0]; exact hB (0 : Fin 2)
    · rw [p1, abs_neg]; exact hB (1 : Fin 2)
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [p0]; exact hz (0 : Fin 2)
    · obtain ⟨z, hz⟩ := hz (1 : Fin 2)
      exact ⟨-z, by rw [p1, hz]; push_cast; rfl⟩

/-- Lemma 3.4. -/
theorem symmetry : SymmetryStatement := by
  intro d
  cases d with
  | zero => exact digon_symmetry
  | succ d =>
    intro x y φ hφ
    obtain ⟨-, hP, hQ, h1, h2, h3, h4⟩ := (frame_iff SignedFlowSix.digon (piece d) x y φ).1 hφ
    obtain ⟨a, -, b, -⟩ := (digon_iff _ _ _).1 hP
    set u := φ (.inl 4) 0 with hu
    set m := φ (.inl 5) 0 with hm
    set v := φ (.inl 6) 0 with hv
    have p0 : digonFlow u (-m) 0 0 = φ (.inr (.inl (1 : Fin 2))) 0 := by
      refine Eq.trans ?_ b.symm; change (u + -m) / 2 = _; ring
    have p1 : digonFlow u (-m) 1 0 = φ (.inr (.inl (0 : Fin 2))) 0 := by
      refine Eq.trans ?_ a.symm; change (u - -m) / 2 = _; ring
    refine ⟨frameFlow ![φ (.inl 2) 0, φ (.inl 3) 0, φ (.inl 0) 0, φ (.inl 1) 0, u, -m, -v]
      (digonFlow u (-m)) (fun e i ↦ -φ (.inr (.inr e)) i),
      frameFlow_isFlow _ (digonFlow_isFlow u (-m)) (neg_isFlow hQ) h4 ?_ ?_ h1,
      fun B hB ↦ ?_, fun hz ↦ ?_⟩
    · change φ (.inl 0) 0 = -φ (.inl 2) 0 - u
      linarith
    · change φ (.inl 1) 0 = φ (.inl 3) 0 + -v
      linarith
    · rintro (j | e | e)
      · fin_cases j
        · exact hB (.inl 2)
        · exact hB (.inl 3)
        · exact hB (.inl 0)
        · exact hB (.inl 1)
        · exact hB (.inl 4)
        · change |-m| ∈ B
          rw [abs_neg]; exact hB (.inl 5)
        · change |-v| ∈ B
          rw [abs_neg]; exact hB (.inl 6)
      · revert e
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · change |digonFlow u (-m) 0 0| ∈ B
          rw [p0]; exact hB _
        · change |digonFlow u (-m) 1 0| ∈ B
          rw [p1]; exact hB _
      · change |-φ (.inr (.inr e)) 0| ∈ B
        rw [abs_neg]; exact hB _
    · have hneg : ∀ r : ℝ, (∃ z : ℤ, r = z) → ∃ z : ℤ, -r = z := by
        rintro r ⟨z, rfl⟩
        exact ⟨-z, by push_cast; rfl⟩
      rintro (j | e | e)
      · fin_cases j
        · exact hz (.inl 2)
        · exact hz (.inl 3)
        · exact hz (.inl 0)
        · exact hz (.inl 1)
        · exact hz (.inl 4)
        · exact hneg _ (hz (.inl 5))
        · exact hneg _ (hz (.inl 6))
      · revert e
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · obtain ⟨z, h⟩ := hz (.inr (.inl (1 : Fin 2)))
          exact ⟨z, p0.trans h⟩
        · obtain ⟨z, h⟩ := hz (.inr (.inl (0 : Fin 2)))
          exact ⟨z, p1.trans h⟩
      · exact hneg _ (hz (.inr (.inr e)))

/-- The arithmetic of Lemma 3.5 (i) for the digon. -/
theorem digon_arith {x y a b : ℤ} (h1 : x + y = 2 * a) (h2 : x - y = 2 * b) (ha : 1 ≤ |a|)
    (hb : 1 ≤ |b|) (hx : 1 ≤ |x|) (hx' : |x| ≤ 4) (hy : 1 ≤ |y|) (hy' : |y| ≤ 4) :
    (|x| = 1 ∧ |y| = 3) ∨ (|x| = 3 ∧ |y| = 1) ∨ (|x| = 2 ∧ |y| = 4) ∨ (|x| = 4 ∧ |y| = 2) := by
  simp only [abs_eq_max_neg] at *
  omega

theorem digon_obstruction (x y : ℤ) (φ : Fin 2 → Fin 2 → ℝ)
    (hφ : SignedFlowSix.digon.IsFlowFromTo x y φ)
    (hz : ∀ e, ∃ z : ℤ, φ e 0 = z ∧ 1 ≤ |z| ∧ |z| ≤ 4)
    (hx : 1 ≤ |x|) (hx' : |x| ≤ 4) (hy : 1 ≤ |y|) (hy' : |y| ≤ 4) :
    (|x| = 1 ∧ |y| = 3) ∨ (|x| = 3 ∧ |y| = 1) ∨ (|x| = 2 ∧ |y| = 4) ∨ (|x| = 4 ∧ |y| = 2) := by
  obtain ⟨p, -, q, -⟩ := (digon_iff _ _ _).1 hφ
  obtain ⟨a, ha, ha1, -⟩ := hz 0
  obtain ⟨b, hb, hb1, -⟩ := hz 1
  rw [ha] at p
  rw [hb] at q
  have h1 : (x : ℝ) + y = 2 * a := by linarith
  have h2 : (x : ℝ) - y = 2 * b := by linarith
  exact digon_arith (by exact_mod_cast h1) (by exact_mod_cast h2) ha1 hb1 hx hx' hy hy'

/-- Lemma 3.5 (i). -/
theorem integerObstruction : IntegerObstructionStatement := by
  intro d
  induction d with
  | zero => exact digon_obstruction
  | succ d ih =>
    intro x y φ hφ hz hx hx' hy hy'
    obtain ⟨-, hP, hQ, h1, h2, h3, h4⟩ := (frame_iff SignedFlowSix.digon (piece d) x y φ).1 hφ
    obtain ⟨j, ej, j1, -⟩ := hz (.inl 0)
    obtain ⟨k, ek, k1, -⟩ := hz (.inl 1)
    obtain ⟨l, el, l1, -⟩ := hz (.inl 2)
    obtain ⟨h, eh, h1', -⟩ := hz (.inl 3)
    obtain ⟨u, eu, u1, u4⟩ := hz (.inl 4)
    obtain ⟨m, em, m1, m4⟩ := hz (.inl 5)
    obtain ⟨v, ev, v1, v4⟩ := hz (.inl 6)
    rw [eu, em] at hP
    rw [em, ev] at hQ
    rw [ej, ek] at h1
    rw [el, ej, eu] at h2
    rw [eh, ek, ev] at h3
    rw [el, eh] at h4
    have cP := digon_obstruction u m _ hP (fun e ↦ hz (.inr (.inl e))) u1 u4 m1 m4
    have cQ := ih m v _ hQ (fun e ↦ hz (.inr (.inr e))) m1 m4 v1 v4
    have huv : |u| = |v| := by omega
    have g1 : x = j + k := by exact_mod_cast h1
    have g2 : l = -j - u := by exact_mod_cast h2
    have g3 : h = k + v := by exact_mod_cast h3
    have g4 : y = l + h := by exact_mod_cast h4
    rcases abs_eq_abs.1 huv with e | e
    · exact digon_arith (a := k) (b := j) (by omega) (by omega) k1 j1 hx hx' hy hy'
    · refine digon_arith (a := h) (b := -l) (by omega) (by omega) h1' ?_ hx hx' hy hy'
      rwa [abs_neg]

/-- The bound of Lemma 3.5 (ii). -/
theorem bound_le {x y z : ℤ} (h1 : 1 ≤ |z|) (h4 : |z| ≤ 4) :
    1 ≤ |z| ∧ |z| ≤ (if |x| ≤ 3 ∧ |y| ≤ 3 then 4 else 5) := by
  refine ⟨h1, ?_⟩
  split_ifs <;> omega

/-- Two odd integers of different absolute values at most `5` are `a + b` and `a - b` for
non-zero integers `a`, `b` of absolute value at most `4`, at most one of which is `±1`. -/
theorem odd_split {x y : ℤ} (ox : Odd x) (oy : Odd y) (hne : |x| ≠ |y|) (hx : |x| ≤ 5)
    (hy : |y| ≤ 5) : ∃ a b : ℤ, x = a + b ∧ y = a - b ∧ 1 ≤ |a| ∧ |a| ≤ 4 ∧ 1 ≤ |b| ∧ |b| ≤ 4 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 1 ≤ |-b - ε| ∧ 1 ≤ |a + ε| ∧
        |-b - ε| ≤ (if |x| ≤ 3 ∧ |y| ≤ 3 then 4 else 5) ∧
        |a + ε| ≤ (if |x| ≤ 3 ∧ |y| ≤ 3 then 4 else 5) := by
  obtain ⟨p, rfl⟩ := ox
  obtain ⟨q, rfl⟩ := oy
  refine ⟨p + q + 1, p - q, by ring, by ring, ?_⟩
  simp only [abs_eq_max_neg] at *
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  by_cases h : p - q = -1 ∨ p + q + 1 = -1
  · refine ⟨-1, Or.inr rfl, by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega
  · refine ⟨1, Or.inl rfl, by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega

theorem digonFlow_int {x y a b : ℤ} (hx : x = a + b) (hy : y = a - b) :
    digonFlow x y 0 0 = a ∧ digonFlow x y 1 0 = b := by
  subst hx hy
  constructor
  · change (((a + b : ℤ) : ℝ) + ((a - b : ℤ) : ℝ)) / 2 = a
    push_cast; ring
  · change (((a + b : ℤ) : ℝ) - ((a - b : ℤ) : ℝ)) / 2 = b
    push_cast; ring

theorem digon_integerFlow (x y : ℤ) (ox : Odd x) (oy : Odd y) (hne : |x| ≠ |y|) (hx : |x| ≤ 5)
    (hy : |y| ≤ 5) : ∀ e : Fin 2, ∃ z : ℤ, digonFlow x y e 0 = z ∧ 1 ≤ |z| ∧ |z| ≤ 4 := by
  obtain ⟨a, b, ha, hb, a1, a4, b1, b4, -⟩ := odd_split ox oy hne hx hy
  obtain ⟨p, q⟩ := digonFlow_int ha hb
  exact Fin.forall_fin_two.2 ⟨⟨a, p, a1, a4⟩, ⟨b, q, b1, b4⟩⟩

/-- Lemma 3.5 (ii). -/
theorem integerFlow : IntegerFlowStatement := by
  intro d
  induction d with
  | zero =>
    intro x y ox oy hne hx hy
    refine ⟨digonFlow x y, digonFlow_isFlow x y, fun e ↦ ?_⟩
    obtain ⟨z, h, h1, h4⟩ := digon_integerFlow x y ox oy hne hx hy e
    exact ⟨z, h, bound_le h1 h4⟩
  | succ d ih =>
    intro x y ox oy hne hx hy
    obtain ⟨k, j, rfl, rfl, k1, k4, j1, j4, ε, hε, l1, h1, l5, h5⟩ := odd_split ox oy hne hx hy
    have oε : Odd ε := by rcases hε with rfl | rfl <;> decide
    have aε : |ε| = 1 := by rcases hε with rfl | rfl <;> rfl
    have o3 : Odd (3 : ℤ) := by decide
    have a3 : |(3 : ℤ)| = 3 := rfl
    obtain ⟨β, hβ, bβ⟩ := ih 3 ε o3 oε (by omega) (by omega) (by omega)
    have bα := digon_integerFlow ε 3 oε o3 (by omega) (by omega) (by omega)
    refine ⟨frameFlow ![(j : ℝ), k, ((-j - ε : ℤ) : ℝ), ((k + ε : ℤ) : ℝ), ε, ((3 : ℤ) : ℝ), ε]
      (digonFlow ε (3 : ℤ)) β,
      frameFlow_isFlow _ (digonFlow_isFlow _ _) hβ ?_ ?_ ?_ ?_, ?_⟩
    · change ((k + j : ℤ) : ℝ) = j + k
      push_cast; ring
    · change ((-j - ε : ℤ) : ℝ) = -(j : ℝ) - ε
      push_cast; ring
    · change ((k + ε : ℤ) : ℝ) = (k : ℝ) + ε
      push_cast; ring
    · change ((k - j : ℤ) : ℝ) = ((-j - ε : ℤ) : ℝ) + ((k + ε : ℤ) : ℝ)
      push_cast; ring
    · rintro (i | e | e)
      · fin_cases i
        · exact ⟨j, rfl, bound_le j1 j4⟩
        · exact ⟨k, rfl, bound_le k1 k4⟩
        · exact ⟨_, rfl, l1, l5⟩
        · exact ⟨_, rfl, h1, h5⟩
        · exact ⟨ε, rfl, bound_le (by omega) (by omega)⟩
        · exact ⟨3, rfl, bound_le (by omega) (by omega)⟩
        · exact ⟨ε, rfl, bound_le (by omega) (by omega)⟩
      · obtain ⟨z, h, z1, z4⟩ := bα e
        exact ⟨z, h, bound_le z1 z4⟩
      · obtain ⟨z, h, z1, z4⟩ := bβ e
        rw [ite_eq_left ⟨by omega, by omega⟩] at z4
        exact ⟨z, h, bound_le z1 z4⟩

end Piece
end SignedFlowSix
end GraphPuzzles
