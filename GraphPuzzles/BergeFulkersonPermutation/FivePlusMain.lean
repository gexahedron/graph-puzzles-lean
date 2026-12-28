module

public import GraphPuzzles.BergeFulkersonPermutation.FivePlusPath

@[expose] public section

/-!
# Five consecutive positive steps and runs

`FivePlusStatement`: the sum of five consecutive positive steps is less than `2n`, the outer pairs
are small and the inner pairs large. `RunsStatement`: no six consecutive steps of one sign, a run
begins with a small pair, no run of three.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace FivePlus

variable {n : ℕ}

/-- The four-step bounds give the pattern of the pairs. -/
theorem pattern {F : Frame n} (G : Good F)
    (h0 : F.x 0 + F.x 1 + F.x 2 + F.x 3 < 2 * n) (h1 : F.x 1 + F.x 2 + F.x 3 + F.x 4 < 2 * n) :
    F.x 0 + F.x 1 < n ∧ n < F.x 1 + F.x 2 ∧ n < F.x 2 + F.x 3 ∧ F.x 3 + F.x 4 < n := by
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have s2 := G.step 2 (by omega)
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have t0 := (G.three 0 (by omega)).1
  have t1 := (G.three 1 (by omega)).1
  have t2 := (G.three 2 (by omega)).1
  simp only [Nat.zero_add, Nat.reduceAdd] at t0 t1 t2
  have := G.hyp.1
  omega

/-- The sum of the five steps does not lie between `3n` and `4n`. -/
theorem not_high (hF : FrameStatement) (hD : DAdjStatement) (hG : GenFourStatement)
    {F : Frame n} (G : Good F) (hc : F.D 0 5 ≠ 1 - n)
    (h3 : 3 * n < F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4) : False := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have hodd := G.hyp.1
  obtain ⟨-, q, hq, e5⟩ := G.disp A
  obtain ⟨d1, d2, -, d4⟩ := hD n F 5 hodd (by omega) (by omega)
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have t0 := (G.three 0 (by omega)).2
  have t1 := (G.three 1 (by omega)).2
  have t2 := (G.three 2 (by omega)).2
  simp only [Nat.zero_add, Nat.reduceAdd] at t0 t1 t2
  have hτ : F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 - 4 * n := by
    have := A.D_lt 0 5
    rcases hq with rfl | rfl | rfl <;> omega
  have hlt := A.D_lt 0 5
  have hτ0 : F.D 0 5 < 0 := by omega
  have g5 := fd_five A hn
  simp only [hτ0, ↓reduceIte] at g5
  have ne := fun a b ha hb hab ↦ lab_ne A (a := a) (b := b) ha hb hab
  have g1 : (F.fd (F.lab 1) : ℤ) = n - F.x 0 := by
    have := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    change _ = if F.x 0 < 0 then -F.x 0 else n - F.x 0 at this
    simp only [show ¬ F.x 0 < 0 by omega, ↓reduceIte] at this
    exact this
  have g4 : (F.fd (F.lab 4) : ℤ) ≤ -F.D 0 5 := by
    have := A.fdn_eq 4 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    obtain ⟨r, hr, c⟩ := A.D_chain 0 4 5
    change F.D 0 5 = F.D 0 4 + F.x 4 + _ at c
    change (F.fd (F.lab 4) : ℤ) = _ at this
    have l04 := A.D_lt 0 4
    split_ifs at this <;> rcases hr with rfl | rfl | rfl <;> omega
  have onv (j : ℕ) (hj : (F.fd (F.lab j) : ℤ) ≤ -F.D 0 5) : F.onH 5 (F.vv j) :=
    Or.inr (Or.inr ⟨hτ0, by rw [Equiv.symm_apply_apply]; exact hj⟩)
  obtain ⟨x, mX, x1, x2, x3⟩ := mark_v A hn (j := 1) (by omega) (by omega) (onv 1 (by omega))
  obtain ⟨y, mY, y1, y2, y3⟩ := mark_v A hn (j := 4) (by omega) (by omega) (onv 4 g4)
  simp only [show ¬ 0 < F.D 0 5 by omega, ↓reduceIte] at x3 y3
  have hxy : x ≠ y := fun e ↦
    ne 1 4 (by omega) (by omega) (by omega) (A.fd_inj _ _ (by omega))
  have m0 : 5 < F.m 0 := G.m_ext A (by omega)
    (fun _ e ↦ by have := G.two 0 (by omega) e; simp only [Nat.zero_add] at this; omega)
    (fun _ ↦ hc) (fun e ↦ by omega)
  have p5 : 5 < F.p 5 := G.p_ext A (by omega)
    (fun _ e ↦ by have := G.two 3 (by omega) e; simp only [Nat.reduceAdd] at this; omega)
    (fun e ↦ by omega) (fun _ ↦ hc)
  have m0l := A.m_lt 0
  have p5l := A.p_lt 5
  have hab : F.m 0 ≠ F.p 5 := fun e ↦ by
    have u := (m_eq A m0l).1 rfl
    have v := (p_eq A p5l).1 rfl
    rw [← e, A.D_anti (F.m 0) 5] at v
    obtain ⟨r, hr, c⟩ := A.D_chain 0 (F.m 0) 5
    rcases hr with rfl | rfl | rfl <;> omega
  have num (i : ℕ) (hi : i < n) : F.num (F.lab i) = i := by
    rw [A.num_lab, Nat.mod_eq_of_lt hi]
  have mA := mark_u A hn (w := F.lab (F.m 0)) (by rw [num _ m0l]; exact m0)
  have mB := mark_u A hn (w := F.lab (F.p 5)) (by rw [num _ p5l]; exact p5)
  rw [num _ m0l] at mA
  rw [num _ p5l] at mB
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have a1 := d4 (F.lab 0) hτ0 (by rw [f0, Nat.sub_zero, Nat.mod_self]; omega)
    (by rw [f0, Nat.sub_zero, Nat.mod_self])
  have lm : F.dn (F.lab 0) = F.lab (F.m 0) := (A.lab_num _).symm
  have lp : F.up (F.lab 5) = F.lab (F.p 5) := (A.lab_num _).symm
  have fp : F.fd (F.lab (F.p 5)) = F.fd (F.lab 5) + 1 := by
    rw [← lp, A.fd_up, Nat.mod_eq_of_lt (by omega)]
  have db : F.dn (F.lab (F.p 5)) = F.lab 5 := by
    apply A.fd_inj
    have gl := A.fd_lt (F.lab 5)
    rw [A.fd_dn, fp, show F.fd (F.lab 5) + 1 + (n - 1) = F.fd (F.lab 5) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt gl]
  have r : (n - F.fd (F.lab (F.p 5))) % n = n - F.fd (F.lab (F.p 5)) :=
    Nat.mod_eq_of_lt (by omega)
  have ev : F.D 0 5 % 2 = 0 := A.D_even 0 5
  have b1 := d4 (F.lab (F.p 5)) hτ0 (by rw [r]; omega) (by rw [r]; omega)
  rw [lm] at a1
  rw [db] at b1
  have w (i : ℕ) (hi : i < n) (h5 : 5 < i) :=
    dAdj_symm (d1 (F.lab i) (ne i 0 hi (by omega) (by omega)) (ne i 5 hi (by omega) (by omega)))
  have v (i : ℕ) (hi : 0 < i) (h5 : i < 5) :=
    d1 (F.lab i) (ne i 0 (by omega) (by omega) (by omega)) (ne i 5 (by omega) (by omega) (by omega))
  exact words hG A G.hyp hn
    ((Relation.ReflTransGen.single (d2 0 (by omega))).tail (v 1 (by omega) (by omega)))
    ((Relation.ReflTransGen.single a1).tail (w _ m0l m0))
    ((Relation.ReflTransGen.single (dAdj_symm b1)).tail (w _ p5l p5))
    ((Relation.ReflTransGen.single (dAdj_symm (d2 2 (by omega)))).tail
      (v 4 (by omega) (by omega)))
    mX mA mB mY (by omega) (by omega) (by omega) (Or.inl ⟨x1, x2⟩) (Or.inl ⟨y1, y2⟩) hxy
    (fun _ _ ↦ by omega)

/-- The sum of the five steps does not lie between `2n` and `3n`. -/
theorem not_mid (hF : FrameStatement) (hTr : TravStatement) (hD : DAdjStatement)
    (hG : GenFourStatement) (hA : AdjStatement) (hS : SsStatement)
    {F : Frame n} (G : Good F) (G' : Good (F.rev 5))
    (hc : F.D 0 5 ≠ n - 1 ∧ F.D 0 5 ≠ 1 - n)
    (h2 : 2 * n < F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4)
    (h3 : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 3 * n) : False := by
  have A := hF n F G.hyp.1 G.hyp.2.1
  have hn := G.nine
  have hodd := G.hyp.1
  obtain ⟨-, q, hq, e5⟩ := G.disp A
  obtain ⟨d1, -, d3, -⟩ := hD n F 5 hodd (by omega) (by omega)
  have hτ : F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 - 2 * n := by
    have := A.D_lt 0 5
    rcases hq with rfl | rfl | rfl <;> omega
  have hlt := A.D_lt 0 5
  have ev : F.D 0 5 % 2 = 0 := A.D_even 0 5
  have hτ0 : 0 < F.D 0 5 := by omega
  have g5 := fd_five A hn
  simp only [show ¬ F.D 0 5 < 0 by omega, ↓reduceIte] at g5
  have p0 : 5 < F.p 0 := G.p_ext A (by omega) (fun e ↦ by omega) (fun _ ↦ hc.1)
    (fun e ↦ by omega)
  have m5 : 5 < F.m 5 := G.m_ext A (by omega) (fun e ↦ by omega) (fun e ↦ by omega)
    (fun _ ↦ hc.1)
  have p0l := A.p_lt 0
  have m5l := A.m_lt 5
  have hab : F.p 0 ≠ F.m 5 := fun e ↦ by
    have u := (p_eq A p0l).1 rfl
    have v := (m_eq A m5l).1 rfl
    rw [← e, A.D_anti (F.p 0) 5] at v
    obtain ⟨r, hr, c⟩ := A.D_chain 0 (F.p 0) 5
    rcases hr with rfl | rfl | rfl <;> omega
  have num (i : ℕ) (hi : i < n) : F.num (F.lab i) = i := by
    rw [A.num_lab, Nat.mod_eq_of_lt hi]
  have mA := mark_u A hn (w := F.lab (F.p 0)) (by rw [num _ p0l]; exact p0)
  have mB := mark_u A hn (w := F.lab (F.m 5)) (by rw [num _ m5l]; exact m5)
  rw [num _ p0l] at mA
  rw [num _ m5l] at mB
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have a1 := d3 (F.lab 0) hτ0 (by rw [f0]; omega) (by rw [f0])
  have lp : F.up (F.lab 0) = F.lab (F.p 0) := (A.lab_num _).symm
  rw [lp] at a1
  have jA : DJoin F.π (F.mult 5) (F.vv 0) (false, F.lab (F.p 0)) :=
    (Relation.ReflTransGen.single a1).tail
      (dAdj_symm (d1 _ (lab_ne A p0l (by omega) (by omega)) (lab_ne A p0l (by omega) (by omega))))
  have jB := back_step A hD hodd hn hτ0 (j := 5) (by omega) (by omega) (by omega) (by omega)
  have test := fun {X' Y' x y} jX jY mX mY ↦
    words hG (X' := X') (Y' := Y') (x := x) (y := y) A G.hyp hn jX jA jB jY mX mA mB mY
      (by omega) (by omega) (by omega)
  rcases xpath hF hD hA hS G h2 h3 with ⟨j, hj, oX, jX⟩ | ⟨w, jX, w1, w2, w3, w4, w5⟩ <;>
    rcases ypath hF hTr hD hA hS G G' h2 h3 with ⟨i, hi, oY, jY⟩ | ⟨z, jY, z1, z2, z3, z4, z5⟩
  · obtain ⟨x, mX, x1, x2, x3⟩ := mark_v A hn (j := j) (by omega) (by omega) oX
    obtain ⟨y, mY, y1, y2, y3⟩ := mark_v A hn (j := i) (by omega) (by omega) oY
    simp only [hτ0, ↓reduceIte] at x3 y3
    exact test jX jY mX mY (Or.inl ⟨x1, x2⟩) (Or.inl ⟨y1, y2⟩)
      (fun e ↦ lab_ne A (a := j) (b := i) (by omega) (by omega) (by omega)
        (A.fd_inj _ _ (by omega))) (fun _ _ ↦ by omega)
  · obtain ⟨x, mX, x1, x2, -⟩ := mark_v A hn (j := j) (by omega) (by omega) oX
    have ne : F.num z ≠ F.p 0 := fun e ↦ by
      by_cases c : F.m 2 = 4
      · have := A.p_inj 3 0 (by rw [← z5 c, e])
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
        omega
      · have := A.p_inj 4 0 (by rw [← z4 c, e])
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
        omega
    exact test jX jY mX (mark_u A hn z1) (Or.inl ⟨x1, x2⟩) (Or.inr (by omega)) (by omega)
      (fun _ _ ↦ by omega)
  · obtain ⟨y, mY, y1, y2, -⟩ := mark_v A hn (j := i) (by omega) (by omega) oY
    have ne : F.num w ≠ F.m 5 := fun e ↦ by
      by_cases c : F.m 1 = 3
      · have := A.m_inj 2 5 (by rw [← w5 c, e])
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      · have := A.m_inj 1 5 (by rw [← w4 c, e])
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
    exact test jX jY (mark_u A hn w1) mY (Or.inr (by omega)) (Or.inl ⟨y1, y2⟩) (by omega)
      (fun _ _ ↦ by omega)
  · -- both exterior: Lemma 5.3 at the labels `1, 2, 3, 4` gives `Y ≺ X`
    have pt := pattern G z3 w3
    have s := (ss_at hF hS G 1 (by omega)).1 pt.2.1 pt.2.2.1
    simp only [Nat.reduceAdd] at s
    rw [Ne, Ne, ← m_eq A (show 3 < n by omega), ← m_eq A (show 4 < n by omega)] at s
    have yx : F.num z < F.num w := by
      have lw := A.num_lt w
      have lz := A.num_lt z
      have bb := G.both 1 (by omega)
      rw [← m_eq A (show 3 < n by omega), ← m_eq A (show 4 < n by omega)] at bb
      by_cases c : F.m 1 = 3
      · have c' : F.m 2 ≠ 4 := fun e ↦ bb ⟨c, e⟩
        have := (s.2.1 c).2
        rw [← z4 c', ← w5 c] at this
        unfold rel at this
        split_ifs at this <;> omega
      · by_cases c' : F.m 2 = 4
        · have := (s.2.2 c').2
          rw [← z5 c', ← w4 c] at this
          unfold rel at this
          split_ifs at this <;> omega
        · have := (s.1 c c').2
          rw [← z4 c', ← w4 c] at this
          unfold rel at this
          split_ifs at this <;> omega
    exact test jX jY (mark_u A hn w1) (mark_u A hn z1) (Or.inr (by omega)) (Or.inr (by omega))
      (by omega) (fun _ _ ↦ by omega)

/-- **Lemma 6.1 (five steps of one sign).** -/
theorem fivePlusStatement (hF : FrameStatement) (hTr : TravStatement) (hD : DAdjStatement)
    (hG : GenFourStatement) (hA : AdjStatement) (hT : ThreeStatement) (hS : SsStatement)
    (hN : SmallStatement) (hC : FourContactStatement) : FivePlusStatement := by
  intro n F h x0 x1 x2 x3 x4
  have A := hF n F h.1 h.2.1
  have pos : ∀ k, k < 5 → 0 < F.x k := fun k hk ↦ by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have G := good hF hA hT hS hN hC F h pos
  have G' := good hF hA hT hS hN hC (F.rev 5) h fun k hk ↦ by
    rw [A.rev_x 5 k hk]
    exact pos _ (by omega)
  have hn := G.nine
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have s2 := G.step 2 (by omega)
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have S : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 2 * n := by
    by_contra hS'
    by_cases e : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 = 2 * n
    · obtain ⟨-, q, hq, e5⟩ := G.disp A
      have := A.D_lt 0 5
      have z : F.D 0 5 = 0 := by rcases hq with rfl | rfl | rfl <;> omega
      have := (A.D_eq_zero 0 5).1 z
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · have c := no_contact hF hA hS G (by omega)
      have := h.1
      by_cases l : F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 3 * n
      · exact not_mid hF hTr hD hG hA hS G G' c (by omega) l
      · exact not_high hF hD hG G c.2 (by omega)
  exact ⟨S, pattern G (by omega) (by omega)⟩

/-- **Runs.** No six consecutive steps of one sign; a run begins with a small pair; no run of
three. -/
theorem runsStatement (hF : FrameStatement) (hTr : TravStatement) (hD : DAdjStatement)
    (hG : GenFourStatement) (hA : AdjStatement) (hT : ThreeStatement) (hS : SsStatement)
    (hN : SmallStatement) (hC : FourContactStatement) : RunsStatement := by
  have five := fivePlusStatement hF hTr hD hG hA hT hS hN hC
  intro n F h
  have A := hF n F h.1 h.2.1
  have hn := hN n F h
  have begins : F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → F.x 1 + F.x 2 < n := fun a b c ↦ by
    have := (hT n (F.rev 3) h).2.1
    rw [A.rev_x 3 0 (by omega), A.rev_x 3 1 (by omega), A.rev_x 3 2 (by omega)] at this
    simp only [Nat.reduceSub] at this
    have := this c b a
    omega
  refine ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ?_, begins, fun ⟨a, b, c, d, e⟩ ↦ ?_⟩
  · have u := five n F h a b c d e
    have v := five n (F.shift 1) h
    simp only [A.shift_x, Nat.reduceAdd] at v
    have := v b c d e f
    omega
  · have u := begins a b c
    have v := (hT n (F.shift 2) h).2.1
    have w := (hT n (F.shift 1) h).1
    simp only [A.shift_x, Nat.reduceAdd] at v w
    have := v c d e
    have := (w b c d).1
    omega

end FivePlus
end BergeFulkersonPermutation
end GraphPuzzles
