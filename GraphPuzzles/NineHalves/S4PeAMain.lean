module

public import GraphPuzzles.NineHalves.S4Statements
public import GraphPuzzles.NineHalves.S4SymBasic
public import GraphPuzzles.NineHalves.S4BlkMain
public import GraphPuzzles.NineHalves.S2FiveMain

@[expose] public section

/-!
# v1 Lemma 4.5 (`ac:pentagon`), first part: the symmetry and the admissible choices

The labels `0`, `1`, `2` are `p`, `q = F.succ false p`, `w = F.succ false q`, and
`F.succ true p = w`. Further `u = F.pred true p` and `v = F.succ true w`.

* `reverseBoth_…`: the frame in which both rims are reversed;
* `dist_two`, `dist_true_two`, `pentagon_ne`: distances and distinct labels;
* `acPentagonSymStatement`, `acPentagonChoiceStatement`;
* `choice_two`: the corresponding statement for the label `2`;
* `isActive_of_even`, `isAdmissible_of_even` and the same for `2`: the case of even `d_B(0, 1)`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4PeA

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### Both rims reversed -/

theorem reverseBoth_succ (c : Bool) (u : Fin n) :
    ((F.reverse false).reverse true).succ c u = F.pred c u := by
  cases c
  · rw [S2Sym.reverse_succ_of_ne _ (by decide), S2Sym.reverse_succ]
  · rw [S2Sym.reverse_succ, S2Sym.reverse_pred_of_ne _ (by decide)]

theorem reverseBoth_pred (c : Bool) (u : Fin n) :
    ((F.reverse false).reverse true).pred c u = F.succ c u := by
  cases c
  · rw [S2Sym.reverse_pred_of_ne _ (by decide), S2Sym.reverse_pred]
  · rw [S2Sym.reverse_pred, S2Sym.reverse_succ_of_ne _ (by decide)]

theorem reverseBoth_dist (c : Bool) (u v : Fin n) :
    ((F.reverse false).reverse true).dist c u v = F.dist c v u := by
  cases c
  · rw [S2Sym.reverse_dist_of_ne _ (by decide), S2Sym.reverse_dist]
  · rw [S2Sym.reverse_dist, S2Sym.reverse_dist_of_ne _ (by decide)]

theorem isCounter_reverseBoth :
    ((F.reverse false).reverse true).IsCounter ↔ F.IsCounter :=
  (S2Sym.isCounter_reverse _ true).trans (S2Sym.isCounter_reverse F false)

theorem isChoice_reverseBoth (x t y : Fin n) :
    ((F.reverse false).reverse true).IsChoice x t y ↔ F.IsChoice x t y :=
  (S4Sym.isChoice_reverse _ true x t y).trans (S4Sym.isChoice_reverse F false x t y)

theorem isAdmissible_reverseBoth (hn : 3 ≤ n) {x t y : Fin n} (h : F.IsChoice x t y) :
    ((F.reverse false).reverse true).IsAdmissible x t y ↔ F.IsAdmissible x t y :=
  (S4Sym.isAdmissible_reverse _ hn true ((S4Sym.isChoice_reverse F false x t y).2 h)).trans
    (S4Sym.isAdmissible_reverse F hn false h)

/-! ### Distances and distinct labels -/

/-- `d(0, 2) = 2` for consecutive labels `0, 1, 2`. -/
theorem dist_two (hn : 3 ≤ n) (c : Bool) (p : Fin n) :
    F.dist c p (F.succ c (F.succ c p)) = 2 := by
  have h : F.succ c (F.succ c p) = F.fwd c p 2 := by rw [← S2Dist.succ_fwd, S2Dist.fwd_one]
  rw [h, S2Dist.dist_fwd F c p (by omega)]

/-- If `2` follows `0` on `B`, then `d_B(2, 1) + 1 = d_B(0, 1)`, for every label `q ≠ 0` in the
place of `1`. -/
theorem dist_true_two (hn : 2 ≤ n) {p q w : Fin n} (hw : F.succ true p = w) (hq : p ≠ q) :
    F.dist true w q + 1 = F.dist true p q := by
  subst hw
  have h1 := S2Dist.dist_add_cases F true p (F.succ true p) q
  have h2 := S2Dist.dist_self_succ F true hn p
  have h3 := S2Dist.dist_pos F true hq
  have h4 := S2Dist.dist_lt F true (F.succ true p) q
  omega

/-- The labels `u, 0, 1, 2, v` are distinct (`u = F.pred true p`, `v = F.succ true w`). -/
theorem pentagon_ne (hcyc : NoCyclicCutBelow F.graph 5) {p q w : Fin n}
    (hq : F.succ false p = q) (hw : F.succ false q = w) (hB : F.succ true p = w) :
    (p ≠ q ∧ q ≠ w ∧ p ≠ w) ∧ (F.pred true p ≠ p ∧ F.pred true p ≠ q ∧ F.pred true p ≠ w) ∧
      (F.succ true w ≠ p ∧ F.succ true w ≠ q ∧ F.succ true w ≠ w) ∧
      F.pred true p ≠ F.succ true w := by
  obtain ⟨h5, -, hadj, -⟩ := S2Bas.preBasicStatement n F hcyc
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have a1 := hadj p q
  have a2 := hadj q w
  have hpw : p ≠ w := fun h ↦ S2Dist.succ_ne F true h2 p (hB.trans h.symm)
  have hup : F.succ true (F.pred true p) = p := S2Dist.succ_pred F true p
  refine ⟨⟨fun h ↦ S2Dist.succ_ne F false h2 p (hq.trans h.symm),
    fun h ↦ S2Dist.succ_ne F false h2 q (hw.trans h.symm), hpw⟩,
    ⟨S2Dist.pred_ne F true h2 p, fun h ↦ a1 ⟨.inl hq, .inr (h ▸ hup)⟩,
      fun h ↦ S2Dist.succ_ne_pred F true h3 p (hB.trans h.symm)⟩,
    ⟨fun h ↦ S2Dist.succ_ne_pred F true h3 p
        (hB.trans ((S2Dist.succ_eq_iff F true).1 h)),
      fun h ↦ a2 ⟨.inl hw, .inr h⟩, S2Dist.succ_ne F true h2 w⟩, fun h ↦ ?_⟩
  have e : F.fwd true (F.pred true p) 3 = F.fwd true (F.pred true p) 0 := by
    rw [S2Dist.fwd_zero, ← S2Dist.succ_fwd, ← S2Dist.succ_fwd, S2Dist.fwd_one, hup, hB, h]
  have := (S2Dist.fwd_inj F true _ (by omega) (by omega)).1 e
  omega

/-! ### The symmetry -/

/-- **The symmetry in the proof of v1 Lemma 4.5.** -/
theorem acPentagonSymStatement : AcPentagonSymStatement := by
  intro n _ F hodd h5 p q w hq hw hB
  have hpq : p ≠ q := fun h ↦ S2Dist.succ_ne F false (by omega) p (hq.trans h.symm)
  have hqw : q ≠ w := fun h ↦ S2Dist.succ_ne F false (by omega) q (hw.trans h.symm)
  simp only [reverseBoth_succ, reverseBoth_pred, reverseBoth_dist]
  refine ⟨((S2Dist.succ_eq_iff F false).1 hw).symm, ((S2Dist.succ_eq_iff F false).1 hq).symm,
    ((S2Dist.succ_eq_iff F true).1 hB).symm, trivial, ?_⟩
  have h1 := dist_true_two F (by omega) hB hpq
  have h2 := S2Dist.dist_add_dist F true hqw
  have h3 := Nat.odd_iff.1 hodd
  omega

/-! ### Admissible choices -/

/-- v1 Lemma 4.3 with the finished inputs supplied. -/
theorem acBlocked (hPath : SgPathStatement) : AcBlockedStatement :=
  S4Blk.acBlockedStatement S2Five.preFivecutStatement S2Five.preLongPathStatement hPath

/-- v1 Lemma 3.4 with the finished inputs supplied. -/
theorem sgViolating : SgViolatingStatement.{0, 0} :=
  S3Viol.sgViolatingStatement (S3Ineq.sgIneqStatement S3Arith.sgArithStatement.{0, 0})

/-- v1 Lemma 3.4 (iii) for the signing of an admissible choice: in the cut of a violating set with
positive sum the ends inside are positive and the ends outside are negative. -/
theorem sign_of_crosses (hF : F.IsCounter) {x t y : Fin n} (hc : F.IsChoice x t y)
    (ha : F.IsAdmissible x t y) {U : Finset (Frame.Vertex n)}
    (hpos : 0 < ∑ v ∈ U, F.choiceSigning x t y v)
    (hviol : Violates F.graph 9 5 (F.choiceSigning x t y) U) {e : Frame.Edge n}
    (he : Crosses F.graph U e) (i : Fin 2) :
    (F.graph.endAt e i ∈ U → F.choiceSigning x t y (F.graph.endAt e i) = 1) ∧
      (F.graph.endAt e i ∉ U → F.choiceSigning x t y (F.graph.endAt e i) = -1) :=
  ((sgViolating _ _ F.graph (S2Num.degree_graph F) hF.cyc _ _
    ((S4Sig.acSigningStatement n F hF.cyc hF.odd x t y hc).1.2 ha) U hpos hviol).2.2.1 e he).2 i

/-- **The first part of the proof of v1 Lemma 4.5**: the only possible admissible choice at `0`. -/
theorem acPentagonChoiceStatement (hPath : SgPathStatement) : AcPentagonChoiceStatement := by
  intro n _ F hF p hB x y hc ha
  have h7 := hF.seven
  have hn : 3 ≤ n := by omega
  obtain ⟨⟨U, hpos, hviol⟩, hall⟩ := acBlocked hPath n F hF x p y hc ha
  obtain ⟨-, -, ⟨hq, -, hw, -⟩, -⟩ := hall U hpos hviol
  rw [hB] at hw
  -- the edge `A_1 A_2` is in the cut, so `A_1` is positive
  have hs : F.choiceSigning x p y (false, F.succ false p) = 1 :=
    (sign_of_crosses F hF hc ha hpos hviol (e := .inl (false, F.succ false p))
      (.inl ⟨hq.1, Finset.mem_compl.1 hw.1⟩) 0).1 hq.1
  rw [S4Sig.choiceSigning_false, S4Sig.pathSign_eq_one_iff] at hs
  obtain rfl : y = F.succ false p := by
    rcases (S4Par.adj_iff F false p y).1 hc.2 with h | h
    · exact h
    · rw [h, S4Par.pathDist_pred F hn, S2Dist.dist_self_succ F false (by omega)] at hs
      exact absurd hs (by decide)
  obtain ⟨ha1, ha2⟩ := ha
  obtain rfl : x = F.pred true p := by
    rcases (S4Par.adj_iff F true p x).1 hc.1 with h | h
    · rw [h, hB, S4Par.pathDist_succ, Nat.even_iff] at ha1
      have h1 := dist_two F hn false p
      have h2 : p ≠ F.succ false (F.succ false p) := fun h2 ↦ by
        rw [← h2, S2Dist.dist_self] at h1
        omega
      have h3 := S2Dist.dist_add_dist F false h2
      have h4 := Nat.odd_iff.1 hF.odd
      omega
    · exact h
  rw [S4Par.pathDist_pred F hn] at ha2
  exact ⟨rfl, rfl, ha2⟩

/-- The same at the label `2`: the only possible admissible choice is `(v, 2, 1)`, and `d_B(0, 1)`
is even. -/
theorem choice_two (hPath : SgPathStatement) (hF : F.IsCounter) {p q w : Fin n}
    (hq : F.succ false p = q) (hw : F.succ false q = w) (hB : F.succ true p = w) {x y : Fin n}
    (hc : F.IsChoice x w y) (ha : F.IsAdmissible x w y) :
    y = q ∧ x = F.succ true w ∧ Even (F.dist true p q) := by
  have h7 := hF.seven
  obtain ⟨s1, s2, s3, s4, s5⟩ := acPentagonSymStatement n F hF.odd (by omega) p q w hq hw hB
  obtain ⟨h1, h2, h3⟩ := acPentagonChoiceStatement hPath n _ ((isCounter_reverseBoth F).2 hF) w
    (by rw [s1, s2, s3]) x y ((isChoice_reverseBoth F x w y).2 hc)
    ((isAdmissible_reverseBoth F (by omega) hc).2 ha)
  rw [s1] at h1 h3
  rw [s4] at h2
  rw [Nat.even_iff, s5, ← Nat.even_iff] at h3
  exact ⟨h1, h2, h3⟩

/-- "Both labels are inactive if `r` is odd." -/
theorem not_isActive_of_odd (hPath : SgPathStatement) (hF : F.IsCounter) {p q w : Fin n}
    (hq : F.succ false p = q) (hw : F.succ false q = w) (hB : F.succ true p = w)
    (hr : Odd (F.dist true p q)) : ¬ F.IsActive p ∧ ¬ F.IsActive w := by
  refine ⟨fun ⟨x, y, hc, ha⟩ ↦ ?_, fun ⟨x, y, hc, ha⟩ ↦ ?_⟩
  · have h := (acPentagonChoiceStatement hPath n F hF p (by rw [hq, hw, hB]) x y hc ha).2.2
    rw [hq] at h
    exact Nat.not_even_iff_odd.2 hr h
  · exact Nat.not_even_iff_odd.2 hr (choice_two F hPath hF hq hw hB hc ha).2.2

/-! ### The case of even `d_B(0, 1)` -/

/-- If `r = d_B(0, 1)` is even, then `0` is active. -/
theorem isActive_of_even (hn : 3 ≤ n) (hodd : Odd n) {p q w : Fin n}
    (hq : F.succ false p = q) (hw : F.succ false q = w) (hB : F.succ true p = w)
    (hr : Even (F.dist true p q)) : F.IsActive p := by
  by_contra h
  have h1 := ((S4Par.not_isActive_iff F hn hodd p).1 h).2.2
  have h2 := dist_two F hn false p
  rw [hq, hw] at h2
  rw [hB, hq, h2, Nat.even_iff.1 hr] at h1
  exact h1 rfl

/-- If `r` is even, then `(u, 0, 1)` is an admissible choice at `0`. -/
theorem isAdmissible_of_even (hPath : SgPathStatement) (hF : F.IsCounter) {p q w : Fin n}
    (hq : F.succ false p = q) (hw : F.succ false q = w) (hB : F.succ true p = w)
    (hr : Even (F.dist true p q)) :
    F.IsChoice (F.pred true p) p q ∧ F.IsAdmissible (F.pred true p) p q := by
  have h7 := hF.seven
  obtain ⟨x, y, hc, ha⟩ := isActive_of_even F (by omega) hF.odd hq hw hB hr
  obtain ⟨h1, h2, -⟩ :=
    acPentagonChoiceStatement hPath n F hF p (by rw [hq, hw, hB]) x y hc ha
  rw [hq] at h1
  subst h1 h2
  exact ⟨hc, ha⟩

end S4PeA
end NineHalves
end GraphPuzzles
