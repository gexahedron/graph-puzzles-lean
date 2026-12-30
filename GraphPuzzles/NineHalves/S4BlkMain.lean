module

public import GraphPuzzles.NineHalves.S4SigMain
public import GraphPuzzles.NineHalves.S2CutBasic
public import GraphPuzzles.NineHalves.S2RunBasic
public import GraphPuzzles.NineHalves.S3ArithMain
public import GraphPuzzles.NineHalves.S3IneqMain
public import GraphPuzzles.NineHalves.S3ViolMain

@[expose] public section

/-!
# v1 Lemma 4.3 (`ac:blocked`): the sets that violate the signing of an admissible choice

* `even_sub_of_alt`: an alternating sequence with the value `1` at both ends has an even number of
  steps;
* `even_card_of_signs`: an interval of a rim whose boundary labels are positive, and on which the
  signs alternate except along one edge with two positive ends, has an even number of labels;
* `lift_split`: the place of the spoke of `t` in the lifted path (6) of a choice;
* `acBlockedStatement`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Blk

open LoopMultigraph SixFlow FiveFlowOddness

/-! ### Alternating sequences -/

theorem even_sub_of_alt (g : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → g i = -g (i + 1)) (ha : g a = 1) (hb : g b = 1) :
    Even (b - a) := by
  have key : ∀ k, a + k ≤ b → (k % 2 = 0 → g (a + k) = 1) ∧ (k % 2 = 1 → g (a + k) = -1) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ ha, fun h1 ↦ by omega⟩
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h (a + k) (by omega) (by omega)
      rw [show a + (k + 1) = a + k + 1 by omega]
      constructor
      · intro h3
        have h4 := h1.2 (by omega)
        omega
      · intro h3
        have h4 := h1.1 (by omega)
        omega
  have h1 := (key (b - a) (by omega)).2
  rw [show a + (b - a) = b by omega] at h1
  rw [Nat.even_iff]
  by_contra h2
  have h3 := h1 (by omega)
  omega

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- The number of labels of an interval `K` of the rim `c` is even, if the function `g` has the
value `1` at the ends of `K`, and alternates on `K` except along one edge inside `K` whose two ends
have the value `1`. -/
theorem even_card_of_signs (c : Bool) {K : Finset (Fin n)} (hK : F.IsInterval c K)
    (g : Fin n → ℤ) {w : Fin n} (hw : w ∈ K) (hw' : F.succ c w ∈ K) (gw : g w = 1)
    (gw' : g (F.succ c w) = 1) (halt : ∀ u, u ≠ w → g u = -g (F.succ c u))
    (hfirst : ∀ u ∈ K, F.pred c u ∉ K → g u = 1) (hlast : ∀ u ∈ K, F.succ c u ∉ K → g u = 1) :
    Even K.card := by
  obtain ⟨a, m, h0, hm, rfl⟩ := (S2Run.isInterval_iff_arc F c).1 hK
  rw [S2Run.card_arc F c a hm.le]
  have hi := (S2Run.mem_arc F c hm.le).1 hw
  obtain ⟨i, hi'⟩ : ∃ i, i = F.dist c a w := ⟨_, rfl⟩
  have hiw : F.fwd c a i = w := by rw [hi', S2Dist.fwd_dist]
  rw [← hi'] at hi
  have hi1 : i + 1 < m := by
    by_contra h1
    have h2 : i + 1 = m := by omega
    rw [← hiw, S2Dist.succ_fwd, h2] at hw'
    exact S2Run.fwd_notMem_arc F c a hm hw'
  have ha : ∀ j, j < n → j ≠ i → g (F.fwd c a j) = -g (F.fwd c a (j + 1)) := by
    intro j hj hji
    have h1 := halt (F.fwd c a j) fun h1 ↦
      hji ((S2Dist.fwd_inj F c a hj (by omega)).1 (h1.trans hiw.symm))
    rwa [S2Dist.succ_fwd] at h1
  have e1 := even_sub_of_alt (fun j ↦ g (F.fwd c a j)) (Nat.zero_le i)
    (fun j _ h2 ↦ ha j (by omega) (by omega))
    (by
      rw [S2Dist.fwd_zero]
      exact hfirst a (S2Run.first_mem_arc F c a h0 hm.le) (S2Run.pred_notMem_arc F c a hm))
    (by rw [hiw, gw])
  have e2 := even_sub_of_alt (fun j ↦ g (F.fwd c a j)) (a := i + 1) (b := m - 1) (by omega)
    (fun j h1 h2 ↦ ha j (by omega) (by omega))
    (by rw [← S2Dist.succ_fwd, hiw, gw'])
    (by
      refine hlast _ (S2Run.last_mem_arc F c a h0 hm.le) ?_
      rw [S2Dist.succ_fwd, Nat.sub_add_cancel h0]
      exact S2Run.fwd_notMem_arc F c a hm)
  rw [Nat.even_iff] at e1 e2 ⊢
  omega

/-! ### The lifted path of a choice -/

omit [NeZero n] in
/-- The edge from `A_t` to `B_t` in the list (6) of the lifted path. -/
theorem lift_split {x t y : Fin n} (hy : y ≠ t) {p q : List (Frame.Vertex n)}
    (h : (Frame.liftedPath true [x, t, y]).reverse = p ++ (false, t) :: (true, t) :: q) :
    p = [(true, y), (false, y)] ∧ q = [(true, x), (false, x)] := by
  have h1 : [(true, y), (false, y), (false, t), (true, t), (true, x), (false, x)] =
      p ++ (false, t) :: (true, t) :: q := h
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, p⟩⟩⟩⟩⟩
  · simp at h1
  · simp [hy] at h1
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h1
    exact ⟨by rw [← h1.1, ← h1.2.1], h1.2.2.symm⟩
  · simp at h1
  · simp at h1
  · have h2 := congrArg List.length h1
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    omega

/-! ### The violating sets -/

/-- **v1 Lemma 4.3** (`ac:blocked`). -/
theorem acBlockedStatement (hFive : PreFivecutStatement) (hLong : PreLongPathStatement)
    (hPath : SgPathStatement) : AcBlockedStatement := by
  intro n _ F hF x t y hc hadm
  have h7 := hF.seven
  have hn : 3 ≤ n := by omega
  have hdeg := S2Num.degree_graph F
  obtain ⟨⟨-, -, hyt⟩, hl, -⟩ := S4Sig.acChoiceStatement n F hF.cyc hF.odd x t y hc
  obtain ⟨hsig, hexp⟩ := S4Sig.acSigningStatement n F hF.cyc hF.odd x t y hc
  have hM := hsig.2 hadm
  obtain ⟨-, -, hsy⟩ := hexp hadm
  obtain ⟨e1, e2, e3, e4⟩ := S4Sig.choiceSigning_ends F hn hF.odd hc
  have hs := S4Sig.isSigning_choiceSigning F x t y
  have hIneq : SgIneqStatement.{0, 0} := S3Ineq.sgIneqStatement S3Arith.sgArithStatement.{0, 0}
  refine ⟨?_, fun U hpos hviol ↦ ?_⟩
  · have h0 := (hIneq _ _ F.graph hdeg _ _ hM).2.1.2
    exact (S3Arith.sgComplementStatement.{0, 0} _ _ F.graph _ 9 5 (by norm_num) h0).2
      (S2Bas.preCounterStatement n F hF _ hs)
  obtain ⟨⟨hcut, -⟩, -, hedge, -, hcyc⟩ :=
    S3Viol.sgViolatingStatement.{0, 0} hIneq _ _ F.graph hdeg hF.cyc _ _ hM U hpos hviol
  -- the lifted path
  obtain ⟨d, a, p, q, hP, ha, hsplit, hda, hp, hdU, hdU', hq⟩ :=
    hPath n F hF.cyc h7 true [x, t, y] _ hl hM _ (.inr rfl)
      (fun v hv ↦ by
        have h1 : (true, y) = v := Option.some.inj hv
        rw [← h1]; exact hsy) U hpos hviol
  obtain rfl : t = a := by simpa [eq_comm] using ha
  obtain rfl : d = false := by
    cases d
    · rfl
    · rw [e3] at hda; norm_num at hda
  obtain ⟨rfl, rfl⟩ := lift_split hyt hP
  have m1 : (true, y) ∈ U := hp _ (by simp)
  have m2 : (false, y) ∈ U := hp _ (by simp)
  have m3 : (true, x) ∉ U := hq _ (by simp)
  have m4 : (false, x) ∉ U := hq _ (by simp)
  have m5 : (true, t) ∉ U := hdU'
  -- both shores
  have hcyc' : IsCyclicCut F.graph Uᶜ := (S2Gen.preSubmodStatement _ _ F.graph U U).2.2.2.2 hcyc
  have hcut' : cutCard F.graph Uᶜ = 5 :=
    (S2Gen.preSubmodStatement _ _ F.graph U U).2.2.1.trans hcut
  obtain ⟨-, -, hint, c, t', hlp, htI, hon, -, hsu, hpr, hI⟩ :=
    hFive n F hF.cyc h7 U hcyc hcut
  obtain rfl : t = t' := ((hsplit t').1 ((hlp.1 t').2 rfl)).symm
  obtain rfl : c = false := by
    cases c
    · rfl
    · exact absurd hlp.2 m5
  obtain ⟨-, -, -, c', t'', hlp', -, -, -, hsu', hpr', hI'⟩ :=
    hFive n F hF.cyc h7 Uᶜ hcyc' hcut'
  obtain ⟨hlc, -, -, hcard, -⟩ := hLong n U false t hlp
  obtain rfl : t = t'' := ((hlc.1 t'').1 ((hlp'.1 t'').2 rfl)).symm
  obtain rfl : c' = true := by
    cases c'
    · exact absurd hdU (Finset.mem_compl.1 hlp'.2)
    · rfl
  have hcard' := (hLong n Uᶜ true t hlp').2.2.2.1
  -- the parity of the number of labels of `U` on `A`
  have hsign : ∀ u, F.graph.endAt (.inl (false, u)) 0 = (false, u) ∧
      F.graph.endAt (.inl (false, u)) 1 = (false, F.succ false u) := fun u ↦ ⟨rfl, rfl⟩
  have hlast : ∀ u ∈ Frame.onRim false U, F.succ false u ∉ Frame.onRim false U →
      F.choiceSigning x t y (false, u) = 1 := by
    intro u h1 h2
    rw [S2Cut.mem_onRim] at h1 h2
    exact ((hedge (.inl (false, u)) (.inl ⟨h1, h2⟩)).2 0).1 h1
  have hfirst : ∀ u ∈ Frame.onRim false U, F.pred false u ∉ Frame.onRim false U →
      F.choiceSigning x t y (false, u) = 1 := by
    intro u h1 h2
    rw [S2Cut.mem_onRim] at h1 h2
    have h3 : F.graph.endAt (.inl (false, F.pred false u)) 1 = (false, u) := by
      rw [(hsign _).2, S2Dist.succ_pred]
    have h4 := ((hedge (.inl (false, F.pred false u)) (.inr ⟨h2, by rw [h3]; exact h1⟩)).2 1).1
    rw [h3] at h4
    exact h4 h1
  have halt : ∀ u, u ≠ (F.rimEdge false t y).2 → F.choiceSigning x t y (false, u) =
      -F.choiceSigning x t y (false, F.succ false u) := fun u hu ↦
    S4Sig.choiceSigning_alt F hn hc (false, u)
      (fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)) fun h ↦ hu (congrArg Prod.snd h)
  have heven : Even (Frame.onRim false U).card := by
    rcases S3Lab.rimEdge_ends F hc.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · refine even_card_of_signs F false (hint false).1
        (fun u ↦ F.choiceSigning x t y (false, u)) (w := (F.rimEdge false t y).2)
        ?_ ?_ ?_ ?_ halt hfirst hlast
      · rwa [S2Cut.mem_onRim, h1]
      · rwa [S2Cut.mem_onRim, h2]
      · simpa only [h1]
      · simpa only [h2]
  rw [hon, Finset.card_insert_of_notMem htI, Nat.even_iff] at heven
  have hsum : U.card + Uᶜ.card = 2 * n := by
    rw [Finset.card_add_card_compl]; simp
  have hodd := Nat.odd_iff.1 hF.odd
  have k1 : U.card % 4 = 3 := by omega
  have k2 : Uᶜ.card % 4 = 3 := by omega
  rw [S2Cut.mem_fullLabels] at hsu hpr hsu' hpr'
  exact ⟨⟨hcyc, hcut, hsplit⟩, ⟨hdU, m2, m1, m5, m3, m4⟩, ⟨hsu, hpr, hsu', hpr'⟩,
    ⟨k1, k2⟩, ⟨fun h ↦ by have := h.1; omega, fun h ↦ by have := h.1; omega⟩,
    by omega, by omega⟩

end S4Blk
end NineHalves
end GraphPuzzles
