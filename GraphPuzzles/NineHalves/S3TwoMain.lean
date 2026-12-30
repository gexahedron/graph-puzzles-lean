module

public import GraphPuzzles.NineHalves.S3ArithMain
public import GraphPuzzles.NineHalves.S3RootBasic
public import GraphPuzzles.NineHalves.S2CutBasic
public import GraphPuzzles.NineHalves.S2RunBasic
public import GraphPuzzles.NineHalves.S2NumMain

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: v1 Lemma 3.8, the two-root test

* `abs_sum_le_spokeCut`: `|s(U)|` is at most the number of spokes in the cut of `U`.
* `abs_sum_sub_le_rimCut`: on one rim the sum of the signs differs from the contribution of the root
  by at most the number of edges of this rim in the cut.
* `not_three`: three consecutive labels of a rim do not have equal signs.
* `sgTworootStatement`: the two-root test.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Two

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### The two bounds -/

/-- A full label contributes `0` and a split label `1` or `-1` to `s(U)`. -/
theorem abs_sum_le_spokeCut {σ : Fin n → ℤ} (hσ : IsSigning σ) (U : Finset (Frame.Vertex n)) :
    |∑ v ∈ U, Frame.rootSigning σ v| ≤ (F.spokeCut U : ℤ) := by
  have h1 : ∑ v ∈ U, Frame.rootSigning σ v =
      ∑ u, ((if (false, u) ∈ U then σ u else 0) - if (true, u) ∈ U then σ u else 0) := by
    rw [S3Root.sum_rootSigning, Finset.sum_sub_distrib]
    simp only [Frame.onRim, Finset.sum_filter]
  rw [h1, S2Cut.spokeCut_eq_card_split, Finset.card_filter, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  have h2 : |σ u| = 1 := by rcases hσ u with h | h <;> simp [h]
  by_cases h3 : (false, u) ∈ U <;> by_cases h4 : (true, u) ∈ U <;>
    simp [Frame.IsSplit, h3, h4, h2]

/-- A sum over the labels, arranged along the edges of the matching with the root `r`. -/
theorem sum_eq_root_add {c : Bool} (hn : Odd n) (r : Fin n) (g : Fin n → ℤ) :
    ∑ u, g u = g r + ∑ u, if (c, u) ∈ F.rootMatching c r then g u + g (F.succ c u) else 0 := by
  have h1 : ∑ u, (if (c, u) ∈ F.rootMatching c r then g (F.succ c u) else 0) =
      ∑ u, if (c, F.pred c u) ∈ F.rootMatching c r then g u else 0 := by
    refine Fintype.sum_bijective (F.succ c)
      (Finite.injective_iff_bijective.1 (S2Dist.succ_injective F c)) _ _ fun u ↦ ?_
    rw [S2Dist.pred_succ]
  have h2 : ∀ u, (if (c, u) ∈ F.rootMatching c r then g u + g (F.succ c u) else 0) =
      (if (c, u) ∈ F.rootMatching c r then g u else 0) +
        if (c, u) ∈ F.rootMatching c r then g (F.succ c u) else 0 := by
    intro u
    split_ifs <;> simp
  have h3 : g r = ∑ u, if u = r then g u else 0 := by simp
  simp only [h2]
  rw [Finset.sum_add_distrib, h1, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u = r
  · subst hu
    simp [S3Root.root_notMem, S3Root.pred_root_notMem F hn]
  · by_cases h4 : (c, u) ∈ F.rootMatching c r <;> simp [S3Root.pred_mem_iff F hu, h4, hu]

/-- On the rim `c` the sum of the signs of the labels in `U` is the contribution of the root up to
the number of edges of the rim in the cut of `U`. -/
theorem abs_sum_sub_le_rimCut {c : Bool} (hn : Odd n) {r : Fin n} {σ : Fin n → ℤ}
    (hσ : IsSigning σ) (hr : σ r = 1)
    (halt : ∀ u, (c, u) ∈ F.rootMatching c r → σ u = -σ (F.succ c u))
    (U : Finset (Frame.Vertex n)) :
    |∑ u ∈ Frame.onRim c U, σ u - if (c, r) ∈ U then 1 else 0| ≤ (F.rimCut c U : ℤ) := by
  have h1 := sum_eq_root_add F (c := c) hn r fun u ↦ if (c, u) ∈ U then σ u else 0
  have h2 : ∑ u ∈ Frame.onRim c U, σ u = ∑ u, if (c, u) ∈ U then σ u else 0 := by
    rw [Frame.onRim, Finset.sum_filter]
  rw [h2, h1, hr, add_sub_cancel_left, Frame.rimCut, Finset.card_filter, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  have h3 : |σ (F.succ c u)| = 1 := by rcases hσ (F.succ c u) with h | h <;> simp [h]
  by_cases hm : (c, u) ∈ F.rootMatching c r
  · by_cases h4 : (c, u) ∈ U <;> by_cases h5 : (c, F.succ c u) ∈ U <;>
      simp [S2Cut.crosses_inl, hm, h4, h5, halt u hm, h3]
  · simp only [hm, ↓reduceIte, abs_zero]
    positivity

/-! ### Three consecutive labels -/

/-- Three consecutive labels of a rim do not have equal signs, if a neighbour of the root has the
sign `-1`. -/
theorem not_three {c : Bool} {r : Fin n} {σ : Fin n → ℤ}
    (hσ : IsSigning σ) (hr : σ r = 1)
    (halt : ∀ u, (c, u) ∈ F.rootMatching c r → σ u = -σ (F.succ c u))
    (hnb : ∃ r', F.Adj c r r' ∧ σ r' = -1) {K : Finset (Fin n)} (hK : K.card = 3)
    (hrun : F.runs c K = 1) : |∑ u ∈ K, σ u| ≠ 3 := by
  intro h
  obtain ⟨u, m, -, hmn, hKe⟩ := (S2Run.isInterval_iff_runs F c).2 hrun
  change K = (Finset.range m).image (F.fwd c u) at hKe
  have hinj : Set.InjOn (F.fwd c u) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact (S2Dist.fwd_inj F c u (hi.trans hmn) (hj.trans hmn)).1 hij
  obtain rfl : m = 3 := by
    rw [← hK, hKe, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hKe, Finset.sum_image hinj] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have e1 : F.succ c (F.fwd c u 0) = F.fwd c u 1 := S2Dist.succ_fwd F c u 0
  have e2 : F.succ c (F.fwd c u 1) = F.fwd c u 2 := S2Dist.succ_fwd F c u 1
  have e3 : F.pred c (F.fwd c u 1) = F.fwd c u 0 := S2Dist.pred_fwd F c u 0
  have s0 := hσ (F.fwd c u 0)
  have s1 := hσ (F.fwd c u 1)
  have s2 := hσ (F.fwd c u 2)
  have heq : σ (F.fwd c u 0) = σ (F.fwd c u 1) ∧ σ (F.fwd c u 2) = σ (F.fwd c u 1) := by
    rcases s0 with s0 | s0 <;> rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;>
      simp [s0, s1, s2] at h ⊢
  by_cases hw : F.fwd c u 1 = r
  · obtain ⟨r', h1 | h1, h2⟩ := hnb
    · rw [← hw, e2] at h1
      rw [← h1, heq.2, hw] at h2
      omega
    · rw [S2Dist.succ_eq_iff, ← hw, e3] at h1
      rw [h1, heq.1, hw] at h2
      omega
  · by_cases h1 : (c, F.fwd c u 1) ∈ F.rootMatching c r
    · have := halt _ h1
      rw [e2] at this
      omega
    · have := halt _ ((S3Root.pred_mem_iff F hw).2 h1)
      rw [S2Dist.succ_pred, e3] at this
      omega

/-! ### Vertex sets on one rim -/

omit [NeZero n] in
/-- For a set without vertices on the rim `!c` the sum of the signing is, up to the sign, the sum
over the labels on the rim `c`. -/
theorem abs_sum_of_onRim_eq_empty {c : Bool} (σ : Fin n → ℤ) {U : Finset (Frame.Vertex n)}
    (h : Frame.onRim (!c) U = ∅) :
    |∑ v ∈ U, Frame.rootSigning σ v| = |∑ u ∈ Frame.onRim c U, σ u| := by
  rw [S3Root.sum_rootSigning]
  cases c
  · rw [Bool.not_false] at h
    rw [h, Finset.sum_empty, sub_zero]
  · rw [Bool.not_true] at h
    rw [h, Finset.sum_empty, zero_sub, abs_neg]

/-- For a set without vertices on the rim `!c` the spokes in the cut are those of its labels. -/
theorem spokeCut_of_onRim_eq_empty {c : Bool} {U : Finset (Frame.Vertex n)}
    (h : Frame.onRim (!c) U = ∅) : F.spokeCut U = (Frame.onRim c U).card := by
  have h1 : ∀ u, ((!c), u) ∉ U := fun u hu ↦ by
    have h2 := (S2Cut.mem_onRim (c := !c)).2 hu
    rw [h] at h2
    exact Finset.notMem_empty _ h2
  rw [S2Cut.spokeCut_eq_card_split]
  congr 1
  ext u
  rw [Finset.mem_filter, S2Cut.mem_onRim]
  have h2 := h1 u
  cases c
  · rw [Bool.not_false] at h2
    simp [Frame.IsSplit, h2]
  · rw [Bool.not_true] at h2
    simp [Frame.IsSplit, h2]

theorem rimCut_compl (c : Bool) (U : Finset (Frame.Vertex n)) :
    F.rimCut c Uᶜ = F.rimCut c U := by
  rw [S2Cut.rimCut_eq_runs, S2Cut.rimCut_eq_runs, S2Cut.onRim_compl, S2Run.runs_compl]

theorem spokeCut_compl (U : Finset (Frame.Vertex n)) : F.spokeCut Uᶜ = F.spokeCut U := by
  rw [S2Cut.spokeCut_eq_card_split, S2Cut.spokeCut_eq_card_split]
  congr 1
  ext u
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Frame.IsSplit, Finset.mem_compl]
  tauto

/-- A cut with three spokes, two edges of the rim `c` and no edge of the other rim separates three
consecutive vertices of the rim `c` from the rest, and their signs are not equal. -/
theorem abs_sum_ne_three {c : Bool} {r : Fin n} {σ : Fin n → ℤ}
    (hσ : IsSigning σ) (hr : σ r = 1)
    (halt : ∀ u, (c, u) ∈ F.rootMatching c r → σ u = -σ (F.succ c u))
    (hnb : ∃ r', F.Adj c r r' ∧ σ r' = -1) {U : Finset (Frame.Vertex n)}
    (hs : F.spokeCut U = 3) (h2 : F.rimCut c U = 2) (h0 : F.rimCut (!c) U = 0) :
    |∑ v ∈ U, Frame.rootSigning σ v| ≠ 3 := by
  have key : ∀ W : Finset (Frame.Vertex n), F.spokeCut W = 3 → F.rimCut c W = 2 →
      Frame.onRim (!c) W = ∅ → |∑ v ∈ W, Frame.rootSigning σ v| ≠ 3 := by
    intro W hs h2 h
    rw [abs_sum_of_onRim_eq_empty σ h]
    rw [spokeCut_of_onRim_eq_empty F h] at hs
    rw [S2Cut.rimCut_eq_runs] at h2
    exact not_three F hσ hr halt hnb hs (by omega)
  rcases (S2Cut.rimCut_eq_zero F _ _).1 h0 with h | h
  · exact key U hs h2 h
  · have h1 := key Uᶜ (by rw [spokeCut_compl, hs]) (by rw [rimCut_compl, h2])
      (by rw [S2Cut.onRim_compl, h, Finset.compl_univ])
    rwa [S3Arith.sum_compl_of_sum_eq_zero (S3Root.sum_univ_rootSigning σ), abs_neg] at h1

/-! ### The two-root test -/

/-- **v1 Lemma 3.8** (`sg:tworoot`), the two-root test. -/
theorem sgTworootStatement : SgTworootStatement := by
  intro n _ F hcyc hn _ x y σ hσ hx hy
  have hs := S3Root.isSigning_rootSigning hσ.sign
  refine ⟨hs, fun U ↦ ?_⟩
  obtain ⟨haltA, haltB⟩ := (S3Root.forall_rootEdges F).1 hσ.alt
  by_contra hviol
  have hm := abs_sum_le_spokeCut F hσ.sign U
  have hA := abs_sum_sub_le_rimCut F hn hσ.sign hσ.left haltA U
  have hB := abs_sum_sub_le_rimCut F hn hσ.sign hσ.right haltB U
  have hq : |∑ v ∈ U, Frame.rootSigning σ v| ≤
      (F.rimCut false U : ℤ) + (F.rimCut true U : ℤ) + 1 := by
    rw [S3Root.sum_rootSigning]
    rw [abs_le] at hA hB ⊢
    split_ifs at hA hB <;> constructor <;> omega
  have hcut := S2Cut.cutCard_eq F U
  obtain ⟨h5, h3⟩ := S3Arith.sgArithStatement _ _ F.graph (S2Num.preGraphStatement n F).1 hcyc
    (Frame.rootSigning σ) U hs (by omega) (not_le.1 hviol)
  have eA := S2Cut.even_rimCut F false U
  have eB := S2Cut.even_rimCut F true U
  rw [Nat.even_iff] at eA eB
  have hcase : (F.rimCut false U = 2 ∧ F.rimCut true U = 0) ∨
      (F.rimCut true U = 2 ∧ F.rimCut false U = 0) := by omega
  rcases hcase with ⟨h2, h0⟩ | ⟨h2, h0⟩
  · exact abs_sum_ne_three F (c := false) hσ.sign hσ.left haltA hx (by omega) h2 h0 h3
  · exact abs_sum_ne_three F (c := true) hσ.sign hσ.right haltB hy (by omega) h2 h0 h3

end S3Two
end NineHalves
end GraphPuzzles
