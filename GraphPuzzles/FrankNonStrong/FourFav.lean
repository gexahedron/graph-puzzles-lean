module

public import GraphPuzzles.FrankNonStrong.FourPair

@[expose] public section

/-!
# Cyclic 4-edge cuts: a favourable sign, Lemma 6.6

* `good_contact`: the main part of the proof, from (`fc:eq:goodcontact`) on, in the new colours;
* `favourable_zero`: the change of the colours for a sign at `B_0`;
* `conf_swap`, `conf_rev`: the two changes that transform configurations into configurations;
* `favourable`: Lemma 6.6.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V} {j : Fin 4 → E}
  {X Y Z : Fin 3} {cA cB : E → Fin 3} {FA UA FB UB : E → ℤ}

theorem good_contact (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (Γ : Glue G B j X Y Z cA cB FA UA FB UB)
    (a0 : valueAt G FA (j 0) (innerEnd G Bᶜ (j 0)) = -1)
    (a1 : valueAt G FA (j 1) (innerEnd G Bᶜ (j 1)) = 1)
    (a2 : valueAt G FA (j 2) (innerEnd G Bᶜ (j 2)) = 1)
    (a3 : valueAt G FA (j 3) (innerEnd G Bᶜ (j 3)) = -1)
    (F0 : valueAt G FB (j 0) (innerEnd G B (j 0)) = 0)
    (F1 : valueAt G FB (j 1) (innerEnd G B (j 1)) = 1)
    (F2 : valueAt G FB (j 2) (innerEnd G B (j 2)) = 0)
    (F3 : valueAt G FB (j 3) (innerEnd G B (j 3)) = -1)
    (U0 : valueAt G UB (j 0) (innerEnd G B (j 0)) = 1)
    (U1 : valueAt G UB (j 1) (innerEnd G B (j 1)) = -1)
    (U2 : valueAt G UB (j 2) (innerEnd G B (j 2)) = -1)
    (U3 : valueAt G UB (j 3) (innerEnd G B (j 3)) = 1)
    {eX : E} (x0 : AtVertex G eX (innerEnd G B (j 0))) (x1 : cB eX = X)
    (x2 : valueAt G FB eX (innerEnd G B (j 0)) = 1)
    {eY : E} (y0 : AtVertex G eY (innerEnd G Bᶜ (j 2))) (y1 : cA eY = Y)
    (y2 : valueAt G UA eY (innerEnd G Bᶜ (j 2)) = -1) : HasPair G := by
  have hB := Γ.setting
  have hG := hB.snark
  have hl := hG.simple.loopless
  have hj := hB.numbering
  set f := joinF G B FA UA FB UB with hf
  set g := joinG G B FA UA FB UB with hg
  have hnf : ∀ e, f e ≠ 0 := fun e ↦ (Γ.nonzero e).1
  have hng : ∀ e, g e ≠ 0 := fun e ↦ (Γ.nonzero e).2
  -- the table
  have f0 := (Γ.value 0).1
  have f1 := (Γ.value 1).1
  have f2 := (Γ.value 2).1
  have f3 := (Γ.value 3).1
  have g0 := (Γ.value 0).2
  have g1 := (Γ.value 1).2
  have g2 := (Γ.value 2).2
  have g3 := (Γ.value 3).2
  rw [a0] at f0 g0
  rw [a1] at f1 g1
  rw [a2] at f2 g2
  rw [a3] at f3 g3
  have kf0 := val_f (G := G) FB UB (j 0) (innerEnd G B (j 0))
  have kf1 := val_f (G := G) FB UB (j 1) (innerEnd G B (j 1))
  have kf2 := val_f (G := G) FB UB (j 2) (innerEnd G B (j 2))
  have kf3 := val_f (G := G) FB UB (j 3) (innerEnd G B (j 3))
  have kg0 := val_gB (G := G) FB UB (j 0) (innerEnd G B (j 0))
  have kg1 := val_gB (G := G) FB UB (j 1) (innerEnd G B (j 1))
  have kg2 := val_gB (G := G) FB UB (j 2) (innerEnd G B (j 2))
  have kg3 := val_gB (G := G) FB UB (j 3) (innerEnd G B (j 3))
  rw [F0, U0] at kf0 kg0
  rw [F1, U1] at kf1 kg1
  rw [F2, U2] at kf2 kg2
  rw [F3, U3] at kf3 kg3
  have df0 := (Γ.divPort 0).1
  have df1 := (Γ.divPort 1).1
  have df2 := (Γ.divPort 2).1
  have df3 := (Γ.divPort 3).1
  have dg0 := (Γ.divPort 0).2
  have dg1 := (Γ.divPort 1).2
  have dg2 := (Γ.divPort 2).2
  have dg3 := (Γ.divPort 3).2
  rw [← hf] at f0 f1 f2 f3 df0 df1 df2 df3
  rw [← hg] at g0 g1 g2 g3 dg0 dg1 dg2 dg3
  rw [f0, kf0] at df0
  rw [f1, kf1] at df1
  rw [f2, kf2] at df2
  rw [f3, kf3] at df3
  rw [g0, kg0] at dg0
  rw [g1, kg1] at dg1
  rw [g2, kg2] at dg2
  rw [g3, kg3] at dg3
  norm_num at f0 f1 f2 f3 g0 g1 g2 g3 kf0 kf1 kf2 kf3 df0 df1 df2 df3 dg0 dg1 dg2 dg3
  replace kg0 := kg0.trans (show (-2 * 0 + 1 : ℤ) = 1 from rfl)
  replace kg1 := kg1.trans (show (-2 * 1 + -1 : ℤ) = -3 from rfl)
  replace kg2 := kg2.trans (show (-2 * 0 + -1 : ℤ) = -1 from rfl)
  replace kg3 := kg3.trans (show (-2 * -1 + 1 : ℤ) = 3 from rfl)
  have sf : ∀ S, ∑ v ∈ S, divergence G f v =
      (if innerEnd G B (j 0) ∈ S then -1 else 0) + if innerEnd G B (j 2) ∈ S then 1 else 0 := by
    intro S
    rw [Γ.div_sum (fun x hx ↦ (Γ.divZero x hx).1) S, Fin.sum_univ_four, df0, df1, df2, df3]
    split_ifs <;> rfl
  have sg : ∀ S, ∑ v ∈ S, divergence G g v =
      (if innerEnd G B (j 0) ∈ S then 1 else 0) + (if innerEnd G B (j 1) ∈ S then 1 else 0) +
        (if innerEnd G B (j 2) ∈ S then -1 else 0) + if innerEnd G B (j 3) ∈ S then -1 else 0 := by
    intro S
    rw [Γ.div_sum (fun x hx ↦ (Γ.divZero x hx).2) S, Fin.sum_univ_four, dg0, dg1, dg2, dg3]
  have strongf : IsStrong G (orientationOf f) := (hstrong V E G f).2.2 hG hnf fun S ↦ by
    rw [sf]; split_ifs <;> norm_num
  have strongg : IsStrong G (orientationOf g) := (hstrong V E G g).2.2 hG hng fun S ↦ by
    rw [sg]; split_ifs <;> norm_num
  -- the bound for a sole exit
  have hwt := fun h e S (hw : ∀ e, h e ≠ 0) he ↦ (hweight V E G h hw e S he).2.2
  have absj : ∀ (h : E → ℤ) i, |valueAt G h (j i) (innerEnd G B (j i))| = |h (j i)| := fun h i ↦
    abs_valueAt (innerEnd_at _)
  -- the edges allotted to `f`
  have delf : ∀ e, |f e| = 1 → e ≠ j 2 → IsDeletable G (orientationOf f) e := by
    intro e he hne
    by_contra hn
    have hp : PassesLocal G (orientationOf f) e := by
      refine passes_of hl (hnf e) fun x hx ↦ ?_
      by_cases hxi : ∃ i, x = innerEnd G B (j i)
      · obtain ⟨i, rfl⟩ := hxi
        by_cases hpe : e ∈ ports G B
        · obtain ⟨i', rfl⟩ := num_exists hj hpe
          have hii : i = i' := by
            rcases Γ.at_j hx with h' | h'
            · exact Γ.inj h'
            · exact absurd rfl (h'.2 i)
          subst hii
          have hk : ∀ i, |valueAt G (fun e ↦ FB e + 2 * UB e) (j i) (innerEnd G B (j i))| = 1 →
              |(fun e ↦ FB e + 2 * UB e) (j i)| = 1 := fun i h' ↦ (absj _ i).symm.trans h'
          fin_cases i
          · -- `e_0` at `B_0`
            refine ⟨eX, fun h' ↦ ?_, ?_⟩
            · have h'' : valueAt G FB eX (innerEnd G B (j 0)) = 0 := h' ▸ F0
              omega
            · have hin : Inside G B eX := by
                refine Γ.inside_at x0 fun h' ↦ ?_
                obtain ⟨i, rfl⟩ := num_exists hj h'
                have : i = 0 := by
                  rcases Γ.at_j x0 with h'' | h''
                  · exact (Γ.inj h'').symm
                  · exact absurd rfl (h''.2 0)
                subst this
                omega
              have hU : valueAt G UB eX (innerEnd G B (j 0)) = 0 :=
                valueAt_zero (directs_zero Γ.dUB (by rw [x1]; exact Γ.XY) (by rw [x1]; exact Γ.XZ))
              have h2 := val_f (G := G) FB UB eX (innerEnd G B (j 0))
              rw [← valueAt_congr (Γ.f_inside hin), x2, hU] at h2
              change valueAt G f eX (innerEnd G B (j 0)) = _ at h2
              change 0 < valueAt G f (j 0) (innerEnd G B (j 0)) *
                valueAt G f eX (innerEnd G B (j 0))
              rw [f0, h2]
              norm_num
          · exact Γ.pass_inner (fun e ↦ Γ.f_inside) hnf (Γ.div_fB 1) (by
              change 0 < valueAt G f (j 1) (innerEnd G B (j 1)) * _
              rw [f1, kf1]; norm_num) hx (hk 1 (by rw [kf1]; rfl))
          · exact absurd rfl hne
          · exact Γ.pass_inner (fun e ↦ Γ.f_inside) hnf (Γ.div_fB 3) (by
              change 0 < valueAt G f (j 3) (innerEnd G B (j 3)) * _
              rw [f3, kf3]; norm_num) hx (hk 3 (by rw [kf3]; rfl))
        · refine Γ.pass_inner (fun e ↦ Γ.f_inside) hnf (Γ.div_fB i) ?_ hx
            ((congrArg abs (Γ.f_inside (Γ.inside_at hx hpe))).symm.trans he)
          fin_cases i
          · change 0 < valueAt G f (j 0) (innerEnd G B (j 0)) * valueAt G _ (j 0) (innerEnd G B (j 0))
            rw [f0, kf0]; norm_num
          · change 0 < valueAt G f (j 1) (innerEnd G B (j 1)) * valueAt G _ (j 1) (innerEnd G B (j 1))
            rw [f1, kf1]; norm_num
          · change 0 < valueAt G f (j 2) (innerEnd G B (j 2)) * valueAt G _ (j 2) (innerEnd G B (j 2))
            rw [f2, kf2]; norm_num
          · change 0 < valueAt G f (j 3) (innerEnd G B (j 3)) * valueAt G _ (j 3) (innerEnd G B (j 3))
            rw [f3, kf3]; norm_num
      · push Not at hxi
        exact Γ.pass_zero hnf (Γ.divZero x hxi).1 hx he
    obtain ⟨S, hS, -, h4⟩ := not_deletable hG strongf hp hn
    have h5 := hwt f e S hnf hS
    rw [he, sf] at h5
    split_ifs at h5 <;> omega
  -- the local test for `g`
  have passg : ∀ e, (|g e| = 1 ∧ e ∉ ports G B) → PassesLocal G (orientationOf g) e := by
    rintro e ⟨he, hpe⟩
    refine passes_of hl (hng e) fun x hx ↦ ?_
    by_cases hxi : ∃ i, x = innerEnd G B (j i)
    · obtain ⟨i, rfl⟩ := hxi
      refine Γ.pass_inner (fun e ↦ Γ.g_inside) hng (Γ.div_gB i) ?_ hx
        ((congrArg abs (Γ.g_inside (Γ.inside_at hx hpe))).symm.trans he)
      fin_cases i
      · change 0 < valueAt G g (j 0) (innerEnd G B (j 0)) * valueAt G _ (j 0) (innerEnd G B (j 0))
        rw [g0, kg0]; norm_num
      · change 0 < valueAt G g (j 1) (innerEnd G B (j 1)) * valueAt G _ (j 1) (innerEnd G B (j 1))
        rw [g1, kg1]; norm_num
      · change 0 < valueAt G g (j 2) (innerEnd G B (j 2)) * valueAt G _ (j 2) (innerEnd G B (j 2))
        rw [g2, kg2]; norm_num
      · change 0 < valueAt G g (j 3) (innerEnd G B (j 3)) * valueAt G _ (j 3) (innerEnd G B (j 3))
        rw [g3, kg3]; norm_num
    · push Not at hxi
      exact Γ.pass_zero hng (Γ.divZero x hxi).2 hx he
  have delg : ∀ e, |g e| = 1 → e ∉ ports G B → IsDeletable G (orientationOf g) e := by
    intro e he hpe
    by_contra hn
    obtain ⟨S, hS, -, h4⟩ := not_deletable hG strongg (passg e ⟨he, hpe⟩) hn
    have h5 := hwt g e S hng hS
    rw [he, sg] at h5
    have h6 : innerEnd G B (j 0) ∉ S ∧ innerEnd G B (j 1) ∉ S ∧ innerEnd G B (j 2) ∈ S ∧
        innerEnd G B (j 3) ∈ S ∧ cutCard G S ≤ 4 := by
      split_ifs at h5 <;> first | omega | exact ⟨‹_›, ‹_›, ‹_›, ‹_›, by omega⟩
    have h7 := hsep V E G B j hB Sᶜ (Finset.mem_compl.2 h6.1) (Finset.mem_compl.2 h6.2.1)
      (fun h ↦ Finset.mem_compl.1 h h6.2.2.1) fun h ↦ Finset.mem_compl.1 h h6.2.2.2.1
    rw [cutCard_compl] at h7
    omega
  -- the joining edge `e_2`
  have hg2A : valueAt G g (j 2) (innerEnd G Bᶜ (j 2)) = 2 := by
    rw [valueAt_compl (Γ.port 2), g2]; rfl
  have hY : valueAt G g eY (innerEnd G Bᶜ (j 2)) = 1 := by
    have hout := join_outside (innerEnd_compl_notMem (Γ.port 2)) y0
    have h1 : g eY = (fun e ↦ 2 * FA e - UA e) eY := by simp [hg, joinG, hout]
    rw [valueAt_congr (U' := fun e ↦ 2 * FA e - UA e) h1, val_gA, y2, valueAt_zero (directs_zero Γ.dFA
      (by rw [y1]; exact Γ.XY.symm) (by rw [y1]; exact Γ.YZ))]
    rfl
  have hg2 : |g (j 2)| = 2 := by rw [← absj, g2]; rfl
  have del2 : IsDeletable G (orientationOf g) (j 2) := by
    by_contra hn
    have hp : PassesLocal G (orientationOf g) (j 2) := by
      refine passes_of hl (hng _) fun x hx ↦ ?_
      rcases Γ.at_j hx with rfl | ⟨rfl, -⟩
      · refine Γ.pass_inner (fun e ↦ Γ.g_inside) hng (Γ.div_gB 2) ?_ hx ?_
        · change 0 < valueAt G g (j 2) (innerEnd G B (j 2)) * _
          rw [g2, kg2]; norm_num
        · exact (absj (fun e ↦ -2 * FB e + UB e) 2).symm.trans (by rw [kg2]; rfl)
      · refine ⟨eY, fun h' ↦ ?_, ?_⟩
        · rw [h'] at hY
          omega
        · rw [hg2A, hY]; norm_num
    obtain ⟨S, hS, -, h4⟩ := not_deletable hG strongg hp hn
    have h5 := hwt g _ S hng hS
    have ht : innerEnd G Bᶜ (j 2) ∈ S := by
      rw [← tail_of_pos (h := g) (e := j 2) (v := innerEnd G Bᶜ (j 2)) (by rw [hg2A]; norm_num)]
      exact hS.1.1
    have hh : innerEnd G B (j 2) ∉ S := by
      rw [← head_of_neg (h := g) (e := j 2) (v := innerEnd G B (j 2)) (by rw [g2]; norm_num)]
      exact hS.1.2
    rw [hg2, sg] at h5
    have h6 : innerEnd G B (j 0) ∉ S ∧ innerEnd G B (j 1) ∉ S ∧ innerEnd G B (j 3) ∈ S ∧
        cutCard G S ≤ 4 := by
      simp only [hh, ↓reduceIte] at h5
      split_ifs at h5 <;> first | omega | exact ⟨‹_›, ‹_›, ‹_›, by omega⟩
    -- the other joining edges are not in the cut
    have hno : ∀ i, i ≠ 2 → |g (j i)| = 2 → (innerEnd G B (j i) ∈ S ↔ innerEnd G Bᶜ (j i) ∈ S) := by
      intro i hi hgi
      by_contra hcr
      have h7 := sole_exit_le hng hS ((crosses_port (Γ.port i) S).2 hcr) fun h' ↦ hi (hj.1 h')
      rw [hgi, hg2, sg] at h7
      simp only [hh, h6.1, h6.2.1, h6.2.2.1, ↓reduceIte] at h7
      omega
    have n0 := hno 0 (by decide) (by rw [← absj, g0]; rfl)
    have n3 := hno 3 (by decide) (by rw [← absj, g3]; rfl)
    have hj' := num_compl hj
    have s1 := two_le_split hcuts hbasic hG (shore_compl hB.shore) (innerEnd_mem (num_port hj' 2))
      ht (innerEnd_mem (num_port hj' 0)) fun h' ↦ h6.1 (n0.2 h')
    have s2 := two_le_split hcuts hbasic hG hB.shore (innerEnd_mem (Γ.port 3)) h6.2.2.1
      (innerEnd_mem (Γ.port 2)) hh
    have s3 := cut_split hj S
    have s4 : 1 ≤ ∑ i, if (innerEnd G B (j i) ∈ S ↔ innerEnd G Bᶜ (j i) ∈ S) then 0 else 1 := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 2))
      simp [hh, ht]
    omega
  refine ⟨orientationOf f, orientationOf g, strongf, strongg, fun e ↦ ?_⟩
  by_cases hpe : e ∈ ports G B
  · obtain ⟨i, rfl⟩ := num_exists hj hpe
    fin_cases i
    · exact .inl (delf _ (by change |f (j 0)| = 1; rw [← absj, f0]; rfl)
        fun h ↦ absurd (hj.1 h) (by decide))
    · exact .inl (delf _ (by change |f (j 1)| = 1; rw [← absj, f1]; rfl)
        fun h ↦ absurd (hj.1 h) (by decide))
    · exact .inr del2
    · exact .inl (delf _ (by change |f (j 3)| = 1; rw [← absj, f3]; rfl)
        fun h ↦ absurd (hj.1 h) (by decide))
  · rcases Γ.weight_one e with h | h
    · exact .inl (delf e h fun h' ↦ hpe (h' ▸ Γ.port 2))
    · exact .inr (delg e h hpe)

end Four
end FrankNonStrong
end GraphPuzzles
