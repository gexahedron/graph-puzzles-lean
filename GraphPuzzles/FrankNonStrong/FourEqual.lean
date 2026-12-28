module

public import GraphPuzzles.FrankNonStrong.FourPair

@[expose] public section

/-!
# Cyclic 4-edge cuts: equal signs at all four terminals, the two orientations

`equal_signs`: if `x = y` at `B_0, …, B_3` in a configuration, then `f` and `g` form a Frank pair, or
there is a cyclic 4-edge cut with a shore `C` that contains exactly one of the vertices `B_0`, `B_2`
and none of the other `B_k`, all of whose edges have weight one in `f`.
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

theorem equal_signs (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (Γ : Glue G B j X Y Z cA cB FA UA FB UB)
    (hconf : IsConfiguration G B j X Y Z cB FB UB)
    (hag : ∀ i a b, AtVertex G a (innerEnd G B (j i)) → AtVertex G b (innerEnd G B (j i)) →
      cB a = X → cB b = Y →
      valueAt G FB a (innerEnd G B (j i)) = valueAt G UB b (innerEnd G B (j i)))
    (a0 : valueAt G FA (j 0) (innerEnd G Bᶜ (j 0)) = 1)
    (a1 : valueAt G FA (j 1) (innerEnd G Bᶜ (j 1)) = -1)
    (a2 : valueAt G FA (j 2) (innerEnd G Bᶜ (j 2)) = -1)
    (a3 : valueAt G FA (j 3) (innerEnd G Bᶜ (j 3)) = 1) :
    HasPair G ∨ ∃ (C : Finset V) (i : Fin 4), (i = 0 ∨ i = 2) ∧ IsShore G C 4 ∧
      (∀ k, innerEnd G B (j k) ∈ C ↔ k = i) ∧
      ∀ e ∈ ports G C, |joinF G B FA UA FB UB e| = 1 := by
  have hB := Γ.setting
  have hG := hB.snark
  have hl := hG.simple.loopless
  have hj := hB.numbering
  set f := joinF G B FA UA FB UB with hf
  set g := joinG G B FA UA FB UB with hg
  have hnf : ∀ e, f e ≠ 0 := fun e ↦ (Γ.nonzero e).1
  have hng : ∀ e, g e ≠ 0 := fun e ↦ (Γ.nonzero e).2
  have F0 := hconf.stop0
  have F2 := hconf.start2
  have U1 := hconf.stop1
  have U3 := hconf.start3
  have F1 : valueAt G FB (j 1) (innerEnd G B (j 1)) = 0 := valueAt_zero (directs_zero hconf.dirF
    (by rw [hconf.col1]; exact Γ.XY.symm) (by rw [hconf.col1]; exact Γ.YZ))
  have F3 : valueAt G FB (j 3) (innerEnd G B (j 3)) = 0 := valueAt_zero (directs_zero hconf.dirF
    (by rw [hconf.col3]; exact Γ.XY.symm) (by rw [hconf.col3]; exact Γ.YZ))
  have U0 : valueAt G UB (j 0) (innerEnd G B (j 0)) = 0 := valueAt_zero (directs_zero hconf.dirU
    (by rw [hconf.col0]; exact Γ.XY) (by rw [hconf.col0]; exact Γ.XZ))
  have U2 : valueAt G UB (j 2) (innerEnd G B (j 2)) = 0 := valueAt_zero (directs_zero hconf.dirU
    (by rw [hconf.col2]; exact Γ.XY) (by rw [hconf.col2]; exact Γ.XZ))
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
  replace kg0 := kg0.trans (show (-2 * 1 + 0 : ℤ) = -2 from rfl)
  replace kg1 := kg1.trans (show (-2 * 0 + 1 : ℤ) = 1 from rfl)
  replace kg2 := kg2.trans (show (-2 * -1 + 0 : ℤ) = 2 from rfl)
  replace kg3 := kg3.trans (show (-2 * 0 + -1 : ℤ) = -1 from rfl)
  have sf : ∀ S, ∑ v ∈ S, divergence G f v =
      (if innerEnd G B (j 0) ∈ S then -2 else 0) + (if innerEnd G B (j 1) ∈ S then -1 else 0) +
        (if innerEnd G B (j 2) ∈ S then 2 else 0) + if innerEnd G B (j 3) ∈ S then 1 else 0 := by
    intro S
    rw [Γ.div_sum (fun x hx ↦ (Γ.divZero x hx).1) S, Fin.sum_univ_four, df0, df1, df2, df3]
  have sg : ∀ S, ∑ v ∈ S, divergence G g v =
      (if innerEnd G B (j 1) ∈ S then 1 else 0) + if innerEnd G B (j 3) ∈ S then -1 else 0 := by
    intro S
    rw [Γ.div_sum (fun x hx ↦ (Γ.divZero x hx).2) S, Fin.sum_univ_four, dg0, dg1, dg2, dg3]
    split_ifs <;> rfl
  have hwt := fun h e S (hw : ∀ e, h e ≠ 0) he ↦ (hweight V E G h hw e S he).2.2
  have absj : ∀ (h : E → ℤ) i, |valueAt G h (j i) (innerEnd G B (j i))| = |h (j i)| := fun h i ↦
    abs_valueAt (innerEnd_at _)
  have hport : ∀ {i i'}, AtVertex G (j i') (innerEnd G B (j i)) → i = i' := fun {i i'} h ↦ by
    rcases Γ.at_j h with h' | h'
    · exact Γ.inj h'
    · exact absurd rfl (h'.2 i)
  have strongg : IsStrong G (orientationOf g) := (hstrong V E G g).2.2 hG hng fun S ↦ by
    rw [sg]; split_ifs <;> norm_num
  have strongf : IsStrong G (orientationOf f) := by
    refine (FOrient.strongExitStatement V E G (orientationOf f)).1.2 fun S hS hS' ↦ ?_
    by_contra hno
    have h1 := no_exit_le hnf hno
    have h2 := (hcuts V E G hG).1 S hS hS'
    rw [sf] at h1
    have h3 : innerEnd G B (j 0) ∈ S ∧ innerEnd G B (j 1) ∈ S ∧ innerEnd G B (j 2) ∉ S ∧
        innerEnd G B (j 3) ∉ S ∧ cutCard G S = 3 := by
      split_ifs at h1 <;> first | omega | exact ⟨‹_›, ‹_›, ‹_›, ‹_›, by omega⟩
    rcases h2.2 h3.2.2.2.2 with h4 | h4
    · exact absurd (Γ.inj (Finset.card_le_one.1 h4.le _ h3.1 _ h3.2.1)) (by decide)
    · exact absurd (Γ.inj (Finset.card_le_one.1 h4.le _ (Finset.mem_compl.2 h3.2.2.1) _
        (Finset.mem_compl.2 h3.2.2.2.1))) (by decide)
  have delg : ∀ e, |g e| = 1 → e ∉ ports G B → IsDeletable G (orientationOf g) e := by
    intro e he hpe
    by_contra hn
    have hp : PassesLocal G (orientationOf g) e := by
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
    obtain ⟨S, hS, -, h4⟩ := not_deletable hG strongg hp hn
    have h5 := hwt g e S hng hS
    rw [he, sg] at h5
    split_ifs at h5 <;> omega
  -- the edges at `B_i`
  have hstar : ∀ i, ∃ s : Fin 3 → E,
      (∀ a, AtVertex G (s a) (innerEnd G B (j i)) ∧ cB (s a) = a) ∧
      (∀ e, AtVertex G e (innerEnd G B (j i)) → e = s (cB e)) ∧
      valueAt G UB (s X) (innerEnd G B (j i)) = 0 ∧ valueAt G FB (s Y) (innerEnd G B (j i)) = 0 ∧
      valueAt G UB (s Y) (innerEnd G B (j i)) = valueAt G FB (s X) (innerEnd G B (j i)) ∧
      valueAt G FB (s Z) (innerEnd G B (j i)) = -valueAt G FB (s X) (innerEnd G B (j i)) ∧
      valueAt G UB (s Z) (innerEnd G B (j i)) = -valueAt G FB (s X) (innerEnd G B (j i)) := by
    intro i
    have hb : innerEnd G B (j i) ∈ B := innerEnd_mem (Γ.port i)
    obtain ⟨s, hs, hu, -⟩ := star hl hG.cubic Γ.colB hb
    have e1 := hag i _ _ (hs X).1 (hs Y).1 (hs X).2 (hs Y).2
    refine ⟨s, hs, hu, valueAt_zero (directs_zero Γ.dUB (by rw [(hs X).2]; exact Γ.XY)
      (by rw [(hs X).2]; exact Γ.XZ)), valueAt_zero (directs_zero Γ.dFB
      (by rw [(hs Y).2]; exact Γ.XY.symm) (by rw [(hs Y).2]; exact Γ.YZ)), e1.symm,
      directs_star hl hG.cubic Γ.colB Γ.XY Γ.XZ Γ.YZ Γ.dFB hb (hs X).1 (hs Z).1 (hs X).2 (hs Z).2, ?_⟩
    rw [e1]
    exact directs_star hl hG.cubic Γ.colB Γ.XY.symm Γ.YZ Γ.XZ Γ.dUB hb (hs Y).1 (hs Z).1 (hs Y).2
      (hs Z).2
  -- a third edge at `B_i` with a value of the sign of the joining edge
  have hinner : ∀ {i e}, AtVertex G e (innerEnd G B (j i)) → e ≠ j i → Inside G B e := fun hx hne ↦
    Γ.inside_at hx fun h' ↦ by
      obtain ⟨i', rfl⟩ := num_exists hj h'
      exact hne (hport hx ▸ rfl)
  have hvf : ∀ {i e}, AtVertex G e (innerEnd G B (j i)) → e ≠ j i →
      valueAt G f e (innerEnd G B (j i)) =
        valueAt G FB e (innerEnd G B (j i)) + 2 * valueAt G UB e (innerEnd G B (j i)) :=
    fun hx hne ↦ (valueAt_congr (Γ.f_inside (hinner hx hne)) _).trans (val_f FB UB _ _)
  have passj : ∀ i, PassAt G f (j i) (innerEnd G B (j i)) := by
    intro i
    obtain ⟨s, hs, hu, s1, s2, s3, s4, s5⟩ := hstar i
    have hji := hu (j i) (innerEnd_at _)
    have hneXY : s X ≠ s Y := fun h ↦ Γ.XY (by rw [← (hs X).2, h, (hs Y).2])
    have hneXZ : s Z ≠ s X := fun h ↦ Γ.XZ (by rw [← (hs X).2, ← h, (hs Z).2])
    fin_cases i
    · change j 0 = s (cB (j 0)) at hji
      rw [hconf.col0] at hji
      have hne : s Z ≠ j 0 := hji ▸ hneXZ
      refine ⟨s Z, hne, ?_⟩
      change 0 < valueAt G f (j 0) (innerEnd G B (j 0)) * valueAt G f (s Z) (innerEnd G B (j 0))
      rw [hvf (i := 0) (hs Z).1 hne]
      have e1 : valueAt G FB (s X) (innerEnd G B (j 0)) = 1 := hji ▸ F0
      change valueAt G FB (s Z) (innerEnd G B (j 0)) = -valueAt G FB (s X) (innerEnd G B (j 0)) at s4
      change valueAt G UB (s Z) (innerEnd G B (j 0)) = -valueAt G FB (s X) (innerEnd G B (j 0)) at s5
      rw [f0, s4, s5, e1]
      norm_num
    · change j 1 = s (cB (j 1)) at hji
      rw [hconf.col1] at hji
      have hne : s X ≠ j 1 := hji ▸ hneXY
      refine ⟨s X, hne, ?_⟩
      change 0 < valueAt G f (j 1) (innerEnd G B (j 1)) * valueAt G f (s X) (innerEnd G B (j 1))
      rw [hvf (i := 1) (hs X).1 hne]
      have e1 : valueAt G UB (s Y) (innerEnd G B (j 1)) = 1 := hji ▸ U1
      change valueAt G UB (s X) (innerEnd G B (j 1)) = 0 at s1
      change valueAt G UB (s Y) (innerEnd G B (j 1)) = valueAt G FB (s X) (innerEnd G B (j 1)) at s3
      rw [f1, s1, ← s3, e1]
      norm_num
    · change j 2 = s (cB (j 2)) at hji
      rw [hconf.col2] at hji
      have hne : s Z ≠ j 2 := hji ▸ hneXZ
      refine ⟨s Z, hne, ?_⟩
      change 0 < valueAt G f (j 2) (innerEnd G B (j 2)) * valueAt G f (s Z) (innerEnd G B (j 2))
      rw [hvf (i := 2) (hs Z).1 hne]
      have e1 : valueAt G FB (s X) (innerEnd G B (j 2)) = -1 := hji ▸ F2
      change valueAt G FB (s Z) (innerEnd G B (j 2)) = -valueAt G FB (s X) (innerEnd G B (j 2)) at s4
      change valueAt G UB (s Z) (innerEnd G B (j 2)) = -valueAt G FB (s X) (innerEnd G B (j 2)) at s5
      rw [f2, s4, s5, e1]
      norm_num
    · change j 3 = s (cB (j 3)) at hji
      rw [hconf.col3] at hji
      have hne : s X ≠ j 3 := hji ▸ hneXY
      refine ⟨s X, hne, ?_⟩
      change 0 < valueAt G f (j 3) (innerEnd G B (j 3)) * valueAt G f (s X) (innerEnd G B (j 3))
      rw [hvf (i := 3) (hs X).1 hne]
      have e1 : valueAt G UB (s Y) (innerEnd G B (j 3)) = -1 := hji ▸ U3
      change valueAt G UB (s X) (innerEnd G B (j 3)) = 0 at s1
      change valueAt G UB (s Y) (innerEnd G B (j 3)) = valueAt G FB (s X) (innerEnd G B (j 3)) at s3
      rw [f3, s1, ← s3, e1]
      norm_num
  -- the edges at `B_0`, `B_2` other than the joining edges are allotted to `g`
  have gone : ∀ i, (i = 0 ∨ i = 2) → ∀ e, AtVertex G e (innerEnd G B (j i)) → e ∉ ports G B →
      |g e| = 1 := by
    intro i hi e he hpe
    obtain ⟨s, hs, hu, s1, s2, s3, s4, s5⟩ := hstar i
    have hcol : cB (j i) = X := by rcases hi with rfl | rfl; exacts [hconf.col0, hconf.col2]
    have hji := hu (j i) (innerEnd_at _)
    rw [hcol] at hji
    have hx : valueAt G FB (s X) (innerEnd G B (j i)) = 1 ∨
        valueAt G FB (s X) (innerEnd G B (j i)) = -1 := by
      rw [← hji]
      rcases hi with rfl | rfl
      · exact .inl F0
      · exact .inr F2
    rw [← abs_valueAt he, valueAt_congr (U' := fun e ↦ -2 * FB e + UB e)
      (Γ.g_inside (Γ.inside_at he hpe)), val_gB]
    have hes := hu e he
    rcases colour_cases Γ.XY Γ.XZ Γ.YZ (cB e) with h | h | h <;> rw [h] at hes
    · exact absurd (Γ.port i) (by rw [hji, ← hes]; exact hpe)
    · rw [hes, s2, s3]
      rcases hx with h | h <;> rw [h] <;> rfl
    · rw [hes, s4, s5]
      rcases hx with h | h <;> rw [h] <;> rfl
  have passf : ∀ e, |f e| = 1 → (e ∈ ports G B ∨ |g e| ≠ 1) → PassesLocal G (orientationOf f) e := by
    intro e he hor
    refine passes_of hl (hnf e) fun x hx ↦ ?_
    by_cases hxi : ∃ i, x = innerEnd G B (j i)
    · obtain ⟨i, rfl⟩ := hxi
      by_cases hpe : e ∈ ports G B
      · obtain ⟨i', rfl⟩ := num_exists hj hpe
        obtain rfl := hport hx
        exact passj i
      · have hi : ¬ (i = 0 ∨ i = 2) := fun h ↦ hor.elim hpe fun h' ↦ h' (gone i h e hx hpe)
        refine Γ.pass_inner (fun e ↦ Γ.f_inside) hnf (Γ.div_fB i) ?_ hx
          ((congrArg abs (Γ.f_inside (Γ.inside_at hx hpe))).symm.trans he)
        fin_cases i
        · exact absurd (.inl rfl) hi
        · change 0 < valueAt G f (j 1) (innerEnd G B (j 1)) * valueAt G _ (j 1) (innerEnd G B (j 1))
          rw [f1, kf1]; norm_num
        · exact absurd (.inr rfl) hi
        · change 0 < valueAt G f (j 3) (innerEnd G B (j 3)) * valueAt G _ (j 3) (innerEnd G B (j 3))
          rw [f3, kf3]; norm_num
    · push Not at hxi
      exact Γ.pass_zero hnf (Γ.divZero x hxi).1 hx he
  by_cases hall : ∀ e, |f e| = 1 → (e ∈ ports G B ∨ |g e| ≠ 1) → IsDeletable G (orientationOf f) e
  · refine .inl ⟨orientationOf f, orientationOf g, strongf, strongg, fun e ↦ ?_⟩
    by_cases hpe : e ∈ ports G B
    · refine .inl (hall e ?_ (.inl hpe))
      obtain ⟨i, rfl⟩ := num_exists hj hpe
      rw [← absj]
      fin_cases i
      · change |valueAt G f (j 0) (innerEnd G B (j 0))| = 1
        rw [f0]; rfl
      · change |valueAt G f (j 1) (innerEnd G B (j 1))| = 1
        rw [f1]; rfl
      · change |valueAt G f (j 2) (innerEnd G B (j 2))| = 1
        rw [f2]; rfl
      · change |valueAt G f (j 3) (innerEnd G B (j 3))| = 1
        rw [f3]; rfl
    · by_cases hge : |g e| = 1
      · exact .inr (delg e hge hpe)
      · exact .inl (hall e ((Γ.weight_one e).resolve_right hge) (.inr hge))
  · right
    push Not at hall
    obtain ⟨e, he, hor, hn⟩ := hall
    obtain ⟨S, hS, hcyc, h4⟩ := not_deletable hG strongf (passf e he hor) hn
    have h5 := hwt f e S hnf hS
    rw [he, sf] at h5
    have hone : ∀ f', Crosses G S f' → (4 : ℤ) - ∑ v ∈ S, divergence G f v ≤ 6 → |f f'| = 1 := by
      intro f' hf' hs
      by_cases hfe : f' = e
      · rw [hfe, he]
      · have h6 := sole_exit_le hnf hS hf' hfe
        have h7 := Int.one_le_abs (hnf f')
        rw [he] at h6
        omega
    have hcase : (innerEnd G B (j 0) ∈ S ∧ innerEnd G B (j 1) ∉ S ∧ innerEnd G B (j 2) ∉ S ∧
          innerEnd G B (j 3) ∉ S ∧ cutCard G S = 4) ∨
        (innerEnd G B (j 0) ∈ S ∧ innerEnd G B (j 1) ∈ S ∧ innerEnd G B (j 2) ∉ S ∧
          innerEnd G B (j 3) ∈ S ∧ cutCard G S = 4) := by
      split_ifs at h5 with b0 b1 b2 b3 b2 b3 b1 b2 b3 b2 b3 <;>
        first
        | omega
        | exact .inl ⟨‹_›, ‹_›, ‹_›, ‹_›, by omega⟩
        | exact .inr ⟨‹_›, ‹_›, ‹_›, ‹_›, by omega⟩
        | (exfalso
           have := hsep V E G B j hB S ‹_› ‹_› ‹_› ‹_›
           omega)
    rcases hcase with ⟨b0, b1, b2, b3, h6⟩ | ⟨b0, b1, b2, b3, h6⟩
    · refine ⟨S, 0, .inl rfl, ⟨hcyc, h6⟩, fun k ↦ ?_, fun e he ↦ hone e (mem_ports.1 he) ?_⟩
      · fin_cases k
        · exact iff_of_true b0 rfl
        · exact iff_of_false b1 (by decide)
        · exact iff_of_false b2 (by decide)
        · exact iff_of_false b3 (by decide)
      · rw [sf]
        simp only [b0, b1, b2, b3, ↓reduceIte]
        norm_num
    · refine ⟨Sᶜ, 2, .inr rfl, shore_compl ⟨hcyc, h6⟩, fun k ↦ ?_, fun e he ↦
        hone e (mem_ports.1 (ports_compl (G := G) (S := S) ▸ he)) ?_⟩
      · rw [Finset.mem_compl]
        fin_cases k
        · exact iff_of_false (fun h ↦ h b0) (by decide)
        · exact iff_of_false (fun h ↦ h b1) (by decide)
        · exact iff_of_true b2 rfl
        · exact iff_of_false (fun h ↦ h b3) (by decide)
      · rw [sf]
        simp only [b0, b1, b2, b3, ↓reduceIte]
        norm_num

end Four
end FrankNonStrong
end GraphPuzzles
