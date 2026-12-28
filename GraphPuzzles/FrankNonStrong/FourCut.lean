module

public import GraphPuzzles.FrankNonStrong.FourConf
public import GraphPuzzles.FrankNonStrong.FourEqual

@[expose] public section

/-!
# Cyclic 4-edge cuts: the proof of Theorem 6.1

* `reverse_inner`: the `YZ`-circuit or path at `B_i` that stays inside `C` is reversed;
* `insert_sign`: the colouring of `C` is replaced by one of Lemma 6.5;
* `fourCut`: Theorem 6.1.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B C : Finset V} {j : Fin 4 → E}
  {X Y Z : Fin 3} {c : E → Fin 3} {F U : E → ℤ}

theorem value_inj {U W : E → ℤ} {e : E} {v : V} (hv : AtVertex G e v)
    (h : valueAt G U e v = valueAt G W e v) : U e = W e := by
  rcases valueAt_sign hv with h' | h' <;> rw [h', h'] at h <;> omega

/-- The conclusion of Lemma 6.6 for all configurations. -/
def Fav (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E) (X Y Z : Fin 3) : Prop :=
  ∀ (c : E → Fin 3) (F U : E → ℤ), IsConfiguration G B j X Y Z c F U →
    ∀ (i : Fin 4) (a b : E), AtVertex G a (innerEnd G B (j i)) → AtVertex G b (innerEnd G B (j i)) →
      c a = X → c b = Y →
      valueAt G F a (innerEnd G B (j i)) ≠ valueAt G U b (innerEnd G B (j i)) → HasPair G

theorem port_inner (hj : IsNumbering G B j) (hCB : C ⊆ B) {k : Fin 4} (h : Meets G C (j k)) :
    innerEnd G B (j k) ∈ C ∧ j k ∈ ports G C := by
  obtain ⟨v, hv, hat⟩ := exists_at_of_meets h
  have hb := eq_innerEnd (num_port hj k) (hCB hv) hat
  refine ⟨hb ▸ hv, (port_or_inside h).resolve_right fun hin ↦ ?_⟩
  exact inside_not_port (S := B) ⟨hCB hin.1, hCB hin.2⟩ (num_port hj k)

/-- All terminals of `C` have the colour `X`. -/
theorem reverse_inner (hkd : KempeDirectStatement.{u, v}) (hB : IsFourSetting G B j)
    (hfav : Fav G B j X Y Z) (hconf : IsConfiguration G B j X Y Z c F U) (hCB : C ⊆ B) {i : Fin 4}
    (hiC : innerEnd G B (j i) ∈ C) (hiX : c (j i) = X)
    (hX : ∀ e ∈ ports G C, c e = X) : HasPair G := by
  have hG := hB.snark
  have hj := hB.numbering
  have hc := hconf.colouring
  obtain ⟨s, hs, -, -⟩ := star hG.simple.loopless hG.cubic hc (innerEnd_mem (num_port hj i))
  have hin : ∀ f, SameKempe G B c Y Z (s Y) f → Inside G C f := by
    intro f hf
    have hne : ∀ e, (c e = Y ∨ c e = Z) → Meets G C e → Inside G C e := fun e he hm ↦
      (port_or_inside hm).resolve_left fun hp ↦ by
        rw [hX e hp] at he
        exact he.elim hconf.neXY hconf.neXZ
    induction hf with
    | refl => exact hne _ (.inl (hs Y).2) (meets_of_at hiC (hs Y).1)
    | tail _ hstep ih =>
      obtain ⟨-, h2, v, -, h3, h4⟩ := hstep
      refine hne _ h2 (meets_of_at (v := v) ?_ h4)
      rcases at_iff.1 h3 with h' | h'
      · exact h' ▸ ih.1
      · exact h' ▸ ih.2
  obtain ⟨U', hU', h1, h2⟩ : ∃ U', Directs G B c Y Z U' ∧ U' (s Y) = -U (s Y) ∧
      ∀ f, ¬ SameKempe G B c Y Z (s Y) f → U' f = U f :=
    ⟨_, ((hkd V E G B c Y Z hG.cubic hG.simple hc hconf.neYZ).2 U hconf.dirU).1 (s Y),
      by simp only [show SameKempe G B c Y Z (s Y) (s Y) from .refl, ↓reduceIte],
      fun f hf ↦ by simp only [hf, ↓reduceIte]⟩
  have h3 : ∀ k, U' (j k) = U (j k) := fun k ↦ h2 _ fun h ↦
    inside_not_port (S := B) ⟨hCB (hin _ h).1, hCB (hin _ h).2⟩ (num_port hj k)
  have hconf' : IsConfiguration G B j X Y Z c F U' :=
    ⟨hconf.neXY, hconf.neXZ, hconf.neYZ, hc, hconf.col0, hconf.col1, hconf.col2, hconf.col3,
      hconf.dirF, hU', hconf.start2, hconf.stop0, by rw [valueAt_congr (h3 3)]; exact hconf.start3,
      by rw [valueAt_congr (h3 1)]; exact hconf.stop1⟩
  by_cases hag : valueAt G F (j i) (innerEnd G B (j i)) = valueAt G U (s Y) (innerEnd G B (j i))
  · refine hfav c F U' hconf' i (j i) (s Y) (innerEnd_at _) (hs Y).1 hiX (hs Y).2 ?_
    rw [valueAt_congr (U' := fun e ↦ -U e) h1, valueAt_neg, hag]
    have h4 := valueAt_pm (hs Y).1 (directs_val hconf.dirU
      (meets_of_at (innerEnd_mem (num_port hj i)) (hs Y).1) (.inl (hs Y).2))
    omega
  · exact hfav c F U hconf i (j i) (s Y) (innerEnd_at _) (hs Y).1 hiX (hs Y).2 hag

/-- Some terminal of `C` has the colour `Z`. -/
theorem insert_sign (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v})
    (hsign : SignStatement.{u, v}) (hB : IsFourSetting G B j)
    (hfav : Fav G B j X Y Z) (hconf : IsConfiguration G B j X Y Z c F U) (hC : IsShore G C 4)
    (hCB : C ⊂ B) {i : Fin 4} (hiC : innerEnd G B (j i) ∈ C) (hiX : c (j i) = X)
    (hY : ∀ e ∈ ports G C, c e ≠ Y) {z : E} (hz : z ∈ ports G C) (hcz : c z = Z) : HasPair G := by
  have hG := hB.snark
  have hj := hB.numbering
  have hc := hconf.colouring
  have hXY := hconf.neXY
  have hXZ := hconf.neXZ
  have hYZ := hconf.neYZ
  have hpi : j i ∈ ports G C := (port_inner hj hCB.1 (meets_of_at hiC (innerEnd_at _))).2
  have hinner : innerEnd G B (j i) = innerEnd G C (j i) := eq_innerEnd hpi hiC (innerEnd_at _)
  -- the restriction to `C`
  have hcC := restrict hCB.1 hc
  have hUC := restrict_directs hCB.1 hconf.dirU
  have res : ∀ e ∈ ports G C, (if Meets G C e then c e else 0) = c e := fun e he ↦ by
    simp only [meets_of_port he, ↓reduceIte]
  have resU : ∀ e ∈ ports G C, (fun e ↦ if Meets G C e then U e else 0) e = U e := fun e he ↦ by
    simp only [meets_of_port he, ↓reduceIte]
  obtain ⟨q, hq, hqi, hcq, -⟩ := kempe_end hk hG hcC hXY hpi (.inl ((res _ hpi).trans hiX))
  rw [res q hq] at hcq
  replace hcq := hcq.resolve_right (hY q hq)
  obtain ⟨r, s, hr, hs, hrs, hcr, hcs, hvr, hvs⟩ : ∃ r s, r ∈ ports G C ∧ s ∈ ports G C ∧ r ≠ s ∧
      c r = Z ∧ c s = Z ∧ valueAt G U r (innerEnd G C r) = -1 ∧
      valueAt G U s (innerEnd G C s) = 1 := by
    have hz' := Or.inr (a := (fun e ↦ if Meets G C e then c e else 0) z = Y) ((res z hz).trans hcz)
    obtain ⟨w, hw, hwz, hcw, hsame, -⟩ := kempe_end hk hG hcC hYZ hz hz'
    have hop := direct_opp hkd hG hcC hYZ hUC hz hw (Ne.symm hwz) hz' hsame
    rw [res w hw] at hcw
    replace hcw := hcw.resolve_left (hY w hw)
    rw [valueAt_congr (U := fun e ↦ if Meets G C e then U e else 0) (U' := U) (resU w hw),
      valueAt_congr (U := fun e ↦ if Meets G C e then U e else 0) (U' := U) (resU z hz)] at hop
    rcases valueAt_pm (innerEnd_at (S := C) z) (directs_val hconf.dirU
      (meets_mono hCB.1 (meets_of_port hz)) (.inr hcz)) with h | h <;> rw [h] at hop
    · exact ⟨w, z, hw, hz, hwz, hcw, hcz, hop, h⟩
    · exact ⟨z, w, hz, hw, hwz.symm, hcz, hcw, h, by rw [hop]; rfl⟩
  have hnum : IsNumbering G C ![j i, q, r, s] := by
    have n1 : j i ≠ r := fun h ↦ hXZ (by rw [← hiX, h, hcr])
    have n2 : j i ≠ s := fun h ↦ hXZ (by rw [← hiX, h, hcs])
    have n3 : q ≠ r := fun h ↦ hXZ (by rw [← hcq, h, hcr])
    have n4 : q ≠ s := fun h ↦ hXZ (by rw [← hcq, h, hcs])
    have hinj : Function.Injective ![j i, q, r, s] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact absurd hab hqi.symm
        | exact absurd hab hqi
        | exact absurd hab n1
        | exact absurd hab n1.symm
        | exact absurd hab n2
        | exact absurd hab n2.symm
        | exact absurd hab n3
        | exact absurd hab n3.symm
        | exact absurd hab n4
        | exact absurd hab n4.symm
        | exact absurd hab hrs
        | exact absurd hab hrs.symm
    refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
      fin_cases k
      · exact hpi
      · exact hq
      · exact hr
      · exact hs
    · rw [Finset.card_image_of_injective _ hinj]
      exact hC.2.le
  have hpat : HasPattern G C ![j i, q, r, s] 1 := by
    refine ⟨_, hcC, isPattern_iff.2 ?_⟩
    have e1 : (fun k ↦ (fun e ↦ if Meets G C e then c e else 0) (![j i, q, r, s] k)) =
        ![X, X, Z, Z] := by
      funext k
      fin_cases k
      · exact (res _ hpi).trans hiX
      · exact (res _ hq).trans hcq
      · exact (res _ hr).trans hcr
      · exact (res _ hs).trans hcs
    rw [e1]
    exact (by decide : ∀ X Z : Fin 3, X ≠ Z → Pat ![X, X, Z, Z] 1) X Z hXZ
  have hx := valueAt_pm (G := G) (innerEnd_at (S := B) (j i)) (directs_val hconf.dirF
    (meets_of_port (num_port hj i)) (.inl hiX))
  obtain ⟨d, W, hd, d0, d1, d2, d3, hW, w2, w3, b, hb, hdb, hwb⟩ := hsign V E G hG hB.critical C
    ![j i, q, r, s] hC hnum (hB.minimal C hCB hC) hpat X Y Z hXY hXZ hYZ
    (-valueAt G F (j i) (innerEnd G B (j i))) (by omega)
  change d (j i) = X at d0
  change d q = X at d1
  change d r = Z at d2
  change d s = Z at d3
  change valueAt G W r (innerEnd G C r) = -1 at w2
  change valueAt G W s (innerEnd G C s) = 1 at w3
  change AtVertex G b (innerEnd G C (j i)) at hb
  change valueAt G W b (innerEnd G C (j i)) = _ at hwb
  rw [← hinner] at hb hwb
  have zX : ∀ {e}, d e = X → c e = X → W e = U e := fun h1 h2 ↦ by
    rw [directs_zero hW (by rw [h1]; exact hXY) (by rw [h1]; exact hXZ),
      directs_zero hconf.dirU (by rw [h2]; exact hXY) (by rw [h2]; exact hXZ)]
  have hports : ∀ e ∈ ports G C, d e = c e ∧ W e = U e := by
    intro e he
    obtain ⟨k, rfl⟩ := num_exists hnum he
    fin_cases k
    · exact ⟨d0.trans hiX.symm, zX d0 hiX⟩
    · exact ⟨d1.trans hcq.symm, zX d1 hcq⟩
    · exact ⟨d2.trans hcr.symm, value_inj (innerEnd_at _) (w2.trans hvr.symm)⟩
    · exact ⟨d3.trans hcs.symm, value_inj (innerEnd_at _) (w3.trans hvs.symm)⟩
  -- the new configuration
  have hc' := glue_colouring hCB.1 hc hd fun e he ↦ (hports e he).1
  have hU' := glue_directs hCB.1 hconf.dirU hW fun e he ↦ (hports e he).2
  have cj : ∀ k, (fun e ↦ if Meets G C e then d e else c e) (j k) = c (j k) := fun k ↦ by
    by_cases hm : Meets G C (j k)
    · simp only [hm, ↓reduceIte]
      exact (hports _ (port_inner hj hCB.1 hm).2).1
    · simp only [hm, ↓reduceIte]
  have uj : ∀ k, (fun e ↦ if Meets G C e then W e else U e) (j k) = U (j k) := fun k ↦ by
    by_cases hm : Meets G C (j k)
    · simp only [hm, ↓reduceIte]
      exact (hports _ (port_inner hj hCB.1 hm).2).2
    · simp only [hm, ↓reduceIte]
  obtain ⟨F', hF', f0, f2⟩ := dir_pair hk hkd hG hj hc' hXZ (i := 0) (i' := 2)
    ((cj 0).trans hconf.col0) fun k hk ↦ by
      replace hk : c (j k) = X ∨ c (j k) = Z := by
        rw [← cj k]
        exact hk
      fin_cases k
      · exact .inl rfl
      · exact absurd (hconf.col1 ▸ hk) (by simp [hXY.symm, hYZ])
      · exact .inr rfl
      · exact absurd (hconf.col3 ▸ hk) (by simp [hXY.symm, hYZ])
  have hconf' : IsConfiguration G B j X Y Z _ F' _ :=
    ⟨hXY, hXZ, hYZ, hc', (cj 0).trans hconf.col0, (cj 1).trans hconf.col1, (cj 2).trans hconf.col2,
      (cj 3).trans hconf.col3, hF', hU', f2, f0,
      (valueAt_congr (uj 3) _).trans hconf.start3, (valueAt_congr (uj 1) _).trans hconf.stop1⟩
  have hF : valueAt G F' (j i) (innerEnd G B (j i)) = valueAt G F (j i) (innerEnd G B (j i)) := by
    fin_cases i
    · exact f0.trans hconf.stop0.symm
    · exact absurd (hiX.symm.trans hconf.col1) hXY
    · exact f2.trans hconf.start2.symm
    · exact absurd (hiX.symm.trans hconf.col3) hXY
  have hmb := meets_of_at hiC hb
  refine hfav _ _ _ hconf' i (j i) b (innerEnd_at _) hb ((cj i).trans hiX)
    (by simp only [hmb, ↓reduceIte]; exact hdb) ?_
  rw [hF, valueAt_congr (U := fun e ↦ if Meets G C e then W e else U e) (U' := W) (e := b)
    (by simp only [hmb, ↓reduceIte]), hwb]
  omega

/-- **Theorem 6.1** (`thm:fourcut`). -/
theorem fourCut (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hP : PatternsStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (hsign : SignStatement.{u, v}) (hJ : JoinStatement.{u, v})
    (hF : FavourableStatement.{u, v}) (hG : IsSnark G) (hcrit : IsCritical G)
    (hS : IsShore G S 4) : HasPair G := by
  obtain ⟨B, j, hB⟩ := exists_setting hP hG hcrit hS
  have hj := hB.numbering
  have hXY : (0 : Fin 3) ≠ 1 := by decide
  have hXZ : (0 : Fin 3) ≠ 2 := by decide
  have hYZ : (1 : Fin 3) ≠ 2 := by decide
  have hfav : Fav G B j 0 1 2 := fun c F U h i a b h1 h2 h3 h4 h5 ↦
    hF V E G B j hB 0 1 2 c F U h ⟨i, a, b, h1, h2, h3, h4, h5⟩
  obtain ⟨c, F, U, hconf⟩ := exists_conf hk hkd hP hB hXY hXZ hYZ
  obtain ⟨⟨cA, hcA, hX⟩, hall⟩ := hJ V E G B j hB 0 1 2 hXY hXZ hYZ
  obtain ⟨hFA, hUA, -⟩ := hall cA hcA hX
  obtain ⟨FA, hFA, a0, a1, a2, a3⟩ := hFA 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨UA, hUA, -⟩ := hUA 0 1 (.inl rfl)
  have Γ := Glue.mk' hJ hB (distinct hcuts hbasic hG hB.shore) hXY hXZ hYZ hcA hX hconf.colouring
    hFA hUA hconf.dirF hconf.dirU
  by_contra hno
  rcases equal_signs hcuts hstrong hweight hsep Γ hconf (fun i a b h1 h2 h3 h4 ↦ by
    by_contra h5
    exact hno (hfav _ _ _ hconf i a b h1 h2 h3 h4 h5)) a0 a1 a2 (by rw [a3]; rfl) with
    h | ⟨C, i, hi, hC, hiC, hw⟩
  · exact hno h
  have hCB := inner_shore hcuts hbasic hB hC hiC
  have hiX : c (j i) = 0 := by rcases hi with rfl | rfl; exacts [hconf.col0, hconf.col2]
  have hY : ∀ e ∈ ports G C, c e ≠ 1 := by
    intro e he h1
    have hm := meets_mono hCB.1 (meets_of_port he)
    rcases port_or_inside hm with hp | hin
    · obtain ⟨k, rfl⟩ := num_exists hj hp
      obtain rfl := (hiC k).1 (port_inner hj hCB.1 (meets_of_port he)).1
      exact hXY (hiX.symm.trans h1)
    · have h2 := hw e he
      rw [Γ.f_inside hin] at h2
      beta_reduce at h2
      rw [directs_zero hconf.dirF (by rw [h1]; exact hXY.symm) (by rw [h1]; exact hYZ)] at h2
      rcases directs_val hconf.dirU hm (.inl h1) with h3 | h3 <;> rw [h3] at h2 <;>
        exact absurd h2 (by norm_num)
  by_cases hz : ∃ z ∈ ports G C, c z = 2
  · obtain ⟨z, hz, hcz⟩ := hz
    exact hno (insert_sign hk hkd hsign hB hfav hconf hC hCB ((hiC i).2 rfl) hiX hY hz hcz)
  · push Not at hz
    exact hno (reverse_inner hkd hB hfav hconf hCB.1 ((hiC i).2 rfl) hiX fun e he ↦
      ((colour_cases hXY hXZ hYZ (c e)).resolve_right fun h ↦ h.elim (hY e he) (hz e he)))

end Four
end FrankNonStrong
end GraphPuzzles
