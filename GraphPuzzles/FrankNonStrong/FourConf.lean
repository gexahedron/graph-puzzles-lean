module

public import GraphPuzzles.FrankNonStrong.FourPatterns
public import GraphPuzzles.FrankNonStrong.FourDirect

@[expose] public section

/-!
# Cyclic 4-edge cuts: the choice of the cut, configurations, and a shore inside `B`

* `exists_setting`: "The choice of the cut";
* `dir_pair`: a direction of the paths whose only terminals are the two terminals of one colour;
* `exists_conf`: configurations exist;
* `restrict_directs`, `glue_directs`: directions on a smaller shore and glued directions;
* `inner_shore`: a shore of a cyclic 4-edge cut that contains exactly one `B_i` lies in `B`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B C : Finset V} {j : Fin 4 → E}

/-! ### The choice of the cut -/

theorem exists_numbering (h : cutCard G S = 4) : ∃ j, IsNumbering G S j := by
  have h' : (ports G S).card = 4 := h
  let φ := (ports G S).equivFinOfCardEq h'
  refine ⟨fun i ↦ (φ.symm i).1, fun a b hab ↦ φ.symm.injective (Subtype.ext hab), ?_⟩
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ.symm i).2, fun he ↦ ⟨φ ⟨e, he⟩, by simp⟩⟩

theorem pat_perm {κ : Fin 4 → Fin 3} {t : Fin 4} (h0 : t ≠ 0) (h : Pat κ t) :
    Pat (κ ∘ Equiv.swap 1 t) 1 := by
  have hp := pat_eq h
  have key : ∀ i i', (κ ∘ Equiv.swap 1 t) i = (κ ∘ Equiv.swap 1 t) i' ↔
      ((i = 0 ∨ i = 1) ↔ (i' = 0 ∨ i' = 1)) := by
    intro i i'
    rw [Function.comp_apply, Function.comp_apply, hp]
    clear hp h
    revert t i i'
    decide
  unfold Pat
  simp only [key]
  decide

theorem numbering_perm (hj : IsNumbering G S j) (π : Equiv.Perm (Fin 4)) :
    IsNumbering G S (j ∘ π) := by
  refine ⟨hj.1.comp π.injective, ?_⟩
  rw [← hj.2]
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨π i, h⟩, fun ⟨i, h⟩ ↦ ⟨π.symm i, by rw [π.apply_symm_apply]; exact h⟩⟩

theorem exists_setting (hP : PatternsStatement.{u, v}) (hG : IsSnark G) (hcrit : IsCritical G)
    (hS : IsShore G S 4) : ∃ B j, IsFourSetting G B j := by
  classical
  have h0 : ∃ B, IsShore G B 4 ∧ ¬ IsIsochromatic G B := by
    obtain ⟨j, hj⟩ := exists_numbering hS.2
    by_contra hno
    push Not at hno
    exact (hP V E G hG hcrit S j hS hj).2.2 0 ⟨(isochromatic_iff hj).1 (hno S hS),
      (isochromatic_iff (num_compl hj)).1 (hno _ (shore_compl hS))⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun B ↦ IsShore G B 4 ∧ ¬ IsIsochromatic G B) Finset.card
    (h0.imp fun B hB ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
  obtain ⟨-, hB, hhet⟩ := Finset.mem_filter.1 hB
  obtain ⟨j, hj⟩ := exists_numbering hB.2
  obtain ⟨-, ⟨t, t', hne, hall⟩, hd⟩ := hP V E G hG hcrit B j hB hj
  obtain ⟨-, ⟨s, s', hne', hall'⟩, -⟩ := hP V E G hG hcrit Bᶜ j (shore_compl hB) (num_compl hj)
  have h1 : ¬ (0 = t ∨ 0 = t') := fun h ↦ hhet ((isochromatic_iff hj).2 ((hall 0).2 h))
  have hdis : ∀ i, ¬ ((i = t ∨ i = t') ∧ (i = s ∨ i = s')) := fun i h ↦
    hd i ⟨(hall i).2 h.1, (hall' i).2 h.2⟩
  have d1 := hdis t
  have d2 := hdis t'
  obtain ⟨r, hr0, hr⟩ : ∃ r, r ≠ 0 ∧ HasPattern G Bᶜ j r := by
    by_cases hs : s = 0
    · exact ⟨s', by omega, (hall' _).2 (.inr rfl)⟩
    · exact ⟨s, hs, (hall' _).2 (.inl rfl)⟩
  refine ⟨B, j ∘ Equiv.swap 1 r, hG, hcrit, hB, hhet, fun X hX hX4 ↦ ?_, numbering_perm hj _, ?_⟩
  · by_contra hi
    exact absurd (hmin X (Finset.mem_filter.2 ⟨Finset.mem_univ _, hX4, hi⟩))
      (not_le.2 (Finset.card_lt_card hX))
  · obtain ⟨c, hc, hr⟩ := hr
    exact ⟨c, hc, isPattern_iff.2 (pat_perm hr0 (isPattern_iff.1 hr))⟩

/-! ### Configurations -/

/-- If exactly the terminals `i`, `i'` have a colour in `{a, b}`, there is a direction in which the
path of these colours leads from `i'` to `i`. -/
theorem dir_pair (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    (hj : IsNumbering G S j) {c : E → Fin 3} (hc : IsShoreColouring G S c) {a b : Fin 3}
    (hab : a ≠ b) {i i' : Fin 4} (hi : c (j i) = a)
    (h : ∀ k, (c (j k) = a ∨ c (j k) = b) → k = i ∨ k = i') :
    ∃ U, Directs G S c a b U ∧ valueAt G U (j i) (innerEnd G S (j i)) = 1 ∧
      valueAt G U (j i') (innerEnd G S (j i')) = -1 := by
  obtain ⟨f, hf, hne, hcf, h1, -⟩ := kempe_end hk hG hc hab (num_port hj i) (.inl hi)
  obtain ⟨k, rfl⟩ := num_exists hj hf
  obtain rfl : k = i' := (h k hcf).resolve_left fun h' ↦ hne (h' ▸ rfl)
  obtain ⟨U, hU, hv⟩ := direct_one hkd hG hc hab (innerEnd_at (S := S) (j i))
    (meets_of_port (num_port hj i)) (.inl hi) (y := 1) (.inl rfl)
  refine ⟨U, hU, hv, ?_⟩
  rw [direct_opp hkd hG hc hab hU (num_port hj i) (num_port hj k) (Ne.symm hne) (.inl hi) h1, hv]

theorem exists_conf (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v})
    (hP : PatternsStatement.{u, v}) (hB : IsFourSetting G B j) {X Y Z : Fin 3} (hXY : X ≠ Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) : ∃ c F U, IsConfiguration G B j X Y Z c F U := by
  have hp : Pat ![X, Y, X, Y] 2 :=
    (by decide : ∀ X Y : Fin 3, X ≠ Y → Pat ![X, Y, X, Y] 2) X Y hXY
  obtain ⟨c, hc, hcol⟩ := recolour hB.numbering (setting_patterns hP hB).1 hp
  have c0 : c (j 0) = X := hcol 0
  have c1 : c (j 1) = Y := hcol 1
  have c2 : c (j 2) = X := hcol 2
  have c3 : c (j 3) = Y := hcol 3
  obtain ⟨F, hF, f0, f2⟩ := dir_pair hk hkd hB.snark hB.numbering hc hXZ (i := 0) (i' := 2) c0
    fun k hk ↦ by
      fin_cases k
      · exact .inl rfl
      · exact absurd (c1 ▸ hk) (by simp [hXY.symm, hYZ])
      · exact .inr rfl
      · exact absurd (c3 ▸ hk) (by simp [hXY.symm, hYZ])
  obtain ⟨U, hU, u1, u3⟩ := dir_pair hk hkd hB.snark hB.numbering hc hYZ (i := 1) (i' := 3) c1
    fun k hk ↦ by
      fin_cases k
      · exact absurd (c0 ▸ hk) (by simp [hXY, hXZ])
      · exact .inl rfl
      · exact absurd (c2 ▸ hk) (by simp [hXY, hXZ])
      · exact .inr rfl
  exact ⟨c, F, U, hXY, hXZ, hYZ, hc, c0, c1, c2, c3, hF, hU, f2, f0, u3, u1⟩

/-! ### Directions on a smaller shore -/

theorem mem_dir {c : E → Fin 3} {a b : Fin 3} {e : E} :
    e ∈ (Finset.univ.filter fun e ↦ Meets G S e ∧ (c e = a ∨ c e = b)) ↔
      Meets G S e ∧ (c e = a ∨ c e = b) := by
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem restrict_directs (hCB : C ⊆ B) {c : E → Fin 3} {a b : Fin 3} {U : E → ℤ}
    (hU : Directs G B c a b U) :
    Directs G C (fun e ↦ if Meets G C e then c e else 0) a b
      fun e ↦ if Meets G C e then U e else 0 := by
  refine ⟨⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · beta_reduce
    by_cases hm : Meets G C e
    · rw [mem_dir] at he
      simp only [hm, ↓reduceIte, true_and, not_or] at he ⊢
      exact directs_zero hU he.1 he.2
    · simp only [hm, ↓reduceIte]
  · rw [mem_dir] at he
    obtain ⟨hm, hc⟩ := he
    simp only [hm, ↓reduceIte] at hc ⊢
    exact directs_val hU (meets_mono hCB hm) hc
  · rw [divergence_congr (U' := U) fun e he ↦ by simp only [meets_of_at hv he, ↓reduceIte]]
    exact hU.2 v (hCB hv)

/-- At a vertex outside `C` a glued function agrees with the old one. -/
theorem glue_outside {α : Type*} {W U : E → α} (h : ∀ e ∈ ports G C, W e = U e) {v : V}
    (hv : v ∉ C) {e : E} (he : AtVertex G e v) : (if Meets G C e then W e else U e) = U e := by
  by_cases hm : Meets G C e
  · simp only [hm, ↓reduceIte]
    refine h e ((port_or_inside hm).resolve_right fun hin ↦ hv ?_)
    rcases at_iff.1 he with h' | h'
    · exact h' ▸ hin.1
    · exact h' ▸ hin.2
  · simp only [hm, ↓reduceIte]

theorem glue_colouring (hCB : C ⊆ B) {c d : E → Fin 3} (hc : IsShoreColouring G B c)
    (hd : IsShoreColouring G C d) (h : ∀ e ∈ ports G C, d e = c e) :
    IsShoreColouring G B fun e ↦ if Meets G C e then d e else c e := by
  refine ⟨fun v hv e f hne he hf ↦ ?_, fun e he ↦ ?_⟩
  · by_cases hvC : v ∈ C
    · simp only [meets_of_at hvC he, meets_of_at hvC hf, ↓reduceIte]
      exact hd.1 v hvC e f hne he hf
    · beta_reduce
      rw [glue_outside h hvC he, glue_outside h hvC hf]
      exact hc.1 v hv e f hne he hf
  · have hm : ¬ Meets G C e := fun h' ↦ he (meets_mono hCB h')
    simp only [hm, ↓reduceIte]
    exact hc.2 e he

theorem glue_directs (hCB : C ⊆ B) {c d : E → Fin 3} {a b : Fin 3} {U W : E → ℤ}
    (hU : Directs G B c a b U) (hW : Directs G C d a b W)
    (h : ∀ e ∈ ports G C, W e = U e) :
    Directs G B (fun e ↦ if Meets G C e then d e else c e) a b
      fun e ↦ if Meets G C e then W e else U e := by
  refine ⟨⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [mem_dir] at he
    beta_reduce
    by_cases hm : Meets G C e
    · simp only [hm, meets_mono hCB hm, ↓reduceIte, true_and, not_or] at he ⊢
      exact directs_zero hW he.1 he.2
    · simp only [hm, ↓reduceIte] at he ⊢
      by_cases hm' : Meets G B e
      · simp only [hm', true_and, not_or] at he
        exact directs_zero hU he.1 he.2
      · exact directs_zero' hU hm'
  · rw [mem_dir] at he
    obtain ⟨hm', hc⟩ := he
    beta_reduce
    by_cases hm : Meets G C e
    · simp only [hm, ↓reduceIte] at hc ⊢
      exact directs_val hW hm hc
    · simp only [hm, ↓reduceIte] at hc ⊢
      exact directs_val hU hm' hc
  · by_cases hvC : v ∈ C
    · rw [divergence_congr (U' := W) fun e he ↦ by simp only [meets_of_at hvC he, ↓reduceIte]]
      exact hW.2 v hvC
    · rw [divergence_congr (U' := U) fun e he ↦ glue_outside h hvC he]
      exact hU.2 v hv

/-! ### A shore with exactly one `B_i` -/

theorem inner_shore (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hB : IsFourSetting G B j) (hC : IsShore G C 4) {i : Fin 4}
    (hi : ∀ k, innerEnd G B (j k) ∈ C ↔ k = i) : C ⊂ B := by
  have hG := hB.snark
  have hj := hB.numbering
  have hj' := num_compl hj
  obtain ⟨m, hm⟩ : ∃ m, m ≠ i :=
    (by decide : ∀ i : Fin 4, ∃ m, m ≠ i) i
  have hbi : innerEnd G B (j i) ∈ B := innerEnd_mem (num_port hj i)
  have hbm : innerEnd G B (j m) ∈ B := innerEnd_mem (num_port hj m)
  have hiC : innerEnd G B (j i) ∈ C := (hi i).2 rfl
  have hmC : innerEnd G B (j m) ∉ C := fun h ↦ hm ((hi m).1 h)
  suffices h : C ⊆ B from ⟨h, fun h' ↦ hmC (h' hbm)⟩
  have h1 := cut_split hj C
  have h2 := two_le_split hcuts hbasic hG hB.shore hbi hiC hbm hmC
  rw [hC.2] at h1
  intro x hx
  by_contra hxB
  have hxA : x ∈ Bᶜ := Finset.mem_compl.2 hxB
  by_cases hA : Bᶜ ⊆ C
  · have h3 : 3 ≤ ∑ k, if (innerEnd G B (j k) ∈ C ↔ innerEnd G Bᶜ (j k) ∈ C) then 0 else 1 := by
      have h4 : ∀ k, innerEnd G Bᶜ (j k) ∈ C := fun k ↦ hA (innerEnd_mem (num_port hj' k))
      simp only [hi, h4, iff_true]
      exact (by decide : ∀ i : Fin 4, 3 ≤ ∑ x, if x = i then 0 else 1) i
    omega
  · obtain ⟨y, hy, hyC⟩ := Finset.not_subset.1 hA
    have h3 := two_le_split hcuts hbasic hG (shore_compl hB.shore) hxA hx hy hyC
    have h4 : ∑ k, (if (innerEnd G B (j k) ∈ C ↔ innerEnd G Bᶜ (j k) ∈ C) then 0 else 1) = 0 := by
      omega
    have h5 : ∀ k, innerEnd G Bᶜ (j k) ∈ C ↔ k = i := by
      intro k
      have h6 := (Finset.sum_eq_zero_iff.1 h4) k (Finset.mem_univ k)
      rw [← hi k]
      by_cases h7 : innerEnd G B (j k) ∈ C ↔ innerEnd G Bᶜ (j k) ∈ C
      · exact h7.symm
      · simp only [h7, ↓reduceIte, one_ne_zero] at h6
    have hone : ∑ k, (if k = i then 1 else 0) = 1 := by simp
    have e1 := cut_sub hj (T := B ∩ C) Finset.inter_subset_left
    have e2 := cut_sub hj' (T := Bᶜ ∩ C) Finset.inter_subset_left
    have g1 : ∀ k, innerEnd G B (j k) ∈ B ∩ C ↔ k = i := fun k ↦ by
      rw [Finset.mem_inter, hi]
      exact and_iff_right (innerEnd_mem (num_port hj k))
    have g2 : ∀ k, innerEnd G Bᶜ (j k) ∈ Bᶜ ∩ C ↔ k = i := fun k ↦ by
      rw [Finset.mem_inter, h5]
      exact and_iff_right (innerEnd_mem (num_port hj' k))
    simp only [g1, hone, Finset.sdiff_inter_self_left] at e1
    simp only [g2, hone, Finset.sdiff_inter_self_left] at e2
    have hd := distinct hcuts hbasic hG hB.shore
    obtain ⟨m', hm', hmm'⟩ : ∃ m', m' ≠ i ∧ m' ≠ m :=
      (by decide : ∀ i m : Fin 4, ∃ m', m' ≠ i ∧ m' ≠ m) i m
    have hm'C : innerEnd G B (j m') ∉ C := fun h ↦ hm' ((hi m').1 h)
    have hbne : innerEnd G B (j m) ≠ innerEnd G B (j m') :=
      hd _ (num_port hj m) _ (num_port hj m') fun h ↦ hmm' (hj.1 h).symm
    have small : ∀ T : Finset V, T ⊆ C → T.Nonempty → cutCard G T = 3 → T.card = 1 := by
      intro T hT hne h3
      refine ((three_le hcuts hG hne ⟨_, Finset.mem_compl.2 fun h ↦ hmC (hT h)⟩).2 h3).resolve_right
        fun h4 ↦ hbne ?_
      exact Finset.card_le_one.1 h4.le _ (Finset.mem_compl.2 fun h ↦ hmC (hT h)) _
        (Finset.mem_compl.2 fun h ↦ hm'C (hT h))
    have s1 := small (B ∩ C) Finset.inter_subset_right ⟨_, Finset.mem_inter.2 ⟨hbi, hiC⟩⟩ (by omega)
    have s2 := small (Bᶜ ∩ C) Finset.inter_subset_right ⟨x, Finset.mem_inter.2 ⟨hxA, hx⟩⟩ (by omega)
    have s3 : C.card ≤ (B ∩ C).card + (Bᶜ ∩ C).card := by
      refine le_trans (Finset.card_le_card fun z hz ↦ ?_) (Finset.card_union_le _ _)
      by_cases hzB : z ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hzB, hz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨Finset.mem_compl.2 hzB, hz⟩)
    have s4 := five_le hbasic hG hC.1.1
    omega

end Four
end FrankNonStrong
end GraphPuzzles
