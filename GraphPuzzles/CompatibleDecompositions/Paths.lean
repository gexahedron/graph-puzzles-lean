module

public import GraphPuzzles.CompatibleDecompositions.PathTools

@[expose] public section

/-!
# Proposition 3.3 (`prop:paths`)

For a path with positions `L = [x₀, x₁, …]` (distinct) and functionals `χ`, write
`P_a` for the local complex of the subpath from `x_a` on and `W̃_a` for its enlarged weight.
Then `6μ(P₀) ≥ W̃₀`, `6μ(P₀/P₁) ≥ W̃₀ + 2`, and `6μ(P₀) ≥ W̃₀ + 1` if no position is zero and
some position is weak.  The proof follows the paper's induction: Step 1 proves the quotient
bound, Step 2 the other two, with Cases 1–3 for the quotient `Y = P₀/S₁`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The enlarged weight `W̃` of a list of positions. -/
noncomputable def wsum (χ : Fnl F α) : List α → ℕ
  | [] => 0
  | x :: L => wt (χ x) + wsum χ L

@[simp] theorem wsum_nil (χ : Fnl F α) : wsum χ [] = 0 := rfl

@[simp] theorem wsum_cons (χ : Fnl F α) (x : α) (L : List α) :
    wsum χ (x :: L) = wt (χ x) + wsum χ L := rfl

theorem wt_le_one_of_not_strong {c : Fin 3 → F} (h : ¬ IsStrong c) : wt c ≤ 1 := by
  rcases trichotomy c with rfl | hw | hs
  · rw [wt_zero]; omega
  · rw [wt_of_weak hw]
  · exact absurd hs h

theorem wsum_le_tail (χ : Fnl F α) (L : List α) : wsum χ L ≤ wsum χ L.tail + 3 := by
  cases L with
  | nil => simp
  | cons x L => have := wt_le (χ x); simp only [wsum_cons, List.tail_cons]; omega

theorem wsum_le_length (χ : Fnl F α) : ∀ L : List α, wsum χ L ≤ 3 * L.length
  | [] => by simp
  | x :: L => by
    have := wt_le (χ x); have := wsum_le_length χ L
    simp only [wsum_cons, List.length_cons]; omega

theorem wsum_le_length_of_weak (χ : Fnl F α) {y : α} (hy : IsWeak (χ y)) :
    ∀ L : List α, y ∈ L → wsum χ L + 2 ≤ 3 * L.length
  | [], h => absurd h List.not_mem_nil
  | x :: L, h => by
    simp only [wsum_cons, List.length_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have := wt_of_weak hy; have := wsum_le_length χ L; omega
    · have := wt_le (χ x); have := wsum_le_length_of_weak χ hy L h; omega

theorem wsum_le_tail_add_one_of_weak (χ : Fnl F α) {y : α} (hy : IsWeak (χ y)) :
    ∀ L : List α, y ∈ L → y ∉ L.tail → wsum χ L ≤ wsum χ L.tail + 1
  | [], h, _ => absurd h List.not_mem_nil
  | x :: L, h, ht => by
    simp only [wsum_cons, List.tail_cons] at ht ⊢
    rcases List.mem_cons.mp h with rfl | h
    · rw [wt_of_weak hy]; omega
    · exact absurd h ht

theorem wsum_eq_zero (χ : Fnl F α) : ∀ L : List α, (∀ x ∈ L, χ x = 0) → wsum χ L = 0
  | [], _ => rfl
  | x :: L, h => by
    simp only [wsum_cons, h x List.mem_cons_self, wt_zero, zero_add]
    exact wsum_eq_zero χ L fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- The three inequalities of Proposition 3.3 for the path `L`. -/
def PathRes (χ : Fnl F α) (L : List α) : Prop :=
  Bound χ (pathCx L) ⊥ (wsum χ L) ∧
  Bound χ (pathCx L) (pathCx L.tail) (wsum χ L + 2) ∧
  ((∀ x ∈ L, χ x ≠ 0) → (∃ x ∈ L, IsWeak (χ x)) → Bound χ (pathCx L) ⊥ (wsum χ L + 1))

/-! ### Small facts about lists -/

theorem nodup_facts {x y : α} {L : List α} (h : (x :: y :: L).Nodup) :
    x ≠ y ∧ x ∉ L ∧ y ∉ L ∧ x ∉ L.tail ∧ y ∉ L.tail ∧ (y :: L).Nodup ∧ L.Nodup ∧
      L.tail.Nodup := by
  have h1 : (y :: L).Nodup := h.of_cons
  have h2 : L.Nodup := h1.of_cons
  have hxyL := (List.nodup_cons.mp h).1
  have hxy : x ≠ y := fun e ↦ hxyL (e ▸ List.mem_cons_self)
  have hxL : x ∉ L := fun e ↦ hxyL (List.mem_cons_of_mem _ e)
  have hyL : y ∉ L := (List.nodup_cons.mp h1).1
  exact ⟨hxy, hxL, hyL, fun e ↦ hxL (List.mem_of_mem_tail e),
    fun e ↦ hyL (List.mem_of_mem_tail e), h1, h2, (List.tail_sublist L).nodup h2⟩

theorem graded_sup3 {A B C : Submodule F (Ch F α)} (hA : Graded A) (hB : Graded B)
    (hC : Graded C) : Graded (A ⊔ B ⊔ C) := (hA.sup hB).sup hC

section Step1

variable [CharP F 2] (χ : Fnl F α)

/-- **Step 1** of the proof of Proposition 3.3: `6μ(Z₀) ≥ W̃₀ + 2`. -/
theorem paths_step1 (L : List α) (hL : L.Nodup)
    (IH : ∀ L' : List α, L'.length < L.length → L'.Nodup → PathRes χ L') :
    Bound χ (pathCx L) (pathCx L.tail) (wsum χ L + 2) := by
  match L, hL, IH with
  | [], _, _ => exact bound_self χ _ _
  | [x0], _, _ =>
    rw [pathCx_single, List.tail_cons, pathCx_nil]
    have := bound_blockSpC (χ := χ) (C := {x0}) (B := {x0}) subset_rfl (W := dsp {x0})
      (W' := ⊥) le_rfl bot_le disjoint_bot_right (P := unitSp) (P' := ⊥) (A := unitSp)
      (unitSp_le_offSp _) bot_le (graded_of_le_dsp unitSp_le_dsp)
      (graded_of_le_dsp unitSp_le_dsp) (unitSp_subcx χ)
      (fun w hw T hT ↦ by
        rw [mulB_single_bd χ hw (unitSp_le_offSp _ hT)]; exact smul_mem _ _ hT)
      (fun w _ T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _)
      (le_comap_secCut_of_offSp (Finset.mem_singleton_self x0) (unitSp_le_offSp _))
      (bound_zero χ unitSp ⊥)
    have hw := wt_le (χ x0)
    simp only [Finset.card_singleton, mul_one, zero_add] at this
    exact this.mono (by simp only [wsum_cons, wsum_nil]; omega)
  | x0 :: x1 :: R, hL, IH =>
    obtain ⟨hx01, hx0R, hx1R, hx0Rt, hx1Rt, h1, hR, hRt⟩ := nodup_facts hL
    have IHR := IH R (by simp) hR
    have IHRt := IH R.tail (by simp; omega) hRt
    set P1 : Submodule F (Ch F α) := pathCx (x1 :: R) with hP1_def
    set PR : Submodule F (Ch F α) := pathCx R with hPR_def
    set PRt : Submodule F (Ch F α) := pathCx R.tail with hPRt_def
    have hPL : (pathCx (x0 :: x1 :: R) : Submodule F (Ch F α)) = P1 ⊔
        map₂ (mulB {x0}) (dsp {x0}) PR ⊔ map₂ (mulB {x0, x1}) (dimerSp x0 x1) PRt :=
      pathCx_cons_cons x0 x1 R
    rw [hPL, List.tail_cons]
    have hP1off : P1 ≤ offSp {x0} := pathCx_le_offSp (by simp [hx01, hx0R])
    have hPRoff : PR ≤ offSp {x0, x1} := pathCx_le_offSp (by simp [hx0R, hx1R])
    have hPRtoff : PRt ≤ offSp {x0, x1} := pathCx_le_offSp (by simp [hx0Rt, hx1Rt])
    have hPRt_le : PRt ≤ PR := pathCx_tail_le_self R
    have hPR_le : PR ≤ P1 := pathCx_tail_le x1 R
    have hP1g : Graded P1 := pathCx_graded _ h1
    have hPRg : Graded PR := pathCx_graded _ hR
    have hPRtg : Graded PRt := pathCx_graded _ hRt
    have hP1c : IsSubcx χ P1 := pathCx_subcx χ _ h1
    have hPRc : IsSubcx χ PR := pathCx_subcx χ _ hR
    have hD1 : map₂ (mulB {x1}) (dsp {x1}) PRt ≤ P1 := pathCx_single_le x1 R
    have hDx0off : map₂ (mulB {x0}) (dsp {x0}) PR ≤ offSp {x1} :=
      map₂_le_offSp (dsp_le_inSp _) (hPRoff.trans (offSp_mono (by simp)))
        (Finset.disjoint_singleton.mpr hx01)
    have hcard2 : ({x0, x1} : Finset α).card = 2 := Finset.card_pair hx01
    have hwt0 := wt_le (χ x0)
    have hwt1 := wt_le (χ x1)
    have hwRt := wsum_le_tail χ R
    -- the boundary of a dimer chain over `PRt`
    have hpair : ∀ w ∈ (dsp {x0, x1} : Submodule F (Ch F α)), ∀ T ∈ PRt,
        mulB {x0, x1} (bd χ w) T = mulB {x0} (ctr χ {x0, x1} {x0} w) T +
          mulB {x1} (ctr χ {x0, x1} {x1} w) T := fun w hw T hT ↦
      mulB_pair_bd χ hx01 hw (hPRtoff hT)
    have hsecond : ∀ w ∈ (dsp {x0, x1} : Submodule F (Ch F α)), ∀ T ∈ PRt,
        mulB {x1} (ctr χ {x0, x1} {x1} w) T ∈ P1 := fun w hw T hT ↦
      hD1 (apply_mem_map₂ _ (ctr_pair_mem χ hw) hT)
    have hD0A : ∀ T ∈ PR, ∀ w ∈ (dsp {x0} : Submodule F (Ch F α)),
        mulB {x0} (bd χ w) T ∈ P1 := fun T hT w hw ↦ by
      rw [mulB_single_bd χ hw ((hPRoff.trans (offSp_mono (by simp))) hT)]
      exact smul_mem _ _ (hPR_le hT)
    have hzero : ∀ (M : Submodule F (Ch F α)) (w T : Ch F α),
        T ∈ (⊥ : Submodule F (Ch F α)) → mulB {x0, x1} w T ∈ M :=
      fun _ w T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _
    by_cases hs : IsStrong (χ x1)
    · -- position `x₁` is strong: a cone and a block
      set f := ctr χ {x0, x1} {x0} with hf_def
      have hsurj := dimerSp_map_ctr_left χ hx01 hs
      obtain ⟨L', hL'B, hsup, hdKL, hdL, hmapL⟩ := exists_split f (dimerSp x0 x1)
      have hL'd : L' ≤ dsp {x0, x1} := hL'B.trans (dimerSp_le hx01)
      have hK'd : dimerSp x0 x1 ⊓ LinearMap.ker f ≤ dsp {x0, x1} :=
        inf_le_left.trans (dimerSp_le hx01)
      have hfL : L'.map f = dsp {x0} := hmapL.trans hsurj
      have hA2' : ∀ w ∈ L', ∀ T ∈ PRt,
          mulB {x0, x1} (bd χ w) T - mulB {x0} (f w) T ∈ P1 := by
        intro w hw T hT
        rw [hpair w (hL'd hw) T hT, add_sub_cancel_left]
        exact hsecond w (hL'd hw) T hT
      have hcone := bound_coneSpC (χ := χ) (C := {x0, x1}) (B1 := {x0}) (B2 := {x0, x1})
        (by simp) subset_rfl (by rw [hcard2, Finset.card_singleton]) (W1 := dsp {x0})
        (W2 := L') (W1' := ⊥) (W2' := ⊥) le_rfl hL'd bot_le bot_le disjoint_bot_right
        disjoint_bot_right f hdL hfL (P1 := PR) (P2 := PRt) (A := P1) hPRoff hPRt_le hPRg
        hPRtg hP1g hP1c (fun w hw T hT ↦ hD0A T hT w hw) hA2'
        (le_comap_secCut_of_offSp (by simp) hP1off)
        (le_comap_secCut_of_offSp (by simp) hP1off) IHR.2.1
      have hA'g : Graded (P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR ⊔
          map₂ (mulB {x0, x1}) L' PRt) :=
        graded_sup3 hP1g (graded_map₂ le_rfl hPRg) (graded_map₂ hL'd hPRtg)
      have hA'c : IsSubcx χ (P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR ⊔
          map₂ (mulB {x0, x1}) L' PRt) :=
        isSubcx_cone (by simp) le_rfl hL'd hPRoff hPRt_le hP1c hPRc (pathCx_subcx χ _ hRt) f
          (fun w hw ↦ hfL ▸ mem_map_of_mem hw) (fun w hw T hT ↦ hD0A T hT w hw) hA2'
      have hblock := bound_blockSpC (χ := χ) (C := {x0, x1}) (B := {x0, x1}) subset_rfl
        (W := dimerSp x0 x1 ⊓ LinearMap.ker f) (W' := L') hK'd (hL'd.trans (dsp_le_inSp _))
        hdKL (P := PRt) (P' := ⊥) hPRtoff bot_le hPRtg hA'g hA'c
        (fun w hw T hT ↦ by
          rw [hpair w (hK'd hw) T hT]
          have : ctr χ {x0, x1} {x0} w = 0 := (mem_inf.mp hw).2
          rw [this, map_zero, LinearMap.zero_apply, zero_add]
          exact mem_sup_left (mem_sup_left (hsecond w (hK'd hw) T hT)))
        (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hP1off)
          (le_comap_secCut_of_offSp (by simp) hDx0off))
          (map₂_le_comap_secCut hL'd (hPRtoff.trans (offSp_mono Finset.sdiff_subset))
            fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) IHRt.1
      have htot : P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR ⊔
          map₂ (mulB {x0, x1}) (dimerSp x0 x1) PRt =
          (P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR ⊔ map₂ (mulB {x0, x1}) L' PRt) ⊔
            map₂ (mulB {x0, x1}) (dimerSp x0 x1 ⊓ LinearMap.ker f) PRt := by
        conv_lhs => rw [← hsup, map₂_sup_left]
        ac_rfl
      rw [htot]
      simp only [Finset.card_singleton, mul_one, hcard2] at hcone hblock
      exact Bound.trans (le_sup_left.trans le_sup_left) hA'g
        (hA'g.sup (graded_map₂ hK'd hPRtg)) le_sup_left
        (hcone.mono (by simp only [wsum_cons]; omega))
        (hblock.mono (by simp only [wsum_cons]; omega))
    · -- position `x₁` is zero or weak: two blocks
      have hwt1' : wt (χ x1) ≤ 1 := wt_le_one_of_not_strong hs
      have hPRoff0 : PR ≤ offSp {x0} := hPRoff.trans (offSp_mono (by simp))
      have hAg : Graded (P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR) :=
        hP1g.sup (graded_map₂ le_rfl hPRg)
      have hAc : IsSubcx χ (P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR) :=
        isSubcx_block le_rfl hPRoff0 hP1c hPRc fun w hw T hT ↦ mem_sup_left (hD0A T hT w hw)
      have hb1 := bound_blockSpC (χ := χ) (C := {x0}) (B := {x0}) subset_rfl (W := dsp {x0})
        (W' := ⊥) le_rfl bot_le disjoint_bot_right (P := PR) (P' := ⊥) (A := P1)
        hPRoff0 bot_le hPRg hP1g hP1c (fun w hw T hT ↦ hD0A T hT w hw)
        (fun w _ T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _)
        (le_comap_secCut_of_offSp (Finset.mem_singleton_self x0) hP1off) IHR.1
      have hb2 := bound_blockSpC (χ := χ) (C := {x0, x1}) (B := {x0, x1}) subset_rfl
        (W := dimerSp x0 x1) (W' := ⊥) (dimerSp_le hx01) bot_le disjoint_bot_right
        (P := PRt) (P' := ⊥) (A := P1 ⊔ map₂ (mulB {x0}) (dsp {x0}) PR) hPRtoff bot_le hPRtg
        hAg hAc
        (fun w hw T hT ↦ by
          rw [hpair w (dimerSp_le hx01 hw) T hT]
          exact add_mem (mem_sup_right
              (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hx01 hw)) (hPRt_le hT)))
            (mem_sup_left (hsecond w (dimerSp_le hx01 hw) T hT)))
        (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (le_comap_secCut_of_offSp (by simp) hP1off)
          (le_comap_secCut_of_offSp (by simp) hDx0off)) IHRt.1
      simp only [Finset.card_singleton, mul_one, hcard2] at hb1 hb2
      exact Bound.trans le_sup_left hAg (hAg.sup (graded_map₂ (dimerSp_le hx01) hPRtg))
        le_sup_left (hb1.mono (by simp only [wsum_cons]; omega))
        (hb2.mono (by simp only [wsum_cons]; omega))

end Step1

theorem map₂_dsp_le_offSp {B : Finset α} {z : α} {W P : Submodule F (Ch F α)}
    (hW : W ≤ dsp B) (hz : z ∉ B) (hP : P ≤ offSp {z}) : map₂ (mulB B) W P ≤ offSp {z} :=
  map₂_le_offSp (hW.trans (dsp_le_inSp B)) hP (Finset.disjoint_singleton_right.mpr hz)

section Step2

variable [CharP F 2] (χ : Fnl F α)

set_option maxHeartbeats 1000000 in
/-- The quotient `Y = P₀ / S₁` in Step 2 of the proof of Proposition 3.3, for a path
`x₀ x₁ x₂ ⋯` with `χ_{x₀} ≠ 0`: Cases 1–3 of the paper. -/
theorem paths_quotY (x0 x1 x2 : α) (rest : List α) (hL : (x0 :: x1 :: x2 :: rest).Nodup)
    (IH : ∀ L' : List α, L'.length < rest.length + 3 → L'.Nodup → PathRes χ L')
    (h0 : χ x0 ≠ 0) :
    Bound χ (pathCx (x0 :: x1 :: x2 :: rest))
        (pathCx (x2 :: rest) ⊔ map₂ (mulB {x0}) (dsp {x0}) (pathCx (x2 :: rest)))
        (wsum χ (x0 :: x1 :: x2 :: rest)) ∧
      ((∀ x ∈ x0 :: x1 :: x2 :: rest, χ x ≠ 0) → (∃ x ∈ x0 :: x1 :: x2 :: rest, IsWeak (χ x)) →
        Bound χ (pathCx (x0 :: x1 :: x2 :: rest))
          (pathCx (x2 :: rest) ⊔ map₂ (mulB {x0}) (dsp {x0}) (pathCx (x2 :: rest)))
          (wsum χ (x0 :: x1 :: x2 :: rest) + 1)) := by
  obtain ⟨hx01, hx0R, hx1R, hx0r, hx1r, h1, hR, hr⟩ := nodup_facts hL
  obtain ⟨hx12, -, hx2r, hx1rt, hx2rt, -, -, hrt⟩ := nodup_facts h1
  have hx02 : x0 ≠ x2 := fun e ↦ hx0R (e ▸ List.mem_cons_self)
  have hx0rt : x0 ∉ rest.tail := fun e ↦ hx0r (List.mem_of_mem_tail e)
  simp only [List.tail_cons] at hx0r hx1r hr
  have IHR := IH (x2 :: rest) (by simp) hR
  have IHr := IH rest (by omega) hr
  have IHrt := IH rest.tail (by simp; omega) hrt
  have hPL : (pathCx (x0 :: x1 :: x2 :: rest) : Submodule F (Ch F α)) =
      (pathCx (x2 :: rest) ⊔ map₂ (mulB {x0}) (dsp {x0}) (pathCx (x2 :: rest))) ⊔
      map₂ (mulB {x1}) (dsp {x1}) (pathCx rest) ⊔
      map₂ (mulB {x0, x1}) (dimerSp x0 x1) (pathCx rest) ⊔
      map₂ (mulB {x1, x2}) (dimerSp x1 x2) (pathCx rest.tail) := by
    rw [pathCx_cons_cons x0 x1 (x2 :: rest), pathCx_cons_cons x1 x2 rest, List.tail_cons]
    ac_rfl
  have hwL : wsum χ (x0 :: x1 :: x2 :: rest) =
      wt (χ x0) + wt (χ x1) + wt (χ x2) + wsum χ rest := by
    simp only [wsum_cons]; omega
  set PR : Submodule F (Ch F α) := pathCx (x2 :: rest) with hPR_def
  set P3 : Submodule F (Ch F α) := pathCx rest with hP3_def
  set P4 : Submodule F (Ch F α) := pathCx rest.tail with hP4_def
  set S1 : Submodule F (Ch F α) := PR ⊔ map₂ (mulB {x0}) (dsp {x0}) PR with hS1_def
  -- supports
  have hPRoff0 : PR ≤ offSp {x0} := pathCx_le_offSp (by simpa using hx0R)
  have hPRoff1 : PR ≤ offSp {x1} := pathCx_le_offSp (by simpa using hx1R)
  have hS1off1 : S1 ≤ offSp {x1} :=
    sup_le hPRoff1 (map₂_dsp_le_offSp le_rfl (by simpa using hx01.symm) hPRoff1)
  have hP3off : P3 ≤ offSp {x0, x1, x2} := pathCx_le_offSp (by simp [hx0r, hx1r, hx2r])
  have hP4off : P4 ≤ offSp {x0, x1, x2} := pathCx_le_offSp (by simp [hx0rt, hx1rt, hx2rt])
  have hP3off01 : P3 ≤ offSp {x0, x1} := hP3off.trans (offSp_mono (by intro z; simp; tauto))
  have hP3off0 : P3 ≤ offSp {x0} := hP3off.trans (offSp_mono (by simp))
  have hP3off1 : P3 ≤ offSp {x1} := hP3off.trans (offSp_mono (by simp))
  have hP3off2 : P3 ≤ offSp {x2} := hP3off.trans (offSp_mono (by simp))
  have hP4off12 : P4 ≤ offSp {x1, x2} := hP4off.trans (offSp_mono (by intro z; simp; tauto))
  have hP3le : P3 ≤ PR := pathCx_tail_le x2 rest
  have hP4le : P4 ≤ P3 := pathCx_tail_le_self rest
  have hD2 : map₂ (mulB {x2}) (dsp {x2}) P4 ≤ PR := pathCx_single_le x2 rest
  have hPRg : Graded PR := pathCx_graded _ hR
  have hP3g : Graded P3 := pathCx_graded _ hr
  have hP4g : Graded P4 := pathCx_graded _ hrt
  have hPRc : IsSubcx χ PR := pathCx_subcx χ _ hR
  have hP3c : IsSubcx χ P3 := pathCx_subcx χ _ hr
  have hP4c : IsSubcx χ P4 := pathCx_subcx χ _ hrt
  have hS1g : Graded S1 := hPRg.sup (graded_map₂ le_rfl hPRg)
  have hS1c : IsSubcx χ S1 := isSubcx_block le_rfl hPRoff0 hPRc hPRc fun w hw T hT ↦
    mem_sup_left (by rw [mulB_single_bd χ hw (hPRoff0 hT)]; exact smul_mem _ _ hT)
  have hcard01 : ({x0, x1} : Finset α).card = 2 := Finset.card_pair hx01
  have hcard12 : ({x1, x2} : Finset α).card = 2 := Finset.card_pair hx12
  have hcard01' : ({x0, x1} : Finset α).card = ({x1} : Finset α).card + 1 := by
    rw [hcard01, Finset.card_singleton]
  have hcard12' : ({x1, x2} : Finset α).card = ({x1} : Finset α).card + 1 := by
    rw [hcard12, Finset.card_singleton]
  have hx2n01 : x2 ∉ ({x0, x1} : Finset α) := by simp [hx02.symm, hx12.symm]
  have hx0n1 : x0 ∉ ({x1} : Finset α) := by simpa using hx01
  have hx2n1 : x2 ∉ ({x1} : Finset α) := by simpa using hx12.symm
  -- boundaries
  have hzero : ∀ {B : Finset α} (M : Submodule F (Ch F α)) (w T : Ch F α),
      T ∈ (⊥ : Submodule F (Ch F α)) → mulB B w T ∈ M :=
    fun _ w T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _
  have hU1 : ∀ w ∈ (dsp {x1} : Submodule F (Ch F α)), ∀ T ∈ P3, mulB {x1} (bd χ w) T ∈ S1 :=
    fun w hw T hT ↦ by
      rw [mulB_single_bd χ hw (hP3off1 hT)]; exact mem_sup_left (smul_mem _ _ (hP3le hT))
  have hpair01 : ∀ w ∈ (dsp {x0, x1} : Submodule F (Ch F α)), ∀ T ∈ P3,
      mulB {x0, x1} (bd χ w) T = mulB {x0} (ctr χ {x0, x1} {x0} w) T +
        mulB {x1} (ctr χ {x0, x1} {x1} w) T :=
    fun w hw T hT ↦ mulB_pair_bd χ hx01 hw (hP3off01 hT)
  have hpair12 : ∀ w ∈ (dsp {x1, x2} : Submodule F (Ch F α)), ∀ T ∈ P4,
      mulB {x1, x2} (bd χ w) T = mulB {x1} (ctr χ {x1, x2} {x1} w) T +
        mulB {x2} (ctr χ {x1, x2} {x2} w) T :=
    fun w hw T hT ↦ mulB_pair_bd χ hx12 hw (hP4off12 hT)
  have h01_0 : ∀ w ∈ (dsp {x0, x1} : Submodule F (Ch F α)), ∀ T ∈ P3,
      mulB {x0} (ctr χ {x0, x1} {x0} w) T ∈ S1 :=
    fun w hw T hT ↦ mem_sup_right (apply_mem_map₂ _ (ctr_pair_mem χ hw) (hP3le hT))
  have h12_2 : ∀ w ∈ (dsp {x1, x2} : Submodule F (Ch F α)), ∀ T ∈ P4,
      mulB {x2} (ctr χ {x1, x2} {x2} w) T ∈ S1 :=
    fun w hw T hT ↦ mem_sup_left (hD2 (apply_mem_map₂ _ (ctr_pair_mem χ hw) hT))
  have h12_1 : ∀ w ∈ (dsp {x1, x2} : Submodule F (Ch F α)), ∀ T ∈ P4,
      mulB {x1} (ctr χ {x1, x2} {x1} w) T ∈ map₂ (mulB {x1}) (dsp {x1}) P3 :=
    fun w hw T hT ↦ apply_mem_map₂ _ (ctr_pair_mem χ hw) (hP4le hT)
  have hD1off0 : map₂ (mulB {x1}) (dsp {x1}) P3 ≤ offSp {x0} :=
    map₂_dsp_le_offSp le_rfl hx0n1 hP3off0
  have hD1off2 : map₂ (mulB {x1}) (dsp {x1}) P3 ≤ offSp {x2} :=
    map₂_dsp_le_offSp le_rfl hx2n1 hP3off2
  have hwt0 := wt_le (χ x0)
  have hwt1 := wt_le (χ x1)
  have hwt2 := wt_le (χ x2)
  have hwr := wsum_le_tail χ rest
  by_cases hs0 : IsStrong (χ x0)
  · -- Case 1: `x₀` strong
    have hwt0' := wt_of_strong hs0
    have hwrt := wsum_le_tail χ rest
    set f0 := ctr χ {x0, x1} {x1} with hf0_def
    have hsurj := dimerSp_map_ctr_right χ hx01 hs0
    obtain ⟨L0, hL0B, hsup0, hdK0, hdL0, hmap0⟩ := exists_split f0 (dimerSp x0 x1)
    set K0 := dimerSp x0 x1 ⊓ LinearMap.ker f0 with hK0_def
    have hL0d : L0 ≤ dsp {x0, x1} := hL0B.trans (dimerSp_le hx01)
    have hK0d : K0 ≤ dsp {x0, x1} := inf_le_left.trans (dimerSp_le hx01)
    have hfL0 : L0.map f0 = dsp {x1} := hmap0.trans hsurj
    have hA2a : ∀ w ∈ L0, ∀ T ∈ P3,
        mulB {x0, x1} (bd χ w) T - mulB {x1} (f0 w) T ∈ S1 := by
      intro w hw T hT
      rw [hpair01 w (hL0d hw) T hT, add_sub_cancel_right]
      exact h01_0 w (hL0d hw) T hT
    -- `E₀ = 𝒰 + L₀ ⊗ P₃` is the cone of an isomorphism
    have hcone0 := bound_coneSpC (χ := χ) (C := {x0, x1}) (B1 := {x1}) (B2 := {x0, x1})
      (by simp) subset_rfl hcard01' (W1 := dsp {x1}) (W2 := L0) (W1' := ⊥) (W2' := ⊥) le_rfl
      hL0d bot_le bot_le disjoint_bot_right disjoint_bot_right f0 hdL0 hfL0 (P1 := P3)
      (P2 := P3) (A := S1) hP3off01 le_rfl hP3g hP3g hS1g hS1c hU1 hA2a
      (le_comap_secCut_of_offSp (by simp) hS1off1)
      (le_comap_secCut_of_offSp (by simp) hS1off1)
      (bound_self χ P3 (wsum χ (x0 :: x1 :: x2 :: rest) + 1))
    have hA1g : Graded (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 ⊔ map₂ (mulB {x0, x1}) L0 P3) :=
      graded_sup3 hS1g (graded_map₂ le_rfl hP3g) (graded_map₂ hL0d hP3g)
    have hA1c : IsSubcx χ (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 ⊔
        map₂ (mulB {x0, x1}) L0 P3) :=
      isSubcx_cone (by simp) le_rfl hL0d hP3off01 le_rfl hS1c hP3c hP3c f0
        (fun w hw ↦ hfL0 ▸ mem_map_of_mem hw) hU1 hA2a
    set A1 := S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 ⊔ map₂ (mulB {x0, x1}) L0 P3 with hA1_def
    have hK0bd : ∀ w ∈ K0, ∀ T ∈ P3, mulB {x0, x1} (bd χ w) T ∈ A1 := by
      intro w hw T hT
      rw [hpair01 w (hK0d hw) T hT,
        show f0 w = 0 from LinearMap.mem_ker.mp (mem_inf.mp hw).2, map_zero,
        LinearMap.zero_apply, add_zero]
      exact mem_sup_left (mem_sup_left (h01_0 w (hK0d hw) T hT))
    have hblockK := bound_blockSpC (χ := χ) (C := {x0, x1}) (B := {x0, x1}) subset_rfl
      (W := K0) (W' := L0) hK0d (hL0d.trans (dsp_le_inSp _)) hdK0 (P := P3) (P' := ⊥)
      hP3off01 bot_le hP3g hA1g hA1c hK0bd (fun w _ T hT ↦ hzero _ w T hT)
      (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
        (le_comap_secCut_of_offSp (by simp) hD1off0))
        (map₂_le_comap_secCut hL0d (hP3off01.trans (offSp_mono Finset.sdiff_subset))
          fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) IHr.1
    have hA2g : Graded (A1 ⊔ map₂ (mulB {x0, x1}) K0 P3) := hA1g.sup (graded_map₂ hK0d hP3g)
    have hA2c : IsSubcx χ (A1 ⊔ map₂ (mulB {x0, x1}) K0 P3) :=
      isSubcx_block hK0d hP3off01 hA1c hP3c fun w hw T hT ↦ mem_sup_left (hK0bd w hw T hT)
    set A2 := A1 ⊔ map₂ (mulB {x0, x1}) K0 P3 with hA2_def
    have hA1A2 : A1 ≤ A2 := le_sup_left
    have hS1A2 : S1 ≤ A2 := (le_sup_left.trans le_sup_left).trans hA1A2
    have hL0off2 : map₂ (mulB {x0, x1}) L0 P3 ≤ offSp {x2} :=
      map₂_dsp_le_offSp hL0d hx2n01 hP3off2
    have hK0off2 : map₂ (mulB {x0, x1}) K0 P3 ≤ offSp {x2} :=
      map₂_dsp_le_offSp hK0d hx2n01 hP3off2
    simp only [Finset.card_singleton, mul_one, hcard01] at hcone0 hblockK
    have hb2 : Bound χ A2 S1 (wsum χ (x0 :: x1 :: x2 :: rest) + 1) :=
      Bound.trans (le_sup_left.trans le_sup_left) hA1g hA2g hA1A2 (hcone0.mono (by omega))
        (hblockK.mono (by omega))
    have htot : (pathCx (x0 :: x1 :: x2 :: rest) : Submodule F (Ch F α)) =
        A2 ⊔ map₂ (mulB {x1, x2}) (dimerSp x1 x2) P4 := by
      rw [hPL, ← hsup0, map₂_sup_left, hA2_def, hA1_def]
      simp only [sup_assoc, sup_comm]
    -- the last block `B₁₂ ⊗ P₄`, for any bound on `P₄`
    have key : ∀ c t, Bound χ P4 ⊥ c → t ≤ c + 12 → t ≤ wsum χ (x0 :: x1 :: x2 :: rest) + 1 →
        Bound χ (pathCx (x0 :: x1 :: x2 :: rest)) S1 t := by
      intro c t hc ht1 ht2
      have hblock12 := bound_blockSpC (χ := χ) (C := {x1, x2}) (B := {x1, x2}) subset_rfl
        (W := dimerSp x1 x2) (W' := ⊥) (dimerSp_le hx12) bot_le disjoint_bot_right (P := P4)
        (P' := ⊥) hP4off12 bot_le hP4g hA2g hA2c
        (fun w hw T hT ↦ by
          rw [hpair12 w (dimerSp_le hx12 hw) T hT]
          exact add_mem
            (hA1A2 (mem_sup_left (mem_sup_right (h12_1 w (dimerSp_le hx12 hw) T hT))))
            (hS1A2 (h12_2 w (dimerSp_le hx12 hw) T hT)))
        (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hD1off2))
          (le_comap_secCut_of_offSp (by simp) hL0off2))
          (le_comap_secCut_of_offSp (by simp) hK0off2)) hc
      simp only [hcard12] at hblock12
      rw [htot]
      exact Bound.trans hS1A2 hA2g (hA2g.sup (graded_map₂ (dimerSp_le hx12) hP4g)) le_sup_left
        (hb2.mono ht2) (hblock12.mono (by omega))
    refine ⟨key _ _ IHrt.1 (by omega) (by omega), fun hnz ⟨y, hy, hyw⟩ ↦ ?_⟩
    by_cases hyt : y ∈ rest.tail
    · exact key _ _ (IHrt.2.2 (fun x hx ↦ hnz x (by simp [List.mem_of_mem_tail hx]))
        ⟨y, hyt, hyw⟩) (by omega) le_rfl
    · have hwy := wt_of_weak hyw
      have : wsum χ (x0 :: x1 :: x2 :: rest) ≤ wsum χ rest.tail + 10 := by
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        have := wsum_le_tail_add_one_of_weak χ hyw rest hy hyt
        omega
      exact key _ _ IHrt.1 (by omega) le_rfl
  · have hweak0 : IsWeak (χ x0) := by
      rcases trichotomy (χ x0) with h | h | h
      · exact absurd h h0
      · exact h
      · exact absurd h hs0
    have hwt0' := wt_of_weak hweak0
    suffices hY : Bound χ (pathCx (x0 :: x1 :: x2 :: rest)) S1
        (wsum χ (x0 :: x1 :: x2 :: rest) + 1) from
      ⟨hY.mono (by omega), fun _ _ ↦ hY⟩
    by_cases hs2 : IsStrong (χ x2)
    · -- Case 3: `x₀` weak, `x₂` strong
      have hwt2' := wt_of_strong hs2
      have hwrt := wsum_le_tail χ rest
      set f0 := ctr χ {x0, x1} {x1} with hf0_def
      set I0 : Submodule F (Ch F α) := (dimerSp x0 x1).map f0 with hI0_def
      have hI0 : I0 ≤ dsp {x1} := by
        rw [hI0_def, map_le_iff_le_comap]; intro w hw; exact ctr_pair_mem χ (dimerSp_le hx01 hw)
      obtain ⟨L0, hL0B, hsup0, hdK0, hdL0, hmap0⟩ := exists_split f0 (dimerSp x0 x1)
      rw [← hI0_def] at hmap0
      set K0 := dimerSp x0 x1 ⊓ LinearMap.ker f0 with hK0_def
      have hL0d : L0 ≤ dsp {x0, x1} := hL0B.trans (dimerSp_le hx01)
      have hK0d : K0 ≤ dsp {x0, x1} := inf_le_left.trans (dimerSp_le hx01)
      have hA2a : ∀ w ∈ L0, ∀ T ∈ P3,
          mulB {x0, x1} (bd χ w) T - mulB {x1} (f0 w) T ∈ S1 := by
        intro w hw T hT
        rw [hpair01 w (hL0d hw) T hT, add_sub_cancel_right]
        exact h01_0 w (hL0d hw) T hT
      have hcone0 := bound_coneSpC (χ := χ) (C := {x0, x1}) (B1 := {x1}) (B2 := {x0, x1})
        (by simp) subset_rfl hcard01' (W1 := I0) (W2 := L0) (W1' := ⊥) (W2' := ⊥) hI0 hL0d
        bot_le bot_le disjoint_bot_right disjoint_bot_right f0 hdL0 hmap0 (P1 := P3) (P2 := P3)
        (A := S1) hP3off01 le_rfl hP3g hP3g hS1g hS1c (fun w hw T hT ↦ hU1 w (hI0 hw) T hT)
        hA2a (le_comap_secCut_of_offSp (by simp) hS1off1)
        (le_comap_secCut_of_offSp (by simp) hS1off1)
        (bound_self χ P3 (wsum χ (x0 :: x1 :: x2 :: rest) + 1))
      have hA1g : Graded (S1 ⊔ map₂ (mulB {x1}) I0 P3 ⊔ map₂ (mulB {x0, x1}) L0 P3) :=
        graded_sup3 hS1g (graded_map₂ hI0 hP3g) (graded_map₂ hL0d hP3g)
      have hA1c : IsSubcx χ (S1 ⊔ map₂ (mulB {x1}) I0 P3 ⊔ map₂ (mulB {x0, x1}) L0 P3) :=
        isSubcx_cone (by simp) hI0 hL0d hP3off01 le_rfl hS1c hP3c hP3c f0
          (fun w hw ↦ hmap0 ▸ mem_map_of_mem hw) (fun w hw T hT ↦ hU1 w (hI0 hw) T hT) hA2a
      set A1 := S1 ⊔ map₂ (mulB {x1}) I0 P3 ⊔ map₂ (mulB {x0, x1}) L0 P3 with hA1_def
      have hK0bd : ∀ w ∈ K0, ∀ T ∈ P3, mulB {x0, x1} (bd χ w) T ∈ A1 := by
        intro w hw T hT
        rw [hpair01 w (hK0d hw) T hT,
          show f0 w = 0 from LinearMap.mem_ker.mp (mem_inf.mp hw).2, map_zero,
          LinearMap.zero_apply, add_zero]
        exact mem_sup_left (mem_sup_left (h01_0 w (hK0d hw) T hT))
      have hI0off0 : map₂ (mulB {x1}) I0 P3 ≤ offSp {x0} := map₂_dsp_le_offSp hI0 hx0n1 hP3off0
      have hblockK := bound_blockSpC (χ := χ) (C := {x0, x1}) (B := {x0, x1}) subset_rfl
        (W := K0) (W' := L0) hK0d (hL0d.trans (dsp_le_inSp _)) hdK0 (P := P3) (P' := ⊥)
        hP3off01 bot_le hP3g hA1g hA1c hK0bd (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hI0off0))
          (map₂_le_comap_secCut hL0d (hP3off01.trans (offSp_mono Finset.sdiff_subset))
            fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) IHr.1
      have hA2g : Graded (A1 ⊔ map₂ (mulB {x0, x1}) K0 P3) := hA1g.sup (graded_map₂ hK0d hP3g)
      have hA2c : IsSubcx χ (A1 ⊔ map₂ (mulB {x0, x1}) K0 P3) :=
        isSubcx_block hK0d hP3off01 hA1c hP3c fun w hw T hT ↦ mem_sup_left (hK0bd w hw T hT)
      set A2 := A1 ⊔ map₂ (mulB {x0, x1}) K0 P3 with hA2_def
      have hA1A2 : A1 ≤ A2 := le_sup_left
      have hS1A2 : S1 ≤ A2 := (le_sup_left.trans le_sup_left).trans hA1A2
      -- the contraction at `x₂` onto `D₁`, and a lift `J` of `D₁ / I₀`
      set f2 := ctr χ {x1, x2} {x1} with hf2_def
      have hsurj2 := dimerSp_map_ctr_left χ hx12 hs2
      obtain ⟨L2, hL2B, hsup2, hdK2, hdL2, hdJI, hcover⟩ :=
        exists_split_rel f2 (dimerSp x1 x2) I0
      set K2 := dimerSp x1 x2 ⊓ I0.comap f2 with hK2_def
      set J := L2.map f2 with hJ_def
      have hL2d : L2 ≤ dsp {x1, x2} := hL2B.trans (dimerSp_le hx12)
      have hK2d : K2 ≤ dsp {x1, x2} := inf_le_left.trans (dimerSp_le hx12)
      have hJ : J ≤ dsp {x1} := by
        rw [hJ_def, map_le_iff_le_comap]; intro w hw; exact ctr_pair_mem χ (hL2d hw)
      have hD1eq : (dsp {x1} : Submodule F (Ch F α)) = I0 ⊔ J := by
        apply le_antisymm
        · rw [← hsurj2]; exact hcover.trans (le_of_eq (sup_comm _ _))
        · exact sup_le hI0 hJ
      have hA2b : ∀ w ∈ L2, ∀ T ∈ P4,
          mulB {x1, x2} (bd χ w) T - mulB {x1} (f2 w) T ∈ A2 := by
        intro w hw T hT
        rw [hpair12 w (hL2d hw) T hT, add_sub_cancel_left]
        exact hS1A2 (h12_2 w (hL2d hw) T hT)
      have hJ1 : ∀ w ∈ J, ∀ T ∈ P3, mulB {x1} (bd χ w) T ∈ A2 :=
        fun w hw T hT ↦ hS1A2 (hU1 w (hJ hw) T hT)
      have hC : ({x1, x2} : Finset α) ⊆ {x0, x1, x2} := by intro z; simp; tauto
      have hne01 : ({x0, x1} : Finset α) ∩ {x0, x1, x2} ≠ {x1} := by
        intro h
        have : x0 ∈ ({x0, x1} : Finset α) ∩ {x0, x1, x2} := by simp
        rw [h, Finset.mem_singleton] at this
        exact hx01 this
      have hL0off2 : map₂ (mulB {x0, x1}) L0 P3 ≤ offSp {x2} :=
        map₂_dsp_le_offSp hL0d hx2n01 hP3off2
      have hK0off2 : map₂ (mulB {x0, x1}) K0 P3 ≤ offSp {x2} :=
        map₂_dsp_le_offSp hK0d hx2n01 hP3off2
      have hI0off2 : map₂ (mulB {x1}) I0 P3 ≤ offSp {x2} := map₂_dsp_le_offSp hI0 hx2n1 hP3off2
      have hP3offC : ∀ B' : Finset α, P3 ≤ offSp ({x0, x1, x2} \ B') :=
        fun _ ↦ hP3off.trans (offSp_mono Finset.sdiff_subset)
      have hconeJ := bound_coneSpC (χ := χ) (C := {x0, x1, x2}) (B1 := {x1}) (B2 := {x1, x2})
        (by simp) hC hcard12' (W1 := J) (W2 := L2) (W1' := I0) (W2' := ⊥) hJ hL2d
        (hI0.trans (dsp_le_inSp _)) bot_le hdJI disjoint_bot_right f2 hdL2 rfl (P1 := P3)
        (P2 := P4) (A := A2) hP3off hP4le hP3g hP4g hA2g hA2c hJ1 hA2b
        (sup_le (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hI0off2))
          (le_comap_secCut_of_offSp (by simp) hL0off2))
          (le_comap_secCut_of_offSp (by simp) hK0off2))
        (sup_le (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (map₂_le_comap_secCut hI0 (hP3offC _) fun _ ↦ map₂_le_map₂ le_rfl le_top))
          (map₂_le_comap_secCut hL0d (hP3offC _) fun h ↦ absurd h hne01))
          (map₂_le_comap_secCut hK0d (hP3offC _) fun h ↦ absurd h hne01))
        IHr.2.1
      have hA3g : Graded (A2 ⊔ map₂ (mulB {x1}) J P3 ⊔ map₂ (mulB {x1, x2}) L2 P4) :=
        graded_sup3 hA2g (graded_map₂ hJ hP3g) (graded_map₂ hL2d hP4g)
      have hA3c : IsSubcx χ (A2 ⊔ map₂ (mulB {x1}) J P3 ⊔ map₂ (mulB {x1, x2}) L2 P4) :=
        isSubcx_cone (by simp) hJ hL2d (hP3off.trans (offSp_mono hC)) hP4le hA2c hP3c hP4c f2
          (fun w hw ↦ mem_map_of_mem hw) hJ1 hA2b
      set A3 := A2 ⊔ map₂ (mulB {x1}) J P3 ⊔ map₂ (mulB {x1, x2}) L2 P4 with hA3_def
      have hA2A3 : A2 ≤ A3 := le_sup_left.trans le_sup_left
      have hK2bd : ∀ w ∈ K2, ∀ T ∈ P4, mulB {x1, x2} (bd χ w) T ∈ A3 := by
        intro w hw T hT
        rw [hpair12 w (hK2d hw) T hT]
        have hfw : f2 w ∈ I0 := (mem_inf.mp hw).2
        exact add_mem
          (hA2A3 (hA1A2 (mem_sup_left (mem_sup_right (apply_mem_map₂ _ hfw (hP4le hT))))))
          (hA2A3 (hS1A2 (h12_2 w (hK2d hw) T hT)))
      have hJoff2 : map₂ (mulB {x1}) J P3 ≤ offSp {x2} := map₂_dsp_le_offSp hJ hx2n1 hP3off2
      have hblock2 := bound_blockSpC (χ := χ) (C := {x1, x2}) (B := {x1, x2}) subset_rfl
        (W := K2) (W' := L2) hK2d (hL2d.trans (dsp_le_inSp _)) hdK2 (P := P4) (P' := ⊥)
        hP4off12 bot_le hP4g hA3g hA3c hK2bd (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (sup_le (sup_le (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hI0off2))
          (le_comap_secCut_of_offSp (by simp) hL0off2))
          (le_comap_secCut_of_offSp (by simp) hK0off2))
          (le_comap_secCut_of_offSp (by simp) hJoff2))
          (map₂_le_comap_secCut hL2d (hP4off12.trans (offSp_mono Finset.sdiff_subset))
            fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top)))
        IHrt.1
      have htot : (pathCx (x0 :: x1 :: x2 :: rest) : Submodule F (Ch F α)) =
          A3 ⊔ map₂ (mulB {x1, x2}) K2 P4 := by
        rw [hPL, ← hsup0, ← hsup2, hD1eq, map₂_sup_left, map₂_sup_left, map₂_sup_left, hA3_def,
          hA2_def, hA1_def]
        ac_rfl
      rw [htot]
      simp only [Finset.card_singleton, mul_one, hcard01] at hcone0 hblockK
      simp only [Finset.card_singleton, mul_one, hcard12] at hconeJ hblock2
      have b2 : Bound χ A2 S1 (wsum χ (x0 :: x1 :: x2 :: rest) + 1) :=
        Bound.trans (le_sup_left.trans le_sup_left) hA1g hA2g hA1A2 (hcone0.mono (by omega))
          (hblockK.mono (by omega))
      have b3 : Bound χ A3 S1 (wsum χ (x0 :: x1 :: x2 :: rest) + 1) :=
        Bound.trans hS1A2 hA2g hA3g hA2A3 b2 (hconeJ.mono (by omega))
      exact Bound.trans (hS1A2.trans hA2A3) hA3g (hA3g.sup (graded_map₂ hK2d hP4g)) le_sup_left
        b3 (hblock2.mono (by omega))
    · -- Case 2: `x₀` weak, `x₂` zero or weak
      have hwt2' := wt_le_one_of_not_strong hs2
      have hbU := bound_blockSpC (χ := χ) (C := {x1}) (B := {x1}) subset_rfl (W := dsp {x1})
        (W' := ⊥) le_rfl bot_le disjoint_bot_right (P := P3) (P' := ⊥) (A := S1) hP3off1 bot_le
        hP3g hS1g hS1c hU1 (fun w _ T hT ↦ hzero _ w T hT)
        (le_comap_secCut_of_offSp (Finset.mem_singleton_self x1) hS1off1) IHr.1
      have hAUg : Graded (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3) :=
        hS1g.sup (graded_map₂ le_rfl hP3g)
      have hAUc : IsSubcx χ (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3) :=
        isSubcx_block le_rfl hP3off1 hS1c hP3c fun w hw T hT ↦ mem_sup_left (hU1 w hw T hT)
      have hV1 : ∀ w ∈ dimerSp x0 x1, ∀ T ∈ P3, mulB {x0, x1} (bd χ w) T ∈
          S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 := fun w hw T hT ↦ by
        rw [hpair01 w (dimerSp_le hx01 hw) T hT]
        exact add_mem (mem_sup_left (h01_0 w (dimerSp_le hx01 hw) T hT))
          (mem_sup_right (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hx01 hw)) hT))
      have hbV := bound_blockSpC (χ := χ) (C := {x0, x1}) (B := {x0, x1}) subset_rfl
        (W := dimerSp x0 x1) (W' := ⊥) (dimerSp_le hx01) bot_le disjoint_bot_right (P := P3)
        (P' := ⊥) hP3off01 bot_le hP3g hAUg hAUc hV1 (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hD1off0)) IHr.1
      have hAVg : Graded (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 ⊔
          map₂ (mulB {x0, x1}) (dimerSp x0 x1) P3) :=
        hAUg.sup (graded_map₂ (dimerSp_le hx01) hP3g)
      have hAVc : IsSubcx χ (S1 ⊔ map₂ (mulB {x1}) (dsp {x1}) P3 ⊔
          map₂ (mulB {x0, x1}) (dimerSp x0 x1) P3) :=
        isSubcx_block (dimerSp_le hx01) hP3off01 hAUc hP3c fun w hw T hT ↦
          mem_sup_left (hV1 w hw T hT)
      have hbW := bound_blockSpC (χ := χ) (C := {x1, x2}) (B := {x1, x2}) subset_rfl
        (W := dimerSp x1 x2) (W' := ⊥) (dimerSp_le hx12) bot_le disjoint_bot_right (P := P4)
        (P' := ⊥) hP4off12 bot_le hP4g hAVg hAVc
        (fun w hw T hT ↦ by
          rw [hpair12 w (dimerSp_le hx12 hw) T hT]
          exact add_mem (mem_sup_left (mem_sup_right (h12_1 w (dimerSp_le hx12 hw) T hT)))
            (mem_sup_left (mem_sup_left (h12_2 w (dimerSp_le hx12 hw) T hT))))
        (fun w _ T hT ↦ hzero _ w T hT)
        (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off1)
          (le_comap_secCut_of_offSp (by simp) hD1off2))
          (le_comap_secCut_of_offSp (by simp)
            (map₂_dsp_le_offSp (dimerSp_le hx01) hx2n01 hP3off2))) IHrt.1
      simp only [Finset.card_singleton, mul_one, hcard01, hcard12] at hbU hbV hbW
      rw [hPL]
      refine Bound.trans (le_sup_left.trans le_sup_left) hAVg
        (hAVg.sup (graded_map₂ (dimerSp_le hx12) hP4g)) le_sup_left
        (Bound.trans le_sup_left hAUg hAVg le_sup_left (hbU.mono (by omega))
          (hbV.mono (by omega))) (hbW.mono (by omega))

/-- **Step 2** of the proof of Proposition 3.3. -/
theorem paths_step2 (L : List α) (hL : L.Nodup)
    (IH : ∀ L' : List α, L'.length < L.length → L'.Nodup → PathRes χ L')
    (hq : Bound χ (pathCx L) (pathCx L.tail) (wsum χ L + 2)) :
    Bound χ (pathCx L) ⊥ (wsum χ L) ∧
      ((∀ x ∈ L, χ x ≠ 0) → (∃ x ∈ L, IsWeak (χ x)) → Bound χ (pathCx L) ⊥ (wsum χ L + 1)) := by
  by_cases hshort : L.length ≤ 2
  · by_cases hne : ∃ x ∈ L, χ x ≠ 0
    · obtain ⟨x, hx, hχx⟩ := hne
      have h1 := wsum_le_length χ L
      refine ⟨bound_six_pathCx χ hx hχx (by omega), fun _ ⟨y, hy, hyw⟩ ↦
        bound_six_pathCx χ hx hχx ?_⟩
      have := wsum_le_length_of_weak χ hyw L hy; omega
    · push Not at hne
      rw [wsum_eq_zero χ L hne]
      exact ⟨bound_zero _ _ _, fun h ⟨y, hy, _⟩ ↦ absurd (hne y hy) (h y hy)⟩
  match L, hL, IH, hq, hshort with
  | [], _, _, _, h => simp at h
  | [_], _, _, _, h => simp at h
  | [_, _], _, _, _, h => simp at h
  | x0 :: x1 :: x2 :: rest, hL, IH, hq, _ =>
    obtain ⟨hx01, hx0R, hx1R, -, -, h1, hR, -⟩ := nodup_facts hL
    have IH1 := IH (x1 :: x2 :: rest) (by simp) h1
    by_cases h0 : χ x0 = 0
    · have hw : wsum χ (x0 :: x1 :: x2 :: rest) = wsum χ (x1 :: x2 :: rest) := by
        rw [wsum_cons, h0, wt_zero, zero_add]
      refine ⟨?_, fun h _ ↦ absurd h0 (h x0 List.mem_cons_self)⟩
      rw [hw]
      exact Bound.trans bot_le (pathCx_graded _ h1) (pathCx_graded _ hL) (pathCx_tail_le x0 _)
        IH1.1 (hq.mono (by omega))
    · have IHR := IH (x2 :: rest) (by simp) hR
      have hPRoff0 : (pathCx (x2 :: rest) : Submodule F (Ch F α)) ≤ offSp {x0} :=
        pathCx_le_offSp (by simpa using hx0R)
      have hPRg := pathCx_graded (F := F) _ hR
      have hPRc := pathCx_subcx χ _ hR
      have hS1 := bound_tensor_single χ h0 hPRoff0 hPRg hPRc IHR.1
      have hS1g : Graded ((pathCx (x2 :: rest) : Submodule F (Ch F α)) ⊔
          map₂ (mulB {x0}) (dsp {x0}) (pathCx (x2 :: rest))) :=
        hPRg.sup (graded_map₂ le_rfl hPRg)
      have hS1le : (pathCx (x2 :: rest) : Submodule F (Ch F α)) ⊔
          map₂ (mulB {x0}) (dsp {x0}) (pathCx (x2 :: rest)) ≤ pathCx (x0 :: x1 :: x2 :: rest) :=
        sup_le ((pathCx_tail_le x1 _).trans (pathCx_tail_le x0 _))
          (by rw [pathCx_cons_cons]; exact le_sup_right.trans le_sup_left)
      have hY := paths_quotY χ x0 x1 x2 rest hL (fun L' hl hL' ↦ IH L' (by simp; omega) hL') h0
      have hwt0 := wt_le (χ x0)
      have hwt1 := wt_le (χ x1)
      have hPLg := pathCx_graded (F := F) _ hL
      refine ⟨Bound.trans bot_le hS1g hPLg hS1le (hS1.mono (by simp only [wsum_cons]; omega))
        hY.1, fun hnz hweak ↦ Bound.trans bot_le hS1g hPLg hS1le ?_ (hY.2 hnz hweak)⟩
      by_cases hw01 : IsWeak (χ x0) ∨ IsWeak (χ x1)
      · have : wt (χ x0) + wt (χ x1) ≤ 4 := by
          rcases hw01 with h | h
          · rw [wt_of_weak h]; omega
          · rw [wt_of_weak h]; omega
        exact hS1.mono (by simp only [wsum_cons]; omega)
      · push Not at hw01
        have hs0 : wt (χ x0) = 3 :=
          wt_of_strong ⟨hnz x0 List.mem_cons_self, hw01.1⟩
        have hs1 : wt (χ x1) = 3 :=
          wt_of_strong ⟨hnz x1 (by simp), hw01.2⟩
        obtain ⟨y, hy, hyw⟩ := hweak
        have hyR : y ∈ x2 :: rest := by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hyw hw01.1
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd hyw hw01.2
          exact hy
        have := bound_tensor_single χ h0 hPRoff0 hPRg hPRc
          (IHR.2.2 (fun x hx ↦ hnz x (by simp [hx])) ⟨y, hyR, hyw⟩)
        exact this.mono (by simp only [wsum_cons] at *; omega)

/-- **Proposition 3.3** (`prop:paths`). -/
theorem prop_paths (L : List α) (hL : L.Nodup) : PathRes χ L := by
  suffices h : ∀ n, ∀ L : List α, L.length = n → L.Nodup → PathRes χ L from h _ L rfl hL
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL
    have IH : ∀ L' : List α, L'.length < L.length → L'.Nodup → PathRes χ L' :=
      fun L' hl hL' ↦ ih _ (hn ▸ hl) L' rfl hL'
    have hq := paths_step1 χ L hL IH
    obtain ⟨h1, h3⟩ := paths_step2 χ L hL IH hq
    exact ⟨h1, hq, h3⟩

end Step2

end CompatibleDecompositions
end GraphPuzzles
