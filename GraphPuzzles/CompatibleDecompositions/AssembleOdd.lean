module

public import GraphPuzzles.CompatibleDecompositions.BridgeOdd
public import GraphPuzzles.CompatibleDecompositions.AlignedFinal
public import GraphPuzzles.CompatibleDecompositions.BasisFace
public import GraphPuzzles.CompatibleDecompositions.OddRep

@[expose] public section

/-!
# The odd-cycle input of Lemma 6.2 from Sections 4 and 5

`oddLocal_of_hyps`: on an odd cycle of length `2m+1 ≥ 5`, the conclusion of Proposition 4.1
(`OddLocalHyp`) and of Lemma 4.2 (`RepHyp`) together with Propositions 5.2 and 5.3 give the
local input `OddLocal` of Lemma 6.2 (three cases: `6μ ≥ W_C`; aligned with `m ≥ 4`; aligned
with `m = 3` and `χ_i(u) = 0`).  `main_of_sec4` is Theorem 1.1 with the two Section 4 statements
as hypotheses.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule

section Local

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The conclusion of Proposition 4.1 (`prop:odd-local`). -/
def OddLocalHyp (χ : Fnl F α) (adj : α → α → Prop) (V : Finset α) (m : ℕ) : Prop :=
  ∀ j, 6 * j < ∑ i ∈ V, twt (χ i) → ExactRel χ (oddSp adj V m) ⊥ j ∨
    (j = m ∧ (∀ i ∈ V, IsFull (χ i)) ∧ ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c)

/-- The conclusion of Lemma 4.2 (`lem:odd-rep`, second part) in degree `m`, with the placement
left existential (the form used in Section 5). -/
def RepHyp (χ : Fnl F α) (adj : α → α → Prop) (V : Finset α) (m : ℕ) : Prop :=
  ∀ z ∈ (cfg3Sp adj V : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
    ∃ I ⊆ V, I.card = m ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      ∃ y ∈ (cfg3Sp adj V : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ I

theorem ev_pc_pal03 (c : Fin 3 → F) : ev c (pc (pal 0 3 (by decide))) = c 0 := by
  simp [ev, pc, pal, Fin.sum_univ_three]

variable [CharP F 2] [Algebra (ZMod 2) F]

theorem OddCyc.card_plc {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)
    (g : ZMod (2 * m + 1)) : (C.plc g).card = m := by
  rw [OddCyc.plc, card_image_of_injOn, card_range]
  intro k hk l hl h
  simp only [coe_range, Set.mem_Iio] at hk hl
  have := (C.pt_eq_iff g (by omega) (by omega)).mp h
  omega

omit [Algebra (ZMod 2) F] in
/-- **Lemma 4.2** (`lem:odd-rep`, second part) in the form used by Section 5. -/
theorem repHyp_of_odd_rep (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m)
    (hW : 6 * m < ∑ i ∈ V, twt (χ i)) : RepHyp χ adj V m := by
  obtain ⟨s0, hs0, hmin⟩ := V.exists_min_image (fun i ↦ twt (χ i)) (card_pos.mp (by omega))
  obtain ⟨C, -, hrep⟩ := lem_odd_rep χ hC hV hm hW hs0 hmin
  intro z hz hzh hzc
  obtain ⟨y, hy, hzy⟩ := hrep z hz hzh hzc
  exact ⟨C.plc (-1), C.plc_subset _, C.card_plc _, fun u hu v hv ↦ C.plc_indep _ hu hv, y, hy,
    hzy⟩

omit [Algebra (ZMod 2) F] in
theorem sum_twt_of_full (χ : Fnl F α) {V : Finset α} (hfull : ∀ i ∈ V, IsFull (χ i)) :
    ∑ i ∈ V, twt (χ i) = 3 * V.card := by
  rw [sum_congr rfl fun i hi ↦ (isFull_iff_twt (χ i)).mp (hfull i hi), sum_const, smul_eq_mul,
    mul_comm]

omit [Algebra (ZMod 2) F] in
/-- **Proposition 5.2** (`prop:len5`), first assertion: `H_2(𝒞_C) = 0` for an aligned
`5`-cycle. -/
theorem prop_5_2_exact (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} (hC : IsCyc adj V)
    (hV : V.card = 5) (hfull : ∀ i ∈ V, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c) :
    ExactRel χ (oddSp adj V 2) ⊥ 2 :=
  Aligned.prop_len5 χ hC hV hfull hal
    (repHyp_of_odd_rep χ hC hV le_rfl (by rw [sum_twt_of_full χ hfull]; omega))

omit [Algebra (ZMod 2) F] in
/-- **Proposition 5.3** (`prop:len7`): for an aligned `7`-cycle with `H_3(𝒞_C) ≠ 0`,
`χ(u) = 0`. -/
theorem prop_5_3 (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} (hC : IsCyc adj V)
    (hV : V.card = 7) (hfull : ∀ i ∈ V, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c) :
    ¬ ExactRel χ (oddSp adj V 3) ⊥ 3 → ∀ i ∈ V, ∑ a, χ i a = 0 :=
  Aligned.prop_len7 χ hC hV hfull hal
    (repHyp_of_odd_rep χ hC hV (by norm_num) (by rw [sum_twt_of_full χ hfull]; omega))

/-- **The odd-cycle input of Lemma 6.2.** -/
theorem oddLocal_of_hyps (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m)
    (h41 : OddLocalHyp χ adj V m) (hrep : 6 * m < ∑ i ∈ V, twt (χ i) → RepHyp χ adj V m) :
    OddLocal χ V m (oddSp adj V m) := by
  have hgp : ∑ i ∈ V, (gpot (χ i)).card = ∑ i ∈ V, twt (χ i) :=
    sum_congr rfl fun i _ ↦ (twt_eq_card_gpot (χ i)).symm
  unfold OddLocal
  rw [hgp]
  by_cases hal : (∀ i ∈ V, IsFull (χ i)) ∧ ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c
  · obtain ⟨hfull, c, hc⟩ := hal
    have hW : ∑ i ∈ V, twt (χ i) = 6 * m + 3 := by
      rw [sum_congr rfl fun i hi ↦ (isFull_iff_twt (χ i)).mp (hfull i hi), sum_const, hV,
        smul_eq_mul]
      ring
    have hrep' := hrep (by omega)
    have hB : Bound χ (oddSp adj V m) ⊥ (6 * m) := by
      intro j hj
      rcases h41 j (by omega) with h | h
      · exact h
      · omega
    obtain ⟨i0, hi0⟩ : V.Nonempty := card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hc i0 hi0
    have hfull0 := hfull i0 hi0 (pal 0 3 (by decide))
    rw [ht, Aligned.ev_smul_left t c] at hfull0
    have hc0 : c 0 ≠ 0 := by
      intro h; apply hfull0; rw [ev_pc_pal03, h, mul_zero]
    have ht0 : t ≠ 0 := by
      intro h; apply hfull0; rw [h, zero_mul]
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | h4
    · left
      have hlow : ∀ j < 2, ExactRel χ (oddSp adj V 2) ⊥ j := by
        intro j hj
        rcases h41 j (by omega) with h | h
        · exact h
        · omega
      exact (Aligned.prop_len5_bound χ hC hV hfull ⟨c, hc⟩ hrep' hlow).mono (by omega)
    · by_cases hex : ExactRel χ (oddSp adj V 3) ⊥ 3
      · left
        intro j hj
        rcases (show j < 3 ∨ j = 3 by omega) with h | rfl
        · exact hB j (by omega)
        · exact hex
      · right
        have hσ := Aligned.prop_len7 χ hC hV hfull ⟨c, hc⟩ hrep' hex i0 hi0
        rw [ht] at hσ
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hσ
        exact ⟨c, hc0, hc, hB, Or.inr ⟨rfl, (mul_eq_zero.mp hσ).resolve_left ht0⟩⟩
    · exact Or.inr ⟨c, hc0, hc, hB, Or.inl h4⟩
  · left
    intro j hj
    rcases h41 j hj with h | h
    · exact h
    · exact absurd ⟨h.2.1, h.2.2⟩ hal

end Local

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

/-- Proposition 4.1 for all odd cycles over all fields of characteristic `2`. -/
def Sec4Prop41 : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (χ : Fnl F E) {adj : E → E → Prop} {V : Finset E} {m : ℕ},
    IsCyc adj V → V.card = 2 * m + 1 → 2 ≤ m → OddLocalHyp χ adj V m

/-- Lemma 4.2 (second part) for all odd cycles over all fields of characteristic `2`. -/
def Sec4Lemma42 : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (χ : Fnl F E) {adj : E → E → Prop} {V : Finset E} {m : ℕ},
    IsCyc adj V → V.card = 2 * m + 1 → 2 ≤ m → 6 * m < ∑ i ∈ V, twt (χ i) → RepHyp χ adj V m

theorem sec4Lemma42 : Sec4Lemma42 (E := E) :=
  fun _ _ _ χ _ _ _ hC hV hm hW ↦ repHyp_of_odd_rep χ hC hV hm hW

namespace TransitionSystem

theorem oddInput_of_sec4 (h41 : Sec4Prop41 (E := E)) (h42 : Sec4Lemma42 (E := E)) :
    T.OddInput := by
  intro F _ _ a e hcyc hodd h5
  have := charP_two_of_algebra F
  obtain ⟨m, hm⟩ := hodd
  have hm' : (T.comp e).card / 2 = m := by omega
  rw [hm', faceSp_eq_oddSp F hcyc hm (by omega)]
  have hC := isCyc_comp e hcyc (by omega)
  exact oddLocal_of_hyps _ hC hm (by omega) (h41 F _ hC hm (by omega)) (h42 F _ hC hm (by omega))

/-- **Theorem 1.1**, with Proposition 4.1 and Lemma 4.2 as hypotheses. -/
theorem main_of_sec4 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (h41 : Sec4Prop41 (E := E)) (h42 : Sec4Lemma42 (E := E)) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  T.main_of_oddInput hEul hT6 (T.oddInput_of_sec4 h41 h42)

/-- **Theorem 1.1**, with Proposition 4.1 as hypothesis. -/
theorem main_of_prop41 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (h41 : Sec4Prop41 (E := E)) : ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  T.main_of_sec4 hEul hT6 h41 sec4Lemma42

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
