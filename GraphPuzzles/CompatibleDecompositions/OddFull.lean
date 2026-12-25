module

public import GraphPuzzles.CompatibleDecompositions.OddPath

@[expose] public section

/-!
# Lemma 4.3 (`lem:all-full`)

Under the hypotheses of Lemma 4.2 (`H_j(X') ≠ 0` for some `6j < W_C`), every position of the
odd cycle is full.

* `odd_setup`: a cocycle `ψ` of degree `m`, nonzero on a class, and the numbering of Lemma 4.2,
  with `ψ` nonzero on a kernel product on the placement `{1, 3, …, 2m-1}`.
* `case1_core`: Case 1 at one move `i → j` (`i` strong and not full, `j` full).
* `case2_core`: Case 2 (position `0` weak, all other positions full).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_twt_split (χ : Fnl F α) {V T : Finset α} (hT : T ⊆ V) :
    ∑ i ∈ V, twt (χ i) ≤ 3 * (V.card - T.card) + ∑ i ∈ T, twt (χ i) := by
  rw [← sum_sdiff hT]
  have h := sum_le_card_nsmul (V \ T) (fun i ↦ twt (χ i)) 3 fun i _ ↦ twt_le (χ i)
  rw [card_sdiff_of_subset hT, smul_eq_mul] at h
  omega

variable [CharP F 2] (χ : Fnl F α)

theorem twt_le_two_of_not_full {c : Fin 3 → F} (h : ¬ IsFull c) : twt c ≤ 2 := by
  have := twt_le c
  have h3 : twt c ≠ 3 := fun e ↦ h (isFull_of_twt e)
  omega

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ}

/-- The cocycle `ψ` and the numbering of Lemma 4.2. -/
theorem odd_setup (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m)
    (hW : 6 * m < ∑ i ∈ V, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ m) {s0 : α}
    (hs0 : s0 ∈ V) (hmin : ∀ i ∈ V, twt (χ s0) ≤ twt (χ i)) :
    ∃ ψ : Ch F α →ₗ[F] F, IsCoc χ adj V ψ ∧
      ∃ C : OddCyc adj V m, C.e 0 = s0 ∧ NZ χ ψ (C.plc (-1)) := by
  obtain ⟨ψ, hψ, z, hz, hzh, hzc, hψz⟩ := exists_coc χ h
  obtain ⟨C, hC0, hrep⟩ := lem_odd_rep χ hC hV hm hW hs0 hmin
  obtain ⟨y, hy, hzy⟩ := hrep z hz hzh hzc
  refine ⟨ψ, hψ, C, hC0, nz_of_mem χ hzy ?_⟩
  rw [map_sub, hψ y hy, sub_zero]
  exact hψz

/-- **Lemma 4.3, Case 1**, at one move `i → j`: `ψ` vanishes on all kernel products on the
placement after the move. -/
theorem case1_core {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) {i j : α} {S : Finset α}
    (h : MvFrame adj V i j S) (hsi : IsStrong (χ i)) (hfi : ¬ IsFull (χ i))
    (hfj : IsFull (χ j)) (hnz : NZ χ ψ (insert j S)) : False := by
  obtain ⟨w, hw, hne⟩ := hnz
  have hκ : vwedge S w ∈ kerSp χ S := vwedge_mem_kerSp fun t ht ↦ hw t (mem_insert_of_mem ht)
  obtain ⟨t, ht⟩ := alg_case1 hsi hfi hfj (transfer hψ h hκ)
  apply hne
  rw [psi_vwedge_insert ψ h.jS, ht, oddEv_smul_left, hw j (mem_insert_self j S), mul_zero]

theorem zmod_odd_ne_zero {k : ℕ} (hk : k < m) :
    (-1 - ((2 * k : ℕ) : ZMod (2 * m + 1))) ≠ 0 := by
  intro h
  have : (((2 * k + 1 : ℕ) : ZMod (2 * m + 1))) = ((0 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast at h ⊢; linear_combination -h
  have := (natCast_inj_lt (N := 2 * m + 1) (by omega) (by omega)).mp this
  omega

theorem zmod_one_ne_zero (hm : 1 ≤ m) : (1 : ZMod (2 * m + 1)) ≠ 0 := by
  intro h
  have : (((1 : ℕ) : ZMod (2 * m + 1))) = ((0 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast; exact h
  have := (natCast_inj_lt (N := 2 * m + 1) (by omega) (by omega)).mp this
  omega

/-- **Lemma 4.3, Case 2**: position `0` weak with distinguished colour `d`, all other positions
full, and `ψ` nonzero on a kernel product on `{1, 3, …, 2m-1}`. -/
theorem case2_core (hm : 2 ≤ m) (C : OddCyc adj V m) {ψ : Ch F α →ₗ[F] F}
    (hψ : IsCoc χ adj V ψ) {d : Fin 4}
    (hw1 : ∀ a b, a ≠ d → b ≠ d → pot (χ (C.e 0)) a = pot (χ (C.e 0)) b)
    (hw2 : ∀ a, a ≠ d → pot (χ (C.e 0)) a ≠ pot (χ (C.e 0)) d)
    (hfull : ∀ k, k ≠ 0 → IsFull (χ (C.e k))) (hnz : NZ χ ψ (C.plc (-1))) : False := by
  have hm1 : 1 ≤ m := by omega
  -- the moves `2ℓ-1 → 2ℓ` (`ℓ = m, …, 2`) and `1 → 2`, which avoid position `0`
  have hchain : ∀ k : ℕ, k ≤ m →
      NZ χ ψ (C.plc (-1 - ((2 * k : ℕ) : ZMod (2 * m + 1)))) := by
    intro k
    induction k with
    | zero => intro _; simpa using hnz
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have eg : (-1 - ((2 * (k + 1) : ℕ) : ZMod (2 * m + 1))) + ((2 : ℕ) : ZMod (2 * m + 1)) =
          -1 - ((2 * k : ℕ) : ZMod (2 * m + 1)) := by
        push_cast; ring
      refine C.nz_down χ hm1 hψ _ ?_ (by rw [eg]; exact hprev)
      rw [C.pt_eq_e _ 2 eg]
      exact (hfull _ (zmod_odd_ne_zero (by omega))).isStrong
  have hplc0 : NZ χ ψ (C.plc 0) := by
    have h := hchain m le_rfl
    have e : (-1 - ((2 * m : ℕ) : ZMod (2 * m + 1))) = 0 := by
      have h0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      push_cast at h0 ⊢; linear_combination -h0
    rwa [e] at h
  -- the positions `0, 1, 2`
  have e02 : C.pt 0 2 = C.e 2 := C.pt_eq_e _ _ (by push_cast; ring)
  have e01 : C.pt 0 1 = C.e 1 := C.pt_eq_e _ _ (by push_cast; ring)
  have em2 : C.pt (-1) 2 = C.e 1 := C.pt_eq_e _ _ (by push_cast; ring)
  have em1 : C.pt (-1) 1 = C.e 0 := C.pt_eq_e _ _ (by push_cast; ring)
  have hf1 : IsFull (χ (C.e 1)) := hfull 1 (zmod_one_ne_zero hm1)
  -- a kernel product on `plc 0 = {2, 4, …, 2m}` with `ψ ≠ 0`
  rw [C.plc_eq_insert hm1] at hplc0
  obtain ⟨w, hw, hne⟩ := hplc0
  have hκ : vwedge (C.plcR 0) w ∈ kerSp χ (C.plcR 0) :=
    vwedge_mem_kerSp fun t ht ↦ hw t (mem_insert_of_mem ht)
  -- transport to kernel products on `plcR (-1) = {3, 5, …, 2m-1}`
  obtain ⟨hκZ, hκh, hκc⟩ := C.ker_mem_path hm1 χ (C.plcR_sub_Pset_one 0) hκ
  rw [zero_add] at hκZ
  have h2 : ∀ u ∈ C.Pset 1, 2 ≤ twt (χ u) := by
    intro u hu
    obtain ⟨k, rfl⟩ := C.surj u (C.Pset_subset 1 hu)
    have hk : k ≠ 0 := by
      rintro rfl
      exact C.e_prev_notMem_Pset 1 (by rwa [sub_self])
    rw [twt_of_isFull (hfull k hk)]; omega
  obtain ⟨κ', hκ', s, hsl⟩ := C.claim_transport χ hm hψ 1 h2 hκZ hκh hκc
  rw [show (1 : ZMod (2 * m + 1)) - 2 = -1 by ring] at hκ'
  -- the move `1 → 0` on `plc (-1)`
  have F1 := C.mvFrame hm1 (-1)
  rw [em2, em1] at F1
  obtain ⟨t, ht⟩ := alg_case2a hw1 hw2 hf1 (transfer hψ F1 hκ')
  have hf1' : ∀ p : Palette, d ∉ p.1 →
      ev (sl ψ (C.e 1) (vwedge (C.plcR 0) w)) (pc p) = (t + s) * ev (χ (C.e 1)) (pc p) := by
    intro p hp
    rw [hsl, oddEv_add_left, oddEv_smul_left, ht p hp]; ring
  -- the move `1 → 2` on `plc 2`
  have F0 := C.mvFrame hm1 0
  rw [e02, e01] at F0
  have h2' := alg_case2b hf1 hf1' (transfer hψ F0 hκ)
  apply hne
  rw [psi_vwedge_insert ψ (C.pt2_notMem_plcR 0), e02, h2', oddEv_smul_left,
    ← e02, hw _ (mem_insert_self _ _), mul_zero]

/-- **Lemma 4.3** (`lem:all-full`): under the hypotheses of Lemma 4.2, every position is
full. -/
theorem lem_all_full (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m) {j : ℕ}
    (hj : 6 * j < ∑ i ∈ V, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ j) :
    ∀ i ∈ V, IsFull (χ i) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨s, hs⟩ : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨a0, b0, M0, -, hnd0, hV0, hadj0⟩ := hC s hs
  obtain ⟨C0, -, -⟩ := IsCyc.exists_oddCyc (m := m) hnd0 hV0 hV hadj0
  obtain ⟨hjm, hW3⟩ := lem_odd_rep_deg χ C0 hC hm hj h
  rw [hjm] at hj h
  obtain ⟨s0, hs0, hmin⟩ := V.exists_min_image (fun i ↦ twt (χ i)) ⟨s, hs⟩
  obtain ⟨ψ, hψ, C, hC0, hnz⟩ := odd_setup χ hC hV hm hj h hs0 hmin
  have h3 := odd_step3 χ hW3 hs0 hmin
  by_contra hnf
  push Not at hnf
  obtain ⟨i0, hi0, hni0⟩ := hnf
  by_cases hstr : ∀ u ∈ V, IsStrong (χ u)
  · -- Case 1: every position is strong
    have hall := C.nz_all χ hm1 hψ hstr hnz
    obtain ⟨a, rfl⟩ := C.surj i0 hi0
    have em : C.pt (a - 1) 0 = C.e (a - 1) := C.pt_eq_e _ _ (by push_cast; ring)
    have e1 : C.pt (a - 1) 1 = C.e a := C.pt_eq_e _ _ (by push_cast; ring)
    have e2 : C.pt (a - 1) 2 = C.e (a + 1) := C.pt_eq_e _ _ (by push_cast; ring)
    have hnb : IsFull (χ (C.e (a + 1))) ∨ IsFull (χ (C.e (a - 1))) := by
      by_contra H
      push Not at H
      obtain ⟨H1, H2⟩ := H
      have n01 : C.e (a - 1) ≠ C.e a := by
        rw [← em, ← e1]; exact C.pt_ne _ (by omega) (by omega) (by omega)
      have n02 : C.e (a - 1) ≠ C.e (a + 1) := by
        rw [← em, ← e2]; exact C.pt_ne _ (by omega) (by omega) (by omega)
      have n12 : C.e a ≠ C.e (a + 1) := by
        rw [← e1, ← e2]; exact C.pt_ne _ (by omega) (by omega) (by omega)
      have hT : ({C.e (a - 1), C.e a, C.e (a + 1)} : Finset α) ⊆ V := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact C.mem _
      have hsplit := sum_twt_split χ hT
      rw [sum_insert (by simp [n01, n02]), sum_pair n12, card_insert_of_notMem (by simp [n01, n02]),
        card_pair n12] at hsplit
      have := twt_le_two_of_not_full H1
      have := twt_le_two_of_not_full H2
      have := twt_le_two_of_not_full hni0
      omega
    rcases hnb with hf | hf
    · -- the move `a → a+1`, from `plc (a-1)`
      have Fr := (C.mvFrame hm1 (a - 1)).symm
      rw [e1, e2] at Fr
      have hN := hall (a - 1)
      rw [C.plc_eq_insert hm1, e2] at hN
      exact case1_core χ hψ Fr (hstr _ (C.mem a)) hni0 hf hN
    · -- the move `a → a-1`, from `plc (a-2)`
      have f1 : C.pt (a - 2) 1 = C.e (a - 1) := C.pt_eq_e _ _ (by push_cast; ring)
      have f2 : C.pt (a - 2) 2 = C.e a := C.pt_eq_e _ _ (by push_cast; ring)
      have Fr := C.mvFrame hm1 (a - 2)
      rw [f1, f2] at Fr
      have hN := hall (a - 2 + ((2 : ℕ) : ZMod (2 * m + 1)))
      rw [C.plc_add_two hm1, f1] at hN
      exact case1_core χ hψ Fr (hstr _ (C.mem a)) hni0 hf hN
  · -- Case 2: some position is weak; it is position `0`
    push Not at hstr
    obtain ⟨u, hu, hus⟩ := hstr
    have hu_le : twt (χ u) ≤ 1 := by
      by_cases h0 : χ u = 0
      · rw [twt_eq_zero_of h0]; omega
      · exact twt_of_weak (by by_contra hw; exact hus ⟨h0, hw⟩)
    have hus0 : u = s0 := by
      by_contra hne
      have := h3 u hu hne
      omega
    rw [hus0] at hu hus hu_le
    have hfull : ∀ v ∈ V, v ≠ s0 → IsFull (χ v) := by
      intro v hv hvs
      by_contra hnv
      have hT : ({s0, v} : Finset α) ⊆ V := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs0
        · exact hv
      have hsplit := sum_twt_split χ hT
      rw [sum_pair (Ne.symm hvs), card_pair (Ne.symm hvs)] at hsplit
      have := twt_le_two_of_not_full hnv
      omega
    have hu0 : χ s0 ≠ 0 := by
      intro h0
      have hsplit := sum_twt_split χ (singleton_subset_iff.mpr hs0)
      rw [sum_singleton, card_singleton, twt_eq_zero_of h0] at hsplit
      omega
    have hweak : IsWeak (χ s0) := by
      by_contra hw
      exact hus ⟨hu0, hw⟩
    obtain ⟨d, hw1, hw2⟩ := hweak
    rw [← hC0] at hw1 hw2
    refine case2_core χ hm C hψ hw1 hw2 (fun k hk ↦ hfull _ (C.mem k) ?_) hnz
    rw [← hC0]
    exact fun e ↦ hk (C.inj e)

end CompatibleDecompositions
end GraphPuzzles
