module

public import GraphPuzzles.CompatibleDecompositions.OddStep1

@[expose] public section

/-!
# Steps 2–4 of Lemma 4.2

* Step 2 (`odd_step2`): if `H_j(X') ≠ 0` with `6j < W_C`, then `j = m` and `W_C > 6m`.
* Step 3 (`odd_step3`): if `W_C ≥ 3n - 2` and `w_0` is the smallest weight, then every other
  weight is at least `2`.
* Step 4 (`bound_cyc_path`): if the positions of the path `C - s` are strong, then
  `6 μ(X / P) ≥ 3 (n - 3) + 8`, where `P` is the complex of the path `C - s`; for `n = 2m+1` this
  is `6m + 2 > 6m`, so `H_m(P) → H_m(X)` is surjective.  The paper's connecting-map argument is
  carried out, as in Case 1 of Proposition 3.3, by splitting `B_{s,1} = K'_1 ⊕ L_1` and using
  that `L_1 ⊗ P_{3..} → D_s ⊗ P_{2..}` is a cone of an isomorphism onto `D_s ⊗ P_{3..}`, while
  `D_s ⊗ (P_{2..}/P_{3..})` has the bound (3.2) `eq:path-quot`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

theorem OddCyc.card {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m) :
    V.card = 2 * m + 1 := by
  have hV : V = univ.image C.e := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun hu ↦ C.surj u hu, fun ⟨g, hg⟩ ↦ hg ▸ C.mem g⟩
  rw [hV, card_image_of_injective _ C.inj, card_univ, ZMod.card]

theorem sum_twt_le (χ : Fnl F α) (V : Finset α) : ∑ i ∈ V, twt (χ i) ≤ 3 * V.card := by
  have := sum_le_card_nsmul V (fun i ↦ twt (χ i)) 3 fun i _ ↦ twt_le (χ i)
  rw [smul_eq_mul] at this; omega

theorem sum_twt_le_wt (χ : Fnl F α) (V : Finset α) :
    ∑ i ∈ V, twt (χ i) ≤ ∑ i ∈ V, wt (χ i) :=
  sum_le_sum fun i _ ↦ twt_le_wt (χ i)

/-- **Step 2 of Lemma 4.2**. -/
theorem odd_step2 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (C : OddCyc adj V m) (hC : IsCyc adj V) (hm : 2 ≤ m) {j : ℕ}
    (hj : 6 * j < ∑ i ∈ V, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ j) :
    j = m ∧ 6 * m < ∑ i ∈ V, twt (χ i) := by
  have hWW := sum_twt_le_wt χ V
  have hW3 := sum_twt_le χ V
  have hcard := C.card
  -- Step 1: `H_j(X) ≠ 0`
  have hX : ¬ ExactRel χ (cfgSp adj V) ⊥ j := fun hX ↦
    h (hX.trans bot_le cfgSp_graded cfg3Sp_graded cfgSp_le_cfg3Sp
      (bound_cfg3_cfg χ C hm j (by omega)))
  by_cases hz : (∃ s ∈ V, χ s = 0) ∨ ∃ s ∈ V, ∃ t ∈ V, s ≠ t ∧ IsWeak (χ s) ∧ IsWeak (χ t)
  · exact absurd ((prop_cycles_i χ hC hz) j (by omega)) hX
  push Not at hz
  obtain ⟨hnz, hw1⟩ := hz
  obtain ⟨s, hs, hstrong⟩ : ∃ s ∈ V, ∀ u ∈ V, u ≠ s → IsStrong (χ u) := by
    by_cases hex : ∃ s ∈ V, IsWeak (χ s)
    · obtain ⟨s, hs, hws⟩ := hex
      exact ⟨s, hs, fun u hu hus ↦ ⟨hnz u hu, hw1 s hs u hu (Ne.symm hus) hws⟩⟩
    · push Not at hex
      exact ⟨C.e 0, C.mem 0, fun u hu _ ↦ ⟨hnz u hu, hex u hu⟩⟩
  obtain ⟨a, b, M, hM, hnd, hV, heq⟩ := hC.listing (F := F) hs
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
  have hmemV : ∀ {u}, u ∈ s :: a :: (M ++ [b]) → u ∈ V := fun hu ↦ by
    rw [← hV]; exact List.mem_toFinset.mpr hu
  have hKs : ∀ x ∈ a :: (M ++ [b]), IsStrong (χ x) := fun x hx ↦
    hstrong x (hmemV (List.mem_cons_of_mem _ hx)) fun e ↦ by
      subst e; exact (List.nodup_cons.mp hnd).1 hx
  have hMs : ∀ x ∈ M, IsStrong (χ x) := fun x hx ↦ hKs x (by simp [hx])
  have hcard' : V.card = M.length + 3 := by
    rw [← hV, List.toFinset_card_of_nodup hnd]; simp
  have hBX := bound_cyc_min χ (c := 3 * M.length + 6) hnd hM
    ((prop_paths χ _ hK).1.mono (by rw [wsum_strong χ _ hKs]; simp; omega))
    (prop_paths χ M hMnd).1 (by rw [wsum_strong χ _ hMs])
    (by rw [wsum_strong χ _ fun x hx ↦ hMs x (List.mem_of_mem_tail hx)]; simp; omega)
    (by rw [wsum_strong χ _ fun x hx ↦ hMs x ((List.dropLast_sublist M).subset hx)]; simp
        omega)
  rw [← heq] at hBX
  have hjm : m ≤ j := by
    by_contra hlt
    exact hX (hBX j (by omega))
  omega

/-- **Step 3 of Lemma 4.2**. -/
theorem odd_step3 (χ : Fnl F α) {V : Finset α} (hW : 3 * V.card ≤ ∑ i ∈ V, twt (χ i) + 2)
    {s0 : α} (hs0 : s0 ∈ V) (hmin : ∀ i ∈ V, twt (χ s0) ≤ twt (χ i)) :
    ∀ i ∈ V, i ≠ s0 → 2 ≤ twt (χ i) := by
  intro i hi hne
  by_contra hlt
  push Not at hlt
  have h0 := hmin i hi
  have hs0' : s0 ∈ V.erase i := mem_erase.mpr ⟨Ne.symm hne, hs0⟩
  rw [← add_sum_erase V _ hi, ← add_sum_erase (V.erase i) _ hs0'] at hW
  have hrest := sum_le_card_nsmul ((V.erase i).erase s0) (fun i ↦ twt (χ i)) 3
    fun i _ ↦ twt_le (χ i)
  rw [smul_eq_mul, card_erase_of_mem hs0', card_erase_of_mem hi] at hrest
  have : 2 ≤ V.card := by
    have := card_le_card (show ({i, s0} : Finset α) ⊆ V by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hi
      · exact hs0)
    rwa [card_pair hne] at this
  have : V.card - 1 - 1 = V.card - 2 := by omega
  omega

section Step4

variable [CharP F 2] (χ : Fnl F α)

/-- **Step 4 of Lemma 4.2**: `6 μ(X/P) ≥ 3|M| + 8` when the path `a, M, b = C - s` is strong. -/
theorem bound_cyc_path {s a b : α} {M : List α} (hnd : (s :: a :: (M ++ [b])).Nodup)
    (hM : M ≠ []) (hKs : ∀ x ∈ a :: (M ++ [b]), IsStrong (χ x)) :
    Bound χ (cfgSp (adjL (s :: a :: (M ++ [b, s]))) (s :: a :: (M ++ [b])).toFinset)
      (pathCx (a :: (M ++ [b]))) (3 * M.length + 8) := by
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
  rw [cyc_decomp hnd hM]
  have hMt : M.tail.Nodup := (List.tail_sublist M).nodup hMnd
  have hMd : M.dropLast.Nodup := (List.dropLast_sublist M).nodup hMnd
  have mem_tail : ∀ {u}, u ∈ M.tail → u ∈ M := fun h ↦ List.mem_of_mem_tail h
  have mem_drop : ∀ {u}, u ∈ M.dropLast → u ∈ M := fun h ↦ (List.dropLast_sublist M).subset h
  set K := a :: (M ++ [b]) with hKdef
  have hKmem : ∀ {u}, u ∈ M → u ∈ K := fun h ↦ by simp [hKdef, h]
  have hPeq : (pathCx K : Submodule F (Ch F α)) = cfgSp (adjL K) K.toFinset :=
    pathCx_eq_cfgSp K hK
  have hMs : ∀ x ∈ M, IsStrong (χ x) := fun x hx ↦ hKs x (hKmem hx)
  have hwM : wsum χ M = 3 * M.length := wsum_strong χ M hMs
  have hwT : wsum χ M.tail = 3 * M.tail.length :=
    wsum_strong χ _ fun x hx ↦ hMs x (mem_tail hx)
  have hwD : wsum χ M.dropLast = 3 * M.dropLast.length :=
    wsum_strong χ _ fun x hx ↦ hMs x (mem_drop hx)
  have hlT : M.tail.length = M.length - 1 := List.length_tail
  have hlD : M.dropLast.length = M.length - 1 := List.length_dropLast
  have hlen : 1 ≤ M.length := List.length_pos_iff.mpr hM
  -- graded pieces and subcomplexes
  have hPg := pathCx_graded (F := F) K hK
  have hPMg := pathCx_graded (F := F) M hMnd
  have hPTg := pathCx_graded (F := F) M.tail hMt
  have hPDg := pathCx_graded (F := F) M.dropLast hMd
  have hPc := pathCx_subcx (F := F) χ K hK
  have hPMc := pathCx_subcx (F := F) χ M hMnd
  have hPTc := pathCx_subcx (F := F) χ M.tail hMt
  have hPDc := pathCx_subcx (F := F) χ M.dropLast hMd
  -- supports
  have hPoff : (pathCx K : Submodule F (Ch F α)) ≤ offSp {s} := pathCx_le_offSp fun x hx ↦ by
    rw [mem_singleton.mp hx]; simp [hKdef, hsa, hsb, hsM]
  have hPMoff : (pathCx M : Submodule F (Ch F α)) ≤ offSp {s} := pathCx_le_offSp fun x hx ↦ by
    rw [mem_singleton.mp hx]; exact hsM
  have hPMoff2 : (pathCx M : Submodule F (Ch F α)) ≤ offSp {s, a} :=
    pathCx_le_offSp fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hsM
      · exact haM
  have hPToff : (pathCx M.tail : Submodule F (Ch F α)) ≤ offSp {s, a} :=
    pathCx_le_offSp fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h ↦ hsM (mem_tail h)
      · exact fun h ↦ haM (mem_tail h)
  have hPDoff : (pathCx M.dropLast : Submodule F (Ch F α)) ≤ offSp {s, b} :=
    pathCx_le_offSp fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact fun h ↦ hsM (mem_drop h)
      · exact fun h ↦ hbM (mem_drop h)
  have hNoffa : map₂ (mulB {s}) (dsp {s}) (pathCx M) ≤ (offSp {a} : Submodule F (Ch F α)) :=
    map₂_dsp_le_offSp le_rfl (by simpa using hsa.symm) (pathCx_le_offSp fun x hx ↦ by
      rw [mem_singleton.mp hx]; exact haM)
  have hNoffb : map₂ (mulB {s}) (dsp {s}) (pathCx M) ≤ (offSp {b} : Submodule F (Ch F α)) :=
    map₂_dsp_le_offSp le_rfl (by simpa using hsb.symm) (pathCx_le_offSp fun x hx ↦ by
      rw [mem_singleton.mp hx]; exact hbM)
  have hD1offb : map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) ≤
      (offSp {b} : Submodule F (Ch F α)) :=
    map₂_dsp_le_offSp (dimerSp_le hsa) (by simp [hsb.symm, hab.symm])
      (pathCx_le_offSp fun x hx ↦ by rw [mem_singleton.mp hx]; exact fun h ↦ hbM (mem_tail h))
  -- inclusions used for the boundaries
  have hMK : (pathCx M : Submodule F (Ch F α)) ≤ pathCx K := by
    rw [hPeq]
    exact pathCx_le_cfgSp_of hMnd (fun u hu v hv h ↦ (cyc_adj_mid hnd hu hv).mp h)
      fun u hu ↦ List.mem_toFinset.mpr (hKmem (List.mem_toFinset.mp hu))
  have hDM : (pathCx M.dropLast : Submodule F (Ch F α)) ≤ pathCx M := by
    rw [pathCx_eq_cfgSp M hMnd]
    refine pathCx_le_cfgSp_of hMd (fun u hu v hv h ↦ (adj_dropLast_iff hM hMnd hu hv).mp h)
      fun u hu ↦ List.mem_toFinset.mpr (mem_drop (List.mem_toFinset.mp hu))
  have hAa : map₂ (mulB {a}) (dsp {a}) (pathCx M.tail) ≤ (pathCx K : Submodule F (Ch F α)) := by
    rw [hPeq]
    refine (map₂_le_map₂_right (pathCx_le_cfgSp_of (adj := adjL K) hMt
      (fun u hu v hv h ↦ (adj_tail_iff hMnd hu hv).mp
        ((cyc_adj_mid hnd (mem_tail hu) (mem_tail hv)).mp h)) subset_rfl)).trans ?_
    refine map₂_single_le_cfgSp (adjL_symm' K) (by simp [hKdef]) (adjL_irrefl hK a)
      (fun u hu ↦ List.mem_toFinset.mpr (hKmem (mem_tail (List.mem_toFinset.mp hu))))
      (fun h ↦ haM (mem_tail (List.mem_toFinset.mp h))) fun v hv hav ↦ ?_
    obtain ⟨N, hN'⟩ := adjL_head hK hav
    obtain ⟨x1, M1, rfl⟩ := List.exists_cons_of_ne_nil hM
    simp only [List.cons_append, List.cons.injEq] at hN'
    have hv' : v ∈ M1 := by simpa using hv
    rw [← hN'.1] at hv'
    exact (List.nodup_cons.mp hMnd).1 hv'
  have hAb : map₂ (mulB {b}) (dsp {b}) (pathCx M.dropLast) ≤
      (pathCx K : Submodule F (Ch F α)) := by
    rw [hPeq]
    refine (map₂_le_map₂_right (pathCx_le_cfgSp_of (adj := adjL K) hMd
      (fun u hu v hv h ↦ (adj_dropLast_iff hM hMnd hu hv).mp
        ((cyc_adj_mid hnd (mem_drop hu) (mem_drop hv)).mp h)) subset_rfl)).trans ?_
    refine map₂_single_le_cfgSp (adjL_symm' K) (by simp [hKdef]) (adjL_irrefl hK b)
      (fun u hu ↦ List.mem_toFinset.mpr (hKmem (mem_drop (List.mem_toFinset.mp hu))))
      (fun h ↦ hbM (mem_drop (List.mem_toFinset.mp h))) fun v hv hbv ↦ ?_
    have hKeq : K = (a :: M.dropLast) ++ [M.getLast hM, b] := by
      rw [hKdef]; conv_lhs => rw [← List.dropLast_concat_getLast hM]
      simp
    rw [hKeq] at hbv
    have := adjL_append_pair_last _ hbv
      (by simp only [List.mem_cons, not_or]; exact ⟨hab.symm, fun h ↦ hbM (mem_drop h)⟩)
      (fun e ↦ hbM (e ▸ List.getLast_mem hM))
    rw [this] at hv
    exact getLast_notMem_dropLast hM hMnd (List.mem_toFinset.mp hv)
  have hzero : ∀ {B : Finset α} (A : Submodule F (Ch F α)) (w T : Ch F α),
      T ∈ (⊥ : Submodule F (Ch F α)) → mulB B w T ∈ A :=
    fun _ w T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _
  have hA1N : ∀ w ∈ (dsp {s} : Submodule F (Ch F α)), ∀ T ∈ (pathCx M : Submodule F (Ch F α)),
      mulB {s} (bd χ w) T ∈ (pathCx K : Submodule F (Ch F α)) := fun w hw T hT ↦ by
    rw [mulB_single_bd χ hw (hPMoff hT)]; exact smul_mem _ _ (hMK hT)
  -- the cone `D_s ⊗ P_M ⊕ L₀ ⊗ P_{M.tail}`
  set f0 := ctr χ {s, a} {s} with hf0_def
  have hsurj := dimerSp_map_ctr_left χ hsa (hKs a List.mem_cons_self)
  obtain ⟨L0, hL0B, hsup0, hdK0, hdL0, hmap0⟩ := exists_split f0 (dimerSp s a)
  set K0 := dimerSp s a ⊓ LinearMap.ker f0 with hK0_def
  have hL0d : L0 ≤ dsp {s, a} := hL0B.trans (dimerSp_le hsa)
  have hK0d : K0 ≤ dsp {s, a} := inf_le_left.trans (dimerSp_le hsa)
  have hfL0 : L0.map f0 = dsp {s} := hmap0.trans hsurj
  have hA2a : ∀ w ∈ L0, ∀ T ∈ (pathCx M.tail : Submodule F (Ch F α)),
      mulB {s, a} (bd χ w) T - mulB {s} (f0 w) T ∈ (pathCx K : Submodule F (Ch F α)) := by
    intro w hw T hT
    rw [mulB_pair_bd χ hsa (hL0d hw) (hPToff hT), add_sub_cancel_left]
    exact hAa (apply_mem_map₂ _ (ctr_pair_mem χ (hL0d hw)) hT)
  have hcard' : ({s, a} : Finset α).card = ({s} : Finset α).card + 1 := by
    rw [card_pair hsa, card_singleton]
  have hcone := bound_coneSpC (χ := χ) (C := {s, a}) (B1 := {s}) (B2 := {s, a})
    (by simp) subset_rfl hcard' (W1 := dsp {s}) (W2 := L0) (W1' := ⊥) (W2' := ⊥) le_rfl
    hL0d bot_le bot_le disjoint_bot_right disjoint_bot_right f0 hdL0 hfL0 (P1 := pathCx M)
    (P2 := pathCx M.tail) (A := pathCx K) hPMoff2 (pathCx_tail_le_self M) hPMg hPTg hPg hPc
    hA1N hA2a (le_comap_secCut_of_offSp (by simp) hPoff)
    (le_comap_secCut_of_offSp (by simp) hPoff) (prop_paths χ M hMnd).2.1
  have hA1g : Graded (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) L0 (pathCx M.tail) : Submodule F (Ch F α)) :=
    graded_sup3 hPg (graded_map₂ le_rfl hPMg) (graded_map₂ hL0d hPTg)
  have hA1c : IsSubcx χ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) L0 (pathCx M.tail) : Submodule F (Ch F α)) :=
    isSubcx_cone (by simp) le_rfl hL0d hPMoff2 (pathCx_tail_le_self M) hPc hPMc hPTc f0
      (fun w hw ↦ hfL0 ▸ mem_map_of_mem hw) hA1N hA2a
  -- the block `K₀ ⊗ P_{M.tail}`
  have hK0bd : ∀ w ∈ K0, ∀ T ∈ (pathCx M.tail : Submodule F (Ch F α)),
      mulB {s, a} (bd χ w) T ∈ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
        map₂ (mulB {s, a}) L0 (pathCx M.tail) : Submodule F (Ch F α)) := by
    intro w hw T hT
    rw [mulB_pair_bd χ hsa (hK0d hw) (hPToff hT),
      show f0 w = 0 from LinearMap.mem_ker.mp (mem_inf.mp hw).2, map_zero,
      LinearMap.zero_apply, zero_add]
    exact mem_sup_left (mem_sup_left (hAa (apply_mem_map₂ _ (ctr_pair_mem χ (hK0d hw)) hT)))
  have hblockK := bound_blockSpC (χ := χ) (C := {s, a}) (B := {s, a}) subset_rfl
    (W := K0) (W' := L0) hK0d (hL0d.trans (dsp_le_inSp _)) hdK0 (P := pathCx M.tail) (P' := ⊥)
    hPToff bot_le hPTg hA1g hA1c hK0bd (fun w _ T hT ↦ hzero _ w T hT)
    (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hPoff)
      (le_comap_secCut_of_offSp (by simp) hNoffa))
      (map₂_le_comap_secCut hL0d (hPToff.trans (offSp_mono Finset.sdiff_subset))
        fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) (prop_paths χ M.tail hMt).1
  have hA2eq : (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) L0 (pathCx M.tail) ⊔ map₂ (mulB {s, a}) K0 (pathCx M.tail) :
        Submodule F (Ch F α)) =
      pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
        map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) := by
    rw [← hsup0, map₂_sup_left]
    simp only [sup_assoc, sup_comm]
  have hc2 : ({s, a} : Finset α).card = 2 := card_pair hsa
  have hc3 : ({s, b} : Finset α).card = 2 := card_pair hsb
  simp only [card_singleton, mul_one, hc2] at hcone hblockK
  have hB2 := Bound.trans (le_sup_left.trans le_sup_left) hA1g (hA1g.sup
    (graded_map₂ hK0d hPTg)) le_sup_left (hcone.mono (c' := 3 * M.length + 8) (by omega))
    (hblockK.mono (by omega))
  rw [hA2eq] at hB2
  -- the dimer `{s, b}`
  have hAg2 : Graded (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) : Submodule F (Ch F α)) :=
    graded_sup3 hPg (graded_map₂ le_rfl hPMg) (graded_map₂ (dimerSp_le hsa) hPTg)
  have hAc1 : IsSubcx χ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M)) :=
    isSubcx_block le_rfl hPMoff hPc hPMc fun w hw T hT ↦ mem_sup_left (hA1N w hw T hT)
  have hA1D1 : ∀ w ∈ (dimerSp s a : Submodule F (Ch F α)),
      ∀ T ∈ (pathCx M.tail : Submodule F (Ch F α)), mulB {s, a} (bd χ w) T ∈
        pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) := fun w hw T hT ↦ by
    rw [mulB_pair_bd χ hsa (dimerSp_le hsa hw) (hPToff hT)]
    exact add_mem (mem_sup_right (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hsa hw))
        (pathCx_tail_le_self M hT)))
      (mem_sup_left (hAa (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hsa hw)) hT)))
  have hAc2 : IsSubcx χ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail)) :=
    isSubcx_block (dimerSp_le hsa) hPToff hAc1 hPTc fun w hw T hT ↦
      mem_sup_left (hA1D1 w hw T hT)
  have hA1D2 : ∀ w ∈ (dimerSp s b : Submodule F (Ch F α)),
      ∀ T ∈ (pathCx M.dropLast : Submodule F (Ch F α)), mulB {s, b} (bd χ w) T ∈
        pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
          map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) := fun w hw T hT ↦ by
    rw [mulB_pair_bd χ hsb (dimerSp_le hsb hw) (hPDoff hT)]
    exact add_mem (mem_sup_left (mem_sup_right (apply_mem_map₂ _
        (ctr_pair_mem χ (dimerSp_le hsb hw)) (hDM hT))))
      (mem_sup_left (mem_sup_left (hAb (apply_mem_map₂ _
        (ctr_pair_mem χ (dimerSp_le hsb hw)) hT))))
  have hb3 := bound_blockSpC (χ := χ) (C := {s, b}) (B := {s, b}) subset_rfl
    (W := dimerSp s b) (W' := ⊥) (dimerSp_le hsb) bot_le disjoint_bot_right
    (P := pathCx M.dropLast) (P' := ⊥)
    (A := pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail))
    hPDoff bot_le hPDg hAg2 hAc2 hA1D2 (fun w _ T hT ↦ hzero _ w T hT)
    (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hPoff)
      (le_comap_secCut_of_offSp (by simp) hNoffb))
      (le_comap_secCut_of_offSp (by simp) hD1offb)) (prop_paths χ M.dropLast hMd).1
  simp only [hc3] at hb3
  have hb3' := hb3.mono (c' := 3 * M.length + 8) (by omega)
  have hPA : (pathCx K : Submodule F (Ch F α)) ≤ pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) :=
    (le_sup_left.trans le_sup_left : _ ≤ pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail))
  exact Bound.trans hPA hAg2 (hAg2.sup (graded_map₂ (dimerSp_le hsb) hPDg)) le_sup_left hB2 hb3'

end Step4

end CompatibleDecompositions
end GraphPuzzles
