module

public import GraphPuzzles.CompatibleDecompositions.OddClaimTools

@[expose] public section

/-!
# Step 5 of Lemma 4.2: the Claim on paths

**Claim.** Let `P` be the local complex of a path `1, 2, …, 2ℓ` all of whose weights are at
least `2`, and `P' ⊇ P` the complex of the faces with rule (i), runs of length at most `3` and at
most one triple.  Every cycle of degree `ℓ` of `P` is homologous in `P'` to a cycle in
`K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2ℓ-1}` (`claim_paths`).

The induction follows the paper: the `B_{23}`-part is removed with `ι_{χ_1} : B_{123} → B_{23}`
(`claim_stepA`), the subcomplex `A` of `P/S_2` is handled with `bound_A2`, and the Künneth
formula for `S_2 = P_{1} ⊗ P_{≥3}` is carried out by hand (`kunneth_single`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

theorem oddEv_single (c : Fin 3 → F) (a : Fin 3) : ev c (Pi.single a 1) = c a := by
  simp [ev, Pi.single_apply]

theorem unitSp_le_kerSp (χ : Fnl F α) : (unitSp : Submodule F (Ch F α)) ≤ kerSp χ ∅ := by
  rw [unitSp, span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    ← vwedge_empty (fun _ ↦ (0 : Fin 3 → F))]
  exact vwedge_mem_kerSp fun t ht ↦ absurd ht (notMem_empty t)

theorem cfg3Sp_le_inSp {adj : α → α → Prop} {V : Finset α} :
    (cfg3Sp adj V : Submodule F (Ch F α)) ≤ inSp V := by
  rw [cfg3Sp, span_le]
  rintro _ ⟨I, p, h, rfl⟩
  exact (wedge_isDsp I p).suppIn.mono h.sub

/-- Homogeneous form of an exact relation. -/
theorem ExactRel.hom [CharP F 2] {χ : Fnl F α} {Y A : Submodule F (Ch F α)} {j : ℕ}
    (h : ExactRel χ Y A j) (hY : Graded Y) (hA : Graded A) {z : Ch F α} (hz : z ∈ Y)
    (hzj : IsHom j z) (hza : bd χ z ∈ A) :
    ∃ y ∈ Y, z - bd χ y ∈ A ∧ IsHom j (z - bd χ y) := by
  obtain ⟨y, hy, hzy⟩ := h z hz hzj hza
  refine ⟨hp (j + 1) y, hY _ _ hy, ?_, ?_⟩
  · have : z - bd χ (hp (j + 1) y) = hp j (z - bd χ y) := by
      rw [bd_hp, map_sub, hzj.hp_eq]
    rw [this]; exact hA _ _ hzy
  · have : z - bd χ (hp (j + 1) y) = hp j (z - bd χ y) := by
      rw [bd_hp, map_sub, hzj.hp_eq]
    rw [this]; exact isHom_hp j _

section Claim

variable [CharP F 2] (χ : Fnl F α)

/-- The Künneth formula for `S_2 = P_{x} ⊗ P_{L'}`: a cycle of degree `ℓ + 1` is homologous in
`S_2` to `∑ k_λ ⊗ ζ_λ` with `k_λ ∈ K_x` and cycles `ζ_λ` of degree `ℓ` in `P_{L'}`. -/
theorem kunneth_single {x : α} {L' : List α} (hx : x ∉ L') (hL' : L'.Nodup) (hχ : χ x ≠ 0)
    {ℓ : ℕ} {z : Ch F α} (hz : z ∈ (sTwo x L' : Submodule F (Ch F α))) (hzh : IsHom (ℓ + 1) z)
    (hzc : bd χ z = 0) :
    ∃ H ∈ (sTwo x L' : Submodule F (Ch F α)), ∃ κ : Fin 3 → Fin 3 → F, ∃ u : Fin 3 → Ch F α,
      (∀ k, ev (χ x) (κ k) = 0) ∧
        (∀ k, u k ∈ (pathCx L' : Submodule F (Ch F α)) ∧ IsHom ℓ (u k) ∧ bd χ (u k) = 0) ∧
        z - bd χ H = ∑ k, mulB {x} (vecAt x (κ k)) (u k) := by
  classical
  set P : Submodule F (Ch F α) := pathCx L' with hP
  have hPoff : P ≤ offSp {x} := pathCx_le_offSp (by simpa using hx)
  have hPg : Graded P := pathCx_graded L' hL'
  have hPc : IsSubcx χ P := pathCx_subcx χ L' hL'
  set e : Fin 3 → Ch F α := fun k ↦ vecAt x (Pi.single k 1) with he
  have he_dsp : ∀ k, IsDsp {x} (e k) := fun k ↦ vecAt_isDsp x _
  have he_hom : ∀ k, IsHom 1 (e k) := fun k ↦ by
    have := (he_dsp k).isHom; rwa [card_singleton] at this
  have hvec : ∀ v : Fin 3 → F, vecAt x v = ∑ k, v k • e k := by
    intro v
    conv_lhs => rw [show v = ∑ k, v k • Pi.single k 1 by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [vecAt_sum]
    exact sum_congr rfl fun k _ ↦ vecAt_smul x _ _
  have hspan : span F (Set.range e) = dsp {x} := by
    apply le_antisymm
    · rw [span_le]; rintro _ ⟨k, rfl⟩; exact he_dsp k
    · intro T hT
      rw [eq_vecAt_of_isDsp hT, hvec]
      exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩)
  have hli : LinearIndependent F e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := congrArg (fun T ↦ T (single x k)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, he, vecAt_single, smul_eq_mul, Pi.zero_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero] at this
    simpa [Finset.sum_ite_eq] using this
  rw [sTwo] at hz
  obtain ⟨ρ0, hρ0, ν, hν, rfl⟩ := mem_sup.mp hz
  rw [← hspan, mem_map₂_span_iff] at hν
  obtain ⟨u0, hu0, rfl⟩ := hν
  -- homogeneous parts
  set ρ := hp (ℓ + 1) ρ0 with hρ
  set u : Fin 3 → Ch F α := fun k ↦ hp ℓ (u0 k) with hu
  have hzeq : ρ0 + ∑ k, mulB {x} (e k) (u0 k) = ρ + ∑ k, mulB {x} (e k) (u k) := by
    conv_lhs => rw [← hzh.hp_eq]
    rw [map_add, map_sum]
    congr 1
    exact sum_congr rfl fun k _ ↦ hp_mulB (he_hom k) ℓ (u0 k)
  rw [hzeq] at hzc ⊢
  have hρP : ρ ∈ P := hPg _ _ hρ0
  have huP : ∀ k, u k ∈ P := fun k ↦ hPg _ _ (hu0 k)
  set c : Fin 3 → F := χ x with hc
  -- the boundary
  have hbd : bd χ (ρ + ∑ k, mulB {x} (e k) (u k)) =
      bd χ ρ + ∑ k, (c k • u k + mulB {x} (e k) (bd χ (u k))) := by
    rw [map_add, map_sum]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [bd_mulB_single χ (he_dsp k) (hPoff (huP k)), he, coeffAt_vecAt, oddEv_single]
  rw [hbd] at hzc
  -- the `u k` are cycles
  have hcut := congrArg (secCut {x} {x}) hzc
  rw [map_add, map_sum, map_zero,
    secCut_of_suppOff (mem_singleton_self x) (hPoff hρP).bd_supp, zero_add] at hcut
  have hcut' : ∑ k, mulB {x} (e k) (bd χ (u k)) = 0 := by
    rw [← hcut]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_add, map_smul, secCut_of_suppOff (mem_singleton_self x) (hPoff (huP k)),
      smul_zero, zero_add,
      secCut_mulB_self subset_rfl (he_dsp k) (hPoff (huP k)).bd_supp]
  have huc : ∀ k, bd χ (u k) = 0 :=
    extract_bot hli (fun k ↦ (he_dsp k).suppIn) (fun k ↦ (hPoff (huP k)).bd_supp) hcut'
  have hrel : ∑ k, c k • u k = -bd χ ρ := by
    simp only [huc, map_zero, add_zero] at hzc
    exact eq_neg_of_add_eq_zero_right hzc
  -- a vector with `χ_x(v) = 1`
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra h; push Not at h; exact hχ (funext h)
  set vd : Fin 3 → F := (c a)⁻¹ • Pi.single a 1 with hvd
  have hvd1 : ev (χ x) vd = 1 := by
    rw [hvd, ev_smul, oddEv_single, ← hc, inv_mul_cancel₀ ha]
  refine ⟨mulB {x} (vecAt x vd) ρ, mem_sup_right (apply_mem_map₂ _ (vecAt_isDsp x vd) hρP),
    fun k ↦ Pi.single k 1 + (c k / c a) • Pi.single a 1, u, fun k ↦ ?_,
    fun k ↦ ⟨huP k, isHom_hp ℓ _, huc k⟩, ?_⟩
  · rw [ev_add, ev_smul, oddEv_single, oddEv_single, div_mul_cancel₀ _ ha,
      CharTwo.add_self_eq_zero]
  · rw [bd_mulB_single χ (vecAt_isDsp x vd) (hPoff hρP), coeffAt_vecAt, hvd1, one_smul]
    have h1 : ∀ k, mulB {x} (vecAt x (Pi.single k 1 + (c k / c a) • Pi.single a 1)) (u k) =
        mulB {x} (e k) (u k) + (c k / c a) • mulB {x} (e a) (u k) := by
      intro k
      rw [vecAt_add, vecAt_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    have h2 : ∑ k, (c k / c a) • mulB {x} (e a) (u k) = -mulB {x} (vecAt x vd) (bd χ ρ) := by
      have : ∑ k, (c k / c a) • mulB {x} (e a) (u k) =
          mulB {x} (e a) ((c a)⁻¹ • ∑ k, c k • u k) := by
        rw [smul_sum, map_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, map_smul, div_eq_inv_mul]
      rw [this, hrel, smul_neg, map_neg, hvd, vecAt_smul, map_smul, map_smul, LinearMap.smul_apply]
    simp only [h1, sum_add_distrib, h2]
    abel

/-- **The Claim** of Step 5 of Lemma 4.2. -/
theorem claim_paths : ∀ (ℓ : ℕ) (L : List α), L.length = 2 * ℓ → L.Nodup →
    (∀ x ∈ L, 2 ≤ twt (χ x)) → ∀ z ∈ (pathCx L : Submodule F (Ch F α)), IsHom ℓ z →
      bd χ z = 0 → ∃ y ∈ (cfg3Sp (adjL L) L.toFinset : Submodule F (Ch F α)),
        z - bd χ y ∈ kerSp χ (evens L)
  | 0, L, hlen, _, _, z, hz, _, _ => by
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hL0
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero]
    rw [pathCx_nil] at hz
    exact unitSp_le_kerSp χ hz
  | ℓ + 1, L, hlen, hL, hw, z, hz, hzh, hzc => by
    match L, hlen, hL, hw, hz with
    | [], hlen, _, _, _ => simp at hlen
    | [_], hlen, _, _, _ => simp at hlen; omega
    | x1 :: x2 :: L', hlen, hL, hw, hz =>
      obtain ⟨hx12, hx1L, hx2L, -, -, -, hL', -⟩ := nodup_facts hL
      have hlen' : L'.length = 2 * ℓ := by simp at hlen; omega
      have hw' : ∀ y ∈ L', 2 ≤ twt (χ y) := fun y hy ↦ hw y (by simp [hy])
      have hs : ∀ y ∈ x1 :: x2 :: L', IsStrong (χ y) := fun y hy ↦ isStrong_of_two_le_twt (hw y hy)
      have h1 : 2 ≤ twt (χ x1) := hw x1 (by simp)
      -- Step (a): remove the `B_{23}`-part
      obtain ⟨β, hβ, hzβ⟩ : ∃ β ∈ (cfg3Sp (adjL (x1 :: x2 :: L')) (x1 :: x2 :: L').toFinset :
          Submodule F (Ch F α)), z - bd χ β ∈ aTwo x1 x2 L' := by
        match L', hlen', hL, hz with
        | [], _, _, hz =>
          exact ⟨0, zero_mem _, by rw [map_zero, sub_zero, ← pathCx_pair_eq]; exact hz⟩
        | [_], hlen', _, _ => simp at hlen'; omega
        | x3 :: x4 :: R, _, hL, hz =>
          obtain ⟨β, hβ, h⟩ := claim_stepA χ hL h1 hz hzc
          exact ⟨β, map₂_trip_le_cfg3Sp hL hβ, h⟩
      set P' : Submodule F (Ch F α) := cfg3Sp (adjL (x1 :: x2 :: L')) (x1 :: x2 :: L').toFinset
        with hP'
      have hPP' : (pathCx (x1 :: x2 :: L') : Submodule F (Ch F α)) ≤ P' :=
        pathCx_le_cfg3Sp _ hL
      have hzβc : bd χ (z - bd χ β) = 0 := by rw [map_sub, bd_bd, sub_zero, hzc]
      have hzβh : IsHom (ℓ + 1) (hp (ℓ + 1) (z - bd χ β)) := isHom_hp _ _
      have hzβ' : hp (ℓ + 1) (z - bd χ β) = z - bd χ (hp (ℓ + 2) β) := by
        rw [bd_hp, map_sub, hzh.hp_eq]
      -- Step (b): `H_{ℓ+1}(A) = 0` relative to `S_2`
      have hwT : wsum χ L'.tail = 3 * L'.tail.length :=
        wsum_strong χ _ fun y hy ↦ hs y (by simp [List.mem_of_mem_tail hy])
      have hlT : L'.tail.length = L'.length - 1 := List.length_tail
      have hA := bound_A2 χ hL (hs x1 (by simp)) (ℓ + 1) (by omega)
      obtain ⟨y2, hy2, hz2, hz2h⟩ := hA.hom (aTwo_graded x1 x2 hx12 hL') (sTwo_graded x1 hL')
        (z := z - bd χ (hp (ℓ + 2) β)) (by rw [← hzβ']; exact aTwo_graded x1 x2 hx12 hL' _ _ hzβ)
        (by rw [← hzβ']; exact isHom_hp _ _)
        (by rw [← hzβ', bd_hp, hzβc, map_zero]; exact zero_mem _)
      have hz2c : bd χ (z - bd χ (hp (ℓ + 2) β) - bd χ y2) = 0 := by
        rw [map_sub, bd_bd, sub_zero, ← hzβ', bd_hp, hzβc, map_zero]
      -- Step (c): Künneth for `S_2`
      have hχ1 : χ x1 ≠ 0 := (hs x1 (by simp)).1
      obtain ⟨H, hH, κ, u, hκ, hu, hHeq⟩ := kunneth_single χ hx1L hL' hχ1 hz2 hz2h hz2c
      -- Step (d): the induction hypothesis on `L'`
      have IH := fun k ↦ claim_paths ℓ L' hlen' hL' hw' (u k) (hu k).1 (hu k).2.1 (hu k).2.2
      choose y hy hyk using IH
      have hyoff : ∀ k, SuppOff {x1} (y k) := fun k ↦
        cfg3Sp_le_inSp.trans (inSp_le_offSp (by simpa using hx1L)) (hy k)
      have hYmem : ∑ k, mulB {x1} (vecAt x1 (κ k)) (y k) ∈ P' :=
        sum_mem fun k _ ↦ map₂_single_le_cfg3Sp hL
          (apply_mem_map₂ _ (vecAt_isDsp x1 _) (hy k))
      have hbdY : bd χ (∑ k, mulB {x1} (vecAt x1 (κ k)) (y k)) =
          ∑ k, mulB {x1} (vecAt x1 (κ k)) (bd χ (y k)) := by
        rw [map_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [bd_mulB_single χ (vecAt_isDsp x1 _) (hyoff k), coeffAt_vecAt, hκ k, zero_smul,
          zero_add]
      have hSL : (sTwo x1 L' : Submodule F (Ch F α)) ≤ P' :=
        (sTwo_le_pathCx x1 x2 L').trans hPP'
      have hAL : (aTwo x1 x2 L' : Submodule F (Ch F α)) ≤ P' :=
        (aTwo_le_pathCx x1 x2 L').trans hPP'
      refine ⟨hp (ℓ + 2) β + y2 + H + ∑ k, mulB {x1} (vecAt x1 (κ k)) (y k),
        add_mem (add_mem (add_mem (cfg3Sp_graded _ _ hβ) (hAL hy2)) (hSL hH)) hYmem, ?_⟩
      have : z - bd χ (hp (ℓ + 2) β + y2 + H + ∑ k, mulB {x1} (vecAt x1 (κ k)) (y k)) =
          ∑ k, mulB {x1} (vecAt x1 (κ k)) (u k - bd χ (y k)) := by
        rw [map_add, map_add, map_add, hbdY]
        have e : z - (bd χ (hp (ℓ + 2) β) + bd χ y2 + bd χ H +
            ∑ k, mulB {x1} (vecAt x1 (κ k)) (bd χ (y k))) =
            (z - bd χ (hp (ℓ + 2) β) - bd χ y2 - bd χ H) -
              ∑ k, mulB {x1} (vecAt x1 (κ k)) (bd χ (y k)) := by abel
        rw [e, hHeq, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ ↦ (map_sub _ _ _).symm
      rw [this, evens_cons_cons]
      exact sum_mem fun k _ ↦ mulB_vecAt_mem_kerSp
        (fun h ↦ hx1L (List.mem_toFinset.mp (evens_subset L' h))) (hκ k) (hyk k)

end Claim

end CompatibleDecompositions
end GraphPuzzles
