module

public import GraphPuzzles.CompatibleDecompositions.OddStep4
public import GraphPuzzles.CompatibleDecompositions.OddClaim

@[expose] public section

/-!
# Lemma 4.2 (`lem:odd-rep`)

Let `C` be an odd cycle of length `n = 2m + 1 ≥ 5`.

* `lem_odd_rep_deg`: if `H_j(X') ≠ 0` for some `6j < W_C`, then `j = m` and `W_C ≥ 3n - 2`.
* `lem_odd_rep`: if `6m < W_C` and `s₀` has the smallest weight, there is a numbering
  `C.e : ℤ/n → V` with `C.e 0 = s₀`, and every cycle of degree `m` of `X'` is homologous in `X'`
  to a cycle in `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}` (`kerSp χ (C.plc (-1))`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

theorem cfg3Sp_le_of_restrict {adj adj' : α → α → Prop} {V W : Finset α} (hW : W ⊆ V)
    (hadj : ∀ u ∈ W, ∀ v ∈ W, adj u v → adj' u v) :
    (cfg3Sp adj' W : Submodule F (Ch F α)) ≤ cfg3Sp adj V := by
  rw [cfg3Sp, span_le]
  rintro _ ⟨I, p, h, rfl⟩
  exact wedge_mem_cfg3Sp (h.mono' hW hadj)

variable [CharP F 2] (χ : Fnl F α)

/-- **Lemma 4.2**, first part: `j = m` and `W_C ≥ 3n - 2`. -/
theorem lem_odd_rep_deg {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)
    (hC : IsCyc adj V) (hm : 2 ≤ m) {j : ℕ} (hj : 6 * j < ∑ i ∈ V, twt (χ i))
    (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ j) :
    j = m ∧ 3 * V.card ≤ ∑ i ∈ V, twt (χ i) + 2 := by
  obtain ⟨h1, h2⟩ := odd_step2 χ C hC hm hj h
  refine ⟨h1, ?_⟩
  rw [C.card]; omega

/-- **Lemma 4.2**, second part: classes of degree `m` are carried by kernel products on the
placement `{1, 3, …, 2m-1}`, for a numbering with `w_0` smallest. -/
theorem lem_odd_rep {adj : α → α → Prop} {V : Finset α} {m : ℕ} (hC : IsCyc adj V)
    (hV : V.card = 2 * m + 1) (hm : 2 ≤ m) (hW : 6 * m < ∑ i ∈ V, twt (χ i)) {s0 : α}
    (hs0 : s0 ∈ V) (hmin : ∀ i ∈ V, twt (χ s0) ≤ twt (χ i)) :
    ∃ C : OddCyc adj V m, C.e 0 = s0 ∧
      ∀ z ∈ (cfg3Sp adj V : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
        ∃ y ∈ (cfg3Sp adj V : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) := by
  obtain ⟨a, b, M, hM, hnd, hVl, hadj⟩ := hC s0 hs0
  obtain ⟨C, hC0, hplc⟩ := IsCyc.exists_oddCyc hnd hVl hV hadj
  refine ⟨C, hC0, ?_⟩
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
  have hlenV : V.card = M.length + 3 := by
    rw [← hVl, List.toFinset_card_of_nodup hnd]; simp
  set K := a :: (M ++ [b]) with hKdef
  have hKlen : K.length = 2 * m := by simp [hKdef]; omega
  have hKV : ∀ {u}, u ∈ K → u ∈ V := fun hu ↦ by
    rw [← hVl]; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ hu)
  have hKs0 : ∀ {u}, u ∈ K → u ≠ s0 := fun hu e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hu)
  -- Step 3
  have hW3 : 3 * V.card ≤ ∑ i ∈ V, twt (χ i) + 2 := by rw [hV]; omega
  have hK2 : ∀ x ∈ K, 2 ≤ twt (χ x) := fun x hx ↦
    odd_step3 χ hW3 hs0 hmin x (hKV hx) (hKs0 hx)
  have hKs : ∀ x ∈ K, IsStrong (χ x) := fun x hx ↦ isStrong_of_two_le_twt (hK2 x hx)
  -- Step 4
  have hXeq : (cfgSp adj V : Submodule F (Ch F α)) =
      cfgSp (adjL (s0 :: a :: (M ++ [b, s0]))) (s0 :: a :: (M ++ [b])).toFinset := by
    rw [hVl]; exact cfgSp_congr fun u hu v hv ↦ hadj u (hVl ▸ hu) v (hVl ▸ hv)
  have hB4 := bound_cyc_path χ hnd hM hKs
  rw [← hXeq] at hB4
  have hE4 : ExactRel χ (cfgSp adj V) (pathCx K) m := hB4 m (by omega)
  -- Step 1
  have hWW := sum_twt_le_wt χ V
  have hE1 : ExactRel χ (cfg3Sp adj V) (cfgSp adj V) m :=
    bound_cfg3_cfg χ C hm m (by omega)
  -- combine
  intro z hz hzh hzc
  obtain ⟨y1, hy1, hz1, hz1h⟩ := hE1.hom cfg3Sp_graded cfgSp_graded hz hzh
    (by rw [hzc]; exact zero_mem _)
  have hz1c : bd χ (z - bd χ y1) = 0 := by rw [map_sub, bd_bd, sub_zero, hzc]
  obtain ⟨y2, hy2, hz2, hz2h⟩ := hE4.hom cfgSp_graded (pathCx_graded K hK) hz1 hz1h
    (by rw [hz1c]; exact zero_mem _)
  have hz2c : bd χ (z - bd χ y1 - bd χ y2) = 0 := by rw [map_sub, bd_bd, sub_zero, hz1c]
  obtain ⟨y3, hy3, hz3⟩ := claim_paths χ m K hKlen hK hK2 _ hz2 hz2h hz2c
  have hy3' : y3 ∈ (cfg3Sp adj V : Submodule F (Ch F α)) := by
    refine cfg3Sp_le_of_restrict (fun u hu ↦ hKV (List.mem_toFinset.mp hu))
      (fun u hu v hv h ↦ ?_) hy3
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    exact (cyc_adj_erase hnd (hKs0 hu') (hKs0 hv')).mp ((hadj u (hKV hu') v (hKV hv')).mp h)
  refine ⟨y1 + y2 + y3, add_mem (add_mem hy1 (cfgSp_le_cfg3Sp hy2)) hy3', ?_⟩
  rw [hplc, map_add, map_add]
  convert hz3 using 1
  abel

end CompatibleDecompositions
end GraphPuzzles
