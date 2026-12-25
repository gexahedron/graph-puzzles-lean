module

public import GraphPuzzles.CompatibleDecompositions.OddRep

@[expose] public section

/-!
# Lemma 4.2 for every numbering with `w₀` smallest

`lem_odd_rep` produces one numbering `C` with `C.e 0 = s₀`.  The paper asserts the conclusion
for every numbering `0, 1, …, 2m` of the positions around the cycle (in either direction) in
which `w₀` is the smallest weight.  Here a numbering is any `C : OddCyc adj V m`; from it we
read off the listing `C.e 0, C.e 1, …, C.e (2m)` of the cycle (`OddCyc.exists_listing`) and run
the proof of `lem_odd_rep` with this listing (`lem_odd_rep_all`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace OddCyc

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ}

/-- The listing `C.e 0, C.e 1, …, C.e (2m)` of the cycle, in the form used by `IsCyc`, whose
tail has the placement `{1, 3, …, 2m-1}` in its even places. -/
theorem exists_listing (C : OddCyc adj V m) (hm : 2 ≤ m) :
    ∃ a b : α, ∃ M : List α, M ≠ [] ∧ (C.e 0 :: a :: (M ++ [b])).Nodup ∧
      (C.e 0 :: a :: (M ++ [b])).toFinset = V ∧
      (∀ u ∈ V, ∀ v ∈ V, (adj u v ↔ adjL (C.e 0 :: a :: (M ++ [b, C.e 0])) u v)) ∧
      C.plc (-1) = evens (a :: (M ++ [b])) := by
  set f : ℕ → α := fun i ↦ C.pt 0 i with hf
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by omega⟩
  set M := arcL (fun i ↦ f (i + 2)) k with hMdef
  have hf0 : f 0 = C.e 0 := C.pt_zero 0
  have hfw : f (2 * m + 1) = C.e 0 := by
    rw [← hf0]
    have h := C.pt_wrap 0 0
    rw [Nat.zero_add] at h
    exact h
  have htail : arcL (fun i ↦ f (i + 1)) (2 * m) = f 1 :: (M ++ [f (2 * m)]) := by
    rw [hk, show k + 2 = (k + 1) + 1 from rfl, arcL_add _ (k + 1) 1, arcL_succ, arcL_succ,
      arcL_zero]
    rfl
  have hL : arcL f (2 * m + 1) = C.e 0 :: f 1 :: (M ++ [f (2 * m)]) := by
    rw [arcL_succ, htail, hf0]
  have hL' : arcL f (2 * m + 2) = C.e 0 :: f 1 :: (M ++ [f (2 * m), C.e 0]) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, arcL_add _ (2 * m + 1) 1, hL, arcL_succ,
      arcL_zero, add_zero, hfw]
    simp
  refine ⟨f 1, f (2 * m), M, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMdef, ← List.length_pos_iff_ne_nil, length_arcL]; omega
  · rw [← hL]
    exact nodup_arcL fun i hi j hj e ↦ (C.pt_eq_iff 0 hi hj).mp e
  · rw [← hL]
    ext v
    rw [List.mem_toFinset, mem_arcL]
    constructor
    · rintro ⟨i, -, rfl⟩; exact C.pt_mem 0 i
    · intro hv
      obtain ⟨c, hc, rfl⟩ := C.exists_pt 0 hv
      exact ⟨c, hc, rfl⟩
  · intro u hu v hv
    obtain ⟨a', ha', rfl⟩ := C.exists_pt 0 hu
    obtain ⟨b', hb', rfl⟩ := C.exists_pt 0 hv
    rw [C.adj_pt 0 ha' hb', ← hL', adjL_arcL]
    have hf2 : f (2 * m + 1) = C.pt 0 0 := by rw [hfw, C.pt_zero]
    have hfeq : ∀ c i, c < 2 * m + 1 → i < 2 * m + 1 → (C.pt 0 c = f i ↔ c = i) :=
      fun c i hc hi ↦ C.pt_eq_iff 0 hc hi
    constructor
    · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨a', by omega, Or.inl ⟨rfl, by rw [h]⟩⟩
      · exact ⟨b', by omega, Or.inr ⟨by rw [h], rfl⟩⟩
      · subst h1 h2
        exact ⟨2 * m, by omega, Or.inl ⟨rfl, hf2.symm⟩⟩
      · subst h1 h2
        exact ⟨2 * m, by omega, Or.inr ⟨hf2.symm, rfl⟩⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge (i + 1) (2 * m + 1) with hi1 | hi1
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hfeq a' i ha' (by omega)] at h1
          rw [hfeq b' (i + 1) hb' hi1] at h2
          omega
        · rw [hfeq a' (i + 1) ha' hi1] at h1
          rw [hfeq b' i hb' (by omega)] at h2
          omega
      · have hi2 : i = 2 * m := by omega
        subst hi2
        rw [hf2] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hfeq a' (2 * m) ha' (by omega)] at h1
          rw [C.pt_eq_iff 0 hb' (by omega)] at h2
          omega
        · rw [C.pt_eq_iff 0 ha' (by omega)] at h1
          rw [hfeq b' (2 * m) hb' (by omega)] at h2
          omega
  · rw [← htail, evens_arcL]
    ext u
    simp only [mem_plc, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      simp only [hf, pt]
      congr 1; push_cast; ring
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      simp only [hf, pt]
      congr 1; push_cast; ring

end OddCyc

variable {F : Type*} [Field F] [CharP F 2] (χ : Fnl F α)

/-- **Lemma 4.2**, second part, for every numbering: if `6m < W_C` and the positions of `C` are
numbered `0, 1, …, 2m` around `C` (by `C`) so that `w_0` is the smallest weight, then every
cycle of degree `m` of `X'` is homologous in `X'` to a cycle in `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}`. -/
theorem lem_odd_rep_all {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)
    (hm : 2 ≤ m) (hW : 6 * m < ∑ i ∈ V, twt (χ i))
    (hmin : ∀ i ∈ V, twt (χ (C.e 0)) ≤ twt (χ i)) :
    ∀ z ∈ (cfg3Sp adj V : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
      ∃ y ∈ (cfg3Sp adj V : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) := by
  obtain ⟨a, b, M, hM, hnd, hVl, hadj, hplc⟩ := C.exists_listing hm
  set s0 := C.e 0 with hs0def
  have hs0 : s0 ∈ V := C.mem 0
  have hV := C.card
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

/-- **Lemma 4.2** in the paper's form: if `H_j(X') ≠ 0` for some `j < W_C/6`, then `j = m`,
`W_C ≥ 3n - 2`, and for every numbering `0, 1, …, 2m` of the positions around `C` in which
`w_0` is the smallest weight, every class in `H_m(X')` is represented by a cycle in
`K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}`. -/
theorem lem_odd_rep_paper {adj : α → α → Prop} {V : Finset α} {m : ℕ} (hC : IsCyc adj V)
    (C₀ : OddCyc adj V m) (hm : 2 ≤ m) {j : ℕ} (hj : 6 * j < ∑ i ∈ V, twt (χ i))
    (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ j) :
    j = m ∧ 3 * V.card ≤ ∑ i ∈ V, twt (χ i) + 2 ∧
      ∀ C : OddCyc adj V m, (∀ i ∈ V, twt (χ (C.e 0)) ≤ twt (χ i)) →
        ∀ z ∈ (cfg3Sp adj V : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
          ∃ y ∈ (cfg3Sp adj V : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) := by
  obtain ⟨hjm, hW⟩ := lem_odd_rep_deg χ C₀ hC hm hj h
  subst hjm
  exact ⟨rfl, hW, fun C hmin ↦ lem_odd_rep_all χ C hm hj hmin⟩

end CompatibleDecompositions
end GraphPuzzles
