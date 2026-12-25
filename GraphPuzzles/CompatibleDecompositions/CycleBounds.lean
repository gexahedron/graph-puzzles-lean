module

public import GraphPuzzles.CompatibleDecompositions.CycleCx

@[expose] public section

/-!
# Proposition 3.4: cycles without triples and even cycles

`bound_cyc_min` is inequality (3.6): `6μ(X) ≥ min{6μ(P), 6μ(N_s), W̃_C}`, from the decomposition
of `X` at a position `s`.  `prop_cycles_i` and `prop_cycles_ii_X` are parts (i) and (ii) of
Proposition 3.4 for the complex `X`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Weight sums -/

theorem wsum_append (χ : Fnl F α) : ∀ L R : List α, wsum χ (L ++ R) = wsum χ L + wsum χ R
  | [], R => by simp
  | x :: L, R => by simp only [List.cons_append, wsum_cons, wsum_append χ L R]; omega

theorem wsum_eq_sum (χ : Fnl F α) : ∀ L : List α, L.Nodup →
    wsum χ L = ∑ i ∈ L.toFinset, wt (χ i)
  | [], _ => by simp
  | x :: L, h => by
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using (List.nodup_cons.mp h).1),
      wsum_cons, wsum_eq_sum χ L h.of_cons]

theorem wsum_le_dropLast (χ : Fnl F α) {M : List α} (hM : M ≠ []) :
    wsum χ M ≤ wsum χ M.dropLast + 3 := by
  conv_lhs => rw [← List.dropLast_concat_getLast hM]
  rw [wsum_append]
  have := wt_le (χ (M.getLast hM))
  simp only [wsum_cons, wsum_nil]; omega

theorem wsum_strong (χ : Fnl F α) : ∀ L : List α, (∀ x ∈ L, IsStrong (χ x)) →
    wsum χ L = 3 * L.length
  | [], _ => rfl
  | x :: L, h => by
    simp only [wsum_cons, List.length_cons, wt_of_strong (h x List.mem_cons_self),
      wsum_strong χ L fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    omega

/-! ### Paths inside a configuration space -/

theorem pathCx_le_cfgSp_of {adj : α → α → Prop} {W : Finset α} {L : List α} (hL : L.Nodup)
    (hadj : ∀ u ∈ L, ∀ v ∈ L, adj u v → adjL L u v) (hW : L.toFinset ⊆ W) :
    (pathCx L : Submodule F (Ch F α)) ≤ cfgSp adj W := by
  rw [pathCx_eq_cfgSp L hL]
  exact cfgSp_le_of fun I p hI ↦ hI.mono (hI.sub.trans hW) fun u hu v hv h ↦
    hadj u (List.mem_toFinset.mp (hI.sub hu)) v (List.mem_toFinset.mp (hI.sub hv)) h

/-! ### Inequality (3.6) -/

section Bounds

variable [CharP F 2] (χ : Fnl F α)

theorem bound_cyc_min {s a b : α} {M : List α} (hnd : (s :: a :: (M ++ [b])).Nodup)
    (hM : M ≠ []) {c cN : ℕ} (hP : Bound χ (pathCx (a :: (M ++ [b]))) ⊥ c)
    (hN : Bound χ (pathCx M) ⊥ cN) (hcN : c ≤ cN + 6) (h1 : c ≤ wsum χ M.tail + 12)
    (h2 : c ≤ wsum χ M.dropLast + 12) :
    Bound χ (cfgSp (adjL (s :: a :: (M ++ [b, s]))) (s :: a :: (M ++ [b])).toFinset) ⊥ c := by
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
    obtain ⟨m, M1, rfl⟩ := List.exists_cons_of_ne_nil hM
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
  have hzero : ∀ {B : Finset α} {W A : Submodule F (Ch F α)}, ∀ w ∈ W,
      ∀ T ∈ (⊥ : Submodule F (Ch F α)), mulB B w T ∈ A := fun w _ T hT ↦ by
    rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _
  -- the block `N_s`
  have hA1N : ∀ w ∈ (dsp {s} : Submodule F (Ch F α)), ∀ T ∈ (pathCx M : Submodule F (Ch F α)),
      mulB {s} (bd χ w) T ∈ (pathCx K : Submodule F (Ch F α)) := fun w hw T hT ↦ by
    rw [mulB_single_bd χ hw (hPMoff hT)]; exact smul_mem _ _ (hMK hT)
  have hb1 := bound_blockSpC (χ := χ) (C := {s}) (B := {s}) subset_rfl (W := dsp {s})
    (W' := ⊥) le_rfl bot_le disjoint_bot_right (P := pathCx M) (P' := ⊥) (A := pathCx K)
    hPMoff bot_le hPMg hPg hPc hA1N (fun w hw T hT ↦ hzero w hw T hT)
    (le_comap_secCut_of_offSp (mem_singleton_self s) hPoff) hN
  have hAg1 := hPg.sup (graded_map₂ (B := {s}) le_rfl hPMg)
  have hAc1 : IsSubcx χ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M)) :=
    isSubcx_block le_rfl hPMoff hPc hPMc fun w hw T hT ↦ mem_sup_left (hA1N w hw T hT)
  -- the dimer `{s, a}`
  have hA1D1 : ∀ w ∈ (dimerSp s a : Submodule F (Ch F α)),
      ∀ T ∈ (pathCx M.tail : Submodule F (Ch F α)), mulB {s, a} (bd χ w) T ∈
        pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) := fun w hw T hT ↦ by
    rw [mulB_pair_bd χ hsa (dimerSp_le hsa hw) (hPToff hT)]
    exact add_mem (mem_sup_right (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hsa hw))
        (pathCx_tail_le_self M hT)))
      (mem_sup_left (hAa (apply_mem_map₂ _ (ctr_pair_mem χ (dimerSp_le hsa hw)) hT)))
  have hb2 := bound_blockSpC (χ := χ) (C := {s, a}) (B := {s, a}) subset_rfl
    (W := dimerSp s a) (W' := ⊥) (dimerSp_le hsa) bot_le disjoint_bot_right
    (P := pathCx M.tail) (P' := ⊥) (A := pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M))
    hPToff bot_le hPTg hAg1 hAc1 hA1D1 (fun w hw T hT ↦ hzero w hw T hT)
    (sup_le (le_comap_secCut_of_offSp (by simp) hPoff)
      (le_comap_secCut_of_offSp (by simp) hNoffa)) (prop_paths χ M.tail hMt).1
  have hAg2 := hAg1.sup (graded_map₂ (dimerSp_le hsa) hPTg)
  have hAc2 : IsSubcx χ (pathCx K ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
      map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail)) :=
    isSubcx_block (dimerSp_le hsa) hPToff hAc1 hPTc fun w hw T hT ↦
      mem_sup_left (hA1D1 w hw T hT)
  -- the dimer `{s, b}`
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
    hPDoff bot_le hPDg hAg2 hAc2 hA1D2 (fun w hw T hT ↦ hzero w hw T hT)
    (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hPoff)
      (le_comap_secCut_of_offSp (by simp) hNoffb))
      (le_comap_secCut_of_offSp (by simp) hD1offb)) (prop_paths χ M.dropLast hMd).1
  have hAg3 := hAg2.sup (graded_map₂ (dimerSp_le hsb) hPDg)
  have hc2 : ({s, a} : Finset α).card = 2 := card_pair hsa
  have hc3 : ({s, b} : Finset α).card = 2 := card_pair hsb
  simp only [card_singleton, mul_one, hc2, hc3] at hb1 hb2 hb3
  have hB1 := Bound.trans bot_le hPg hAg1 le_sup_left hP (hb1.mono hcN)
  have hB2 := Bound.trans bot_le hAg1 hAg2 le_sup_left hB1 (hb2.mono (by omega))
  exact Bound.trans bot_le hAg2 hAg3 le_sup_left hB2 (hb3.mono (by omega))

end Bounds

/-! ### Proposition 3.4 for the complex `X` -/

theorem IsCyc.listing {adj : α → α → Prop} {V : Finset α} (hC : IsCyc adj V) {s : α}
    (hs : s ∈ V) : ∃ a b : α, ∃ M : List α, M ≠ [] ∧ (s :: a :: (M ++ [b])).Nodup ∧
      (s :: a :: (M ++ [b])).toFinset = V ∧
      (cfgSp adj V : Submodule F (Ch F α)) =
        cfgSp (adjL (s :: a :: (M ++ [b, s]))) (s :: a :: (M ++ [b])).toFinset := by
  obtain ⟨a, b, M, hM, hnd, hV, hadj⟩ := hC s hs
  exact ⟨a, b, M, hM, hnd, hV, by rw [hV]; exact cfgSp_congr hadj⟩

theorem wsum_listing (χ : Fnl F α) {s a b : α} {M : List α}
    (hnd : (s :: a :: (M ++ [b])).Nodup) :
    ∑ i ∈ (s :: a :: (M ++ [b])).toFinset, wt (χ i) =
      wt (χ s) + wt (χ a) + wsum χ M + wt (χ b) := by
  rw [← wsum_eq_sum χ _ hnd]; simp only [wsum_cons, wsum_append, wsum_nil]; omega

section Prop34

variable [CharP F 2] (χ : Fnl F α)

/-- **Proposition 3.4 (i)** (`prop:even-cycles`): if the cycle has a zero position or two weak
positions, then `6μ(X) ≥ W̃_C`. -/
theorem prop_cycles_i {adj : α → α → Prop} {V : Finset α} (hC : IsCyc adj V)
    (h : (∃ s ∈ V, χ s = 0) ∨ ∃ s ∈ V, ∃ t ∈ V, s ≠ t ∧ IsWeak (χ s) ∧ IsWeak (χ t)) :
    Bound χ (cfgSp adj V) ⊥ (∑ i ∈ V, wt (χ i)) := by
  by_cases hz : ∃ s ∈ V, χ s = 0
  · obtain ⟨s, hs, h0⟩ := hz
    obtain ⟨a, b, M, hM, hnd, hV, heq⟩ := hC.listing (F := F) hs
    obtain ⟨-, -, -, -, -, -, hMnd, hK⟩ := cyc_facts hnd
    rw [heq, ← hV, wsum_listing χ hnd]
    have hs0 : wt (χ s) = 0 := by rw [h0, wt_zero]
    have := wt_le (χ a); have := wt_le (χ b)
    have := wsum_le_tail χ M; have := wsum_le_dropLast χ hM
    refine bound_cyc_min χ hnd hM ((prop_paths χ _ hK).1.mono ?_) (prop_paths χ M hMnd).1
      ?_ ?_ ?_
    all_goals (try simp only [wsum_cons, wsum_append, wsum_nil]); omega
  · obtain ⟨s, hs, t, ht, hst, hws, hwt⟩ := h.resolve_left hz
    push Not at hz
    obtain ⟨a, b, M, hM, hnd, hV, heq⟩ := hC.listing (F := F) hs
    obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
    have hmemV : ∀ {u}, u ∈ s :: a :: (M ++ [b]) → u ∈ V := fun hu ↦ by
      rw [← hV]; exact List.mem_toFinset.mpr hu
    rw [heq, ← hV, wsum_listing χ hnd]
    have hs1 : wt (χ s) = 1 := wt_of_weak hws
    have := wt_le (χ a); have := wt_le (χ b)
    have := wsum_le_tail χ M; have := wsum_le_dropLast χ hM
    have htK : t ∈ a :: (M ++ [b]) := by
      have : t ∈ s :: a :: (M ++ [b]) := by rw [← List.mem_toFinset, hV]; exact ht
      rcases List.mem_cons.mp this with e | h'
      · exact absurd e.symm hst
      · exact h'
    have hP := (prop_paths χ _ hK).2.2 (fun x hx ↦ hz x (hmemV (List.mem_cons_of_mem _ hx)))
      ⟨t, htK, hwt⟩
    by_cases hab_w : IsWeak (χ a) ∨ IsWeak (χ b)
    · have hab4 : wt (χ a) + wt (χ b) ≤ 4 := by
        rcases hab_w with h' | h'
        · rw [wt_of_weak h']; omega
        · rw [wt_of_weak h']; omega
      refine bound_cyc_min χ hnd hM (hP.mono ?_) (prop_paths χ M hMnd).1 ?_ ?_ ?_
      all_goals (try simp only [wsum_cons, wsum_append, wsum_nil]); omega
    · push Not at hab_w
      have hsa' : wt (χ a) = 3 :=
        wt_of_strong ⟨hz a (hmemV (by simp)), hab_w.1⟩
      have hsb' : wt (χ b) = 3 :=
        wt_of_strong ⟨hz b (hmemV (by simp)), hab_w.2⟩
      have htM : t ∈ M := by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at htK
        rcases htK with rfl | h' | rfl
        · exact absurd hwt hab_w.1
        · exact h'
        · exact absurd hwt hab_w.2
      have hN := (prop_paths χ M hMnd).2.2
        (fun x hx ↦ hz x (hmemV (by simp [hx]))) ⟨t, htM, hwt⟩
      refine bound_cyc_min χ hnd hM (hP.mono ?_) hN ?_ ?_ ?_
      all_goals (try simp only [wsum_cons, wsum_append, wsum_nil]); omega

/-- **Proposition 3.4 (ii)**, first part: on an even cycle, `6μ(X) ≥ W̃_C`. -/
theorem prop_cycles_ii_X {adj : α → α → Prop} {V : Finset α} (hC : IsCyc adj V)
    (hn : Even V.card) : Bound χ (cfgSp adj V) ⊥ (∑ i ∈ V, wt (χ i)) := by
  by_cases h : (∃ s ∈ V, χ s = 0) ∨ ∃ s ∈ V, ∃ t ∈ V, s ≠ t ∧ IsWeak (χ s) ∧ IsWeak (χ t)
  · exact prop_cycles_i χ hC h
  push Not at h
  obtain ⟨hnz, hw1⟩ := h
  rcases V.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp only [sum_empty]; exact bound_zero χ _ _
  -- choose `s`: the weak position if there is one
  obtain ⟨s, hs, hstrong⟩ : ∃ s ∈ V, ∀ u ∈ V, u ≠ s → IsStrong (χ u) := by
    by_cases hex : ∃ s ∈ V, IsWeak (χ s)
    · obtain ⟨s, hs, hws⟩ := hex
      exact ⟨s, hs, fun u hu hus ↦ ⟨hnz u hu, hw1 s hs u hu (Ne.symm hus) hws⟩⟩
    · push Not at hex
      exact ⟨s0, hs0, fun u hu _ ↦ ⟨hnz u hu, hex u hu⟩⟩
  obtain ⟨a, b, M, hM, hnd, hV, heq⟩ := hC.listing (F := F) hs
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
  have hmemV : ∀ {u}, u ∈ s :: a :: (M ++ [b]) → u ∈ V := fun hu ↦ by
    rw [← hV]; exact List.mem_toFinset.mpr hu
  have hKs : ∀ x ∈ a :: (M ++ [b]), IsStrong (χ x) := fun x hx ↦
    hstrong x (hmemV (List.mem_cons_of_mem _ hx)) fun e ↦ by
      subst e; exact (List.nodup_cons.mp hnd).1 hx
  have hMs : ∀ x ∈ M, IsStrong (χ x) := fun x hx ↦ hKs x (by simp [hx])
  have hcard : V.card = M.length + 3 := by
    rw [← hV, List.toFinset_card_of_nodup hnd]; simp
  have hlen : 1 ≤ M.length := List.length_pos_iff.mpr hM
  have hWle : ∑ i ∈ V, wt (χ i) ≤ 3 * V.card := by
    rw [← hV, ← wsum_eq_sum χ _ hnd, List.toFinset_card_of_nodup hnd]
    exact wsum_le_length χ _
  rw [heq]
  have hX := bound_cyc_min χ (c := 3 * M.length + 6) hnd hM
    ((prop_paths χ _ hK).1.mono (by rw [wsum_strong χ _ hKs]; simp; omega))
    (prop_paths χ M hMnd).1 (by rw [wsum_strong χ _ hMs])
    (by rw [wsum_strong χ _ fun x hx ↦ hMs x (List.mem_of_mem_tail hx)]; simp; omega)
    (by rw [wsum_strong χ _ fun x hx ↦ hMs x ((List.dropLast_sublist M).subset hx)]; simp
        omega)
  obtain ⟨k, hk⟩ := hn
  intro j hj
  exact hX j (by omega)

end Prop34

end CompatibleDecompositions
end GraphPuzzles
