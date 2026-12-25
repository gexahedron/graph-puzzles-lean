module

public import GraphPuzzles.EvenCycles.AlgoStepSupp4

@[expose] public section

/-!
# Steps `supp` and `theta`: the restorations on frames and presentations

The computable forms of the restorations in the proof of Lemma 2.4 and of Lemma 4.2 (theta):

* `outECD_of_pathChain` (`hasECD_of_pathChain`): restoring the private vertex `p_v`;
* `outA` (`stepA`): case A, the mark is replaced by the chain of the path `u v w`;
* `outB` (`stepB`): case B, Operation II is undone;
* `outBase` (`base_cycle` and the base case of `lemma_2_4`): the frame is a cycle of length two;
* `outTheta` (`theta_hasECD`): the theta graph.
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles Pres

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

section Step

variable {v : V} {k : Fin 3} {u w : V} {j l : Fin 3}
variable (hP : WF F P) (h : F.SuppHyp v k (u, j) (w, l))
include hP h

/-- **Restoring `p_v`** (the computable form of `hasECD_of_pathChain`). -/
theorem outECD_of_pathChain {o : List (List (N × F₂))}
    (hH : OutECD (chainFrom (P.ν (u, j)) (pathChain F P v k u j) + outer F P v u w j l) o) :
    OutECD (HH F P) (subdivOut (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.ν (v, k)) (P.τ v (k + 2))
      (P.τ v (k + 1)) o) := by
  rw [HH_decomp h]
  rw [pathChain_from hP h] at hH
  set X := hm F P (u, j) + hm F P (v, k + 1) + hm F P (v, k + 2) + hm F P (w, l) with hX
  have e1 : hm F P (u, j) + hm F P (v, k + 1) +
        digon (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.τ v k) (P.τ v (k + 2) + P.τ v (k + 1)) +
        hm F P (v, k + 2) + hm F P (w, l) + outer F P v u w j l =
      (s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v (k + 2) + P.τ v (k + 1)) ::ₘ
        ((s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ (X + outer F P v u w j l)) := by
    simp only [hX, digon]; mabel
  rw [e1] at hH
  have hne := Pres.fin3_ne k
  have hp1 : P.ν (v, k) ≠ P.ν (v, k + 1) :=
    ν_ne_of_fst_eq hP h.hv h.hv rfl (by simp)
  have hp2 : P.ν (v, k) ≠ P.ν (v, k + 2) :=
    ν_ne_of_fst_eq hP h.hv h.hv rfl (by simp)
  have hpX : ¬ VMem (P.ν (v, k)) ((s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ
      (X + outer F P v u w j l)) := by
    simp only [vmem_cons, hX, vmem_add, Sym2.mem_iff, not_or]
    refine ⟨⟨hp1, hp2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, p_not_vmem_outer hP h⟩
    · intro hv; exact huv h (p_not_owned hP h (hu h) (owns_of_vmem_hm hv))
    · intro hv
      have := owns_of_vmem_hm hv
      rcases owns_ν hP h.hv h.hv this with he | he
      · exact hne.1 (congrArg Prod.snd he)
      · rw [h.hk] at he; exact hne.1 (congrArg Prod.snd he)
    · intro hv
      have := owns_of_vmem_hm hv
      rcases owns_ν hP h.hv h.hv this with he | he
      · exact hne.2.1 (congrArg Prod.snd he)
      · rw [h.hk] at he; exact hne.2.1 (congrArg Prod.snd he)
    · intro hv; exact hwv h (p_not_owned hP h (hw h) (owns_of_vmem_hm hv))
  have := OutECD.subdivide hH hpX hp1 hp2
  refine this.congr ?_
  rw [pathPart, tri_rot P v k, Sym2.eq_swap (a := P.ν (v, k + 1)) (b := P.ν (v, k)), hX]
  mabel

/-- **Lemma 2.4, case A, restoration** (the computable form of `stepA`). -/
theorem outA (hodd : HasOddDigon (pathChain F P v k u j)) {o : List (List (N × F₂))}
    (hH : OutECD (HH (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l)
      (chainParity (pathChain F P v k u j)))) o) :
    OutECD (HH F P) (subdivOut (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.ν (v, k)) (P.τ v (k + 2))
      (P.τ v (k + 1)) (chainRestoreOut (P.ν (u, j)) (P.ν (w, l)) (P.ν (v, k))
        (chainParity (pathChain F P v k u j)) (pathChain F P v k u j) o)) := by
  set par := chainParity (pathChain F P v k u j) with hpar
  set P' := presA P (P.ν (v, k)) (u, j) (w, l) par with hP'def
  rw [hP'def, HH_presA hP h par, ← hP'def] at hH
  apply outECD_of_pathChain hP h
  have hmk : (F.suppress h true).mkd (u, j) = true := suppress_mkd_u h true
  have hmate : (F.suppress h true).mate (u, j) = (w, l) := suppress_mate_u h true
  have hwl := wl_ne_uj h
  have hec : edgeChain (F.suppress h true) P' (u, j) =
      if par = 0 then [(0, 1, P.ν (v, k)), (0, 1, P.ν (w, l))] else [(0, 1, P.ν (w, l))] := by
    simp [edgeChain, hmk, hmate, hP'def, presA, hwl]
  rw [hec] at hH
  have hAB : P.ν (u, j) ≠ P.ν (w, l) := fun e ↦
    ν_ne_far hP (hu h) (hw h) (Ne.symm hwl) (by rw [mate_u h]) (hwv h) e.symm
  rcases F₂_cases par with hp0 | hp1
  · rw [ite_eq_left hp0] at hH
    rw [hp0]
    exact chainRestore_two hH (p_not_vmem_outer hP h) hAB hodd (pathChain_nodup hP h)
      (pathChain_internal hP h) (pathChain_end hP h) (hpar ▸ hp0)
  · rw [ite_eq_right (by rw [hp1]; decide)] at hH
    rw [hp1]
    exact chainRestore_one (p := P.ν (v, k)) hH hodd (pathChain_nodup hP h)
      (pathChain_internal hP h) (pathChain_end hP h) (hpar ▸ hp1)

/-- **Lemma 2.4, case B, restoration** (the computable form of `stepB`). -/
theorem outB (hev : ¬ HasOddDigon (pathChain F P v k u j)) {o : List (List (N × F₂))}
    (hH : OutECD (HH (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k))) o) :
    OutECD (HH F P) (subdivOut (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.ν (v, k)) (P.τ v (k + 2))
      (P.τ v (k + 1)) (unsplitOut (P.ν (u, j)) (P.ν (w, l)) (P.ν (u, j + 2)) (P.ν (u, j + 1))
        (P.ν (w, l + 2)) (P.ν (w, l + 1)) (P.τ u (j + 1)) (P.τ u (j + 2)) (P.τ w (l + 1))
        (P.τ w (l + 2)) (P.τ v k) o)) := by
  have hmu := B_mk_u hP h hev
  have hmd := B_mk_d₂ hP h hev
  have hc := B_c hP h hev
  have hν₂ := B_ν₂ hP h hev
  have hpc : pathChain F P v k u j =
      [(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2))] := by
    simp [pathChain, edgeChain, hmu, hmd]
  have heq : chainFrom (P.ν (u, j)) (pathChain F P v k u j) + outer F P v u w j l =
      (s(P.ν (u, j), P.ν (u, j + 2)), P.τ u (j + 1)) ::ₘ
      (s(P.ν (u, j), P.ν (u, j + 1)), P.τ u (j + 2)) ::ₘ
      (s(P.ν (w, l), P.ν (w, l + 2)), P.τ w (l + 1)) ::ₘ
      (s(P.ν (w, l), P.ν (w, l + 1)), P.τ w (l + 2)) ::ₘ
      (digon (P.ν (u, j)) (P.ν (w, l)) (P.τ v k) (P.τ v k) + restB F P v u w j l) := by
    rw [hpc, outer, restB, tri_rot P u j, tri_rot P w l]
    simp only [chainFrom_cons, chainFrom_nil, add_zero, hν₂, hc, digon]
    mabel
  have hu' := hu h; have hw' := hw h
  have huw' := huw h
  have hne := Pres.fin3_ne j; have hne' := Pres.fin3_ne l
  rw [HH_presB hP h hev] at hH
  apply outECD_of_pathChain hP h
  rw [heq]
  have hfresh : ∀ e : Dart V, (e = (u, j) ∨ e = (w, l)) →
      ¬ VMem (P.ν e) (restB F P v u w j l) := by
    intro e he hv
    have hev' : e.1 ∈ F.vs := by rcases he with rfl | rfl; exacts [hu', hw']
    obtain ⟨d, hd, hdv, hd1, hd2, hdo⟩ := owner_restB hP h hev hv
    rcases owns_ν hP hev' hd hdo with rfl | rfl
    · rcases he with rfl | rfl
      · exact hd1 rfl
      · exact hd2 rfl
    · rcases he with rfl | rfl
      · rw [mate_u h] at hdv; exact hdv rfl
      · rw [mate_w h] at hdv; exact hdv rfl
  have hmu' : (F.mate (u, j)).1 = v := by rw [mate_u h]
  have hmw' : (F.mate (w, l)).1 = v := by rw [mate_w h]
  exact OutECD.unsplit hH (hfresh _ (Or.inl rfl)) (hfresh _ (Or.inr rfl))
    (ν_ne_far hP hu' hw' (Ne.symm (wl_ne_uj h)) hmu' (hwv h))
    (fun e ↦ ν_ne_far hP hw' hu' (by simp [Ne.symm huw']) hmw' (huv h) e.symm)
    (fun e ↦ ν_ne_far hP hw' hu' (by simp [Ne.symm huw']) hmw' (huv h) e.symm)
    (ν_ne_of_fst_eq hP hw' hw' rfl (by simp))
    (ν_ne_of_fst_eq hP hw' hw' rfl (by simp))

end Step

/-! ### The frame is a cycle of length two -/

/-- The third index. -/
def third (a b : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b then 0 else if (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b then 1 else 2

theorem third_spec : ∀ a b : Fin 3, a ≠ b → third a b ≠ a ∧ third a b ≠ b ∧
    ((a = third a b + 1 ∧ b = third a b + 2) ∨ (a = third a b + 2 ∧ b = third a b + 1)) := by
  decide

/-- The output in the base case: the decomposition of the cyclic chain of digons (Lemma 2.3),
with `p_v` and `p_u` restored. -/
def baseOut (P : Pres V N) (ec₁ ec₂ : List (F₂ × F₂ × N)) (v : V) (k : Fin 3) (u : V)
    (a b : Fin 3) : List (List (N × F₂)) :=
  subdivOut (P.ν (u, b)) (P.ν (u, a)) (P.ν (u, third a b)) (P.τ u a) (P.τ u b)
    (subdivOut (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.ν (v, k)) (P.τ v (k + 2)) (P.τ v (k + 1))
      (cycChainOut (P.ν (u, a)) (ec₁ ++
        [(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2))] ++ ec₂ ++
        [(P.τ u (third a b), P.τ u a + P.τ u b, P.ν (u, a))])))

/-- **The frame is a cycle of length two** (the computable form of `base_cycle`). -/
theorem outBase_core (hP : WF F P) {v u : V} {k a b : Fin 3} (hv : v ∈ F.vs) (hu : u ∈ F.vs)
    (huv : u ≠ v) (hk : F.mate (v, k) = (v, k)) (h1 : F.mate (v, k + 1) = (u, a))
    (h2 : F.mate (v, k + 2) = (u, b)) (hi₃ : F.mate (u, third a b) = (u, third a b))
    (hia : third a b ≠ a) (hib : third a b ≠ b)
    (htri : tri P u = (s(P.ν (u, a), P.ν (u, b)), P.τ u (third a b)) ::ₘ
      (s(P.ν (u, third a b), P.ν (u, b)), P.τ u a) ::ₘ
      (s(P.ν (u, third a b), P.ν (u, a)), P.τ u b) ::ₘ 0)
    (hH : HH F P = block F P v + (tri P u + hm F P (u, a) + hm F P (u, b)))
    (hs : sgn (HH F P) = 0) :
    OutECD (HH F P) (baseOut P (edgeChain F P (u, a)) (edgeChain F P (v, k + 2)) v k u a b) := by
  set i₃ := third a b with hi₃def
  set c₀ := P.τ u i₃
  set c₁ := P.τ u a
  set c₂ := P.τ u b
  have hne := fin3_ne k
  have hma : F.mate (u, a) = (v, k + 1) := by rw [← h1, F.mate_mate]
  have hnda : F.mate (u, a) ≠ (u, a) := by
    rw [hma]; intro he; exact huv (congrArg Prod.fst he).symm
  have hnd2 : F.mate (v, k + 2) ≠ (v, k + 2) := by
    rw [h2]; intro he; exact huv (congrArg Prod.fst he)
  set L : List (F₂ × F₂ × N) := edgeChain F P (u, a) ++
    [(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2))] ++ edgeChain F P (v, k + 2) ++
    [(c₀, c₁ + c₂, P.ν (u, a))] with hL
  have hfrom : chainFrom (P.ν (u, a)) L =
      hm F P (u, a) + hm F P (v, k + 1) +
        digon (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.τ v k) (P.τ v (k + 2) + P.τ v (k + 1)) +
        hm F P (v, k + 2) + hm F P (u, b) + digon (P.ν (u, b)) (P.ν (u, a)) c₀ (c₁ + c₂) := by
    simp only [hL, chainFrom_append, chainEnd_append, chainEnd_edgeChain hP hu hnda, hma,
      chainEnd_cons, chainEnd_nil, chainFrom_cons, chainFrom_nil, add_zero,
      chainEnd_edgeChain hP hv hnd2, h2]
    rw [chainFrom_edgeChain hP hu hnda, chainFrom_edgeChain hP hv hnd2, hma, h2]
    abel
  have hend : chainEnd (P.ν (u, a)) L = P.ν (u, a) := by
    simp [hL, chainEnd_append]
  have hlen : 2 ≤ L.length := by simp [hL]; omega
  have hnodup : (chainTail L).Nodup := by
    have hperm : (chainTail L).Perm (nodes F P (u, a) ++ nodes F P (v, k + 2)) := by
      have : chainTail L = (chainTail (edgeChain F P (u, a)) ++ nodes F P (v, k + 2)) ++
          [P.ν (u, a)] := by
        simp [hL, chainTail_append, nodes]
      rw [this]
      exact (List.perm_append_singleton _ _).trans (by simp [nodes])
    rw [hperm.nodup_iff]
    refine List.nodup_append.mpr ⟨nodes_nodup hP hu hnda, nodes_nodup hP hv hnd2, ?_⟩
    rintro x hx y hy rfl
    rcases owns_unique hP hu hv (owns_of_mem_nodes hx) (owns_of_mem_nodes hy) with he | he
    · exact huv (congrArg Prod.fst he).symm
    · rw [hma] at he; exact hne.2.2 (congrArg Prod.snd he)
  have hvk : hm F P (v, k) = 0 := hm_of_not_mk P (mkd_false_of_dangling hk)
  have hpar : chainParity L = 0 := by
    rw [← sgn_chainFrom (P.ν (u, a)), hfrom, ← hs, hH, block_rot F P v k, hvk, tri_rot P v k, htri]
    simp only [sgn_add, sgn_digon, sgn_cons, sgn_zero, add_zero]
    abel
  have hc := outECD_cyclic_chain hlen hend hnodup hpar
  rw [hfrom] at hc
  -- restore `p_v`
  have hk1 : (v, k + 1) ≠ (v, k) := by simp
  have hk2 : (v, k + 2) ≠ (v, k) := by simp
  have hua : (u, a) ≠ (v, k) := by simp [huv]
  have hub : (u, b) ≠ (v, k) := by simp [huv]
  have e1 : hm F P (u, a) + hm F P (v, k + 1) +
        digon (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.τ v k) (P.τ v (k + 2) + P.τ v (k + 1)) +
        hm F P (v, k + 2) + hm F P (u, b) + digon (P.ν (u, b)) (P.ν (u, a)) c₀ (c₁ + c₂) =
      (s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v (k + 2) + P.τ v (k + 1)) ::ₘ
        ((s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ
          (hm F P (u, a) + hm F P (v, k + 1) + hm F P (v, k + 2) + hm F P (u, b) +
            digon (P.ν (u, b)) (P.ν (u, a)) c₀ (c₁ + c₂))) := by
    simp only [digon]; mabel
  rw [e1] at hc
  have hp1 := dang_ne hP hv hk hv hk1
  have hp2 := dang_ne hP hv hk hv hk2
  have hpa := dang_ne hP hv hk hu hua
  have hpb := dang_ne hP hv hk hu hub
  have hc2 := OutECD.subdivide (p := P.ν (v, k)) hc (by
    simp only [vmem_cons, vmem_add, Sym2.mem_iff, not_or, digon, not_vmem_zero, or_false]
    refine ⟨⟨hp1, hp2⟩, ⟨⟨⟨dang_not_vmem_hm hP hv hk hu hua, dang_not_vmem_hm hP hv hk hv hk1⟩,
      dang_not_vmem_hm hP hv hk hv hk2⟩, dang_not_vmem_hm hP hv hk hu hub⟩,
      ⟨hpb, hpa⟩, ⟨hpb, hpa⟩⟩) hp1 hp2
  -- restore `p_u`
  have hia' : (u, a) ≠ (u, i₃) := by simpa using Ne.symm hia
  have hib' : (u, b) ≠ (u, i₃) := by simpa using Ne.symm hib
  have hvk' : (v, k) ≠ (u, i₃) := by simp [Ne.symm huv]
  have hvk1 : (v, k + 1) ≠ (u, i₃) := by simp [Ne.symm huv]
  have hvk2 : (v, k + 2) ≠ (u, i₃) := by simp [Ne.symm huv]
  have e2 : (s(P.ν (v, k + 1), P.ν (v, k)), P.τ v (k + 2)) ::ₘ
        (s(P.ν (v, k), P.ν (v, k + 2)), P.τ v (k + 1)) ::ₘ
        (s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ
          (hm F P (u, a) + hm F P (v, k + 1) + hm F P (v, k + 2) + hm F P (u, b) +
            digon (P.ν (u, b)) (P.ν (u, a)) c₀ (c₁ + c₂)) =
      (s(P.ν (u, b), P.ν (u, a)), c₁ + c₂) ::ₘ
        ((s(P.ν (u, b), P.ν (u, a)), c₀) ::ₘ (s(P.ν (v, k + 1), P.ν (v, k)), P.τ v (k + 2)) ::ₘ
          (s(P.ν (v, k), P.ν (v, k + 2)), P.τ v (k + 1)) ::ₘ
          (s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ
            (hm F P (u, a) + hm F P (v, k + 1) + hm F P (v, k + 2) + hm F P (u, b))) := by
    simp only [digon]; mabel
  rw [e2] at hc2
  have hq := fun {d : Dart V} (hd : d.1 ∈ F.vs) (hne : d ≠ (u, i₃)) ↦ dang_ne hP hu hi₃ hd hne
  have hc3 := OutECD.subdivide (p := P.ν (u, i₃)) hc2 (by
    simp only [vmem_cons, vmem_add, Sym2.mem_iff, not_or]
    exact ⟨⟨hq hu hib', hq hu hia'⟩, ⟨hq hv hvk1, hq hv hvk'⟩, ⟨hq hv hvk', hq hv hvk2⟩,
      ⟨hq hv hvk1, hq hv hvk2⟩, ⟨⟨⟨dang_not_vmem_hm hP hu hi₃ hu hia',
        dang_not_vmem_hm hP hu hi₃ hv hvk1⟩, dang_not_vmem_hm hP hu hi₃ hv hvk2⟩,
        dang_not_vmem_hm hP hu hi₃ hu hib'⟩⟩) (hq hu hib') (hq hu hia')
  refine hc3.congr ?_
  rw [hH, block_rot F P v k, hvk, tri_rot P v k, htri,
    Sym2.eq_swap (a := P.ν (v, k + 1)) (b := P.ν (v, k)),
    Sym2.eq_swap (a := P.ν (u, b)) (b := P.ν (u, i₃)),
    Sym2.eq_swap (a := P.ν (u, b)) (b := P.ν (u, a))]
  mabel

/-- **The base case of Lemma 2.4**: a vertex `v` of degree two both of whose edges go to the
same vertex `u`; the frame is then a cycle of length two (by connectivity and
bridgelessness, as in the proof of `lemma_2_4`). -/
theorem outBase (hP : WF F P) (hc : F.Connected) (hb : F.Bridgeless) {v u : V} {k a b : Fin 3}
    (hv : v ∈ F.vs) (hk : F.mate (v, k) = (v, k)) (hM₁ : F.mate (v, k + 1) = (u, a))
    (hM₂ : F.mate (v, k + 2) = (u, b)) (hs : sgn (HH F P) = 0) :
    OutECD (HH F P) (baseOut P (edgeChain F P (u, a)) (edgeChain F P (v, k + 2)) v k u a b) := by
  have hne := fin3_ne k
  have hd₁ : F.mate (v, k + 1) ≠ (v, k + 1) := fun he ↦
    hne.1 (F.one_dangling v hv _ _ he hk)
  have hm1 : (F.mate (v, k + 1)).1 ∈ F.vs := F.mate_vs _ hv
  have hl1 : (F.mate (v, k + 1)).1 ≠ v := F.loopless _ hv hd₁
  rw [hM₁] at hm1 hl1
  simp only at hm1 hl1
  have hab : a ≠ b := by
    intro he; subst he
    rw [← hM₂] at hM₁
    exact hne.2.2 (congrArg Prod.snd (F.mate_injective hM₁)).symm
  have hma : F.mate (u, a) = (v, k + 1) := by rw [← hM₁, F.mate_mate]
  have hmb : F.mate (u, b) = (v, k + 2) := by rw [← hM₂, F.mate_mate]
  have hX : ({v, u} : Finset V) ⊆ F.vs := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [hv, hm1]
  have h2 : F.vs.card ≤ 2 := by
    by_contra h2
    push Not at h2
    have hcut : ∀ d ∈ F.cut {v, u}, d.1 = u ∧ d ≠ (u, a) ∧ d ≠ (u, b) := by
      intro d hd
      rw [Frame.mem_cut] at hd
      obtain ⟨hdX, hnd, hout⟩ := hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdX hout
      rcases hdX with hdv | hdu
      · exfalso
        have he : d = (v, d.2) := by rw [← hdv]
        rcases fin3_cases k d.2 with hj | hj | hj <;> rw [hj] at he <;> subst he
        · exact hnd hk
        · rw [hM₁] at hout; exact hout.2 rfl
        · rw [hM₂] at hout; exact hout.2 rfl
      · refine ⟨hdu, ?_, ?_⟩
        · rintro rfl; rw [hma] at hout; exact hout.1 rfl
        · rintro rfl; rw [hmb] at hout; exact hout.1 rfl
    have hle : (F.cut {v, u}).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun d hd d' hd' ↦ ?_
      obtain ⟨h1, h2, h3⟩ := hcut d hd
      obtain ⟨h1', h2', h3'⟩ := hcut d' hd'
      have e1 : d = (u, d.2) := by rw [← h1]
      have e2 : d' = (u, d'.2) := by rw [← h1']
      rw [e1, e2, fin3_pigeon d.2 d'.2 a b hab (fun e ↦ h2 (by rw [e1, e]))
        (fun e ↦ h3 (by rw [e1, e])) (fun e ↦ h2' (by rw [e2, e])) (fun e ↦ h3' (by rw [e2, e]))]
    have h0 : (F.cut {v, u}).card = 0 := by
      have := hb {v, u} hX; omega
    have hne' := hc.2 {v, u} hX (Finset.insert_nonempty _ _) (by
      intro he; rw [← he, Finset.card_pair (Ne.symm hl1)] at h2; omega)
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hne'
    exact Finset.not_nonempty_empty hne'
  have hvs : ({v, u} : Finset V) = F.vs :=
    Finset.eq_of_subset_of_card_le hX (by rw [Finset.card_pair (Ne.symm hl1)]; exact h2)
  obtain ⟨hia, hib, hcase⟩ := third_spec a b hab
  have hi₃ : F.mate (u, third a b) = (u, third a b) := by
    by_contra hnd
    have h1 := F.mate_vs (u, third a b) hm1
    have h2' := F.loopless (u, third a b) hm1 hnd
    rw [← hvs] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · have he : F.mate (u, third a b) = (v, (F.mate (u, third a b)).2) := by rw [← h1]
      rcases fin3_cases k (F.mate (u, third a b)).2 with hj | hj | hj <;> rw [hj] at he
      · rw [F.mate_eq_iff, hk] at he; exact hl1 (congrArg Prod.fst he)
      · rw [F.mate_eq_iff, hM₁] at he; exact hia (congrArg Prod.snd he)
      · rw [F.mate_eq_iff, hM₂] at he; exact hib (congrArg Prod.snd he)
    · exact h2' h1
  have hH : HH F P = block F P v + (tri P u + hm F P (u, a) + hm F P (u, b)) := by
    have hui : hm F P (u, third a b) = 0 := hm_of_not_mk P (mkd_false_of_dangling hi₃)
    rw [HH, ← hvs, Finset.sum_pair (Ne.symm hl1), block_rot F P u (third a b), hui]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; abel
    · rw [← h1, ← h2]; abel
  have htri : tri P u = (s(P.ν (u, a), P.ν (u, b)), P.τ u (third a b)) ::ₘ
      (s(P.ν (u, third a b), P.ν (u, b)), P.τ u a) ::ₘ
      (s(P.ν (u, third a b), P.ν (u, a)), P.τ u b) ::ₘ 0 := by
    rw [tri_rot P u (third a b)]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, Sym2.eq_swap (a := P.ν (u, b)),
        Multiset.cons_swap (s(P.ν (u, third a b), P.ν (u, a)), P.τ u b)
          (s(P.ν (u, third a b), P.ν (u, b)), P.τ u a)]
  exact outBase_core hP hv hm1 hl1 hk hM₁ hM₂ hi₃ hia hib htri hH hs

/-! ### The theta graph -/

/-- The output for the theta graph: the decomposition of the cyclic chain of its three
digons (Lemma 2.3). -/
def thetaOut (P : Pres V N) (u v : V) (π : Fin 3 → Fin 3) : List (List (N × F₂)) :=
  cycChainOut (P.ν (u, 0)) [(P.τ u 2, P.τ v (π 2), P.ν (u, 1)),
    (P.τ u 0, P.τ v (π 0), P.ν (u, 2)), (P.τ u 1, P.τ v (π 1), P.ν (u, 0))]

/-- **Lemma 4.2, the theta graph** (the computable form of `theta_hasECD`). -/
theorem outTheta (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hP : WF F P)
    {u v : V} (huv : u ≠ v) (hvs : F.vs = {u, v})
    (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (hs : sgn (HH F P) = 0) :
    OutECD (HH F P) (thetaOut P u v fun i ↦ (F.mate (u, i)).2) := by
  have hu : u ∈ F.vs := by rw [hvs]; simp
  have hv : v ∈ F.vs := by rw [hvs]; simp
  have hmate : ∀ i : Fin 3, (F.mate (u, i)).1 = v := by
    intro i
    have h1 : (F.mate (u, i)).1 ∈ F.vs := F.mate_vs _ hu
    have h2 : (F.mate (u, i)).1 ≠ u := F.loopless _ hu (hcub _ hu)
    rw [hvs] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_left h2
  set π : Fin 3 → Fin 3 := fun i ↦ (F.mate (u, i)).2
  have hπ : ∀ i, F.mate (u, i) = (v, π i) := fun i ↦ Prod.ext (hmate i) rfl
  have hπinj : ∀ i j, i ≠ j → π i ≠ π j := by
    intro i j hij he
    have : F.mate (u, i) = F.mate (u, j) := by rw [hπ, hπ, he]
    exact hij (congrArg Prod.snd (F.mate_injective this))
  set x : Fin 3 → N := fun i ↦ P.ν (u, i)
  have hxv : ∀ i, P.ν (v, π i) = x i := by
    intro i
    have := (hP.ν_eq (u, i) (F.mate (u, i)) hu (F.mate_vs _ hu)).mpr
      (Or.inr ⟨rfl, hcub _ hu, hM _ hu⟩)
    rw [hπ] at this
    exact this.symm
  have hxinj : ∀ i j, i ≠ j → x i ≠ x j := by
    intro i j hij he
    rcases ν_eq_imp hP hu hu he with h | h
    · exact hij (congrArg Prod.snd h).symm
    · rw [hπ] at h; exact huv (congrArg Prod.fst h)
  have hblock : ∀ w ∈ F.vs, block F P w = tri P w := by
    intro w hw
    simp [block, hm_of_not_mk P (hM (w, 0) hw), hm_of_not_mk P (hM (w, 1) hw),
      hm_of_not_mk P (hM (w, 2) hw)]
  have hHH : HH F P = tri P u + tri P v := by
    rw [HH, hvs, Finset.sum_pair huv, hblock u hu, hblock v hv]
  have htv : tri P v = (s(x 1, x 2), P.τ v (π 0)) ::ₘ (s(x 0, x 2), P.τ v (π 1)) ::ₘ
      (s(x 0, x 1), P.τ v (π 2)) ::ₘ 0 := by
    rw [tri_rot P v (π 0)]
    rcases fin3_perm_cases (π 0) (π 1) (π 2) (hπinj 0 1 (by decide)) (hπinj 0 2 (by decide))
      (hπinj 1 2 (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hxv, hxv, hxv]
    · rw [← h1, ← h2, hxv, hxv, hxv, Sym2.eq_swap (a := x 2)]
      rw [Multiset.cons_swap (s(x 0, x 2), _)]
  have htu : tri P u = (s(x 1, x 2), P.τ u 0) ::ₘ (s(x 0, x 2), P.τ u 1) ::ₘ
      (s(x 0, x 1), P.τ u 2) ::ₘ 0 := rfl
  set L : List (F₂ × F₂ × N) := [(P.τ u 2, P.τ v (π 2), x 1), (P.τ u 0, P.τ v (π 0), x 2),
    (P.τ u 1, P.τ v (π 1), x 0)] with hL
  have hchain : HH F P = chainFrom (x 0) L := by
    rw [hHH, htu, htv]
    simp only [L, chainFrom, digon, add_zero, Sym2.eq_swap (a := x 2) (b := x 0)]
    mabel
  rw [hchain] at hs ⊢
  refine outECD_cyclic_chain (by simp [L]) (by simp [L, chainEnd]) ?_ ?_
  · simp only [L, chainTail, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hxinj 1 2 (by decide), hxinj 1 0 (by decide)⟩, hxinj 2 0 (by decide), not_false⟩
  · rwa [sgn_chainFrom] at hs

end GraphPuzzles.EvenCycles.Algo.Supp
