module

public import GraphPuzzles.EvenCycles.SubCaseB

@[expose] public section

/-!
# Lemma 2.4 (subcubic)

If Theorem 2.2 holds for connected bridgeless cubic frames with fewer than `n` vertices, then
every signed marked line graph of parity `0` over a connected bridgeless frame with fewer
than `n` vertices of degree `3` has an even-cycle decomposition.

The vertices of degree `2` are suppressed one at a time (`stepA`, `stepB`). When the frame is
a cycle of length two, `H` with its two private vertices suppressed is a cyclic chain of digons
and Lemma 2.3 applies (`base_cycle`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- Theorem 2.2 (with marks of one or two digons) for cubic frames with fewer than `n`
vertices. -/
def Thm22Below (V N : Type*) [DecidableEq V] [DecidableEq N] (n : ℕ) : Prop :=
  ∀ (F : Frame V) (P : Pres V N), F.Cubic → F.Connected → F.Bridgeless → F.vs.card < n →
    WF F P → sgn (HH F P) = 0 → HasECD (HH F P)

variable {F : Frame V} {P : Pres V N}

/-- The incidence vertex of a dangling dart is owned by that dart only. -/
theorem dang_ne (hP : WF F P) {e d : Dart V} (he : e.1 ∈ F.vs) (hde : F.mate e = e)
    (hd : d.1 ∈ F.vs) (hne : d ≠ e) : P.ν e ≠ P.ν d := by
  intro heq
  rcases ν_eq_imp hP he hd heq with h | h
  · exact hne h
  · rw [hde] at h; exact hne h

theorem dang_not_vmem_hm (hP : WF F P) {e d : Dart V} (he : e.1 ∈ F.vs) (hde : F.mate e = e)
    (hd : d.1 ∈ F.vs) (hne : d ≠ e) : ¬ VMem (P.ν e) (hm F P d) := by
  intro hv
  rcases owns_ν hP he hd (owns_of_vmem_hm hv) with h | h
  · exact hne h
  · rw [hde] at h; exact hne h

theorem fin3_pigeon : ∀ x y p q : Fin 3, p ≠ q → x ≠ p → x ≠ q → y ≠ p → y ≠ q → x = y := by
  decide

theorem fin3_third : ∀ a b : Fin 3, a ≠ b →
    ∃ i, i ≠ a ∧ i ≠ b ∧ ((a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1)) := by
  decide

/-- **The frame is a cycle of length two.** Suppressing the two private vertices gives a cyclic
chain of digons (Lemma 2.3). -/
theorem base_cycle (hP : WF F P) {v u : V} {k a b i₃ : Fin 3} (hv : v ∈ F.vs) (hu : u ∈ F.vs)
    (huv : u ≠ v) (hk : F.mate (v, k) = (v, k)) (h1 : F.mate (v, k + 1) = (u, a))
    (h2 : F.mate (v, k + 2) = (u, b)) (hi₃ : F.mate (u, i₃) = (u, i₃)) (hia : i₃ ≠ a)
    (hib : i₃ ≠ b) {c₀ c₁ c₂ : F₂}
    (htri : tri P u = (s(P.ν (u, a), P.ν (u, b)), c₀) ::ₘ (s(P.ν (u, i₃), P.ν (u, b)), c₁) ::ₘ
      (s(P.ν (u, i₃), P.ν (u, a)), c₂) ::ₘ 0)
    (hH : HH F P = block F P v + (tri P u + hm F P (u, a) + hm F P (u, b)))
    (hs : sgn (HH F P) = 0) : HasECD (HH F P) := by
  have hne := fin3_ne k
  have hab : a ≠ b := by
    intro he; subst he
    rw [← h2] at h1
    exact hne.2.2 (congrArg Prod.snd (F.mate_injective h1)).symm
  have hma : F.mate (u, a) = (v, k + 1) := by rw [← h1, F.mate_mate]
  have hmb : F.mate (u, b) = (v, k + 2) := by rw [← h2, F.mate_mate]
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
  have hc := hasECD_cyclic_chain hlen hend hnodup hpar
  rw [hfrom] at hc
  -- restore `p_v`
  have hk1 : (v, k + 1) ≠ (v, k) := by simp
  have hk2 : (v, k + 2) ≠ (v, k) := by simp
  have hua : (u, a) ≠ (v, k) := by simp [huv]
  have hub : (u, b) ≠ (v, k) := by simp [huv]
  have hu' : (u, a).1 ∈ F.vs := hu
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
  have hc2 := HasECD.subdivide (p := P.ν (v, k)) hc (by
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
  have hc3 := HasECD.subdivide (p := P.ν (u, i₃)) hc2 (by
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

/-- **Lemma 2.4.** -/
theorem lemma_2_4 {n : ℕ} (hIH : Thm22Below V N n) :
    ∀ (m : ℕ) (F : Frame V) (P : Pres V N), F.vs.card = m → F.Connected → F.Bridgeless →
      F.deg3.card < n → WF F P → sgn (HH F P) = 0 → HasECD (HH F P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F P hcm hc hb h3 hP hs
  by_cases hcub : F.Cubic
  · have hd3 : F.deg3 = F.vs := by
      ext x
      simp only [Frame.deg3, Finset.mem_filter, and_iff_left_iff_imp]
      intro hx i
      exact hcub (x, i) hx
    exact hIH F P hcub hc hb (hd3 ▸ h3) hP hs
  simp only [Frame.Cubic, not_forall, not_not] at hcub
  obtain ⟨⟨v, k⟩, hv, hk⟩ := hcub
  simp only at hv hk
  have hne := fin3_ne k
  have hd₁ : F.mate (v, k + 1) ≠ (v, k + 1) := fun he ↦
    hne.1 (F.one_dangling v hv _ _ he hk)
  have hd₂ : F.mate (v, k + 2) ≠ (v, k + 2) := fun he ↦
    hne.2.1 (F.one_dangling v hv _ _ he hk)
  have hv3 : v ∉ F.deg3 := by
    simp only [Frame.deg3, Finset.mem_filter, not_and, not_forall, not_not]
    exact fun _ ↦ ⟨k, hk⟩
  have hm1 : (F.mate (v, k + 1)).1 ∈ F.vs := F.mate_vs _ hv
  have hm2 : (F.mate (v, k + 2)).1 ∈ F.vs := F.mate_vs _ hv
  have hl1 : (F.mate (v, k + 1)).1 ≠ v := F.loopless _ hv hd₁
  have hl2 : (F.mate (v, k + 2)).1 ≠ v := F.loopless _ hv hd₂
  generalize hM₁ : F.mate (v, k + 1) = M₁ at hm1 hl1
  generalize hM₂ : F.mate (v, k + 2) = M₂ at hm2 hl2
  obtain ⟨u, a⟩ := M₁
  obtain ⟨w, b⟩ := M₂
  simp only at hm1 hm2 hl1 hl2
  by_cases huw : u = w
  · subst huw
    have hab : a ≠ b := by
      intro he; subst he
      rw [← hM₂] at hM₁
      exact hne.2.2 (congrArg Prod.snd (F.mate_injective hM₁)).symm
    have hma : F.mate (u, a) = (v, k + 1) := by rw [← hM₁, F.mate_mate]
    have hmb : F.mate (u, b) = (v, k + 2) := by rw [← hM₂, F.mate_mate]
    have hX : ({v, u} : Finset V) ⊆ F.vs := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hv, hm1]
    by_cases h2 : F.vs.card ≤ 2
    · -- the frame is a cycle of length two
      have hvs : ({v, u} : Finset V) = F.vs :=
        Finset.eq_of_subset_of_card_le hX (by rw [Finset.card_pair (Ne.symm hl1)]; exact h2)
      obtain ⟨i₃, hia, hib, hcase⟩ := fin3_third a b hab
      have hi₃ : F.mate (u, i₃) = (u, i₃) := by
        by_contra hnd
        have h1 := F.mate_vs (u, i₃) hm1
        have h2' := F.loopless (u, i₃) hm1 hnd
        rw [← hvs] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · have he : F.mate (u, i₃) = (v, (F.mate (u, i₃)).2) := by rw [← h1]
          rcases fin3_cases k (F.mate (u, i₃)).2 with hj | hj | hj <;> rw [hj] at he
          · rw [F.mate_eq_iff, hk] at he; exact hl1 (congrArg Prod.fst he)
          · rw [F.mate_eq_iff, hM₁] at he; exact hia (congrArg Prod.snd he)
          · rw [F.mate_eq_iff, hM₂] at he; exact hib (congrArg Prod.snd he)
        · exact h2' h1
      have hH : HH F P = block F P v + (tri P u + hm F P (u, a) + hm F P (u, b)) := by
        have hui : hm F P (u, i₃) = 0 := hm_of_not_mk P (mkd_false_of_dangling hi₃)
        rw [HH, ← hvs, Finset.sum_pair (Ne.symm hl1), block_rot F P u i₃, hui]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · abel
        · abel
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact base_cycle hP hv hm1 hl1 hk hM₁ hM₂ hi₃ hia hib (tri_rot P u i₃) hH hs
      · refine base_cycle hP hv hm1 hl1 hk hM₁ hM₂ hi₃ hia hib (c₀ := P.τ u i₃)
          (c₁ := P.τ u (i₃ + 2)) (c₂ := P.τ u (i₃ + 1)) ?_ hH hs
        rw [tri_rot P u i₃, Sym2.eq_swap (a := P.ν (u, i₃ + 1))]
        mabel
    · -- a 2-edge cut or a bridge around `{v, u}`
      exfalso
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
        rw [e1, e2, fin3_pigeon d.2 d'.2 a b hab (fun e ↦ h2 (by rw [e1, e])) (fun e ↦ h3 (by rw [e1, e]))
          (fun e ↦ h2' (by rw [e2, e])) (fun e ↦ h3' (by rw [e2, e]))]
      have h0 : (F.cut {v, u}).card = 0 := by
        have := hb {v, u} hX; omega
      have hne' := hc.2 {v, u} hX (Finset.insert_nonempty _ _) (by
        intro he; rw [← he, Finset.card_pair (Ne.symm hl1)] at h2; omega)
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hne'
      exact Finset.not_nonempty_empty hne'
  · have h : F.SuppHyp v k (u, a) (w, b) := ⟨hv, hk, hM₁, hM₂, huw⟩
    have hcard : (F.vs.erase v).card < m := by
      rw [Finset.card_erase_of_mem hv, hcm]
      have : 0 < m := hcm ▸ Finset.card_pos.mpr ⟨v, hv⟩
      omega
    by_cases hodd : HasOddDigon (pathChain F P v k u a)
    · obtain ⟨hW, hsg, himp⟩ := stepA hP h hodd
      exact himp (ih _ hcard _ _ rfl (Frame.suppress_connected h true hc)
        (Frame.suppress_bridgeless h true hb) (by rw [Frame.suppress_deg3 h true hv3]; exact h3)
        hW (by rw [hsg]; exact hs))
    · obtain ⟨hW, hsg, himp⟩ := stepB hP h hodd
      exact himp (ih _ hcard _ _ rfl (Frame.suppress_connected h false hc)
        (Frame.suppress_bridgeless h false hb) (by rw [Frame.suppress_deg3 h false hv3]; exact h3)
        hW (by rw [hsg]; exact hs))

end Pres

end GraphPuzzles.EvenCycles
