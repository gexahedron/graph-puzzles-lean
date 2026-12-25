module

public import GraphPuzzles.EvenCycles.SubCaseA

@[expose] public section

/-!
# Lemma 2.4, the path through `v` consists of even digons (case B)

Both edges at `v` are unmarked and the digon `D_v` is even, of parity `c + c` where
`c = τ v k`. The new edge `uw` is unmarked: its two incidence vertices are identified (the
name `ν (u, j)` is kept) and `η(u, uw) = c` is added to the signs of the two edges of `T_u`
at the new vertex. A decomposition is restored by Operation II (`HasECD.unsplit`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

/-- The presentation after suppressing `v` when the new edge `m₁ m₂` is unmarked (case B). -/
def presB (P : Pres V N) (m₁ m₂ : Dart V) (c : F₂) : Pres V N where
  ν d := if d = m₂ then P.ν m₁ else P.ν d
  μ := P.μ
  τ x i := if x = m₁.1 ∧ i ≠ m₁.2 then P.τ x i + c else P.τ x i
  kp := P.kp
  ε := P.ε

theorem ν_eq_imp (hP : WF F P) {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs)
    (he : P.ν d = P.ν d') : d' = d ∨ d' = F.mate d :=
  owns_ν hP hd hd' (Or.inl he)

section Step

variable {v : V} {k : Fin 3} {u w : V} {j l : Fin 3}
variable (hP : WF F P) (h : F.SuppHyp v k (u, j) (w, l))
  (hev : ¬ HasOddDigon (pathChain F P v k u j))
include h hP hev

theorem B_mk_u : F.mkd (u, j) = false := by
  by_contra hm
  simp only [Bool.not_eq_false] at hm
  obtain ⟨d, hd, hdo⟩ := hasOddDigon_edgeChain hP (hu h) hm
  exact hev ⟨d, by simp [pathChain, hd], hdo⟩

theorem B_mk_d₂ : F.mkd (v, k + 2) = false := by
  by_contra hm
  simp only [Bool.not_eq_false] at hm
  obtain ⟨d, hd, hdo⟩ := hasOddDigon_edgeChain hP h.hv hm
  exact hev ⟨d, by simp [pathChain, hd], hdo⟩

theorem B_mk_w : F.mkd (w, l) = false := by
  rw [← h.h₂, F.mkd_mate]; exact B_mk_d₂ hP h hev

theorem B_c : P.τ v (k + 2) + P.τ v (k + 1) = P.τ v k := by
  by_contra hc
  exact hev ⟨(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2)), by simp [pathChain],
    fun e ↦ hc e.symm⟩

theorem B_ν₁ : P.ν (v, k + 1) = P.ν (u, j) := by
  refine ((hP.ν_eq (u, j) (v, k + 1) (hu h) h.hv).mpr (Or.inr ⟨(mate_u h).symm, ?_, ?_⟩)).symm
  · exact nd_u hP h
  · exact B_mk_u hP h hev

theorem B_ν₂ : P.ν (v, k + 2) = P.ν (w, l) :=
  (hP.ν_eq (v, k + 2) (w, l) h.hv (hw h)).mpr
    (Or.inr ⟨h.h₂.symm, nd_d₂ hP h, B_mk_d₂ hP h hev⟩)

omit hev in
theorem mkdB (hmu : F.mkd (u, j) = false) (hmw : F.mkd (w, l) = false) {d : Dart V}
    (hd : d.1 ≠ v) : (F.suppress h false).mkd d = F.mkd d := by
  rw [Frame.suppress_mkd]
  by_cases h1 : d = (u, j)
  · subst h1; simp [hd, hmu]
  · by_cases h2 : d = (w, l)
    · subst h2; simp [hd, hmw]
    · simp [hd, h1, h2]

theorem wf_presB : WF (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k)) where
  ν_eq := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    have hne := wl_ne_uj h
    intro d d' hd hd'
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    rw [mkdB hP h hmu hmw hdv]
    show (if d = (w, l) then P.ν (u, j) else P.ν d) =
      (if d' = (w, l) then P.ν (u, j) else P.ν d') ↔ _
    have key : ∀ {e : Dart V}, e.1 ∈ F.vs → e.1 ≠ v → e ≠ (u, j) → P.ν (u, j) ≠ P.ν e := by
      intro e he hev' h1 heq
      rcases ν_eq_imp hP (hu h) he heq with h' | h'
      · exact h1 h'
      · rw [mate_u h] at h'; exact hev' (by rw [h'])
    by_cases h1 : d = (u, j)
    · subst h1
      rw [suppress_mate_u h, ite_eq_right (Ne.symm hne)]
      by_cases h2' : d' = (w, l)
      · subst h2'; simp [hne, hmu]
      · rw [ite_eq_right h2']
        constructor
        · intro heq
          by_contra hc
          exact key hd' hdv' (fun e ↦ hc (Or.inl e.symm)) heq
        · rintro (rfl | ⟨rfl, -⟩)
          · rfl
          · exact absurd rfl h2'
    · by_cases h2 : d = (w, l)
      · subst h2
        rw [suppress_mate_w h, ite_eq_left rfl]
        by_cases h2' : d' = (w, l)
        · subst h2'; simp
        · rw [ite_eq_right h2']
          by_cases h1' : d' = (u, j)
          · subst h1'; simp [hne, hmw, huw h]
          · constructor
            · intro heq; exact absurd heq (key hd' hdv' h1')
            · rintro (h' | ⟨h', -⟩)
              · exact absurd h'.symm h2'
              · exact absurd h' h1'
      · rw [ite_eq_right h2, suppress_mate_of_ne h false hdv h1 h2]
        obtain ⟨n1, n2⟩ := mate_ne_of_ne_v h hdv
        by_cases h2' : d' = (w, l)
        · subst h2'
          rw [ite_eq_left rfl]
          constructor
          · intro heq; exact absurd heq.symm (key hd hdv h1)
          · rintro (h' | ⟨h', -⟩)
            · exact absurd h' h2
            · exact absurd h'.symm n2
        · rw [ite_eq_right h2', hP.ν_eq d d' hd hd']
  kp_mate := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    intro d hd hmk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    rw [mkdB hP h hmu hmw hdv] at hmk
    have h1 : d ≠ (u, j) := by rintro rfl; rw [hmu] at hmk; exact absurd hmk (by decide)
    have h2 : d ≠ (w, l) := by rintro rfl; rw [hmw] at hmk; exact absurd hmk (by decide)
    rw [suppress_mate_of_ne h false hdv h1 h2]
    exact hP.kp_mate d hd hmk
  μ_mate := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    intro d hd hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    rw [mkdB hP h hmu hmw hdv] at hmk
    have h1 : d ≠ (u, j) := by rintro rfl; rw [hmu] at hmk; exact absurd hmk (by decide)
    have h2 : d ≠ (w, l) := by rintro rfl; rw [hmw] at hmk; exact absurd hmk (by decide)
    rw [suppress_mate_of_ne h false hdv h1 h2]
    exact hP.μ_mate d hd hmk hk
  μ_eq := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    intro d d' hd hd' hmk hmk' hk hk' he
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    rw [mkdB hP h hmu hmw hdv] at hmk
    rw [mkdB hP h hmu hmw hdv'] at hmk'
    have h1 : d ≠ (u, j) := by rintro rfl; rw [hmu] at hmk; exact absurd hmk (by decide)
    have h2 : d ≠ (w, l) := by rintro rfl; rw [hmw] at hmk; exact absurd hmk (by decide)
    rw [suppress_mate_of_ne h false hdv h1 h2]
    exact hP.μ_eq d d' hd hd' hmk hmk' hk hk' he
  μ_ne_ν := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    intro d d' hd hd' hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    rw [mkdB hP h hmu hmw hdv] at hmk
    show P.μ d ≠ (if d' = (w, l) then P.ν (u, j) else P.ν d')
    split_ifs
    · exact hP.μ_ne_ν d (u, j) hd (hu h) hmk hk
    · exact hP.μ_ne_ν d d' hd hd' hmk hk
  ε_mate := by
    have hmu := B_mk_u hP h hev
    have hmw := B_mk_w hP h hev
    intro d hd hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    rw [mkdB hP h hmu hmw hdv] at hmk
    have h1 : d ≠ (u, j) := by rintro rfl; rw [hmu] at hmk; exact absurd hmk (by decide)
    have h2 : d ≠ (w, l) := by rintro rfl; rw [hmw] at hmk; exact absurd hmk (by decide)
    rw [suppress_mate_of_ne h false hdv h1 h2]
    exact hP.ε_mate d hd hmk hk

omit hev in
theorem hm_presB_eq (c : F₂) (hmu : F.mkd (u, j) = false) (hmw : F.mkd (w, l) = false)
    {d : Dart V} (hdv : d.1 ≠ v) (h1 : d ≠ (u, j)) (h2 : d ≠ (w, l)) :
    hm (F.suppress h false) (presB P (u, j) (w, l) c) d = hm F P d := by
  obtain ⟨-, n2⟩ := mate_ne_of_ne_v h hdv
  refine hm_congr (mkdB hP h hmu hmw hdv) (by simp [presB, h2]) rfl rfl rfl ?_
  rw [suppress_mate_of_ne h false hdv h1 h2]
  simp [presB, n2]

/-- The rest of `H'` in case B, away from the identified vertex. -/
def restB (F : Frame V) (P : Pres V N) (v u w : V) (j l : Fin 3) : SGraph N :=
  (s(P.ν (u, j + 1), P.ν (u, j + 2)), P.τ u j) ::ₘ (s(P.ν (w, l + 1), P.ν (w, l + 2)), P.τ w l) ::ₘ
    (hm F P (u, j + 1) + hm F P (u, j + 2) + hm F P (w, l + 1) + hm F P (w, l + 2) +
      ∑ x ∈ restV F v u w, block F P x)

theorem HH_presB :
    HH (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k)) =
      (s(P.ν (u, j), P.ν (u, j + 2)), P.τ u (j + 1) + P.τ v k) ::ₘ
      (s(P.ν (u, j), P.ν (u, j + 1)), P.τ u (j + 2) + P.τ v k) ::ₘ
      (s(P.ν (u, j), P.ν (w, l + 2)), P.τ w (l + 1)) ::ₘ
      (s(P.ν (u, j), P.ν (w, l + 1)), P.τ w (l + 2)) ::ₘ restB F P v u w j l := by
  have hmu := B_mk_u hP h hev
  have hmw := B_mk_w hP h hev
  have huw' := huw h
  have hne := Pres.fin3_ne j; have hne' := Pres.fin3_ne l
  rw [HH, Frame.suppress_vs, finset_sum_two (Finset.mem_erase.mpr ⟨huv h, hu h⟩)
    (Finset.mem_erase.mpr ⟨hwv h, hw h⟩) (Ne.symm huw'),
    block_rot _ _ u j, block_rot _ _ w l]
  rw [hm_presB_eq hP h _ hmu hmw (d := (u, j + 1)) (huv h) (by simp) (by simp [huw']),
    hm_presB_eq hP h _ hmu hmw (d := (u, j + 2)) (huv h) (by simp)
      (by simp [huw']),
    hm_presB_eq hP h _ hmu hmw (d := (w, l + 1)) (hwv h) (by simp [Ne.symm huw'])
      (by simp),
    hm_presB_eq hP h _ hmu hmw (d := (w, l + 2)) (hwv h) (by simp [Ne.symm huw'])
      (by simp),
    hm_of_not_mk (F := F.suppress h false) (d := (u, j)) _
      (by rw [mkdB hP h hmu hmw (huv h)]; exact hmu),
    hm_of_not_mk (F := F.suppress h false) (d := (w, l)) _
      (by rw [mkdB hP h hmu hmw (hwv h)]; exact hmw)]
  have hrest : ∑ x ∈ (F.vs.erase v).erase u |>.erase w,
      block (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k)) x =
      ∑ x ∈ restV F v u w, block F P x := by
    refine sum_rest_eq h fun x hx ↦ ?_
    obtain ⟨-, hxv, hxu, hxw⟩ := mem_restV h hx
    refine block_congr (fun i ↦ hm_presB_eq hP h _ hmu hmw hxv (by simp [hxu]) (by simp [hxw]))
      (tri_congr (fun i ↦ by simp [presB, hxw]) (funext fun i ↦ by simp [presB, hxu]))
  rw [hrest, tri_rot _ u j, tri_rot _ w l]
  simp only [presB, Prod.mk.injEq, huw', Ne.symm huw', false_and, ite_false, ne_eq,
    hne.1, hne.2.1, not_false_eq_true, and_true, ite_true, and_false, not_true_eq_false,
    hne'.1, hne'.2.1]
  rw [restB]
  mabel

theorem owner_restB {n : N} (hn : VMem n (restB F P v u w j l)) :
    ∃ d : Dart V, d.1 ∈ F.vs ∧ d.1 ≠ v ∧ d ≠ (u, j) ∧ d ≠ (w, l) ∧ Owns F P d n := by
  have hu' := hu h; have hw' := hw h
  have huw' := huw h; have huv' := huv h; have hwv' := hwv h
  have hne := Pres.fin3_ne j; have hne' := Pres.fin3_ne l
  simp only [restB, vmem_cons, vmem_add, Sym2.mem_iff] at hn
  rcases hn with (h1 | h1) | (h1 | h1) | ((((h1 | h1) | h1) | h1) | h1)
  · exact ⟨(u, j + 1), hu', huv', by simp, by simp [huw'], Or.inl h1⟩
  · exact ⟨(u, j + 2), hu', huv', by simp, by simp [huw'], Or.inl h1⟩
  · exact ⟨(w, l + 1), hw', hwv', by simp [Ne.symm huw'], by simp, Or.inl h1⟩
  · exact ⟨(w, l + 2), hw', hwv', by simp [Ne.symm huw'], by simp, Or.inl h1⟩
  · exact ⟨(u, j + 1), hu', huv', by simp, by simp [huw'], owns_of_vmem_hm h1⟩
  · exact ⟨(u, j + 2), hu', huv', by simp, by simp [huw'], owns_of_vmem_hm h1⟩
  · exact ⟨(w, l + 1), hw', hwv', by simp [Ne.symm huw'], by simp,
      owns_of_vmem_hm h1⟩
  · exact ⟨(w, l + 2), hw', hwv', by simp [Ne.symm huw'], by simp,
      owns_of_vmem_hm h1⟩
  · obtain ⟨x, hx, hxn⟩ := vmem_finset_sum h1
    obtain ⟨hxs, hxv, hxu, hxw⟩ := mem_restV h hx
    obtain ⟨i, hi⟩ := owns_of_vmem_block hxn
    exact ⟨(x, i), hxs, hxv, by simp [hxu], by simp [hxw], hi⟩

omit h hev in
theorem ν_ne_far {d e : Dart V} (hd : d.1 ∈ F.vs) (he : e.1 ∈ F.vs) (hde : d ≠ e)
    (hme : (F.mate d).1 = v) (hev : e.1 ≠ v) : P.ν e ≠ P.ν d := by
  intro heq
  rcases ν_eq_imp hP hd he heq.symm with h' | h'
  · exact hde h'.symm
  · exact hev (by rw [h', hme])

/-- **Lemma 2.4, case B.** -/
theorem stepB :
    WF (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k)) ∧
    sgn (HH (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k))) = sgn (HH F P) ∧
    (HasECD (HH (F.suppress h false) (presB P (u, j) (w, l) (P.τ v k))) → HasECD (HH F P)) := by
  have hmu := B_mk_u hP h hev
  have hmd := B_mk_d₂ hP h hev
  have hc := B_c hP h hev
  have hν₂ := B_ν₂ hP h hev
  have hpc : pathChain F P v k u j = [(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2))] := by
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
  refine ⟨wf_presB hP h hev, ?_, ?_⟩
  · rw [HH_presB hP h hev, HH_decomp h, sgn_add, sgn_pathPart hP h, ← sgn_chainFrom (P.ν (u, j)),
      ← sgn_add, heq]
    simp only [sgn_cons, sgn_add, sgn_digon]
    linear_combination (norm := f2norm)
  · intro hH
    rw [HH_presB hP h hev] at hH
    apply hasECD_of_pathChain hP h
    rw [heq]
    have hfresh : ∀ e : Dart V, (e = (u, j) ∨ e = (w, l)) → ¬ VMem (P.ν e) (restB F P v u w j l) := by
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
    refine HasECD.unsplit hH (hfresh _ (Or.inl rfl)) (hfresh _ (Or.inr rfl)) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · exact ν_ne_far hP hu' hw' (Ne.symm (wl_ne_uj h)) hmu' (hwv h)
    · exact ν_ne_of_fst_eq hP hu' hu' rfl (by simp)
    · exact ν_ne_of_fst_eq hP hu' hu' rfl (by simp)
    · exact ν_ne_far hP hu' hw' (by simp [huw']) hmu' (hwv h)
    · exact ν_ne_far hP hu' hw' (by simp [huw']) hmu' (hwv h)
    · exact fun e ↦ ν_ne_far hP hw' hu' (by simp [Ne.symm huw']) hmw' (huv h) e.symm
    · exact fun e ↦ ν_ne_far hP hw' hu' (by simp [Ne.symm huw']) hmw' (huv h) e.symm
    · exact ν_ne_of_fst_eq hP hw' hw' rfl (by simp)
    · exact ν_ne_of_fst_eq hP hw' hw' rfl (by simp)

end Step

end Pres

end GraphPuzzles.EvenCycles
