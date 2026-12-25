module

public import GraphPuzzles.EvenCycles.Cap7

@[expose] public section

/-!
# §6 (`sec:cap`), part 8: Case 2 with `D_L` even

Both edges of `D_L` have the same sign `ε`. Delete `D_L`, identify `x_{e_b}` with `x_{e_a}`
(the identified vertex is `x_f`), and add `ε` to the signs of the two edges of `T_{u_a}` at
`x_{e_a}`: the result is `HH S (pres2even …)` over `(S, ∅)`. An even-cycle decomposition of it
gives one of `H_O + D_L` by Operation II read backwards (`HasECD.unsplit`, as in the proof of
Lemma 2.4).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {pa pb : T.Pos}
  (hsep : ∀ X, F.IsSide (F.vs \ Z) X → ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X))
  (hab : pa ≠ pb)

/-- The presentation of Case 2 with `D_L` even. -/
noncomputable def pres2even (P : Pres V N) (ε : F₂) : Pres V N where
  ν d := if d = tA T pb then P.ν (tA T pa) else P.ν d
  μ := P.μ
  τ u j := if u = (tA T pa).1 ∧ j ≠ (tA T pa).2 then P.τ u j + ε else P.τ u j
  kp := P.kp
  ε := P.ε

theorem S2_mkd_false (d : Dart V) : (S2 T hOc hO2 hsep hab false).mkd d = false := by
  show (false && decide (d = tA T pa ∨ d = tA T pb)) = false; rfl

section Names

variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
include hP hM0

theorem ν_ne_tA {d : Dart V} (hd : d.1 ∈ F.vs \ Z) {p : T.Pos} (hne : d ≠ tA T p) :
    P.ν d ≠ P.ν (tA T p) := by
  intro h
  rcases ν_eq0 hP (Finset.mem_sdiff.mp hd).1 (tA_vs T p) h with h | h
  · exact hne h.symm
  · apply (Finset.mem_sdiff.mp hd).2
    have : d = att T p := by rw [← mate_tA, h, F.mate_mate]
    rw [this]; exact att_mem T p

theorem wf_pres2even (ε : F₂) :
    WF (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) P ε) where
  ν_eq d d' hd hd' := by
    show (if d = tA T pb then P.ν (tA T pa) else P.ν d) =
      (if d' = tA T pb then P.ν (tA T pa) else P.ν d') ↔ _
    rw [capFrame_mate, S2_mkd_false]
    have hdv := (Finset.mem_sdiff.mp hd).1
    have hdv' := (Finset.mem_sdiff.mp hd').1
    have hta := tA_ne T hab
    have hswa : swap2 (tA T pa) (tA T pb) (tA T pa) = tA T pb := by simp [swap2]
    have hswb : swap2 (tA T pa) (tA T pb) (tA T pb) = tA T pa := by
      simp [swap2, Ne.symm hta]
    constructor
    · intro h
      by_cases h1 : d = tA T pb <;> by_cases h2 : d' = tA T pb <;>
        simp only [h1, h2, ite_true, ite_false] at h
      · exact Or.inl (h1.trans h2.symm)
      · -- `ν d' = ν (tA pa)`, so `d' = tA pa`
        have : d' = tA T pa := by
          by_contra hne; exact ν_ne_tA T hP hM0 hd' hne h.symm
        subst h1; subst this
        right
        rw [ite_eq_left (isD_tA T pb)]
        exact ⟨(show swap2 _ _ _ = _ from hswb).symm, by
          show swap2 _ _ _ ≠ _; rw [hswb]; exact hta, rfl⟩
      · have : d = tA T pa := by
          by_contra hne; exact ν_ne_tA T hP hM0 hd hne h
        subst h2; subst this
        right
        rw [ite_eq_left (isD_tA T pa)]
        exact ⟨(show swap2 _ _ _ = _ from hswa).symm, by
          show swap2 _ _ _ ≠ _; rw [hswa]; exact Ne.symm hta, rfl⟩
      · rcases ν_eq0 hP hdv hdv' h with h | h
        · exact Or.inl h.symm
        · right
          have hD : ¬ F.IsD Z d := by
            rintro (h' | h')
            · exact (Finset.mem_sdiff.mp hd).2 h'
            · exact (Finset.mem_sdiff.mp hd').2 (h ▸ h')
          rw [ite_eq_right hD]
          exact ⟨h, hcub d hdv, rfl⟩
    · rintro (rfl | ⟨h1, h2, -⟩)
      · rfl
      · by_cases hD : F.IsD Z d
        · rw [ite_eq_left hD] at h1 h2
          change d' = swap2 _ _ d at h1
          change swap2 _ _ d ≠ d at h2
          rcases swap2_cases (tA T pa) (tA T pb) d with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ | ⟨-, -, h⟩
          · rw [h] at h1; subst h1; simp [hta]
          · rw [h] at h1; subst h1; simp [hta]
          · exact absurd h h2
        · rw [ite_eq_right hD] at h1
          subst h1
          have hd1 : d ≠ tA T pb := fun h ↦ hD (h ▸ isD_tA T pb)
          have hd2 : F.mate d ≠ tA T pb := fun h ↦ hD (isD_mate.mp (h ▸ isD_tA T pb))
          rw [ite_eq_right hd1, ite_eq_right hd2, ν_mate hcub hP hM0 hdv]
  kp_mate d _ h := by rw [S2_mkd_false] at h; exact absurd h (by decide)
  μ_mate d _ h := by rw [S2_mkd_false] at h; exact absurd h (by decide)
  μ_eq d _ _ _ h := by rw [S2_mkd_false] at h; exact absurd h (by decide)
  μ_ne_ν d _ _ _ h := by rw [S2_mkd_false] at h; exact absurd h (by decide)
  ε_mate d _ h := by rw [S2_mkd_false] at h; exact absurd h (by decide)

theorem vmem_tri_tA {u : V} (hu : u ∈ F.vs \ Z) {p : T.Pos}
    (h : VMem (P.ν (tA T p)) (tri P u)) : u = (tA T p).1 := by
  obtain ⟨k, hk⟩ := vmem_tri h
  by_contra hne
  exact ν_ne_tA T hP hM0 (d := (u, k)) hu (fun h' ↦ hne (by rw [← h'])) hk.symm

theorem not_mem_sym2_tA {d₁ d₂ : Dart V} (h₁ : d₁.1 ∈ F.vs \ Z) (h₂ : d₂.1 ∈ F.vs \ Z)
    {p : T.Pos} (hne₁ : d₁ ≠ tA T p) (hne₂ : d₂ ≠ tA T p) :
    P.ν (tA T p) ∉ s(P.ν d₁, P.ν d₂) := by
  intro h
  rcases Sym2.mem_iff.mp h with h | h
  · exact ν_ne_tA T hP hM0 h₁ hne₁ h.symm
  · exact ν_ne_tA T hP hM0 h₂ hne₂ h.symm

end Names

theorem fin3_ne1 (i : Fin 3) : i + 1 ≠ i := (fin3_ne i).1
theorem fin3_ne2 (i : Fin 3) : i + 2 ≠ i := (fin3_ne i).2.1

theorem ne_tA_of_fst {u : V} {k : Fin 3} {p : T.Pos} (h : u ≠ (tA T p).1) : (u, k) ≠ tA T p :=
  fun h' ↦ h (by rw [← h'])

theorem ne_tA_of_snd {k : Fin 3} {p : T.Pos} (h : k ≠ (tA T p).2) :
    ((tA T p).1, k) ≠ tA T p := fun h' ↦ h (by rw [← h'])

/-- The rest `R` of `H_O`, outside `T_{u_a}` and `T_{u_b}`, with the edges of `T_{u_a}` and
`T_{u_b}` opposite `x_{e_a}` and `x_{e_b}`. -/
noncomputable def rest2 (P : Pres V N) : SGraph N :=
  (s(P.ν ((tA T pa).1, (tA T pa).2 + 1), P.ν ((tA T pa).1, (tA T pa).2 + 2)),
    P.τ (tA T pa).1 (tA T pa).2) ::ₘ
  (s(P.ν ((tA T pb).1, (tA T pb).2 + 1), P.ν ((tA T pb).1, (tA T pb).2 + 2)),
    P.τ (tA T pb).1 (tA T pb).2) ::ₘ
  ∑ u ∈ ((F.vs \ Z).erase (tA T pa).1).erase (tA T pb).1, tri P u

include hOc hO2 hsep hab in
theorem sum_O_split (g : V → SGraph N) :
    ∑ u ∈ F.vs \ Z, g u = g (tA T pa).1 + g (tA T pb).1 +
      ∑ u ∈ ((F.vs \ Z).erase (tA T pa).1).erase (tA T pb).1, g u := by
  have hua := tA_mem_O T pa
  have hub : (tA T pb).1 ∈ (F.vs \ Z).erase (tA T pa).1 :=
    Finset.mem_erase.mpr ⟨Ne.symm (tA_fst_ne T hOc hO2 hsep hab), tA_mem_O T pb⟩
  rw [← Finset.add_sum_erase _ _ hua, ← Finset.add_sum_erase _ _ hub, add_assoc]

theorem tri_tA (P : Pres V N) (p : T.Pos) : tri P (tA T p).1 =
    (s(P.ν ((tA T p).1, (tA T p).2 + 1), P.ν ((tA T p).1, (tA T p).2 + 2)),
      P.τ (tA T p).1 (tA T p).2) ::ₘ
    (s(P.ν (tA T p), P.ν ((tA T p).1, (tA T p).2 + 2)), P.τ (tA T p).1 ((tA T p).2 + 1)) ::ₘ
    (s(P.ν (tA T p), P.ν ((tA T p).1, (tA T p).2 + 1)), P.τ (tA T p).1 ((tA T p).2 + 2)) ::ₘ 0 :=
  tri_rot P (tA T p).1 (tA T p).2

include hOc hO2 hsep hab in
/-- `HH S (pres2even …)` before the restoration of `D_L`. -/
theorem HH_pres2even (ε : F₂) :
    HH (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) P ε) =
      (s(P.ν (tA T pa), P.ν ((tA T pa).1, (tA T pa).2 + 2)),
        P.τ (tA T pa).1 ((tA T pa).2 + 1) + ε) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pa).1, (tA T pa).2 + 1)),
        P.τ (tA T pa).1 ((tA T pa).2 + 2) + ε) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pb).1, (tA T pb).2 + 2)),
        P.τ (tA T pb).1 ((tA T pb).2 + 1)) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pb).1, (tA T pb).2 + 1)),
        P.τ (tA T pb).1 ((tA T pb).2 + 2)) ::ₘ rest2 T (pa := pa) (pb := pb) P := by
  have hne := tA_fst_ne T hOc hO2 hsep hab
  rw [HH_capFrame]
  have hz : ∑ d ∈ (F.vs \ Z) ×ˢ (Finset.univ : Finset (Fin 3)),
      hm (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) P ε) d = 0 :=
    Finset.sum_eq_zero fun d _ ↦ hm_of_not_mk _ (S2_mkd_false T hOc hO2 hsep hab d)
  rw [hz, add_zero, sum_O_split T hOc hO2 hsep hab]
  have hrest : ∑ u ∈ ((F.vs \ Z).erase (tA T pa).1).erase (tA T pb).1,
      tri (pres2even T (pa := pa) (pb := pb) P ε) u =
      ∑ u ∈ ((F.vs \ Z).erase (tA T pa).1).erase (tA T pb).1, tri P u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu2 : u ≠ (tA T pb).1 := Finset.ne_of_mem_erase hu
    have hu1 : u ≠ (tA T pa).1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
    simp only [tri, pres2even, ne_tA_of_fst T hu2, ite_false, hu1, false_and]
  have ha : tri (pres2even T (pa := pa) (pb := pb) P ε) (tA T pa).1 =
      (s(P.ν ((tA T pa).1, (tA T pa).2 + 1), P.ν ((tA T pa).1, (tA T pa).2 + 2)),
        P.τ (tA T pa).1 (tA T pa).2) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pa).1, (tA T pa).2 + 2)),
        P.τ (tA T pa).1 ((tA T pa).2 + 1) + ε) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pa).1, (tA T pa).2 + 1)),
        P.τ (tA T pa).1 ((tA T pa).2 + 2) + ε) ::ₘ 0 := by
    rw [tri_tA]
    simp only [pres2even, ne_tA_of_fst T hne, ite_false, true_and, ne_eq, not_true_eq_false,
      fin3_ne1, fin3_ne2, not_false_eq_true, ite_true]
  have hb : tri (pres2even T (pa := pa) (pb := pb) P ε) (tA T pb).1 =
      (s(P.ν ((tA T pb).1, (tA T pb).2 + 1), P.ν ((tA T pb).1, (tA T pb).2 + 2)),
        P.τ (tA T pb).1 (tA T pb).2) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pb).1, (tA T pb).2 + 2)),
        P.τ (tA T pb).1 ((tA T pb).2 + 1)) ::ₘ
      (s(P.ν (tA T pa), P.ν ((tA T pb).1, (tA T pb).2 + 1)),
        P.τ (tA T pb).1 ((tA T pb).2 + 2)) ::ₘ 0 := by
    rw [tri_tA]
    simp only [pres2even, ne_tA_of_snd T (fin3_ne1 _), ne_tA_of_snd T (fin3_ne2 _), ite_false,
      Ne.symm hne, false_and, ite_true]
  rw [hrest, ha, hb, rest2]
  mabel


variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)

include hP hM0 in
theorem not_vmem_rest2 {p : T.Pos}
    (h1 : ((tA T pa).1, (tA T pa).2 + 1) ≠ tA T p) (h2 : ((tA T pa).1, (tA T pa).2 + 2) ≠ tA T p)
    (h3 : ((tA T pb).1, (tA T pb).2 + 1) ≠ tA T p) (h4 : ((tA T pb).1, (tA T pb).2 + 2) ≠ tA T p)
    (h5 : (tA T p).1 = (tA T pa).1 ∨ (tA T p).1 = (tA T pb).1) :
    ¬ VMem (P.ν (tA T p)) (rest2 T (pa := pa) (pb := pb) P) := by
  have hua := tA_mem_O T pa
  have hub := tA_mem_O T pb
  simp only [rest2, vmem_cons, not_or]
  refine ⟨not_mem_sym2_tA T hP hM0 (d₁ := ((tA T pa).1, (tA T pa).2 + 1))
    (d₂ := ((tA T pa).1, (tA T pa).2 + 2)) hua hua h1 h2,
    not_mem_sym2_tA T hP hM0 (d₁ := ((tA T pb).1, (tA T pb).2 + 1))
    (d₂ := ((tA T pb).1, (tA T pb).2 + 2)) hub hub h3 h4, ?_⟩
  intro h
  obtain ⟨u, hu, hv⟩ := vmem_finset_sum h
  have hu2 : u ≠ (tA T pb).1 := Finset.ne_of_mem_erase hu
  have hu1 : u ≠ (tA T pa).1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
  have hu0 : u ∈ F.vs \ Z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
  have := vmem_tri_tA T hP hM0 hu0 hv
  rcases h5 with h5 | h5
  · exact hu1 (this.trans h5)
  · exact hu2 (this.trans h5)

include hP hM0 hOc hO2 hsep hab in
/-- **Restoring `D_L`** (Case 2, `D_L` even): undo the identification of `x_{e_a}` with
`x_{e_b}` and insert `D_L` (`HasECD.unsplit`). -/
theorem case2_even_restore (ε : F₂)
    (h : HasECD (HH (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) P ε))) :
    HasECD (∑ u ∈ F.vs \ Z, tri P u + digon (P.ν (tA T pa)) (P.ν (tA T pb)) ε ε) := by
  rw [HH_pres2even T hOc hO2 hsep hab] at h
  have hne := tA_fst_ne T hOc hO2 hsep hab
  have hua := tA_mem_O T pa
  have hub := tA_mem_O T pb
  have hta := tA_ne T hab
  have hRa := not_vmem_rest2 T hP hM0 (p := pa) (ne_tA_of_snd T (fin3_ne1 _))
    (ne_tA_of_snd T (fin3_ne2 _)) (ne_tA_of_fst T (Ne.symm hne)) (ne_tA_of_fst T (Ne.symm hne))
    (Or.inl rfl)
  have hRb := not_vmem_rest2 T hP hM0 (p := pb) (ne_tA_of_fst T hne) (ne_tA_of_fst T hne)
    (ne_tA_of_snd T (fin3_ne1 _)) (ne_tA_of_snd T (fin3_ne2 _)) (Or.inr rfl)
  have hYx : P.ν (tA T pb) ≠ P.ν (tA T pa) := ν_ne_tA T hP hM0 hub (Ne.symm hta)
  have h' := HasECD.unsplit (Y := P.ν (tA T pb)) h hRa hRb hYx
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 2)) hua (ne_tA_of_snd T (fin3_ne2 _)))
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 1)) hua (ne_tA_of_snd T (fin3_ne1 _)))
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 2)) hub (ne_tA_of_fst T (Ne.symm hne)))
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 1)) hub (ne_tA_of_fst T (Ne.symm hne)))
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 2)) hua (ne_tA_of_fst T hne)).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 1)) hua (ne_tA_of_fst T hne)).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 2)) hub
      (ne_tA_of_snd T (fin3_ne2 _))).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 1)) hub
      (ne_tA_of_snd T (fin3_ne1 _))).symm
  convert h' using 1
  rw [sum_O_split T hOc hO2 hsep hab, tri_tA, tri_tA, rest2]
  mabel

include hOc hO2 hsep hab in
theorem sgn_pres2even (ε : F₂) :
    sgn (HH (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) P ε)) =
      sgn (∑ u ∈ F.vs \ Z, tri P u) := by
  rw [HH_pres2even T hOc hO2 hsep hab, sum_O_split T hOc hO2 hsep hab, tri_tA, tri_tA, rest2]
  simp only [sgn_cons, sgn_add, sgn_zero]
  linear_combination (norm := f2norm)

end Pres

end GraphPuzzles.EvenCycles
