module

public import GraphPuzzles.EvenCycles.Cap6

@[expose] public section

/-!
# §6 (`sec:cap`), part 7: Case 2, the graph `S = O + f`

`capData2 marked`: the active attachment darts `tA pa` (at `u_a`) and `tA pb` (at `u_b`) are
joined by the new edge `f`; the inactive attachment darts dangle. `S` is connected and
bridgeless: a side `X` of `O` (a set left by a single edge of `O`, i.e. separated by a bridge)
contains exactly one of `u_a, u_b`, so `f` also leaves `X`. If `D_L` is odd, `f` is marked
and `(Ĥ, σ̂)` is the signed marked line graph `HH S (pres2odd …)`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The transposition of two darts. -/
def swap2 (a b d : Dart V) : Dart V := if d = a then b else if d = b then a else d

theorem swap2_swap2 {a b : Dart V} (hab : a ≠ b) (d : Dart V) : swap2 a b (swap2 a b d) = d := by
  unfold swap2
  by_cases h1 : d = a
  · subst h1; simp [Ne.symm hab]
  · by_cases h2 : d = b
    · subst h2; simp
    · simp [h1, h2]

theorem swap2_cases (a b d : Dart V) :
    (d = a ∧ swap2 a b d = b) ∨ (d = b ∧ d ≠ a ∧ swap2 a b d = a) ∨
      (d ≠ a ∧ d ≠ b ∧ swap2 a b d = d) := by
  unfold swap2
  by_cases h1 : d = a
  · exact Or.inl ⟨h1, ite_eq_left h1⟩
  · by_cases h2 : d = b
    · exact Or.inr (Or.inl ⟨h2, h1, by rw [ite_eq_right h1, ite_eq_left h2]⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by rw [ite_eq_right h1, ite_eq_right h2]⟩)

end Frame

namespace Pres

open Frame

/-- The signed marked line graph of a cap frame: triangles and halves of marks. -/
theorem HH_capFrame {N : Type*} [DecidableEq N] {V : Type*} [DecidableEq V] {F : Frame V} (hcub : F.Cubic) {Z vs' : Finset V}
    (D : CapData F Z vs') (Q : Pres V N) :
    HH (capFrame F hcub Z vs' D) Q = ∑ u ∈ vs', tri Q u +
      ∑ d ∈ vs' ×ˢ (Finset.univ : Finset (Fin 3)), hm (capFrame F hcub Z vs' D) Q d := by
  rw [HH, Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fin.sum_univ_three, block]
  abel


variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (hOc : F.RConn (F.vs \ Z)) (hO2 : 2 ≤ (F.vs \ Z).card) {pa pb : T.Pos}
  (hsep : ∀ X, F.IsSide (F.vs \ Z) X → ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X))
  (hab : pa ≠ pb)

theorem tA_ne (hab : pa ≠ pb) : tA T pa ≠ tA T pb := fun h ↦ hab (tA_injective T h)

theorem dart_O_att {d : Dart V} (hd : d.1 ∈ F.vs \ Z) (hD : F.IsD Z d) : ∃ p, tA T p = d := by
  have hdZ := (Finset.mem_sdiff.mp hd).2
  exact exists_tA T hdZ (hD.resolve_left hdZ)

include hOc hO2 hsep hab in
/-- **The frame data of Case 2.** -/
noncomputable def capData2 (marked : Bool) : CapData F Z (F.vs \ Z) where
  π := swap2 (tA T pa) (tA T pb)
  mkf d := marked && decide (d = tA T pa ∨ d = tA T pb)
  π_π := swap2_swap2 (tA_ne T hab)
  π_D d hd := by
    rcases swap2_cases (tA T pa) (tA T pb) d with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact isD_tA T pb
    · exact isD_tA T pa
    · exact hd
  π_vs d hd _ := by
    rcases swap2_cases (tA T pa) (tA T pb) d with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact tA_mem_O T pb
    · exact tA_mem_O T pa
    · exact hd
  O_sub v hv hvZ := Finset.mem_sdiff.mpr ⟨hv, hvZ⟩
  vs_sub := Finset.sdiff_subset
  π_loop d _ _ hne := by
    rcases swap2_cases (tA T pa) (tA T pb) d with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact Ne.symm (tA_fst_ne T hOc hO2 hsep hab)
    · exact tA_fst_ne T hOc hO2 hsep hab
    · rw [h] at hne; exact absurd rfl hne
  π_dang v hv i j hi hfi hj hfj := by
    obtain ⟨p, hp⟩ := dart_O_att T hv hi
    obtain ⟨q, hq⟩ := dart_O_att T hv hj
    have hnA : ∀ r, tA T r = (v, i) ∨ tA T r = (v, j) →
        swap2 (tA T pa) (tA T pb) (tA T r) = tA T r → r ∉ ({pa, pb} : Finset T.Pos) := by
      intro r _ hfix hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · unfold swap2 at hfix; rw [ite_eq_left rfl] at hfix; exact tA_ne T hab hfix.symm
      · unfold swap2 at hfix
        rw [ite_eq_right (Ne.symm (tA_ne T hab)), ite_eq_left rfl] at hfix
        exact tA_ne T hab hfix
    have hpA := hnA p (Or.inl hp) (by rw [hp]; exact hfi)
    have hqA := hnA q (Or.inr hq) (by rw [hq]; exact hfj)
    have := inactive_unique T hOc hO2 hsep (A := {pa, pb}) (by simp) (by simp) hpA hqA
      (by rw [hp, hq])
    subst this
    exact (Prod.mk.inj (hp.symm.trans hq)).2
  mk_spec d hd := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hm, hd⟩ := hd
    refine ⟨?_, ?_, ?_⟩
    · rcases hd with rfl | rfl
      · exact isD_tA T pa
      · exact isD_tA T pb
    · rcases hd with rfl | rfl
      · simp [swap2, hm]
      · simp [swap2, hm, Ne.symm (tA_ne T hab)]
    · rcases hd with rfl | rfl
      · simp [swap2, Ne.symm (tA_ne T hab)]
      · simp [swap2, Ne.symm (tA_ne T hab), tA_ne T hab]

/-- The graph `S` of Case 2. -/
noncomputable abbrev S2 (marked : Bool) : Frame V :=
  capFrame F hcub Z (F.vs \ Z) (capData2 T hOc hO2 hsep hab marked)

theorem sdiff_Z_of_sub {X : Finset V} (hX : X ⊆ F.vs \ Z) : X \ Z = X :=
  Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hX Finset.sdiff_disjoint)

theorem S2_connected (hOne : (F.vs \ Z).Nonempty) (marked : Bool) :
    (S2 T hOc hO2 hsep hab marked).Connected := by
  refine ⟨hOne, fun X hX hne hXv ↦ ?_⟩
  have h1 := (hOc X hX hne hXv).card_pos
  have h2 := drt_sub_cut hcub (capData2 T hOc hO2 hsep hab marked) hX
  rw [sdiff_Z_of_sub hX] at h2
  exact Finset.card_pos.mp (lt_of_lt_of_le h1 h2)

theorem S2_bridgeless (marked : Bool) : (S2 T hOc hO2 hsep hab marked).Bridgeless := by
  intro X hX
  have hc := card_cut_capFrame hcub (capData2 T hOc hO2 hsep hab marked) hX
  rw [sdiff_Z_of_sub hX] at hc
  show ((S2 T hOc hO2 hsep hab marked).cut X).card ≠ 1
  rw [hc]
  by_cases hX0 : X = ∅
  · subst hX0; simp [drt, piOut]
  by_cases hXO : X = F.vs \ Z
  · subst hXO
    have : piOut (capData2 T hOc hO2 hsep hab marked) (F.vs \ Z) = ∅ := by
      ext d
      simp only [mem_piOut, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hd hD _
      exact (capData2 T hOc hO2 hsep hab marked).π_vs d hd hD
    rw [this]; simp [drt]
  have hne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hX0
  have h1 := (hOc X hX hne hXO).card_pos
  by_cases h2 : (F.drt X ((F.vs \ Z) \ X)).card = 1
  · have hs : F.IsSide (F.vs \ Z) X := ⟨hX, hne, h2⟩
    have hp : (piOut (capData2 T hOc hO2 hsep hab marked) X).Nonempty := by
      by_cases ha : (tA T pa).1 ∈ X
      · refine ⟨tA T pa, (mem_piOut _).mpr ⟨ha, isD_tA T pa, ?_, ?_⟩⟩
        · show swap2 _ _ _ ≠ _
          simp only [swap2, ite_true]; exact Ne.symm (tA_ne T hab)
        · show (swap2 _ _ _).1 ∉ X
          simp only [swap2, ite_true]; exact (hsep X hs).mp ha
      · have hb : (tA T pb).1 ∈ X := by
          by_contra hb; exact ha ((hsep X hs).mpr hb)
        refine ⟨tA T pb, (mem_piOut _).mpr ⟨hb, isD_tA T pb, ?_, ?_⟩⟩
        · show swap2 _ _ _ ≠ _
          simp only [swap2, ite_eq_right (Ne.symm (tA_ne T hab)), ite_true]; exact tA_ne T hab
        · show (swap2 _ _ _).1 ∉ X
          simp only [swap2, ite_eq_right (Ne.symm (tA_ne T hab)), ite_true]; exact ha
    have := hp.card_pos
    omega
  · omega

theorem S2_deg3 (marked : Bool) :
    (S2 T hOc hO2 hsep hab marked).deg3.card ≤ (F.vs \ Z).card :=
  deg3_capFrame_le hcub _

/-! ### Case 2, `D_L` odd: `f` is marked -/

/-- The presentation of Case 2 with `D_L` odd: the mark on `f` is the digon `D_L`. -/
noncomputable def pres2odd (P : Pres V N) (s t : F₂) : Pres V N where
  ν := P.ν
  μ := P.μ
  τ := P.τ
  kp _ := 1
  ε d := if d = tA T pa then s else t

theorem wf_pres2odd (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
    {s t : F₂} (hst : s + t = 1) :
    WF (S2 T hOc hO2 hsep hab true) (pres2odd T (pa := pa) P s t) where
  ν_eq d d' hd hd' := by
    show P.ν d = P.ν d' ↔ _
    rw [capFrame_mate, capFrame_mkd]
    constructor
    · intro h
      rcases ν_eq0 hP (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd').1 h with h | h
      · exact Or.inl h.symm
      · right
        have hD : ¬ F.IsD Z d := by
          rintro (h1 | h1)
          · exact (Finset.mem_sdiff.mp hd).2 h1
          · exact (Finset.mem_sdiff.mp hd').2 (h ▸ h1)
        rw [ite_eq_right hD]
        refine ⟨h, hcub d (Finset.mem_sdiff.mp hd).1, ?_⟩
        show (true && decide (d = tA T pa ∨ d = tA T pb)) = false
        rcases (decide (d = tA T pa ∨ d = tA T pb)).eq_false_or_eq_true with h2 | h2
        · exfalso
          rcases of_decide_eq_true h2 with rfl | rfl
          · exact hD (isD_tA T pa)
          · exact hD (isD_tA T pb)
        · rw [h2]; rfl
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · rfl
      · by_cases hD : F.IsD Z d
        · rw [ite_eq_left hD] at h1 h2
          exfalso
          change (true && decide (d = tA T pa ∨ d = tA T pb)) = false at h3
          simp only [Bool.true_and, decide_eq_false_iff_not, not_or] at h3
          exact h2 (by show swap2 _ _ d = d; simp [swap2, h3.1, h3.2])
        · rw [ite_eq_right hD] at h1
          rw [h1, ν_mate hcub hP hM0 (Finset.mem_sdiff.mp hd).1]
  kp_mate _ _ _ := rfl
  μ_mate _ _ _ h := absurd h one_ne_zero
  μ_eq _ _ _ _ _ _ h := absurd h one_ne_zero
  μ_ne_ν _ _ _ _ _ h := absurd h one_ne_zero
  ε_mate d _ hm _ := by
    change (true && decide (d = tA T pa ∨ d = tA T pb)) = true at hm
    simp only [Bool.true_and, decide_eq_true_eq] at hm
    show (if d = tA T pa then s else t) +
      (if (capFrame F hcub Z (F.vs \ Z) (capData2 T hOc hO2 hsep hab true)).mate d = tA T pa
        then s else t) = 1
    rw [capFrame_mate_of_D]
    · show (if d = tA T pa then s else t) + (if swap2 (tA T pa) (tA T pb) d = tA T pa
        then s else t) = 1
      rcases hm with rfl | rfl
      · simp only [swap2, ite_true, ite_eq_right (Ne.symm (tA_ne T hab))]; exact hst
      · simp only [swap2, ite_eq_right (Ne.symm (tA_ne T hab)), ite_true]
        rw [add_comm]; exact hst
    · rcases hm with rfl | rfl
      · exact isD_tA T pa
      · exact isD_tA T pb

/-- `(Ĥ, σ̂) = HH S (pres2odd …)` in Case 2 with `D_L` odd. -/
theorem HH_pres2odd (s t : F₂) :
    HH (S2 T hOc hO2 hsep hab true) (pres2odd T (pa := pa) P s t) =
      ∑ u ∈ F.vs \ Z, tri P u + digon (P.ν (tA T pa)) (P.ν (tA T pb)) s t := by
  rw [HH_capFrame]
  congr 1
  rw [Finset.sum_eq_add_of_mem (tA T pa) (tA T pb)
    (Finset.mem_product.mpr ⟨tA_mem_O T pa, Finset.mem_univ _⟩)
    (Finset.mem_product.mpr ⟨tA_mem_O T pb, Finset.mem_univ _⟩) (tA_ne T hab)]
  · have hma : (S2 T hOc hO2 hsep hab true).mate (tA T pa) = tA T pb := by
      rw [capFrame_mate_of_D _ _ (isD_tA T pa)]; show swap2 _ _ _ = _; simp [swap2]
    have hmb : (S2 T hOc hO2 hsep hab true).mate (tA T pb) = tA T pa := by
      rw [capFrame_mate_of_D _ _ (isD_tA T pb)]
      show swap2 _ _ _ = _
      simp [swap2, Ne.symm (tA_ne T hab)]
    simp only [hm, capFrame_mkd]
    show (if (true && decide (tA T pa = tA T pa ∨ tA T pa = tA T pb)) = true then _ else _) +
      (if (true && decide (tA T pb = tA T pa ∨ tA T pb = tA T pb)) = true then _ else _) = _
    simp only [true_or, or_true, decide_true, Bool.and_self, ite_true]
    simp only [pres2odd, one_ne_zero, ite_false, hma, hmb, ite_true,
      ite_eq_right (Ne.symm (tA_ne T hab)), digon]
    rw [Sym2.eq_swap (a := P.ν (tA T pb))]
    rfl
  · intro d _ hd
    rw [hm, capFrame_mkd]
    show (if (true && decide (d = tA T pa ∨ d = tA T pb)) = true then _ else _) = 0
    simp [hd.1, hd.2]

end Pres

end GraphPuzzles.EvenCycles
