module

public import GraphPuzzles.EvenCycles.Cap8

@[expose] public section

/-!
# §6 (`sec:cap`), part 9: Case 3, the graph `S = O + w`

`S` is obtained from `O` by adding a new vertex `w` joined to the ends `u_{p_0}, u_{p_1},
u_{p_2}` in `O` of the three active attachment edges. The vertex `w` is represented by a
vertex of `C` (`wp pa`), which is not a vertex of `O`. The triangle `T_w` of `S` is the triangle
`D_L` on the three active vertices; its dart `(w, j)` is named `x_{e_{p_j}}`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (w : V) (hw : w ∈ Z) (tj : Fin 3 → T.Pos) (htj : Function.Injective tj)

/-- The index `j` with `tA (tj j) = d`, if any. -/
noncomputable def jOf (d : Dart V) : Fin 3 := by
  classical
  exact if h : ∃ j, tA T (tj j) = d then h.choose else 0

theorem jOf_spec {d : Dart V} (h : ∃ j, tA T (tj j) = d) : tA T (tj (jOf T tj d)) = d := by
  classical
  unfold jOf; rw [dite_eq_left h]; exact h.choose_spec

include htj in
theorem jOf_tA (j : Fin 3) : jOf T tj (tA T (tj j)) = j :=
  htj (tA_injective T (jOf_spec T tj ⟨j, rfl⟩))

/-- The involution of Case 3: `(w, j) ↔ tA (tj j)`. -/
noncomputable def π3 (d : Dart V) : Dart V := by
  classical
  exact if d.1 = w then tA T (tj d.2) else if ∃ j, tA T (tj j) = d then (w, jOf T tj d) else d

include hw in
theorem tA_fst_ne_w (p : T.Pos) : (tA T p).1 ≠ w := fun h ↦ tA_not_mem T p (h ▸ hw)

theorem π3_w (j : Fin 3) : π3 T w tj (w, j) = tA T (tj j) := by
  classical
  unfold π3; rw [ite_eq_left rfl]

include hw htj in
theorem π3_tA (j : Fin 3) : π3 T w tj (tA T (tj j)) = (w, j) := by
  classical
  unfold π3
  rw [ite_eq_right (tA_fst_ne_w T w hw _), ite_eq_left ⟨j, rfl⟩, jOf_tA T tj htj]

theorem π3_other {d : Dart V} (h1 : d.1 ≠ w) (h2 : ¬ ∃ j, tA T (tj j) = d) : π3 T w tj d = d := by
  classical
  unfold π3; rw [ite_eq_right h1, ite_eq_right h2]

include hw htj in
theorem π3_cases (d : Dart V) :
    (d.1 = w ∧ π3 T w tj d = tA T (tj d.2)) ∨
      (∃ j, tA T (tj j) = d ∧ π3 T w tj d = (w, j)) ∨
      (d.1 ≠ w ∧ (¬ ∃ j, tA T (tj j) = d) ∧ π3 T w tj d = d) := by
  classical
  by_cases h1 : d.1 = w
  · exact Or.inl ⟨h1, by unfold π3; rw [ite_eq_left h1]⟩
  · by_cases h2 : ∃ j, tA T (tj j) = d
    · obtain ⟨j, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨j, rfl, π3_tA T w hw tj htj j⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, π3_other T w tj h1 h2⟩)

variable {A : Finset T.Pos} (hA : ∀ j, tj j ∈ A) (hA3 : A.card = 3)

include htj hA hA3 in
theorem mem_A_iff {p : T.Pos} : p ∈ A ↔ ∃ j, tj j = p := by
  classical
  have himg : Finset.univ.image tj = A := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact hA j)
    (by rw [hA3, Finset.card_image_of_injective _ htj]; simp)
  rw [← himg]; simp

variable (hinact : ∀ p q, p ∉ A → q ∉ A → (tA T p).1 = (tA T q).1 → p = q)

include hw htj hA hA3 hinact in
/-- **The frame data of Case 3.** -/
noncomputable def capData3 : CapData F Z (insert w (F.vs \ Z)) where
  π := π3 T w tj
  mkf _ := false
  π_π d := by
    rcases π3_cases T w hw tj htj d with ⟨h1, h⟩ | ⟨j, rfl, h⟩ | ⟨-, -, h⟩
    · rw [h, π3_tA T w hw tj htj]; exact Prod.ext h1.symm rfl
    · rw [h, π3_w]
    · rw [h, h]
  π_D d hd := by
    rcases π3_cases T w hw tj htj d with ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact isD_tA T _
    · exact Or.inl hw
    · exact hd
  π_vs d hd _ := by
    rcases π3_cases T w hw tj htj d with ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact Finset.mem_insert_of_mem (tA_mem_O T _)
    · exact Finset.mem_insert_self _ _
    · exact hd
  O_sub v hv hvZ := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, hvZ⟩)
  vs_sub := Finset.insert_subset (hZv hw) Finset.sdiff_subset
  π_loop d _ _ hne := by
    rcases π3_cases T w hw tj htj d with ⟨h1, h⟩ | ⟨j, rfl, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · rw [h1]; exact tA_fst_ne_w T w hw _
    · exact Ne.symm (tA_fst_ne_w T w hw _)
    · rw [h] at hne; exact absurd rfl hne
  π_dang v hv i j hi hfi hj hfj := by
    have key : ∀ k, F.IsD Z (v, k) → π3 T w tj (v, k) = (v, k) →
        v ∈ F.vs \ Z ∧ ∃ p, p ∉ A ∧ tA T p = (v, k) := by
      intro k hk hfk
      rcases π3_cases T w hw tj htj (v, k) with ⟨h1, h⟩ | ⟨j', hj', h⟩ | ⟨h1, h2, -⟩
      · rw [h] at hfk
        have e1 : (tA T (tj k)).1 = v := congrArg Prod.fst hfk
        exact (tA_fst_ne_w T w hw _ (e1.trans h1)).elim
      · rw [h] at hfk
        have e1 : w = v := congrArg Prod.fst hfk
        have e2 : (tA T (tj j')).1 = v := congrArg Prod.fst hj'
        exact (tA_fst_ne_w T w hw _ (e2.trans e1.symm)).elim
      · have hvO : v ∈ F.vs \ Z := by
          rcases Finset.mem_insert.mp hv with h | h
          · exact absurd h h1
          · exact h
        obtain ⟨p, hp⟩ := dart_O_att T hvO hk
        refine ⟨hvO, p, fun hpA ↦ ?_, hp⟩
        obtain ⟨j', rfl⟩ := (mem_A_iff T tj htj hA hA3).mp hpA
        exact h2 ⟨j', hp⟩
    obtain ⟨-, p, hpA, hp⟩ := key i hi hfi
    obtain ⟨-, q, hqA, hq⟩ := key j hj hfj
    have := hinact p q hpA hqA (by rw [hp, hq])
    subst this
    exact (Prod.mk.inj (hp.symm.trans hq)).2
  mk_spec d hd := absurd hd (by decide)

/-- The graph `S` of Case 3. -/
noncomputable abbrev S3 : Frame V :=
  capFrame F hcub Z (insert w (F.vs \ Z)) (capData3 T w hw tj htj hA hA3 hinact)

theorem S3_mkd_false (d : Dart V) : (S3 T w hw tj htj hA hA3 hinact).mkd d = false := rfl

include hw in
theorem sdiff_Z_insert {X : Finset V} (hX : X ⊆ insert w (F.vs \ Z)) :
    X \ Z ⊆ F.vs \ Z ∧ (F.vs \ Z) \ X = (F.vs \ Z) \ (X \ Z) ∧
      ∀ v ∈ F.vs \ Z, (v ∈ X ↔ v ∈ X \ Z) := by
  have hm : ∀ v ∈ F.vs \ Z, (v ∈ X ↔ v ∈ X \ Z) := fun v hv ↦ by
    simp [Finset.mem_sdiff.mp hv]
  refine ⟨fun v hv ↦ ?_, ?_, hm⟩
  · obtain ⟨hvX, hvZ⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_insert.mp (hX hvX) with h | h
    · exact absurd (h ▸ hw) hvZ
    · exact h
  · ext v
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h ↦ h2 h.1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h ↦ h2 ⟨h, h1.2⟩⟩

theorem mem_piOut3 {X : Finset V} {d : Dart V} :
    d ∈ piOut (capData3 T w hw tj htj hA hA3 hinact) X ↔
      d.1 ∈ X ∧ F.IsD Z d ∧ π3 T w tj d ≠ d ∧ (π3 T w tj d).1 ∉ X :=
  mem_piOut _

include hw in
theorem w_out (X : Finset V) (j : Fin 3) (hwX : w ∈ X) (hj : (tA T (tj j)).1 ∉ X) :
    (w, j) ∈ piOut (capData3 T w hw tj htj hA hA3 hinact) X := by
  rw [mem_piOut3, π3_w]
  exact ⟨hwX, Or.inl hw, fun h ↦ tA_fst_ne_w T w hw _ (congrArg Prod.fst h), hj⟩

include hw in
theorem tA_out (X : Finset V) (j : Fin 3) (hwX : w ∉ X) (hj : (tA T (tj j)).1 ∈ X) :
    tA T (tj j) ∈ piOut (capData3 T w hw tj htj hA hA3 hinact) X := by
  rw [mem_piOut3, π3_tA T w hw tj htj]
  exact ⟨hj, isD_tA T _, fun h ↦ tA_fst_ne_w T w hw _ (congrArg Prod.fst h).symm, hwX⟩

theorem fin3_01 : (0 : Fin 3) ≠ 1 := by decide

theorem S3_connected (hOc : F.RConn (F.vs \ Z)) : (S3 T w hw tj htj hA hA3 hinact).Connected := by
  refine ⟨⟨w, Finset.mem_insert_self _ _⟩, fun X hX hne hXv ↦ ?_⟩
  obtain ⟨hY, hYc, hm⟩ := sdiff_Z_insert w hw hX
  by_cases hY0 : X \ Z = ∅
  · have hwX : w ∈ X := by
      obtain ⟨v, hv⟩ := hne
      rcases Finset.mem_insert.mp (hX hv) with h | h
      · exact h ▸ hv
      · exact absurd ((hm v h).mp hv) (by rw [hY0]; simp)
    refine Finset.card_pos.mp (lt_of_lt_of_le ?_ (piOut_sub_cut hcub _ hX))
    refine Finset.card_pos.mpr ⟨_, w_out T w hw tj htj hA hA3 hinact X 0 hwX ?_⟩
    intro h
    have := (hm _ (tA_mem_O T _)).mp h
    rw [hY0] at this; simp at this
  by_cases hYO : X \ Z = F.vs \ Z
  · have hwX : w ∉ X := by
      intro hwX
      apply hXv
      ext v
      simp only [capFrame_vs]
      refine ⟨fun hv ↦ hX hv, fun hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with h | h
      · exact h ▸ hwX
      · exact (hm v h).mpr (hYO ▸ h)
    refine Finset.card_pos.mp (lt_of_lt_of_le ?_ (piOut_sub_cut hcub _ hX))
    refine Finset.card_pos.mpr ⟨_, tA_out T w hw tj htj hA hA3 hinact X 0 hwX ?_⟩
    exact (hm _ (tA_mem_O T _)).mpr (hYO ▸ tA_mem_O T _)
  · have h1 := (hOc (X \ Z) hY (Finset.ne_empty_iff_nonempty.mp hY0) hYO).card_pos
    have h2 := drt_sub_cut hcub (capData3 T w hw tj htj hA hA3 hinact) hX
    rw [hYc] at h2
    exact Finset.card_pos.mp (lt_of_lt_of_le h1 h2)

theorem two_le_card {X : Finset (Dart V)} {a b : Dart V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    2 ≤ X.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩

theorem S3_bridgeless (hOc : F.RConn (F.vs \ Z)) {pa pb : T.Pos} (hpa : pa ∈ A) (hpb : pb ∈ A)
    (hsep : ∀ X, F.IsSide (F.vs \ Z) X → ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X)) :
    (S3 T w hw tj htj hA hA3 hinact).Bridgeless := by
  intro X hX
  have hc := card_cut_capFrame hcub (capData3 T w hw tj htj hA hA3 hinact) hX
  show ((S3 T w hw tj htj hA hA3 hinact).cut X).card ≠ 1
  rw [hc]
  obtain ⟨hY, hYc, hm⟩ := sdiff_Z_insert w hw hX
  have hinj : ∀ j k : Fin 3, j ≠ k → tA T (tj j) ≠ tA T (tj k) := fun j k hjk h ↦
    hjk (htj (tA_injective T h))
  by_cases hY0 : X \ Z = ∅
  · by_cases hwX : w ∈ X
    · have hn : ∀ j, (tA T (tj j)).1 ∉ X := fun j h ↦ by
        have := (hm _ (tA_mem_O T _)).mp h
        rw [hY0] at this; simp at this
      have := two_le_card (w_out T w hw tj htj hA hA3 hinact X 0 hwX (hn 0))
        (w_out T w hw tj htj hA hA3 hinact X 1 hwX (hn 1))
        (fun h ↦ fin3_01 (Prod.mk.inj h).2)
      omega
    · have hX0 : X = ∅ := by
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hv
        rcases Finset.mem_insert.mp (hX hv) with h | h
        · exact hwX (h ▸ hv)
        · have := (hm v h).mp hv
          rw [hY0] at this; simp at this
      subst hX0
      simp [drt, piOut]
  by_cases hYO : X \ Z = F.vs \ Z
  · by_cases hwX : w ∈ X
    · have hXv : X = insert w (F.vs \ Z) := by
        refine Finset.Subset.antisymm hX fun v hv ↦ ?_
        rcases Finset.mem_insert.mp hv with h | h
        · exact h ▸ hwX
        · exact (hm v h).mpr (hYO ▸ h)
      subst hXv
      have h0 : piOut (capData3 T w hw tj htj hA hA3 hinact) (insert w (F.vs \ Z)) = ∅ := by
        ext d
        simp only [mem_piOut3, Finset.notMem_empty, iff_false, not_and, not_not]
        intro hd hD _
        exact (capData3 T w hw tj htj hA hA3 hinact).π_vs d hd hD
      rw [h0, hYc, hYO, Finset.sdiff_self]
      simp [drt]
    · have hin : ∀ j, (tA T (tj j)).1 ∈ X := fun j ↦
        (hm _ (tA_mem_O T _)).mpr (hYO ▸ tA_mem_O T _)
      have := two_le_card (tA_out T w hw tj htj hA hA3 hinact X 0 hwX (hin 0))
        (tA_out T w hw tj htj hA hA3 hinact X 1 hwX (hin 1)) (hinj 0 1 fin3_01)
      omega
  have hne : (X \ Z).Nonempty := Finset.ne_empty_iff_nonempty.mp hY0
  have h1 := (hOc (X \ Z) hY hne hYO).card_pos
  rw [hYc]
  by_cases h2 : (F.drt (X \ Z) ((F.vs \ Z) \ (X \ Z))).card = 1
  · have hs : F.IsSide (F.vs \ Z) (X \ Z) := ⟨hY, hne, h2⟩
    obtain ⟨ja, rfl⟩ := (mem_A_iff T tj htj hA hA3).mp hpa
    obtain ⟨jb, rfl⟩ := (mem_A_iff T tj htj hA hA3).mp hpb
    have hp : (piOut (capData3 T w hw tj htj hA hA3 hinact) X).Nonempty := by
      have hsa := hsep _ hs
      by_cases hwX : w ∈ X
      · by_cases ha : (tA T (tj ja)).1 ∈ X \ Z
        · have hb : (tA T (tj jb)).1 ∉ X := fun h ↦ (hsa.mp ha) ((hm _ (tA_mem_O T _)).mp h)
          exact ⟨_, w_out T w hw tj htj hA hA3 hinact X jb hwX hb⟩
        · exact ⟨_, w_out T w hw tj htj hA hA3 hinact X ja hwX
            (fun h ↦ ha ((hm _ (tA_mem_O T _)).mp h))⟩
      · by_cases ha : (tA T (tj ja)).1 ∈ X \ Z
        · exact ⟨_, tA_out T w hw tj htj hA hA3 hinact X ja hwX ((hm _ (tA_mem_O T _)).mpr ha)⟩
        · have hb : (tA T (tj jb)).1 ∈ X \ Z := by
            by_contra hb; exact ha (hsa.mpr hb)
          exact ⟨_, tA_out T w hw tj htj hA hA3 hinact X jb hwX ((hm _ (tA_mem_O T _)).mpr hb)⟩
    have := hp.card_pos
    omega
  · omega

theorem S3_deg3 : (S3 T w hw tj htj hA hA3 hinact).deg3.card ≤ (F.vs \ Z).card + 1 :=
  (deg3_capFrame_le hcub _).trans (Finset.card_insert_le _ _)

theorem capData3_π : (capData3 T w hw tj htj hA hA3 hinact).π = π3 T w tj := rfl

/-- The presentation of Case 3: the dart `(w, j)` is named `x_{e_{p_j}}`, and the triangle
`T_w` has the signs `sw`. -/
noncomputable def pres3 (P : Pres V N) (sw : Fin 3 → F₂) : Pres V N where
  ν d := if d.1 = w then P.ν (tA T (tj d.2)) else P.ν d
  μ := P.μ
  τ u k := if u = w then sw k else P.τ u k
  kp := P.kp
  ε := P.ε

theorem wf_pres3 (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
    (sw : Fin 3 → F₂) :
    WF (S3 T w hw tj htj hA hA3 hinact) (pres3 T w tj P sw) where
  ν_eq d d' hd hd' := by
    show (if d.1 = w then P.ν (tA T (tj d.2)) else P.ν d) =
      (if d'.1 = w then P.ν (tA T (tj d'.2)) else P.ν d') ↔ _
    rw [capFrame_mate, S3_mkd_false, capData3_π]
    have hO : ∀ {e : Dart V}, e.1 ∈ insert w (F.vs \ Z) → e.1 ≠ w → e.1 ∈ F.vs \ Z :=
      fun he hew ↦ (Finset.mem_insert.mp he).resolve_left hew
    have hτ : ∀ j, (tA T (tj j)).1 ∈ F.vs := fun j ↦ tA_vs T _
    constructor
    · intro h
      by_cases h1 : d.1 = w <;> by_cases h2 : d'.1 = w <;>
        simp only [h1, h2, ite_true, ite_false] at h
      · left
        have := ν_att_inj T hP hM0 (p := tj d.2) (q := tj d'.2)
          (by rw [← ν_tA T hP hM0, ← ν_tA T hP hM0]; exact h)
        exact Prod.ext (h1.trans h2.symm) (htj this)
      · -- `d = (w, j)`, `d' = tA (tj j)`
        have hd'O := hO hd' h2
        have : d' = tA T (tj d.2) := by
          by_contra hne; exact ν_ne_tA T hP hM0 hd'O hne h.symm
        right
        rw [ite_eq_left (show F.IsD Z d from Or.inl (by rw [h1]; exact hw))]
        refine ⟨?_, ?_, rfl⟩
        · have : d = (w, d.2) := Prod.ext h1 rfl
          rw [this, π3_w]; exact (by assumption : d' = tA T (tj d.2))
        · have e : d = (w, d.2) := Prod.ext h1 rfl
          rw [e, π3_w]
          exact fun h' ↦ tA_fst_ne_w T w hw _ (congrArg Prod.fst h')
      · have hdO := hO hd h1
        have : d = tA T (tj d'.2) := by
          by_contra hne; exact ν_ne_tA T hP hM0 hdO hne h
        right
        rw [ite_eq_left (show F.IsD Z d by rw [this]; exact isD_tA T _)]
        refine ⟨?_, ?_, rfl⟩
        · rw [this, π3_tA T w hw tj htj]; exact (Prod.ext h2 rfl : d' = (w, d'.2))
        · rw [this, π3_tA T w hw tj htj]
          exact fun h' ↦ tA_fst_ne_w T w hw _ (congrArg Prod.fst h').symm
      · have hdO := hO hd h1
        have hd'O := hO hd' h2
        rcases ν_eq0 hP (Finset.mem_sdiff.mp hdO).1 (Finset.mem_sdiff.mp hd'O).1 h with h | h
        · exact Or.inl h.symm
        · right
          have hD : ¬ F.IsD Z d := by
            rintro (h' | h')
            · exact (Finset.mem_sdiff.mp hdO).2 h'
            · exact (Finset.mem_sdiff.mp hd'O).2 (h ▸ h')
          rw [ite_eq_right hD]
          exact ⟨h, hcub d (Finset.mem_sdiff.mp hdO).1, rfl⟩
    · rintro (rfl | ⟨h1, h2, -⟩)
      · rfl
      · by_cases hD : F.IsD Z d
        · rw [ite_eq_left hD] at h1 h2
          rcases π3_cases T w hw tj htj d with ⟨hdw, h⟩ | ⟨j, rfl, h⟩ | ⟨-, -, h⟩
          · rw [h] at h1; subst h1
            rw [ite_eq_left hdw, ite_eq_right (tA_fst_ne_w T w hw _)]
          · rw [h] at h1; subst h1
            rw [ite_eq_right (tA_fst_ne_w T w hw _), ite_eq_left rfl]
          · exact absurd h h2
        · rw [ite_eq_right hD] at h1
          subst h1
          have hdZ : d.1 ∉ Z := fun h ↦ hD (Or.inl h)
          have hmZ : (F.mate d).1 ∉ Z := fun h ↦ hD (Or.inr h)
          have hd1 : d.1 ≠ w := fun h ↦ hdZ (h ▸ hw)
          have hd2 : (F.mate d).1 ≠ w := fun h ↦ hmZ (h ▸ hw)
          rw [ite_eq_right hd1, ite_eq_right hd2,
            ν_mate hcub hP hM0 (Finset.mem_sdiff.mp (hO hd hd1)).1]
  kp_mate d _ h := by rw [S3_mkd_false] at h; exact absurd h (by decide)
  μ_mate d _ h := by rw [S3_mkd_false] at h; exact absurd h (by decide)
  μ_eq d _ _ _ h := by rw [S3_mkd_false] at h; exact absurd h (by decide)
  μ_ne_ν d _ _ _ h := by rw [S3_mkd_false] at h; exact absurd h (by decide)
  ε_mate d _ h := by rw [S3_mkd_false] at h; exact absurd h (by decide)

/-- `(Ĥ, σ̂) = HH S (pres3 …)` in Case 3: the triangle `T_w` and `H_O`. -/
theorem HH_pres3 (sw : Fin 3 → F₂) :
    HH (S3 T w hw tj htj hA hA3 hinact) (pres3 T w tj P sw) =
      (s(P.ν (tA T (tj 1)), P.ν (tA T (tj 2))), sw 0) ::ₘ
      (s(P.ν (tA T (tj 0)), P.ν (tA T (tj 2))), sw 1) ::ₘ
      (s(P.ν (tA T (tj 0)), P.ν (tA T (tj 1))), sw 2) ::ₘ 0 + ∑ u ∈ F.vs \ Z, tri P u := by
  rw [HH_capFrame]
  have hz : ∑ d ∈ insert w (F.vs \ Z) ×ˢ (Finset.univ : Finset (Fin 3)),
      hm (S3 T w hw tj htj hA hA3 hinact) (pres3 T w tj P sw) d = 0 :=
    Finset.sum_eq_zero fun d _ ↦ hm_of_not_mk _ (S3_mkd_false T w hw tj htj hA hA3 hinact d)
  have hwO : w ∉ F.vs \ Z := fun h ↦ (Finset.mem_sdiff.mp h).2 hw
  rw [hz, add_zero, Finset.sum_insert hwO]
  congr 1
  · simp [tri, pres3]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huw : u ≠ w := fun h ↦ hwO (h ▸ hu)
    simp [tri, pres3, huw]

end Pres

end GraphPuzzles.EvenCycles
