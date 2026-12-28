module

public import GraphPuzzles.BergeFulkersonPermutation.ExtLocal
public import GraphPuzzles.BergeFulkersonPermutation.ExtOrbit

@[expose] public section

/-!
# The paths of doubled edges pair the vertices of `H`

The two involutions "other end of the doubled rim edge, if any" and "other end of the doubled
spoke, if any"; their orbits are the classes of `DJoin`; the mark system of a traversal.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Ext

open LoopMultigraph RemovableCircuits

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ)

/-- The other end of the doubled rim edge at `v`, if any. -/
def fa (v : Bool × Fin n) : Bool × Fin n :=
  if m (er v) = 2 then nx v else if m (el v) = 2 then pv v else v

/-- The other end of the doubled spoke at `v`, if any. -/
def fb (v : Bool × Fin n) : Bool × Fin n := if m (es π v) = 2 then sp π v else v

variable {π m}

theorem fa_er {v : Bool × Fin n} (h : m (er v) = 2) : fa m v = nx v := by simp only [fa, h, ↓reduceIte]

theorem fb_es {v : Bool × Fin n} (h : m (es π v) = 2) : fb π m v = sp π v := by
  simp only [fb, h, ↓reduceIte]

theorem fb_fb (v : Bool × Fin n) : fb π m (fb π m v) = v := by
  by_cases h : m (es π v) = 2
  · rw [fb_es h, fb_es (by rw [es, spokeAt_sp]; exact h), sp_sp]
  · have : fb π m v = v := by simp only [fb, h, ↓reduceIte]
    rw [this, this]

section

variable (hm : TrialLike π m)
include hm

theorem fa_el {v : Bool × Fin n} (h : m (el v) = 2) : fa m v = pv v := by
  have h2 : m (er v) ≠ 2 := by have := local_sum hm v; omega
  simp only [fa, h, h2, ↓reduceIte]

theorem fa_fa (v : Bool × Fin n) : fa m (fa m v) = v := by
  by_cases h : m (er v) = 2
  · rw [fa_er h, fa_el hm (by rw [el, pv_nx]; exact h), pv_nx]
  · by_cases h2 : m (el v) = 2
    · rw [fa_el hm h2, fa_er h2, nx_pv]
    · have : fa m v = v := by simp only [fa, h, h2, ↓reduceIte]
      rw [this, this]

theorem fb_fix (v : Bool × Fin n) : fb π m v = v ↔ m (es π v) = 1 := by
  have := local_sum hm v
  by_cases h : m (es π v) = 2
  · rw [fb_es h]; simp [sp_ne, h]
  · simp only [fb, h, ↓reduceIte, true_iff]; omega

theorem fa_fix (hn : 3 ≤ n) (v : Bool × Fin n) :
    fa m v = v ↔ m (er v) = 1 ∧ m (el v) = 1 := by
  have := local_sum hm v
  by_cases h : m (er v) = 2
  · rw [fa_er h]; simp [nx_ne hn, h]
  · by_cases h2 : m (el v) = 2
    · rw [fa_el hm h2]; simp [pv_ne hn, h2]
    · simp only [fa, h, h2, ↓reduceIte, true_iff]; omega

theorem fix_iff (hn : 3 ≤ n) (v : Bool × Fin n) :
    (fa m v = v ∨ fb π m v = v) ↔ IsH π m v := by
  have := local_sum hm v
  rw [fa_fix hm hn, fb_fix hm, isH_iff]
  omega

theorem not_both (hn : 3 ≤ n) (v : Bool × Fin n) : ¬(fa m v = v ∧ fb π m v = v) := by
  have := local_sum hm v
  rw [fa_fix hm hn, fb_fix hm]
  omega

theorem step_of_dadj {v w : Bool × Fin n} (h : DAdj π m v w) : w = fa m v ∨ w = fb π m v := by
  obtain ⟨e, he, h⟩ := h
  rcases e with u | i
  · rw [(end_inl π u).1, (end_inl π u).2] at h
    left
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (fa_er he).symm
    · rw [fa_el hm (by rw [el, pv_nx]; exact he), pv_nx]
  · rw [(end_inr π i).1, (end_inr π i).2] at h
    right
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (fb_es he).symm
    · rw [fb_es (by rw [es, spokeAt_sp]; exact he), sp_sp]

omit hm in
theorem dadj_symm {v w : Bool × Fin n} (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

omit hm in
theorem djoin_symm {v w : Bool × Fin n} (h : DJoin π m v w) : DJoin π m w v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head (dadj_symm h) ih

omit hm in
theorem dadj_nx {v : Bool × Fin n} (h : m (er v) = 2) : DAdj π m v (nx v) :=
  ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩

omit hm in
theorem dadj_pv {v : Bool × Fin n} (h : m (el v) = 2) : DAdj π m v (pv v) :=
  ⟨_, h, Or.inr ⟨rfl, nx_pv v⟩⟩

omit hm in
theorem dadj_sp {v : Bool × Fin n} (h : m (es π v) = 2) : DAdj π m v (sp π v) := by
  refine ⟨_, h, ?_⟩
  obtain ⟨_ | _, i⟩ := v
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨rfl, ?_⟩
    change (true, π (π.symm i)) = _
    rw [Equiv.apply_symm_apply]

omit hm in
theorem djoin_fa (v : Bool × Fin n) : DJoin π m v (fa m v) := by
  unfold fa
  split_ifs with h h2
  · exact .single (dadj_nx h)
  · exact .single (dadj_pv h2)
  · exact .refl

omit hm in
theorem djoin_fb (v : Bool × Fin n) : DJoin π m v (fb π m v) := by
  unfold fb
  split_ifs with h
  · exact .single (dadj_sp h)
  · exact .refl

/-- The class of a vertex of `H` contains exactly one other vertex of `H`. -/
theorem exists_partner (hn : 3 ≤ n) {x : Bool × Fin n} (hx : IsH π m x) :
    ∃ y, y ≠ x ∧ IsH π m y ∧ DJoin π m x y ∧
      ∀ z, DJoin π m x z → IsH π m z → z = x ∨ z = y := by
  let a : Equiv.Perm (Bool × Fin n) := Function.Involutive.toPerm (fa m) (fa_fa hm)
  let b : Equiv.Perm (Bool × Fin n) := Function.Involutive.toPerm (fb π m) fb_fb
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_other (a := a) (b := b) (fa_fa hm) fb_fb
    (not_both hm hn) ((fix_iff hm hn x).2 hx)
  refine ⟨y, h1, (fix_iff hm hn y).1 h2, ?_, fun z hz h ↦ h4 z ?_ ((fix_iff hm hn z).2 h)⟩
  · clear h4 h2 h1
    induction h3 with
    | refl => exact .refl
    | tail _ h ih =>
      rcases h with rfl | rfl
      · exact ih.trans (djoin_fa _)
      · exact ih.trans (djoin_fb _)
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ step_of_dadj hm h) _ _ hz

/-- The mark system of a traversal. -/
theorem exists_marks (hn : 3 ≤ n) {W : Type} [Fintype W] [DecidableEq W] (T : Traversal π m W) :
    ∃ S : MarkSystem W, S.next = T.next ∧
      (∀ w, DJoin π m (T.vert w) (T.vert (S.partner w))) ∧
      (∀ w w', w' ≠ w → DJoin π m (T.vert w) (T.vert w') → w' = S.partner w) ∧
      (∀ w, S.even w = true ↔
        ¬ (Active π m (T.vert w) ↔ Active π m (T.vert (S.partner w)))) := by
  classical
  have h : ∀ w, ∃ w', w' ≠ w ∧ DJoin π m (T.vert w) (T.vert w') ∧
      ∀ z, z ≠ w → DJoin π m (T.vert w) (T.vert z) → z = w' := by
    intro w
    obtain ⟨y, h1, h2, h3, h4⟩ := exists_partner hm hn (T.vert_isH w)
    obtain ⟨w', rfl⟩ := T.vert_surj y h2
    refine ⟨w', fun h ↦ h1 (by rw [h]), h3, fun z hz h ↦ ?_⟩
    rcases h4 _ h (T.vert_isH z) with h | h
    · exact absurd (T.vert_inj h) hz
    · exact T.vert_inj h
  choose p hne hj hu using h
  have hpp : ∀ w, p (p w) = w := fun w ↦ (hu (p w) w (hne w).symm (djoin_symm (hj w))).symm
  refine ⟨⟨T.next, p, hpp, hne,
    fun w ↦ decide (¬ (Active π m (T.vert w) ↔ Active π m (T.vert (p w)))), fun w ↦ ?_⟩,
    rfl, hj, hu, fun w ↦ by simp⟩
  rw [hpp]
  exact decide_eq_decide.2 (not_congr Iff.comm)

end

end GraphPuzzles.BergeFulkersonPermutation.Ext
