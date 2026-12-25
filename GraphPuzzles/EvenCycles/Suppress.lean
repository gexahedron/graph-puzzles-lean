module

public import GraphPuzzles.EvenCycles.Frame

@[expose] public section

/-!
# Suppressing a vertex of degree two of a frame

For a vertex `v` of degree two whose two neighbours `u = m₁.1` and `w = m₂.1` are distinct,
`Frame.suppress` deletes `v` and joins the darts `m₁` and `m₂`; the new edge is marked or not
according to a parameter. This is the frame operation behind the proof of Lemma 2.4.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

namespace Frame

/-- The data of a vertex `v` of degree two: its dangling dart `(v, k)`, and the mates `m₁, m₂`
of its other two darts, at two distinct vertices. -/
structure SuppHyp (F : Frame V) (v : V) (k : Fin 3) (m₁ m₂ : Dart V) : Prop where
  hv : v ∈ F.vs
  hk : F.mate (v, k) = (v, k)
  h₁ : F.mate (v, k + 1) = m₁
  h₂ : F.mate (v, k + 2) = m₂
  huw : m₁.1 ≠ m₂.1

namespace SuppHyp

variable {F : Frame V} {v : V} {k : Fin 3} {m₁ m₂ : Dart V} (h : SuppHyp F v k m₁ m₂)
include h

theorem d₁_nd : F.mate (v, k + 1) ≠ (v, k + 1) := fun he ↦
  (Pres.fin3_ne k).1 (F.one_dangling v h.hv _ _ he h.hk)

theorem d₂_nd : F.mate (v, k + 2) ≠ (v, k + 2) := fun he ↦
  (Pres.fin3_ne k).2.1 (F.one_dangling v h.hv _ _ he h.hk)

theorem m₁_ne : m₁.1 ≠ v := by
  have := F.loopless (v, k + 1) h.hv h.d₁_nd; rwa [h.h₁] at this

theorem m₂_ne : m₂.1 ≠ v := by
  have := F.loopless (v, k + 2) h.hv h.d₂_nd; rwa [h.h₂] at this

theorem m₁_vs : m₁.1 ∈ F.vs := h.h₁ ▸ F.mate_vs _ h.hv

theorem m₂_vs : m₂.1 ∈ F.vs := h.h₂ ▸ F.mate_vs _ h.hv

theorem mate_m₁ : F.mate m₁ = (v, k + 1) := by rw [← h.h₁, F.mate_mate]

theorem mate_m₂ : F.mate m₂ = (v, k + 2) := by rw [← h.h₂, F.mate_mate]

theorem m₁_ne_m₂ : m₁ ≠ m₂ := fun he ↦ h.huw (he ▸ rfl)

theorem m₁_nd : F.mate m₁ ≠ m₁ := by
  rw [h.mate_m₁]; intro he; exact h.m₁_ne (he ▸ rfl)

theorem m₂_nd : F.mate m₂ ≠ m₂ := by
  rw [h.mate_m₂]; intro he; exact h.m₂_ne (he ▸ rfl)

theorem eq_of_mate_fst {d : Dart V} (hd : (F.mate d).1 = v) :
    d = (v, k) ∨ d = m₁ ∨ d = m₂ := by
  have he : F.mate d = (v, (F.mate d).2) := by rw [← hd]
  rcases Pres.fin3_cases k (F.mate d).2 with hj | hj | hj
  · left; rw [hj] at he; rw [← F.mate_mate d, he, h.hk]
  · right; left; rw [hj] at he; rw [← F.mate_mate d, he, h.h₁]
  · right; right; rw [hj] at he; rw [← F.mate_mate d, he, h.h₂]

theorem fst_eq {d : Dart V} (hd : d.1 = v) : d = (v, k) ∨ d = (v, k + 1) ∨ d = (v, k + 2) := by
  have he : d = (v, d.2) := by rw [← hd]
  rcases Pres.fin3_cases k d.2 with hj | hj | hj
  · left; rw [he, hj]
  · right; left; rw [he, hj]
  · right; right; rw [he, hj]

end SuppHyp

/-- The mate function after suppressing `v`. -/
def supMate (F : Frame V) (v : V) (m₁ m₂ : Dart V) (d : Dart V) : Dart V :=
  if d.1 = v then d else if d = m₁ then m₂ else if d = m₂ then m₁ else F.mate d

/-- **Suppressing a vertex of degree two.** -/
def suppress (F : Frame V) {v : V} {k : Fin 3} {m₁ m₂ : Dart V} (h : SuppHyp F v k m₁ m₂)
    (b : Bool) : Frame V where
  vs := F.vs.erase v
  mate := supMate F v m₁ m₂
  mate_mate := by
    intro d
    simp only [supMate]
    by_cases hd : d.1 = v
    · simp [hd]
    · by_cases h1 : d = m₁
      · subst d; simp [h.m₁_ne, h.m₂_ne, h.m₁_ne_m₂.symm]
      · by_cases h2 : d = m₂
        · subst d; simp [h.m₁_ne, h.m₂_ne, h1]
        · have hv' : (F.mate d).1 ≠ v := by
            intro hv'
            rcases h.eq_of_mate_fst hv' with rfl | rfl | rfl
            · exact hd rfl
            · exact h1 rfl
            · exact h2 rfl
          have hm₁ : F.mate d ≠ m₁ := by
            intro he; rw [F.mate_eq_iff, h.mate_m₁] at he; exact hd (he ▸ rfl)
          have hm₂ : F.mate d ≠ m₂ := by
            intro he; rw [F.mate_eq_iff, h.mate_m₂] at he; exact hd (he ▸ rfl)
          simp [hd, h1, h2, hv', hm₁, hm₂, F.mate_mate]
  mate_vs := by
    intro d hd
    simp only [Finset.mem_erase] at hd ⊢
    simp only [supMate, hd.1, ite_false]
    by_cases h1 : d = m₁
    · subst d; simp [h.m₂_ne, h.m₂_vs]
    · by_cases h2 : d = m₂
      · subst d; simp [h1, h.m₁_ne, h.m₁_vs]
      · simp only [h1, h2, ite_false]
        refine ⟨fun hv' ↦ ?_, F.mate_vs d hd.2⟩
        rcases h.eq_of_mate_fst hv' with rfl | rfl | rfl
        · exact hd.1 rfl
        · exact h1 rfl
        · exact h2 rfl
  loopless := by
    intro d hd hnd
    simp only [Finset.mem_erase] at hd
    simp only [supMate, hd.1, ite_false] at hnd ⊢
    by_cases h1 : d = m₁
    · subst d; simp [Ne.symm h.huw]
    · by_cases h2 : d = m₂
      · subst d; simp [h1, h.huw]
      · simp only [h1, h2, ite_false] at hnd ⊢
        exact F.loopless d hd.2 hnd
  one_dangling := by
    intro x hx i j hi hj
    simp only [Finset.mem_erase] at hx
    have key : ∀ i : Fin 3, supMate F v m₁ m₂ (x, i) = (x, i) → F.mate (x, i) = (x, i) := by
      intro i hi
      simp only [supMate, hx.1, ite_false] at hi
      by_cases h1 : (x, i) = m₁
      · rw [ite_eq_left h1, h1] at hi
        exact absurd hi h.m₁_ne_m₂.symm
      · by_cases h2 : (x, i) = m₂
        · rw [ite_eq_right h1, ite_eq_left h2, h2] at hi
          exact absurd hi h.m₁_ne_m₂
        · rwa [ite_eq_right h1, ite_eq_right h2] at hi
    exact F.one_dangling x hx.2 i j (key i hi) (key j hj)
  mkd d := if d.1 = v then false else if d = m₁ ∨ d = m₂ then b else F.mkd d
  mkd_mate := by
    intro d
    simp only [supMate]
    by_cases hd : d.1 = v
    · simp [hd]
    · by_cases h1 : d = m₁
      · subst d; simp [h.m₁_ne, h.m₂_ne]
      · by_cases h2 : d = m₂
        · subst d; simp [h.m₁_ne, h.m₂_ne, h1]
        · have hv' : (F.mate d).1 ≠ v := by
            intro hv'
            rcases h.eq_of_mate_fst hv' with rfl | rfl | rfl
            · exact hd rfl
            · exact h1 rfl
            · exact h2 rfl
          have hm₁ : F.mate d ≠ m₁ := by
            intro he; rw [F.mate_eq_iff, h.mate_m₁] at he; exact hd (he ▸ rfl)
          have hm₂ : F.mate d ≠ m₂ := by
            intro he; rw [F.mate_eq_iff, h.mate_m₂] at he; exact hd (he ▸ rfl)
          simp [hd, h1, h2, hv', hm₁, hm₂, F.mkd_mate]
  mkd_dangling := by
    intro d hd
    simp only [supMate]
    by_cases hdv : d.1 = v
    · simp [hdv] at hd
    · simp only [hdv, ite_false] at hd ⊢
      by_cases h1 : d = m₁
      · subst d; simp [h.m₁_ne_m₂.symm]
      · by_cases h2 : d = m₂
        · subst d; simp [h1, h.m₁_ne_m₂]
        · simp only [h1, h2, or_self, ite_false] at hd ⊢
          exact F.mkd_dangling d hd

variable {F : Frame V} {v : V} {k : Fin 3} {m₁ m₂ : Dart V} (h : SuppHyp F v k m₁ m₂)

@[simp] theorem suppress_vs (b : Bool) : (F.suppress h b).vs = F.vs.erase v := rfl

theorem suppress_mate (b : Bool) (d : Dart V) :
    (F.suppress h b).mate d = supMate F v m₁ m₂ d := rfl

theorem suppress_mkd (b : Bool) (d : Dart V) :
    (F.suppress h b).mkd d = if d.1 = v then false else if d = m₁ ∨ d = m₂ then b else F.mkd d :=
  rfl

theorem supMate_of_ne {d : Dart V} (hd : d.1 ≠ v) (h1 : d ≠ m₁) (h2 : d ≠ m₂) :
    supMate F v m₁ m₂ d = F.mate d := by simp [supMate, hd, h1, h2]

include h in
theorem supMate_m₁ : supMate F v m₁ m₂ m₁ = m₂ := by simp [supMate, h.m₁_ne]

include h in
theorem supMate_m₂ : supMate F v m₁ m₂ m₂ = m₁ := by
  simp [supMate, h.m₂_ne, h.m₁_ne_m₂.symm]

/-- The cuts of the suppressed frame are cuts of the original one. -/
theorem cut_suppress (b : Bool) {X : Finset V} (hX : X ⊆ F.vs.erase v) :
    (F.suppress h b).cut X = F.cut (if m₁.1 ∈ X ∧ m₂.1 ∈ X then insert v X else X) := by
  have hvX : v ∉ X := fun hv ↦ by simpa using hX hv
  ext d
  rw [mem_cut, mem_cut, suppress_mate]
  by_cases hdv : d.1 = v
  · -- darts of `v` are in neither cut
    have hl : ¬ d.1 ∈ X := hdv ▸ hvX
    simp only [hl, false_and, false_iff, not_and, not_not]
    intro hY hnd
    rcases h.fst_eq hdv with rfl | rfl | rfl
    · exact absurd h.hk hnd
    · rw [h.h₁]; split_ifs with hc
      · exact Finset.mem_insert_of_mem hc.1
      · exact absurd hY (by simpa [hc] using hvX)
    · rw [h.h₂]; split_ifs with hc
      · exact Finset.mem_insert_of_mem hc.2
      · exact absurd hY (by simpa [hc] using hvX)
  · by_cases h1 : d = m₁
    · subst d
      rw [supMate_m₁ h, h.mate_m₁]
      split_ifs with hc
      · simp [hc.2, h.m₁_ne_m₂.symm, Finset.mem_insert, hc.1]
      · simp only [h.m₁_ne_m₂.symm, ne_eq, not_false_eq_true, true_and, hvX,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨h1, -⟩
          exact ⟨h1, by intro he; exact h.m₁_ne (he ▸ rfl)⟩
        · rintro ⟨h1, -⟩
          exact ⟨h1, fun h2 ↦ hc ⟨h1, h2⟩⟩
    · by_cases h2 : d = m₂
      · subst d
        rw [supMate_m₂ h, h.mate_m₂]
        split_ifs with hc
        · simp [hc.1, h.m₁_ne_m₂, Finset.mem_insert, hc.2]
        · simp only [h.m₁_ne_m₂, ne_eq, not_false_eq_true, true_and, hvX,
            not_false_eq_true, and_true]
          constructor
          · rintro ⟨h1, -⟩
            exact ⟨h1, by intro he; exact h.m₂_ne (he ▸ rfl)⟩
          · rintro ⟨h1, -⟩
            exact ⟨h1, fun h2 ↦ hc ⟨h2, h1⟩⟩
      · rw [supMate_of_ne hdv h1 h2]
        have hv' : (F.mate d).1 ≠ v := by
          intro hv'
          rcases h.eq_of_mate_fst hv' with rfl | rfl | rfl
          · exact hdv rfl
          · exact h1 rfl
          · exact h2 rfl
        split_ifs <;> simp [Finset.mem_insert, hdv, hv']

theorem suppress_bridgeless (b : Bool) (hbr : F.Bridgeless) : (F.suppress h b).Bridgeless := by
  intro X hX
  rw [cut_suppress h b hX]
  apply hbr
  have hX' : X ⊆ F.vs := hX.trans (Finset.erase_subset _ _)
  split_ifs
  · exact Finset.insert_subset h.hv hX'
  · exact hX'

theorem suppress_connected (b : Bool) (hc : F.Connected) : (F.suppress h b).Connected := by
  refine ⟨⟨m₁.1, by simp [h.m₁_ne, h.m₁_vs]⟩, ?_⟩
  intro X hX hne hXne
  rw [cut_suppress h b hX]
  have hX' : X ⊆ F.vs := hX.trans (Finset.erase_subset _ _)
  have hvX : v ∉ X := fun hv ↦ by simpa using hX hv
  split_ifs with hc'
  · refine hc.2 _ (Finset.insert_subset h.hv hX') (Finset.insert_nonempty _ _) ?_
    intro he
    apply hXne
    simp only [suppress_vs]
    rw [← he, Finset.erase_insert hvX]
  · refine hc.2 X hX' hne ?_
    rintro rfl
    exact hvX h.hv

theorem suppress_deg3 (b : Bool) (hv3 : v ∉ F.deg3) : (F.suppress h b).deg3 = F.deg3 := by
  ext x
  unfold deg3
  rw [Finset.mem_filter, Finset.mem_filter, suppress_vs, Finset.mem_erase]
  simp only [suppress_mate]
  constructor
  · rintro ⟨⟨hxv, hx⟩, hall⟩
    refine ⟨hx, fun i hi ↦ hall i ?_⟩
    simp only [supMate, hxv, ite_false]
    by_cases h1 : (x, i) = m₁
    · rw [h1] at hi; exact absurd hi h.m₁_nd
    · by_cases h2 : (x, i) = m₂
      · rw [h2] at hi; exact absurd hi h.m₂_nd
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hi
  · rintro ⟨hx, hall⟩
    have hxv : x ≠ v := by
      rintro rfl
      exact hv3 (by simp [deg3, hx, hall])
    refine ⟨⟨hxv, hx⟩, fun i hi ↦ ?_⟩
    simp only [supMate, hxv, ite_false] at hi
    by_cases h1 : (x, i) = m₁
    · rw [ite_eq_left h1] at hi; exact h.m₁_ne_m₂ (h1 ▸ hi.symm)
    · by_cases h2 : (x, i) = m₂
      · rw [ite_eq_right h1, ite_eq_left h2] at hi; exact h.m₁_ne_m₂ (h2 ▸ hi)
      · rw [ite_eq_right h1, ite_eq_right h2] at hi; exact hall i hi

end Frame

end GraphPuzzles.EvenCycles
