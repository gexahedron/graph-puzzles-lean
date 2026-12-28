module

public import GraphPuzzles.PfaffianPermutation.SChildrenSplit

@[expose] public section

/-!
# Step (R3)

`DoubleStatement` says nothing about the size of the group numbers, but `leastGroup s` is at most
`s.k`; if all group numbers are larger than `s.k`, the list `children s ys` is empty. The statement
proved here, `DoubleStatement'`, has the additional hypothesis `GroupsBelow s` and the additional
conclusion `GroupsBelow t`. `insertStatement` and `singleStatement` are in `SChildrenRow.lean` and
`SChildrenPlace.lean`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open BergeFulkersonPermutation Search

/-- **Step (R2)** with the invariant `GroupsBelow`. -/
def SingleStatement' : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Rep π p γ s → GroupsBelow s → ∀ ys, Full π p γ s ys → singles s ys ≠ [] →
    ∃ t ∈ children s ys, Extends π p s t ∧ GroupsBelow t

/-- **Step (R3)** with the invariant `GroupsBelow`: if no gap has width `1`, the state is not
complete and all group numbers are smaller than the number of placed labels, some child of the
state represents the arrangement and has the same property. -/
def DoubleStatement' : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (m : ℕ),
    n % 2 = 1 → 3 ≤ n → m ≤ s.k →
    (∀ S, IsSupport π S → (∀ i < m, p i ∈ S) → S = Finset.univ) → Rep π p γ s → GroupsBelow s →
    ∀ ys, Full π p γ s ys → singles s ys = [] → complete s = false →
    ∃ t ∈ children s ys, Extends π p s t ∧ GroupsBelow t

theorem singleStatement' : SingleStatement' := by
  intro n π p γ s hR hG ys hF hs
  obtain ⟨t, ht, hE, h⟩ := single_step hR hF hs
  exact ⟨t, ht, hE, h hG⟩

theorem singles_nil {s : State} {ys : List Pt} (h : singles s ys = []) :
    (∀ u ∈ s.a, u.w ≠ 1) ∧ ∀ u ∈ s.b, u.w ≠ 1 := by
  simp only [singles, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    beq_iff_eq] at h
  exact h

theorem exists_wide {s : State} (h : complete s = false) : ∃ u ∈ s.a ++ s.b, u.w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : complete s = true := by
    simp only [complete, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨fun u hu ↦ hcon u (List.mem_append_left _ hu),
      fun u hu ↦ hcon u (List.mem_append_right _ hu)⟩
  rw [this] at h
  exact absurd h (by decide)

theorem regroup_group {a g x : ℕ} {v : Gap} : ∀ {l r : List Gap}, r ∈ regroup a g x l → v ∈ r →
    v.g = x ∨ v ∈ l
  | [], r, hr, hv => by
    simp only [regroup, List.mem_singleton] at hr
    simp [hr] at hv
  | y :: l, r, hr, hv => by
    have key : ∀ y' r', r' ∈ regroup a g x l → y' :: r' = r → v = y' ∨ v.g = x ∨ v ∈ l := by
      rintro y' r' hr' rfl
      exact (List.mem_cons.1 hv).imp_right (regroup_group hr')
    unfold regroup at hr
    simp only at hr
    split_ifs at hr
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
        rcases key _ _ hr' e with rfl | h
        · exact Or.inr (by simp)
        · exact h.imp_right (List.mem_cons_of_mem _)
      · obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
        rcases key _ _ hr' e with rfl | h
        · exact Or.inl rfl
        · exact h.imp_right (List.mem_cons_of_mem _)
    · obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
      rcases key _ _ hr' e with rfl | h
      · exact Or.inr (by simp)
      · exact h.imp_right (List.mem_cons_of_mem _)

/-- **Step (R3)** from the bridge. -/
theorem doubleStatement' (hB : BridgeStatement) : DoubleStatement' := by
  classical
  intro n π p γ s m hn h3 hm honly hR hG ys hF hs hc
  obtain ⟨hs1, hs2⟩ := singles_nil hs
  have slotA := fun {u : Gap} (hu : u ∈ s.a) ↦ exists_slot (posA_inj π p) (posA_lt π p)
    (fun _ h ↦ posA_surj π p h) hR.coreA hu
  have slotB := fun {u : Gap} (hu : u ∈ s.b) ↦ exists_slot (posB_inj π p) (posB_lt π p)
    (fun _ h ↦ posB_surj π p h) hR.coreB hu
  -- the group
  obtain ⟨g, hg⟩ : ∃ g, leastGroup s = g := ⟨_, rfl⟩
  have hne : ∃ z, Unplaced p s.k z ∧ γ z = g := by
    obtain ⟨w, hw, hw0⟩ := exists_wide hc
    have hwg : w.g ≤ s.k := by
      rcases List.mem_append.1 hw with h | h
      · exact (hG.1 w h).le
      · exact (hG.2 w h).le
    obtain ⟨v, hv, hv0, hvg⟩ := leastGroup_mem hw hw0 hwg
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨z, hz, hzv⟩ := slotA h hv0
      exact ⟨z, hz, by rw [hR.groupA z hz v hzv, hvg, hg]⟩
    · obtain ⟨z, hz, hzv⟩ := slotB h hv0
      exact ⟨z, hz, by rw [hR.groupB z hz v hzv, hvg, hg]⟩
  -- the bridge
  let U : Finset (Fin n) := Finset.univ.filter fun z ↦ Unplaced p s.k z ∧ γ z = g
  have hU : ∀ z, z ∈ U ↔ Unplaced p s.k z ∧ γ z = g := fun z ↦ by simp [U]
  obtain ⟨x, hxU, c, hc1, hc2, hc3, hc4, hc5⟩ := hB n π hn h3 ((Finset.range m).image p) U
    (fun S hS hX ↦ honly S hS fun i hi ↦ hX (Finset.mem_image_of_mem p (Finset.mem_range.2 hi)))
    (by
      rw [Finset.disjoint_left]
      intro z hz hzU
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact ((hU _).1 hzU).1 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hm) rfl)
    (by
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, (hU z).2 hz⟩)
  obtain ⟨hx, hxg⟩ := (hU x).1 hxU
  obtain ⟨y, hy, hD⟩ := hF.2 x hx
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := descRow_gap hD.rowA hx
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := descRow_gap hD.rowB hx
  have hyg : y.g = g := by rw [desc_group hD hx, hxg]
  -- the colouring is constant on the gaps of the group
  have hcA : ∀ y z, Unplaced p s.k y → γ y = g → Unplaced p s.k z → γ z = g →
      posA π p z = posA π p y + 1 → c (false, y) = c (false, z) := fun y z hy hy' hz hz' e ↦
    hc4 y ((hU y).2 ⟨hy, hy'⟩) z ((hU z).2 ⟨hz, hz'⟩) (link_of_off _ e)
  have hcB : ∀ y z, Unplaced p s.k y → γ y = g → Unplaced p s.k z → γ z = g →
      posB π p z = posB π p y + 1 → c (true, π y) = c (true, π z) := fun y z hy hy' hz hz' e ↦
    hc5 y ((hU y).2 ⟨hy, hy'⟩) z ((hU z).2 ⟨hz, hz'⟩) (link_of_off _ e)
  have hAB : ∀ z, Unplaced p s.k z → γ z = g → z ≠ x → c (false, z) = c (true, π z) :=
    fun z hz hz' hne ↦ hc3 z ((hU z).2 ⟨hz, hz'⟩) hne
  have sameA : ∀ z, Unplaced p s.k z → InGap (posA π p) p s.a u z →
      γ z = g ∧ c (false, z) = true := by
    intro z hz hzu
    have hug : u.g = g := by rw [← hR.groupA x hx u hu, hxg]
    refine ⟨by rw [hR.groupA z hz u hzu, hug], ?_⟩
    rw [← hc1]
    exact gap_const (posA_inj π p) (posA_lt π p) (fun _ h ↦ posA_surj π p h) hR.coreA
      (fun z ↦ c (false, z)) (fun y z hy hyu hz hzu e ↦ hcA y z hy
        (by rw [hR.groupA y hy u hyu, hug]) hz (by rw [hR.groupA z hz u hzu, hug]) e) hz hzu hx hu
  have sameB : ∀ z, Unplaced p s.k z → InGap (posB π p) p s.b v z →
      γ z = g ∧ c (true, π z) = false := by
    intro z hz hzv
    have hvg : v.g = g := by rw [← hR.groupB x hx v hv, hxg]
    refine ⟨by rw [hR.groupB z hz v hzv, hvg], ?_⟩
    rw [← hc2]
    exact gap_const (posB_inj π p) (posB_lt π p) (fun _ h ↦ posB_surj π p h) hR.coreB
      (fun z ↦ c (true, π z)) (fun y z hy hyv hz hzv e ↦ hcB y z hy
        (by rw [hR.groupB y hy v hyv, hvg]) hz (by rw [hR.groupB z hz v hzv, hvg]) e) hz hzv hx hv
  -- the two rows with the new group numbers
  obtain ⟨d, hd1, hd2, hd3⟩ := split_row (posA_inj π p) (posA_lt π p)
    (fun _ h ↦ posA_surj π p h) hR.coreA hR.groupA g u.lab (fun z ↦ c (false, z)) hcA
  obtain ⟨d', he1, he2, he3⟩ := split_row (posB_inj π p) (posB_lt π p)
    (fun _ h ↦ posB_surj π p h) hR.coreB hR.groupB g v.lab (fun z ↦ c (true, π z)) hcB
  have oA : otherGap u.lab s.k (recol d s.k s.a) = true := by
    obtain ⟨z, hzx, hz, hzv⟩ := exists_other (posB_inj π p) (posB_lt π p)
      (fun _ h ↦ posB_surj π p h) hR.coreB hx hv (hs2 v hv.1)
    obtain ⟨hzg, hzc⟩ := sameB z hz hzv
    have hzc' : c (false, z) = false := by rw [hAB z hz hzg hzx, hzc]
    obtain ⟨w, hw⟩ := exists_gap (posA_inj π p) (posA_zero π p) hR.coreA hz
    have := hd3 w z hz hzg hw fun e ↦ by
      rw [core_eq hR.coreA hw.1 hu.1 e] at hw
      rw [(sameA z hz hw).2] at hzc'
      exact absurd hzc' (by decide)
    simpa only [hzc', Bool.false_eq_true, ↓reduceIte] using this
  have oB : otherGap v.lab g (recol d' s.k s.b) = true := by
    obtain ⟨z, hzx, hz, hzu⟩ := exists_other (posA_inj π p) (posA_lt π p)
      (fun _ h ↦ posA_surj π p h) hR.coreA hx hu (hs1 u hu.1)
    obtain ⟨hzg, hzc⟩ := sameA z hz hzu
    have hzc' : c (true, π z) = true := by rw [← hAB z hz hzg hzx, hzc]
    obtain ⟨w, hw⟩ := exists_gap (posB_inj π p) (posB_zero π p) hR.coreB hz
    have := he3 w z hz hzg hw fun e ↦ by
      rw [core_eq hR.coreB hw.1 hv.1 e] at hw
      rw [(sameB z hz hw).2] at hzc'
      exact absurd hzc' (by decide)
    simpa only [hzc', ↓reduceIte] using this
  -- the new state
  have hk : State.k ⟨recol d s.k s.a, recol d' s.k s.b⟩ = s.k :=
    core_length (recol_core hR.coreA)
  obtain ⟨t, ht, hE⟩ := place (π := π) (p := p) (s := ⟨recol d s.k s.a, recol d' s.k s.b⟩)
    (by rw [hk]; exact hR.inj) (by rw [hk]; exact recol_core hR.coreA)
    (by rw [hk]; exact recol_core hR.coreB) (by rw [hk]; exact hx) (recol_gap hu) (recol_gap hv)
    (y := y) (by rw [recolOne_lab]; exact hu1) (by rw [recolOne_w]; exact hu2)
    (by rw [recolOne_lab]; exact hu3) (by rw [recolOne_lab]; exact hv1)
    (by rw [recolOne_w]; exact hv2) (by rw [recolOne_lab]; exact hv3) (g := g) (g' := s.k)
    (fun z ↦ if γ z = g ∧ c (true, π z) = false then s.k else γ z)
    (by
      rw [hk]
      intro z hz hzx w hw
      obtain ⟨w0, hw0, rfl⟩ := gap_recol hw
      rw [recolOne_lab, recolOne_lab]
      by_cases e : w0.lab = u.lab
      · rw [core_eq hR.coreA hw0.1 hu.1 e] at hw0
        obtain ⟨h1, h2⟩ := sameA z hz hw0
        rw [hAB z hz h1 hzx] at h2
        simp only [e, h1, h2, Bool.true_eq_false, and_false, ↓reduceIte]
      · simp only [e, ↓reduceIte]
        rw [hd2 w0 z hz hw0 e]
        by_cases h1 : γ z = g
        · rw [hAB z hz h1 hzx]
        · simp only [h1, false_and, ↓reduceIte])
    (by
      rw [hk]
      intro z hz hzx w hw
      obtain ⟨w0, hw0, rfl⟩ := gap_recol hw
      rw [recolOne_lab, recolOne_lab]
      by_cases e : w0.lab = v.lab
      · rw [core_eq hR.coreB hw0.1 hv.1 e] at hw0
        obtain ⟨h1, h2⟩ := sameB z hz hw0
        simp only [e, h1, h2, and_self, ↓reduceIte]
      · simp only [e, ↓reduceIte]
        exact (he2 w0 z hz hw0 e).symm)
  have hE' : Extends π p s t := by
    unfold Extends at hE ⊢
    rw [hk] at hE
    exact hE
  have hgk : g ≤ s.k := by
    rw [← hxg, hR.groupA x hx u hu]
    exact (hG.1 u hu.1).le
  refine ⟨t, ?_, hE', ?_⟩
  · simp only [children, hs, hg, List.mem_flatMap, List.mem_filter, bridgeAll]
    refine ⟨y, ⟨hy, by rw [beq_iff_eq]; exact hyg⟩, recol d s.k s.a, ⟨?_, ?_⟩,
      recol d' s.k s.b, ⟨?_, ?_⟩, ?_⟩
    · rw [hu1, hyg]; exact hd1
    · rw [hu1]; exact oA
    · rw [hv1, hyg]; exact he1
    · rw [hv1, hyg]; exact oB
    · rw [hyg]; exact ht
  · refine placeAll_groups ht hE.1 ?_ ?_ (by rw [hk]; exact hgk) (by rw [hk])
    · rw [hk]
      intro w hw
      rcases regroup_group hd1 hw with h | h
      · exact h.le
      · exact (hG.1 w h).le
    · rw [hk]
      intro w hw
      rcases regroup_group he1 hw with h | h
      · exact h.le
      · exact (hG.2 w h).le

end SChildren
end PfaffianPermutation
end GraphPuzzles
