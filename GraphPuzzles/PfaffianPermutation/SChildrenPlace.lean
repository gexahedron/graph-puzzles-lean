module

public import GraphPuzzles.PfaffianPermutation.SChildrenRow

@[expose] public section

/-!
# Placing a candidate on both rows, and step (R2)

`place`: the two divisions of `insertStatement` give a member of `placeAll` that represents the
arrangement with one more label. `GroupsBelow s`: all group numbers of the state are smaller than
the number of placed labels; the initial states have this property and both steps keep it.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open BergeFulkersonPermutation Search

variable {n : ℕ}

/-- All group numbers of the gaps are smaller than the number of placed labels. -/
def GroupsBelow (s : State) : Prop := (∀ u ∈ s.a, u.g < s.k) ∧ ∀ u ∈ s.b, u.g < s.k

/-! ### The two position functions -/

section Pos

variable (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n)

theorem posA_inj : Function.Injective (posA π p) := fun _ _ h ↦ Fifteen.off_inj _ h

theorem posB_inj : Function.Injective (posB π p) :=
  fun _ _ h ↦ π.injective (Fifteen.off_inj _ h)

theorem posA_lt (x : Fin n) : posA π p x < n := Fifteen.off_lt _ _

theorem posB_lt (x : Fin n) : posB π p x < n := Fifteen.off_lt _ _

theorem posA_zero : posA π p (p 0) = 0 := Fifteen.off_self _

theorem posB_zero : posB π p (p 0) = 0 := Fifteen.off_self _

theorem posA_surj {k : ℕ} (hk : k < n) : ∃ x, posA π p x = k := Fifteen.exists_off _ hk

theorem posB_surj {k : ℕ} (hk : k < n) : ∃ x, posB π p x = k := by
  obtain ⟨q, hq⟩ := Fifteen.exists_off (π (p 0)) hk
  exact ⟨π.symm q, by simpa [posB] using hq⟩

theorem posA_update {k : ℕ} (hk : 0 < k) (x : Fin n) :
    posA π (Function.update p k x) = posA π p := by
  funext z
  simp only [posA, Function.update_of_ne (show 0 ≠ k by omega)]

theorem posB_update {k : ℕ} (hk : 0 < k) (x : Fin n) :
    posB π (Function.update p k x) = posB π p := by
  funext z
  simp only [posB, Function.update_of_ne (show 0 ≠ k by omega)]

end Pos

/-! ### Labels in a gap of positive width -/

section Slots

variable {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap}

/-- A gap of positive width contains an unplaced label. -/
theorem exists_slot (hf : Function.Injective f) (hn : ∀ x, f x < n)
    (hs : ∀ j < n, ∃ x, f x = j) (h : RowCore f p k l) {u : Gap} (hu : u ∈ l) (hw : u.w ≠ 0) :
    ∃ z, Unplaced p k z ∧ InGap f p l u z := by
  obtain ⟨m, h1, h2, -, h4⟩ := gap_slots hf hn h hu
  have hm : m ≠ 0 := fun e ↦ hw (by rw [h1, e]; rfl)
  obtain ⟨z, hz⟩ := hs (f (p u.lab) + 1) (by omega)
  exact ⟨z, h4 z (by omega) (by omega)⟩

/-- A gap of width at least `2` contains a second unplaced label. -/
theorem exists_other (hf : Function.Injective f) (hn : ∀ x, f x < n)
    (hs : ∀ j < n, ∃ x, f x = j) (h : RowCore f p k l) {u : Gap} {x : Fin n}
    (hx : Unplaced p k x) (hu : InGap f p l u x) (hw : u.w ≠ 1) :
    ∃ z, z ≠ x ∧ Unplaced p k z ∧ InGap f p l u z := by
  obtain ⟨m, h1, h2, h3, h4⟩ := gap_slots hf hn h hu.1
  have h5 := h3 x hx hu
  have h6 := hu.2.1
  have hm : m ≠ 1 := fun e ↦ hw (by rw [h1, e]; rfl)
  by_cases hc : f x = f (p u.lab) + 1
  · obtain ⟨z, hz⟩ := hs (f (p u.lab) + 2) (by omega)
    exact ⟨z, fun e ↦ by rw [e] at hz; omega, h4 z (by omega) (by omega)⟩
  · obtain ⟨z, hz⟩ := hs (f (p u.lab) + 1) (by omega)
    exact ⟨z, fun e ↦ by rw [e] at hz; omega, h4 z (by omega) (by omega)⟩

/-- A function that has equal values at successive slots of a gap is constant on the gap. -/
theorem gap_const (hf : Function.Injective f) (hn : ∀ x, f x < n)
    (hs : ∀ j < n, ∃ x, f x = j) (h : RowCore f p k l) {u : Gap} (c : Fin n → Bool)
    (hc : ∀ y z, Unplaced p k y → InGap f p l u y → Unplaced p k z → InGap f p l u z →
      f z = f y + 1 → c y = c z) {y z : Fin n} (hy : Unplaced p k y) (hyu : InGap f p l u y)
    (hz : Unplaced p k z) (hzu : InGap f p l u z) : c y = c z := by
  obtain ⟨m, -, h2, h3, h4⟩ := gap_slots hf hn h hyu.1
  have key : ∀ (d : ℕ) (y z : Fin n), Unplaced p k y → InGap f p l u y → Unplaced p k z →
      InGap f p l u z → f z = f y + d → c y = c z := by
    intro d
    induction d with
    | zero => exact fun y z _ _ _ _ e ↦ by rw [hf e]
    | succ d ih =>
      intro y z hy hyu hz hzu e
      have h5 := h3 z hz hzu
      have h6 := hyu.2.1
      obtain ⟨w, hw⟩ := hs (f y + d) (by omega)
      obtain ⟨hw1, hw2⟩ := h4 w (by omega) (by omega)
      exact (ih y w hy hyu hw1 hw2 hw).trans (hc w z hw1 hw2 hz hzu (by omega))
  rcases le_total (f y) (f z) with e | e
  · exact key (f z - f y) y z hy hyu hz hzu (by omega)
  · exact (key (f y - f z) z y hz hzu hy hyu (by omega)).symm

end Slots

/-! ### Candidates -/

theorem descRow_gap {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {r : List Gap} {x : Fin n}
    {q c l w d : ℕ} (h : DescRow f p k r x q c l w d) (hx : Unplaced p k x) :
    ∃ u, InGap f p r u x ∧ l = u.lab ∧ w = u.w ∧ d = (f x - f (p u.lab)) % 2 := by
  rcases h.2 with ⟨⟨i, hi, e⟩, -⟩ | h
  · exact absurd e (hx i hi)
  · exact h.2.2

theorem desc_group {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State} {y : Pt}
    {x : Fin n} (h : Desc π p γ s y x) (hx : Unplaced p s.k x) : y.g = γ x := by
  rcases h.lab with ⟨h1, h2⟩ | h
  · exact absurd h2 (hx _ h1)
  · exact h.2.2

/-- The candidate `y` for the label `x` of the gaps `u` and `v` is placed. -/
theorem place {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {s : State}
    (hinj : ∀ i < s.k, ∀ j < s.k, p i = p j → i = j) (hA : RowCore (posA π p) p s.k s.a)
    (hB : RowCore (posB π p) p s.k s.b) {x : Fin n} (hx : Unplaced p s.k x) {u v : Gap}
    (hu : InGap (posA π p) p s.a u x) (hv : InGap (posB π p) p s.b v x) {y : Pt}
    (hla : y.la = u.lab) (hwa : y.wa = u.w) (hpa : y.pa = (posA π p x - posA π p (p u.lab)) % 2)
    (hlb : y.lb = v.lab) (hwb : y.wb = v.w) (hpb : y.pb = (posB π p x - posB π p (p v.lab)) % 2)
    {g g' : ℕ} (γ' : Fin n → ℕ)
    (hγA : ∀ z, Unplaced p s.k z → z ≠ x → ∀ w, InGap (posA π p) p s.a w z →
      γ' z = if w.lab = u.lab then g else w.g)
    (hγB : ∀ z, Unplaced p s.k z → z ≠ x → ∀ w, InGap (posB π p) p s.b w z →
      γ' z = if w.lab = v.lab then g' else w.g) :
    ∃ t ∈ placeAll s y g g', Extends π p s t := by
  obtain ⟨t, ht, hA1, hA2⟩ := insertStatement n (posA π p) p s.k s.a (posA_inj π p) (posA_lt π p)
    (posA_zero π p) hinj hA x u γ' g hx hu hγA
  obtain ⟨t', ht', hB1, hB2⟩ := insertStatement n (posB π p) p s.k s.b (posB_inj π p)
    (posB_lt π p) (posB_zero π p) hinj hB x v γ' g' hx hv hγB
  have hk := core_pos hA
  have hlen : (insertGap u.lab s.k g t s.a).length = s.k + 1 := core_length hA1
  refine ⟨⟨insertGap u.lab s.k g t s.a, insertGap v.lab s.k g' t' s.b⟩, ?_, hlen,
    Function.update p s.k x, γ', fun i hi ↦ Function.update_of_ne (by omega) _ _, ?_⟩
  · simp only [placeAll, List.mem_flatMap, List.mem_map]
    exact ⟨t, by rw [hwa, hpa]; exact ht, t', by rw [hwb, hpb]; exact ht', by rw [hla, hlb]⟩
  · have hk' : State.k ⟨insertGap u.lab s.k g t s.a, insertGap v.lab s.k g' t' s.b⟩ = s.k + 1 :=
      hlen
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hk']
      intro i hi j hj e
      have h1 : ∀ i < s.k, Function.update p s.k x i = p i :=
        fun i hi ↦ Function.update_of_ne (by omega) _ _
      have h2 : Function.update p s.k x s.k = x := Function.update_self _ _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [h1 i hi, h1 j hj] at e
        exact hinj i hi j hj e
      · rw [h1 i hi, h2] at e
        exact absurd e (hx i hi)
      · rw [h1 j hj, h2] at e
        exact absurd e.symm (hx j hj)
      · rfl
    · rw [hk', posA_update π p hk]; exact hA1
    · rw [hk', posB_update π p hk]; exact hB1
    · rw [hk', posA_update π p hk]; exact hA2
    · rw [hk', posB_update π p hk]; exact hB2

/-! ### Group numbers -/

theorem insert_group {l x g : ℕ} {t : ℕ × ℕ} {v : Gap} : ∀ {r : List Gap},
    v ∈ insertGap l x g t r → v.g = g ∨ v ∈ r
  | [], h => by simp [insertGap] at h
  | y :: r, h => by
    unfold insertGap at h
    split_ifs at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl rfl
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (by simp)
      · exact (insert_group h).imp_right (List.mem_cons_of_mem _)

theorem placeAll_groups {s t : State} {y : Pt} {g g' : ℕ} (ht : t ∈ placeAll s y g g')
    (hk : t.k = s.k + 1) (hA : ∀ u ∈ s.a, u.g ≤ s.k) (hB : ∀ u ∈ s.b, u.g ≤ s.k) (hg : g ≤ s.k)
    (hg' : g' ≤ s.k) : GroupsBelow t := by
  simp only [placeAll, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨t1, -, t2, -, rfl⟩ := ht
  unfold GroupsBelow
  rw [hk]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases insert_group hu with h | h
    · omega
    · have := hA u h
      omega
  · rcases insert_group hu with h | h
    · omega
    · have := hB u h
      omega

/-! ### Step (R2) -/

theorem least_mem : ∀ (l : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ), least x l ∈ x :: l
  | [], x => by simp [least]
  | y :: l, x => by
    have h : least x (y :: l) = least (if lexLt y x then y else x) l := rfl
    rw [h]
    rcases List.mem_cons.1 (least_mem l (if lexLt y x then y else x)) with h | h
    · rw [h]
      split_ifs <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- **Step (R2)**, with the addition that the group numbers stay below the number of labels. -/
theorem single_step {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (hR : Rep π p γ s) {ys : List Pt} (hF : Full π p γ s ys) (hs : singles s ys ≠ []) :
    ∃ t ∈ children s ys, Extends π p s t ∧ (GroupsBelow s → GroupsBelow t) := by
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hs
  have hm : least a l ∈ singles s ys := by rw [hal]; exact least_mem l a
  have key : ∃ x, Unplaced p s.k x ∧ ∀ y, Desc π p γ s y x →
      (if (least a l).2.1 == 0 then y.la else y.lb) = (least a l).2.2 := by
    simp only [singles, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hm
    rcases hm with ⟨w, ⟨hw, hw1⟩, e⟩ | ⟨w, ⟨hw, hw1⟩, e⟩
    · obtain ⟨x, hx, hxw⟩ := exists_slot (posA_inj π p) (posA_lt π p)
        (fun _ h ↦ posA_surj π p h) hR.coreA hw (by omega)
      refine ⟨x, hx, fun y hy ↦ ?_⟩
      obtain ⟨u, hu, h1, -⟩ := descRow_gap hy.rowA hx
      rw [← e]
      simpa [h1] using congrArg Gap.lab (gap_unique (posA_inj π p) hR.inj hR.coreA hu hxw)
    · obtain ⟨x, hx, hxw⟩ := exists_slot (posB_inj π p) (posB_lt π p)
        (fun _ h ↦ posB_surj π p h) hR.coreB hw (by omega)
      refine ⟨x, hx, fun y hy ↦ ?_⟩
      obtain ⟨u, hu, h1, -⟩ := descRow_gap hy.rowB hx
      rw [← e]
      simpa [h1] using congrArg Gap.lab (gap_unique (posB_inj π p) hR.inj hR.coreB hu hxw)
  obtain ⟨x, hx, hxl⟩ := key
  obtain ⟨y, hy, hD⟩ := hF.2 x hx
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := descRow_gap hD.rowA hx
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := descRow_gap hD.rowB hx
  have hg := desc_group hD hx
  have hgu := hR.groupA x hx u hu
  have hgv := hR.groupB x hx v hv
  obtain ⟨t, ht, hE⟩ := place hR.inj hR.coreA hR.coreB hx hu hv hu1 hu2 hu3 hv1 hv2 hv3
    (g := y.g) (g' := y.g) γ
    (fun z hz _ w hw ↦ by
      split_ifs with e
      · rw [hR.groupA z hz w hw, core_eq hR.coreA hw.1 hu.1 e, hg, hgu]
      · exact hR.groupA z hz w hw)
    (fun z hz _ w hw ↦ by
      split_ifs with e
      · rw [hR.groupB z hz w hw, core_eq hR.coreB hw.1 hv.1 e, hg, hgv]
      · exact hR.groupB z hz w hw)
  refine ⟨t, ?_, hE, fun hG ↦ ?_⟩
  · simp only [children, hal, List.mem_flatMap, List.mem_filter]
    exact ⟨y, ⟨hy, by rw [beq_iff_eq]; exact hxl y hD⟩, ht⟩
  · have h1 : y.g ≤ s.k := by
      rw [hg, hgu]
      exact (hG.1 u hu.1).le
    exact placeAll_groups ht hE.1 (fun w hw ↦ (hG.1 w hw).le) (fun w hw ↦ (hG.2 w hw).le) h1 h1

/-- **Step (R2).** -/
theorem singleStatement : SingleStatement := by
  intro n π p γ s hR ys hF hs
  obtain ⟨t, ht, hE, -⟩ := single_step hR hF hs
  exact ⟨t, ht, hE⟩

end SChildren
end PfaffianPermutation
end GraphPuzzles
