module

public import GraphPuzzles.SignedPermutationSnarks.FourObs

@[expose] public section

/-!
# Matchings of the extended graph, forced vertices, and the exchange of the rows
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {t : ι → Bool}

/-! ### Edges of the extended graph and of the matching graph -/

lemma MAdj_of_PAdj {a b : MV ι} (h : PAdj T t a b) (ha : a ≠ .u T.len ∧ a ≠ .v T.len)
    (hb : b ≠ .u T.len ∧ b ≠ .v T.len) : T.MAdj t a b := by
  have key : ∀ a b, PArc T t a b → a ≠ .u T.len ∧ a ≠ .v T.len → b ≠ .u T.len ∧ b ≠ .v T.len →
      T.MArc t a b := by
    intro a b h ha hb
    cases h with
    | rowA j hj =>
      refine Strip.MArc.rowA j (lt_of_le_of_ne hj fun h ↦ hb.1 ?_)
      rw [h]
    | closeA => exact absurd rfl ha.1
    | rowB j hj =>
      refine Strip.MArc.rowB j (lt_of_le_of_ne hj fun h ↦ hb.2 ?_)
      rw [h]
    | closeB => exact absurd rfl ha.2
    | spoke i h1 h2 => exact Strip.MArc.spoke i h1 h2
    | spokeA i h1 h2 => exact Strip.MArc.spokeA i h1 h2
    | spokeB i h1 h2 => exact Strip.MArc.spokeB i h1 h2
  rcases h with h | h
  · exact Or.inl (key a b h ha hb)
  · exact Or.inr (key b a h hb ha)

lemma PAdj_z {a b : MV ι} (h : PAdj T t a b) (ha : a = .u T.len) :
    b = .u 0 ∨ b = .u (T.len - 1) := by
  rcases h with h | h
  · cases h with
    | rowA j hj => simp only [MV.u.injEq] at ha; omega
    | closeA => exact Or.inl rfl
    | rowB j hj => cases ha
    | closeB => cases ha
    | spoke i h1 h2 => have := rkA_lt h1; simp only [MV.u.injEq] at ha; omega
    | spokeA i h1 h2 => have := rkA_lt h1; simp only [MV.u.injEq] at ha; omega
    | spokeB i h1 h2 => cases ha
  · cases h with
    | rowA j hj => right; simp only [MV.u.injEq] at ha ⊢; omega
    | closeA => right; simp only [MV.u.injEq] at ha ⊢; omega
    | rowB j hj => cases ha
    | closeB => cases ha
    | spoke i h1 h2 => cases ha
    | spokeA i h1 h2 => cases ha
    | spokeB i h1 h2 => cases ha

lemma mem_mverts {a : MV ι} :
    a ∈ T.mverts t ↔ a ∈ Vp T t ∧ a ≠ .u T.len ∧ a ≠ .v T.len := by
  cases a <;> simp [Strip.mverts] <;> omega

/-! ### The forced vertices -/

/-- The set of ends as a finite set. -/
def ends (T : Strip ι) (c c' e e' : Bool) : Finset (MV ι) :=
  (if c then {.u 0} else ∅) ∪ (if c' then {.u (T.len - 1)} else ∅) ∪
    ((if e then {.v 0} else ∅) ∪ (if e' then {.v (T.len - 1)} else ∅))

lemma mem_ends {c c' e e' : Bool} {a : MV ι} :
    a ∈ ends T c c' e e' ↔ a ∈ T.endSet c c' e e' := by
  unfold ends Strip.endSet
  cases c <;> cases c' <;> cases e <;> cases e' <;> simp <;> tauto

lemma card_ends (hm : 2 ≤ T.len) (c c' e e' : Bool) :
    (ends T c c' e e').card = bcount c c' e e' := by
  have h : ¬ 0 = T.len - 1 := by omega
  have h1 : ∀ (b b' : Bool) (x y : MV ι), x ≠ y →
      ((if b then {x} else ∅) ∪ (if b' then {y} else ∅) : Finset (MV ι)).card =
        b.toNat + b'.toNat := by
    intro b b' x y hxy
    cases b <;> cases b' <;> simp [hxy]
  unfold ends bcount
  rw [Finset.card_union_of_disjoint, h1 _ _ _ _ (by simpa using h), h1 _ _ _ _ (by simpa using h)]
  · omega
  · rw [Finset.disjoint_left]
    intro a h2 h3
    cases c <;> cases c' <;> cases e <;> cases e' <;> simp at h2 h3 <;>
      cases a <;> simp at h2 h3

lemma ends_sub (c c' e e' : Bool) : ends T c c' e e' ⊆ Vp T t := by
  intro a ha
  rw [mem_ends] at ha
  rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

lemma not_mem_ends (hm : 2 ≤ T.len) (c c' e e' : Bool) :
    MV.u T.len ∉ ends T c c' e e' ∧ MV.v T.len ∉ ends T c c' e e' := by
  simp only [mem_ends, Strip.endSet, Set.mem_ofPred_eq, MV.u.injEq, MV.v.injEq, reduceCtorEq,
    false_and, or_false, false_or, not_or, not_and]
  exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩, ⟨fun h ↦ by omega, fun h ↦ by omega⟩⟩

lemma card_Vp : (Vp T t).card = 2 * T.len + 2 + (T.labels.filter fun i ↦ t i = true).card := by
  rw [card_eq T t (Finset.Subset.refl _)]
  have h1 : ∑ j ∈ Finset.range T.len, (decide (MV.u j ∈ Vp T t)).toNat = T.len := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 1)]
    · simp
    · intro j hj
      have := Finset.mem_range.mp hj
      simp [this.le]
  have h2 : ∑ j ∈ Finset.range T.len, (decide (MV.v j ∈ Vp T t)).toNat = T.len := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 1)]
    · simp
    · intro j hj
      have := Finset.mem_range.mp hj
      simp [this.le]
  have h3 : ∑ i ∈ T.labels, (t i && decide (MV.w i ∈ Vp T t)).toNat =
      (T.labels.filter fun i ↦ t i = true).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (memA_iff T i).mp hi
    cases hti : t i <;> simp [this, hti]
  rw [h1, h2, h3]
  simp
  omega

/-! ### No matching of the extended graph -/

/-- The forced set for the parts (a) and (b): the two added vertices and the ends in `Q`. -/
def F2 (T : Strip ι) (c c' e e' : Bool) : Finset (MV ι) :=
  insert (.u T.len) (insert (.v T.len) (ends T c c' e e'))

lemma card_F2 (hm : 2 ≤ T.len) (c c' e e' : Bool) :
    (F2 T c c' e e').card = bcount c c' e e' + 2 := by
  obtain ⟨h1, h2⟩ := not_mem_ends hm c c' e e'
  unfold F2
  rw [Finset.card_insert_of_notMem (by simp [h1]), Finset.card_insert_of_notMem h2, card_ends hm]

lemma F2_sub (c c' e e' : Bool) : F2 T c c' e e' ⊆ Vp T t := by
  unfold F2
  exact Finset.insert_subset (by simp) (Finset.insert_subset (by simp) (ends_sub c c' e e'))

lemma no_inv2 {c c' e e' : Bool} (h : ¬ T.HasPM t (T.endSet c c' e e')) :
    ¬ ∃ f : MV ι → MV ι, ∀ a ∈ Vp T t \ F2 T c c' e e',
      f a ∈ Vp T t \ F2 T c c' e e' ∧ PAdj T t a (f a) ∧ f (f a) = a := by
  have hX : ∀ a, a ∈ Vp T t \ F2 T c c' e e' ↔ a ∈ T.mverts t \ T.endSet c c' e e' := by
    intro a
    rw [Set.mem_sdiff, mem_mverts, ← mem_ends]
    simp only [F2, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto
  rintro ⟨f, hf⟩
  refine h ⟨f, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hf a ((hX a).mpr ha)
  have h4 := (hX _).mp h1
  exact ⟨h4, MAdj_of_PAdj h2 (mem_mverts.mp ha.1).2 (mem_mverts.mp h4.1).2, h3⟩

/-- The forced set for the part (c). -/
def F3 (T : Strip ι) : Finset (MV ι) := insert (.v T.len) (ends T false false true true)

lemma card_F3 (hm : 2 ≤ T.len) : (F3 T).card = 3 := by
  unfold F3
  rw [Finset.card_insert_of_notMem (not_mem_ends hm _ _ _ _).2, card_ends hm]
  rfl

lemma F3_sub : F3 T ⊆ Vp T t :=
  Finset.insert_subset (by simp) (ends_sub _ _ _ _)

/-- A perfect matching of `H' - Q₀` contains one of the two edges at `z`; removing it leaves a
perfect matching of `H - Q` or of `H - Q'`. -/
lemma no_inv3 (h : ¬ T.HasPM t (T.endSet true false true true))
    (h' : ¬ T.HasPM t (T.endSet false true true true)) :
    ¬ ∃ f : MV ι → MV ι, ∀ a ∈ Vp T t \ F3 T,
      f a ∈ Vp T t \ F3 T ∧ PAdj T t a (f a) ∧ f (f a) = a := by
  have hX : ∀ a, a ∈ Vp T t \ F3 T ↔ a ∈ Vp T t ∧ a ≠ .v T.len ∧ a ≠ .v 0 ∧
      a ≠ .v (T.len - 1) := by
    intro a
    simp [F3, ends]
  rintro ⟨f, hf⟩
  have hz : MV.u T.len ∈ Vp T t \ F3 T := (hX _).mpr (by simp)
  obtain ⟨-, z2, z3⟩ := hf _ hz
  have key : ∀ Q : Set (MV ι), (∀ a, a ∈ Q ↔ a = f (.u T.len) ∨ a = .v 0 ∨ a = .v (T.len - 1)) →
      T.HasPM t Q := by
    intro Q hQ
    refine ⟨f, fun a ha ↦ ?_⟩
    have h1 := mem_mverts.mp ha.1
    have h2 := ha.2
    rw [hQ] at h2
    simp only [not_or] at h2
    obtain ⟨g1, g2, g3⟩ := hf a ((hX a).mpr ⟨h1.1, h1.2.2, h2.2⟩)
    obtain ⟨k1, k2, k3⟩ := (hX _).mp g1
    have k4 : f a ≠ .u T.len := fun h3 ↦ h2.1 (by rw [← h3, g3])
    have k5 : f a ≠ f (.u T.len) := fun h3 ↦ h1.2.1 (by rw [← g3, h3, z3])
    have k6 := mem_mverts.mpr ⟨k1, k4, k2⟩
    refine ⟨⟨k6, ?_⟩, MAdj_of_PAdj g2 h1.2 ⟨k4, k2⟩, g3⟩
    rw [hQ]
    simp only [not_or]
    exact ⟨k5, k3⟩
  rcases PAdj_z z2 rfl with h1 | h1
  · exact h (key _ fun a ↦ by rw [h1]; simp [Strip.endSet])
  · exact h' (key _ fun a ↦ by rw [h1]; simp [Strip.endSet])

/-! ### The exchange of the rows -/

/-- The exchange of the rows on the vertices. -/
def fl : MV ι → MV ι
  | .u j => .v j
  | .v j => .u j
  | .w i => .w i

omit [DecidableEq ι] in
@[simp] lemma fl_fl (a : MV ι) : fl (fl a) = a := by cases a <;> rfl

lemma swap_len : T.swap.len = T.len := lenB T

lemma swap_labels : T.swap.labels = T.labels := by
  ext i
  rw [memA_iff, memA_iff]
  exact memB_iff T i

lemma swap_MAdj {a b : MV ι} (h : T.swap.MAdj t a b) : T.MAdj t (fl a) (fl b) := by
  have key : ∀ a b, T.swap.MArc t a b → T.MAdj t (fl a) (fl b) := by
    intro a b h
    cases h with
    | rowA j hj => rw [swap_len] at hj; exact Or.inl (Strip.MArc.rowB j hj)
    | rowB j hj => rw [swap_len] at hj; exact Or.inl (Strip.MArc.rowA j hj)
    | spoke i h1 h2 => exact Or.inr (Strip.MArc.spoke i ((memB_iff T i).mp h1) h2)
    | spokeA i h1 h2 => exact Or.inr (Strip.MArc.spokeB i ((memB_iff T i).mp h1) h2)
    | spokeB i h1 h2 => exact Or.inr (Strip.MArc.spokeA i ((memB_iff T i).mp h1) h2)
  rcases h with h | h
  · exact key a b h
  · exact Or.symm (key b a h)

lemma swap_mem {c c' e e' : Bool} (a : MV ι) :
    fl a ∈ T.swap.mverts t \ T.swap.endSet e e' c c' ↔ a ∈ T.mverts t \ T.endSet c c' e e' := by
  have h1 : ∀ i, i ∈ T.swap.α ↔ i ∈ T.α := memB_iff T
  rw [Set.mem_sdiff, Set.mem_sdiff]
  cases a <;> simp [fl, Strip.mverts, Strip.endSet, swap_len, h1]

lemma swap_HasPM {c c' e e' : Bool} (h : T.swap.HasPM t (T.swap.endSet e e' c c')) :
    T.HasPM t (T.endSet c c' e e') := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun a ↦ fl (f (fl a)), fun a ha ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hf (fl a) ((swap_mem a).mpr ha)
  refine ⟨(swap_mem _).mp (by rwa [fl_fl]), ?_, by simp [h3]⟩
  have := swap_MAdj h2
  rwa [fl_fl] at this

lemma swap_IsBlock {J : Finset ι} (h : T.swap.IsBlock J) : T.IsBlock J := by
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := h
  rw [swap_len] at h2 h3
  exact ⟨q, p, h1, h3, h2, h5, h4⟩

lemma swap_IsObstruction {c c' e e' : Bool} {𝒥 : Finset (Finset ι)} {sα sβ : ι → Bool}
    (h : T.swap.IsObstruction t e e' c c' 𝒥 sα sβ) : T.IsObstruction t c c' e e' 𝒥 sβ sα where
  blocks := fun J hJ ↦ ⟨swap_IsBlock (h.blocks J hJ).1, (h.blocks J hJ).2⟩
  disjoint := h.disjoint
  O1 := fun J hJ ↦ ⟨(h.O1 J hJ).1, fun i hi ↦ ((h.O1 J hJ).2 i hi).symm⟩
  O2A := h.O2B
  O2B := h.O2A
  O3A := h.O3B
  O3B := h.O3A
  O4 := fun i hi hno ↦ by
    rw [← h.O4 i ((memB_iff T i).mpr hi) hno]
    cases sα i <;> cases sβ i <;> rfl

end Four
end SignedPermutationSnarks
end GraphPuzzles
