module

public import GraphPuzzles.PrimitiveSnark.JunctionRecog

@[expose] public section

/-!
# Isomorphisms of junctions

* `attachPole_iso'`: for a pole-like `P`, the explicit graph `attachPole P M' σ` is isomorphic to
  the junction `P * M'`.  Every thread is either an edge of `P` with both ends at vertices, or one
  edge of `M'` together with the dangling edges of `P` glued to its free ends.
* `junction_iso_left'`: an isomorphism `P ≅ N` induces an isomorphism `P * M' ≅ N * M'` for the
  transported bijection of free ends.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace JunctionAux

open Finset FinGraph

/-! ## The explicit junction with a pole-like multipole -/

section Attach

variable {P M' : FinGraph} {σ : freeEnds P ≃ freeEnds M'}

theorem mem_attach_Es {a : ℕ} :
    a ∈ (attachPole P M' σ).Es ↔
      (∃ e ∈ P.Es, (∀ i, P.ends e i ∈ P.Vs) ∧ a = tagL e) ∨ (∃ f ∈ M'.Es, a = tagR f) := by
  simp only [attachPole, mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨e, ⟨he, hi⟩, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact Or.inl ⟨e, he, hi, rfl⟩
    · exact Or.inr ⟨f, hf, rfl⟩
  · rintro (⟨e, he, hi, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact Or.inl ⟨e, ⟨he, hi⟩, rfl⟩
    · exact Or.inr ⟨f, hf, rfl⟩

theorem attach_ends_tagL (e : ℕ) (i : Fin 2) :
    (attachPole P M' σ).ends (tagL e) i = tagL (P.ends e i) := by
  simp [attachPole]

theorem attach_ends_vert {f : ℕ} {i : Fin 2} (hv : M'.ends f i ∈ M'.Vs) :
    (attachPole P M' σ).ends (tagR f) i = tagR (M'.ends f i) := by
  simp [attachPole, hv]

theorem attach_ends_free (q : freeEnds M') :
    (attachPole P M' σ).ends (tagR q.1.1) q.1.2 =
      tagL (P.ends (σ.symm q).1.1 (Fin.rev (σ.symm q).1.2)) := by
  obtain ⟨⟨f, i⟩, hq⟩ := q
  have hv : M'.ends f i ∉ M'.Vs := (mem_freeEnds.mp hq).2
  have hq' : ((tagR f / 2, i) : ℕ × Fin 2) ∈ freeEnds M' := by simpa using hq
  have h1 : ¬ tagR f % 2 = 0 := by simp
  have : (⟨(tagR f / 2, i), hq'⟩ : freeEnds M') = ⟨(f, i), hq⟩ := Subtype.ext (by simp)
  simp only [attachPole]
  rw [ite_eq_right h1, tagR_div, ite_eq_right hv]
  rw [tagR_div] at hq'
  rw [dite_eq_left hq']

variable (σ) in
/-- The ends at vertices of the disjoint union corresponding to the half-edges of
`attachPole`. -/
noncomputable def attachT (a : ℕ) (i : Fin 2) : ℕ × Fin 2 :=
  if a % 2 = 0 then (a, i)
  else if h : (a / 2, i) ∈ freeEnds M' then
    (tagL (σ.symm ⟨(a / 2, i), h⟩).1.1, Fin.rev (σ.symm ⟨(a / 2, i), h⟩).1.2)
  else (a, i)

theorem attachT_tagL (e : ℕ) (i : Fin 2) : attachT σ (tagL e) i = (tagL e, i) := by
  simp [attachT]

theorem attachT_vert {f : ℕ} {i : Fin 2} (hv : M'.ends f i ∈ M'.Vs) :
    attachT σ (tagR f) i = (tagR f, i) := by
  have : ((tagR f / 2, i) : ℕ × Fin 2) ∉ freeEnds M' := by
    rw [mem_freeEnds]; simp [hv]
  simp only [attachT]
  rw [ite_eq_right (by simp), dite_eq_right this]

theorem attachT_free (q : freeEnds M') :
    attachT σ (tagR q.1.1) q.1.2 = (tagL (σ.symm q).1.1, Fin.rev (σ.symm q).1.2) := by
  obtain ⟨⟨f, i⟩, hq⟩ := q
  have hq' : ((tagR f / 2, i) : ℕ × Fin 2) ∈ freeEnds M' := by simpa using hq
  have : (⟨(tagR f / 2, i), hq'⟩ : freeEnds M') = ⟨(f, i), hq⟩ := Subtype.ext (by simp)
  simp only [attachT]
  rw [ite_eq_right (by simp), dite_eq_left hq', this]

/-- The three kinds of half-edges of `attachPole`. -/
theorem attach_cases {a : ℕ} (ha : a ∈ (attachPole P M' σ).Es) (i : Fin 2) :
    (∃ e ∈ P.Es, (∀ j, P.ends e j ∈ P.Vs) ∧ a = tagL e) ∨
      (∃ f ∈ M'.Es, a = tagR f ∧ M'.ends f i ∈ M'.Vs) ∨
      (∃ q : freeEnds M', a = tagR q.1.1 ∧ i = q.1.2) := by
  rcases mem_attach_Es.mp ha with h | ⟨f, hf, rfl⟩
  · exact Or.inl h
  · by_cases hv : M'.ends f i ∈ M'.Vs
    · exact Or.inr (Or.inl ⟨f, hf, rfl, hv⟩)
    · exact Or.inr (Or.inr ⟨⟨(f, i), mem_freeEnds.mpr ⟨hf, hv⟩⟩, rfl, rfl⟩)

theorem symm_mem_freeEnds (q : freeEnds M') :
    P.ends (σ.symm q).1.1 (σ.symm q).1.2 ∉ P.Vs ∧ (σ.symm q).1.1 ∈ P.Es :=
  ⟨(mem_freeEnds.mp (σ.symm q).2).2, (mem_freeEnds.mp (σ.symm q).2).1⟩

theorem attach_isClosed (hpl : IsPoleLike P) : (attachPole P M' σ).IsClosed := by
  intro a ha i
  have hV : (attachPole P M' σ).Vs = P.Vs.image tagL ∪ M'.Vs.image tagR := rfl
  rw [hV]
  rcases attach_cases ha i with ⟨e, -, hi, rfl⟩ | ⟨f, -, rfl, hv⟩ | ⟨q, rfl, rfl⟩
  · rw [attach_ends_tagL]; exact mem_union_left _ (mem_image_of_mem _ (hi i))
  · rw [attach_ends_vert hv]; exact mem_union_right _ (mem_image_of_mem _ hv)
  · rw [attach_ends_free]
    exact mem_union_left _ (mem_image_of_mem _ (hpl _ (σ.symm q).2))

/-- **`attachPole P M' σ ≅ P * M'`** for a pole-like `P`. -/
theorem attachPole_iso' (hpl : IsPoleLike P) :
    Nonempty (Iso (attachPole P M' σ) (junction P M' σ)) := by
  refine recognition (attach_isClosed hpl) id (fun v hv ↦ hv) (fun x hx ↦ ⟨x, hx, rfl⟩)
    (fun _ _ _ _ h ↦ h) (attachT σ) ?_ ?_ ?_ ?_ ?_
  · intro a ha i
    rcases attach_cases ha i with ⟨e, he, -, rfl⟩ | ⟨f, hf, rfl, hv⟩ | ⟨q, rfl, rfl⟩
    · rw [attachT_tagL]; exact tagL_mem_unionEdges he
    · rw [attachT_vert hv]; exact tagR_mem_unionEdges hf
    · rw [attachT_free]; exact tagL_mem_unionEdges (symm_mem_freeEnds q).2
  · intro a ha i
    rcases attach_cases ha i with ⟨e, -, hi, rfl⟩ | ⟨f, -, rfl, hv⟩ | ⟨q, rfl, rfl⟩
    · rw [attachT_tagL, attach_ends_tagL]
      simp only [id]
      rw [tagEnd_tagL, ite_eq_left (hi i)]
    · rw [attachT_vert hv, attach_ends_vert hv]
      simp only [id]
      rw [tagEnd_tagR, ite_eq_left hv]
    · rw [attachT_free, attach_ends_free]
      simp only [id]
      rw [tagEnd_tagL, ite_eq_left (hpl _ (σ.symm q).2)]
  · intro a ha
    -- every end of `a` is joined to `a` itself
    have hj : ∀ i, Relation.EqvGen (Glued P M' σ) a (attachT σ a i).1 := by
      intro i
      rcases attach_cases ha i with ⟨e, -, -, rfl⟩ | ⟨f, -, rfl, hv⟩ | ⟨q, rfl, rfl⟩
      · rw [attachT_tagL]; exact Relation.EqvGen.refl _
      · rw [attachT_vert hv]; exact Relation.EqvGen.refl _
      · rw [attachT_free]
        refine Relation.EqvGen.rel _ _ ⟨σ.symm q, Or.inr ⟨rfl, ?_⟩⟩
        rw [Equiv.apply_symm_apply]
    exact ((hj 0).symm _ _).trans _ _ _ (hj 1)
  · intro a ha a' ha' i i' h
    rcases attach_cases ha i with ⟨e, he, hi, rfl⟩ | ⟨f, hf, rfl, hv⟩ | ⟨q, rfl, rfl⟩ <;>
      rcases attach_cases ha' i' with ⟨e', he', hi', rfl⟩ | ⟨f', hf', rfl, hv'⟩ | ⟨q', rfl, rfl⟩
    · rw [attachT_tagL, attachT_tagL, Prod.mk.injEq] at h
      exact ⟨h.1, h.2⟩
    · rw [attachT_tagL, attachT_vert hv', Prod.mk.injEq] at h
      exact absurd h.1 (tagL_ne_tagR _ _)
    · rw [attachT_tagL, attachT_free, Prod.mk.injEq] at h
      exfalso
      have he : e = (σ.symm q').1.1 := tagL_inj h.1
      exact (symm_mem_freeEnds q').1 (he ▸ hi _)
    · rw [attachT_tagL, attachT_vert hv, Prod.mk.injEq] at h
      exact absurd h.1.symm (tagL_ne_tagR _ _)
    · rw [attachT_vert hv, attachT_vert hv', Prod.mk.injEq] at h
      exact ⟨h.1, h.2⟩
    · rw [attachT_vert hv, attachT_free, Prod.mk.injEq] at h
      exact absurd h.1.symm (tagL_ne_tagR _ _)
    · rw [attachT_free, attachT_tagL, Prod.mk.injEq] at h
      exfalso
      have he : e' = (σ.symm q).1.1 := (tagL_inj h.1).symm
      exact (symm_mem_freeEnds q).1 (he ▸ hi' _)
    · rw [attachT_free, attachT_vert hv', Prod.mk.injEq] at h
      exact absurd h.1 (tagL_ne_tagR _ _)
    · rw [attachT_free, attachT_free, Prod.mk.injEq] at h
      have hs : σ.symm q = σ.symm q' := Subtype.ext (Prod.ext (tagL_inj h.1)
        (Fin.rev_injective h.2))
      have hq : q = q' := σ.symm.injective hs
      subst hq
      exact ⟨rfl, rfl⟩
  · intro p hp hs
    rcases mem_unionEdges.mp hp with ⟨h0, he⟩ | ⟨h1, hf⟩
    · have hp' : p = (tagL (p.1 / 2), p.2) := Prod.ext (tagL_of_even h0).symm rfl
      have hv : P.ends (p.1 / 2) p.2 ∈ P.Vs := by
        rw [hp', tagEnd_tagL] at hs
        split_ifs at hs with hv
        · exact hv
        · simp at hs
      by_cases hin : ∀ j, P.ends (p.1 / 2) j ∈ P.Vs
      · refine ⟨tagL (p.1 / 2), mem_attach_Es.mpr (Or.inl ⟨_, he, hin, rfl⟩), p.2, ?_⟩
        rw [attachT_tagL]
        exact hp'.symm
      · push Not at hin
        obtain ⟨j, hj⟩ := hin
        have hjr : j = Fin.rev p.2 := by
          rcases fin2_eq_or_rev p.2 j with h | h
          · exact absurd (h ▸ hv) hj
          · exact h
        subst hjr
        let q : freeEnds P := ⟨(p.1 / 2, Fin.rev p.2), mem_freeEnds.mpr ⟨he, hj⟩⟩
        have hfq := (mem_freeEnds.mp (σ q).2).1
        refine ⟨tagR (σ q).1.1, mem_attach_Es.mpr (Or.inr ⟨_, hfq, rfl⟩), (σ q).1.2, ?_⟩
        rw [attachT_free, Equiv.symm_apply_apply]
        simp only [q, fin2_rev_rev]
        exact hp'.symm
    · have hp' : p = (tagR (p.1 / 2), p.2) := Prod.ext (tagR_of_odd h1).symm rfl
      have hv : M'.ends (p.1 / 2) p.2 ∈ M'.Vs := by
        rw [hp', tagEnd_tagR] at hs
        split_ifs at hs with hv
        · exact hv
        · simp at hs
      refine ⟨tagR (p.1 / 2), mem_attach_Es.mpr (Or.inr ⟨_, hf, rfl⟩), p.2, ?_⟩
      rw [attachT_vert hv]
      exact hp'.symm

end Attach

/-! ## Changing the left multipole by an isomorphism -/

section Left

variable {P N M' : FinGraph}

theorem fh_mem_freeEnds (φ : Iso P N) {h : ℕ × Fin 2} (hh : h ∈ freeEnds P) :
    φ.fh h ∈ freeEnds N := by
  rw [mem_freeEnds] at hh ⊢
  refine ⟨φ.fe_mem _ hh.1, fun hv ↦ hh.2 ((φ.ends_iff _ hh.1 _).mpr hv)⟩

theorem symm_fh_fh (φ : Iso P N) {h : ℕ × Fin 2} (hh : h.1 ∈ P.Es) :
    φ.symm.fh (φ.fh h) = h := by
  obtain ⟨e, i⟩ := h
  simp only [Iso.fh, Iso.symm]
  rw [φ.ge_fe e hh, sw_sw]

theorem fh_symm_fh (φ : Iso P N) {h : ℕ × Fin 2} (hh : h.1 ∈ N.Es) :
    φ.fh (φ.symm.fh h) = h := by
  obtain ⟨e, i⟩ := h
  simp only [Iso.fh, Iso.symm]
  rw [φ.fe_ge e hh, sw_sw]

/-- The bijection of free ends induced by an isomorphism of multipoles. -/
def freeEquiv (φ : Iso P N) : freeEnds P ≃ freeEnds N where
  toFun h := ⟨φ.fh h.1, fh_mem_freeEnds φ h.2⟩
  invFun h := ⟨φ.symm.fh h.1, fh_mem_freeEnds φ.symm h.2⟩
  left_inv h := Subtype.ext (symm_fh_fh φ (mem_freeEnds.mp h.2).1)
  right_inv h := Subtype.ext (fh_symm_fh φ (mem_freeEnds.mp h.2).1)

variable (φ : Iso P N) (σ : freeEnds P ≃ freeEnds M')

/-- The transported bijection of free ends. -/
def leftEquiv : freeEnds N ≃ freeEnds M' := (freeEquiv φ).symm.trans σ

/-- The relabelling of tagged ends. -/
def leftMap (q : ℕ × Fin 2) : ℕ × Fin 2 :=
  if q.1 % 2 = 0 then (tagL (φ.fe (q.1 / 2)), sw (φ.flip (q.1 / 2)) q.2) else q

theorem leftMap_tagL (e : ℕ) (j : Fin 2) :
    leftMap φ (tagL e, j) = (tagL (φ.fe e), sw (φ.flip e) j) := by
  simp [leftMap]

theorem leftMap_tagR (f : ℕ) (j : Fin 2) : leftMap φ (tagR f, j) = (tagR f, j) := by
  simp [leftMap]

theorem leftMap_fst (q : ℕ × Fin 2) : (leftMap φ q).1 = (leftMap φ (q.1, 0)).1 := by
  unfold leftMap
  split_ifs <;> rfl

theorem glued_leftMap {b c : ℕ} (h : Glued P M' σ b c) :
    Glued N M' (leftEquiv φ σ) (leftMap φ (b, 0)).1 (leftMap φ (c, 0)).1 := by
  have key : ∀ q : freeEnds P, leftEquiv φ σ (freeEquiv φ q) = σ q := by
    intro q
    simp [leftEquiv]
  obtain ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rw [leftMap_tagL, leftMap_tagR]
    refine ⟨freeEquiv φ q, Or.inl ⟨rfl, ?_⟩⟩
    rw [key]
  · rw [leftMap_tagL, leftMap_tagR]
    refine ⟨freeEquiv φ q, Or.inr ⟨rfl, ?_⟩⟩
    rw [key]

theorem eqvGen_leftMap {b c : ℕ} (h : Relation.EqvGen (Glued P M' σ) b c) :
    Relation.EqvGen (Glued N M' (leftEquiv φ σ)) (leftMap φ (b, 0)).1 (leftMap φ (c, 0)).1 := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (glued_leftMap φ σ hxy)
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem leftMap_mem {q : ℕ × Fin 2} (hq : q.1 ∈ unionEdges P M') :
    (leftMap φ q).1 ∈ unionEdges N M' := by
  rcases mem_unionEdges.mp hq with ⟨h0, he⟩ | ⟨h1, hf⟩
  · rw [show q = (tagL (q.1 / 2), q.2) from Prod.ext (tagL_of_even h0).symm rfl, leftMap_tagL]
    exact tagL_mem_unionEdges (φ.fe_mem _ he)
  · rw [show q = (tagR (q.1 / 2), q.2) from Prod.ext (tagR_of_odd h1).symm rfl, leftMap_tagR]
    exact tagR_mem_unionEdges hf

/-- The relabelling of vertices. -/
def leftV (x : ℕ) : ℕ := if x % 2 = 0 then tagL (φ.fv (x / 2)) else x

theorem tagEnd_leftMap {q : ℕ × Fin 2} (hq : q.1 ∈ unionEdges P M') {x : ℕ}
    (hx : tagEnd P M' q.1 q.2 = some x) :
    tagEnd N M' (leftMap φ q).1 (leftMap φ q).2 = some (leftV φ x) := by
  rcases mem_unionEdges.mp hq with ⟨h0, he⟩ | ⟨h1, -⟩
  · have hq' : q = (tagL (q.1 / 2), q.2) := Prod.ext (tagL_of_even h0).symm rfl
    rw [hq', tagEnd_tagL] at hx
    split_ifs at hx with hv
    cases hx
    rw [hq', leftMap_tagL, tagEnd_tagL, ite_eq_left ((φ.ends_iff _ he _).mp hv),
      ← φ.map_ends _ he _ hv]
    simp [leftV]
  · have hq' : q = (tagR (q.1 / 2), q.2) := Prod.ext (tagR_of_odd h1).symm rfl
    rw [hq', tagEnd_tagR] at hx
    split_ifs at hx with hv
    cases hx
    rw [hq', leftMap_tagR, tagEnd_tagR, ite_eq_left hv]
    simp [leftV]

theorem leftMap_inj {q q' : ℕ × Fin 2} (hq : q.1 ∈ unionEdges P M') (hq' : q'.1 ∈ unionEdges P M')
    (h : leftMap φ q = leftMap φ q') : q = q' := by
  rcases mem_unionEdges.mp hq with ⟨h0, he⟩ | ⟨h1, -⟩ <;>
    rcases mem_unionEdges.mp hq' with ⟨h0', he'⟩ | ⟨h1', -⟩
  · rw [show q = (tagL (q.1 / 2), q.2) from Prod.ext (tagL_of_even h0).symm rfl,
      show q' = (tagL (q'.1 / 2), q'.2) from Prod.ext (tagL_of_even h0').symm rfl,
      leftMap_tagL, leftMap_tagL, Prod.mk.injEq] at h
    have he2 : q.1 / 2 = q'.1 / 2 := φ.fe_inj he he' (tagL_inj h.1)
    rw [he2] at h
    refine Prod.ext (by omega) (sw_injective _ h.2)
  · rw [show q = (tagL (q.1 / 2), q.2) from Prod.ext (tagL_of_even h0).symm rfl,
      show q' = (tagR (q'.1 / 2), q'.2) from Prod.ext (tagR_of_odd h1').symm rfl,
      leftMap_tagL, leftMap_tagR, Prod.mk.injEq] at h
    exact absurd h.1 (tagL_ne_tagR _ _)
  · rw [show q = (tagR (q.1 / 2), q.2) from Prod.ext (tagR_of_odd h1).symm rfl,
      show q' = (tagL (q'.1 / 2), q'.2) from Prod.ext (tagL_of_even h0').symm rfl,
      leftMap_tagR, leftMap_tagL, Prod.mk.injEq] at h
    exact absurd h.1.symm (tagL_ne_tagR _ _)
  · rw [show q = (tagR (q.1 / 2), q.2) from Prod.ext (tagR_of_odd h1).symm rfl,
      show q' = (tagR (q'.1 / 2), q'.2) from Prod.ext (tagR_of_odd h1').symm rfl,
      leftMap_tagR, leftMap_tagR] at h
    rw [show q = (tagR (q.1 / 2), q.2) from Prod.ext (tagR_of_odd h1).symm rfl,
      show q' = (tagR (q'.1 / 2), q'.2) from Prod.ext (tagR_of_odd h1').symm rfl, h]

/-- Every end at a vertex of the new union comes from one of the old union. -/
theorem leftMap_surj {p : ℕ × Fin 2} (hp : p.1 ∈ unionEdges N M') (hs : (tagEnd N M' p.1 p.2).isSome) :
    ∃ q : ℕ × Fin 2, q.1 ∈ unionEdges P M' ∧ (tagEnd P M' q.1 q.2).isSome ∧ leftMap φ q = p := by
  rcases mem_unionEdges.mp hp with ⟨h0, he⟩ | ⟨h1, hf⟩
  · have hp' : p = (tagL (p.1 / 2), p.2) := Prod.ext (tagL_of_even h0).symm rfl
    have hv : N.ends (p.1 / 2) p.2 ∈ N.Vs := by
      rw [hp', tagEnd_tagL] at hs
      split_ifs at hs with hv
      · exact hv
      · simp at hs
    set e := φ.ge (p.1 / 2)
    have heP : e ∈ P.Es := φ.ge_mem _ he
    refine ⟨(tagL e, sw (φ.flip e) p.2), tagL_mem_unionEdges heP, ?_, ?_⟩
    · rw [tagEnd_tagL, ite_eq_left]
      · rfl
      · rw [φ.ends_iff _ heP, sw_sw, φ.fe_ge _ he]
        exact hv
    · rw [leftMap_tagL, sw_sw, φ.fe_ge _ he]
      exact hp'.symm
  · have hp' : p = (tagR (p.1 / 2), p.2) := Prod.ext (tagR_of_odd h1).symm rfl
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hp']; exact tagR_mem_unionEdges hf
    · rw [hp', tagEnd_tagR] at hs ⊢
      exact hs
    · rw [hp', leftMap_tagR]

/-- The ends at vertices of the new union attached to an edge of `P * M'`. -/
noncomputable def leftT (a : ℕ) (i : Fin 2) : ℕ × Fin 2 :=
  leftMap φ (decode (if i = 0 then lo σ a else hi σ a))

/-- **An isomorphism of the left multipole induces an isomorphism of junctions.** -/
theorem junction_iso_left' :
    Nonempty (Iso (junction P M' σ) (junction N M' (leftEquiv φ σ))) := by
  have hsel : ∀ a ∈ (junction P M' σ).Es, ∀ i : Fin 2,
      (if i = 0 then lo σ a else hi σ a) ∈ threadEnds P M' σ a := by
    intro a ha i
    have hne := (mem_junction_Es.mp ha).2.2
    split_ifs
    · exact lo_mem hne
    · exact hi_mem hne
  have hselm : ∀ a ∈ (junction P M' σ).Es, ∀ i : Fin 2,
      (decode (if i = 0 then lo σ a else hi σ a)).1 ∈ thread P M' σ a :=
    fun a ha i ↦ (mem_threadEnds.mp (hsel a ha i)).1
  have hselU : ∀ a ∈ (junction P M' σ).Es, ∀ i : Fin 2,
      (decode (if i = 0 then lo σ a else hi σ a)).1 ∈ unionEdges P M' :=
    fun a ha i ↦ thread_subset a (hselm a ha i)
  refine recognition junction_isClosed (leftV φ) ?_ ?_ ?_ (leftT φ σ) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [junction_Vs, mem_union] at hx ⊢
    rcases hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      left
      simp only [leftV, tagL_mod, ite_true, tagL_div]
      exact mem_image_of_mem _ (φ.fv_mem v hv)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      right
      simp only [leftV, tagR_mod]
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false]
      exact mem_image_of_mem _ hv
  · intro x hx
    rw [junction_Vs, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      refine ⟨tagL (φ.gv v), ?_, ?_⟩
      · rw [junction_Vs]; exact mem_union_left _ (mem_image_of_mem _ (φ.gv_mem v hv))
      · simp only [leftV, tagL_mod, ite_true, tagL_div]
        rw [φ.fv_gv v hv]
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      refine ⟨tagR v, ?_, ?_⟩
      · rw [junction_Vs]; exact mem_union_right _ (mem_image_of_mem _ hv)
      · simp [leftV]
  · intro u hu v hv h
    rw [junction_Vs, mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
      simp only [leftV, tagL_mod, ite_true, tagL_div] at h
      rw [φ.fv_inj hu' hv' (tagL_inj h)]
    · obtain ⟨u', -, rfl⟩ := mem_image.mp hu
      obtain ⟨v', -, rfl⟩ := mem_image.mp hv
      simp [leftV] at h
      exact absurd h (tagL_ne_tagR _ _)
    · obtain ⟨u', -, rfl⟩ := mem_image.mp hu
      obtain ⟨v', -, rfl⟩ := mem_image.mp hv
      simp [leftV] at h
      exact absurd h.symm (tagL_ne_tagR _ _)
    · obtain ⟨u', -, rfl⟩ := mem_image.mp hu
      obtain ⟨v', -, rfl⟩ := mem_image.mp hv
      simpa [leftV] using h
  · intro a ha i
    exact leftMap_mem φ (hselU a ha i)
  · intro a ha i
    have hne := (mem_junction_Es.mp ha).2.2
    have hspec := codeVertex_spec (hsel a ha i)
    have hends : (junction P M' σ).ends a i =
        codeVertex P M' (if i = 0 then lo σ a else hi σ a) := junction_ends hne i
    rw [← hends] at hspec
    exact tagEnd_leftMap φ (hselU a ha i) hspec
  · intro a ha
    have h0 := (mem_thread.mp (hselm a ha 0)).2
    have h1 := (mem_thread.mp (hselm a ha 1)).2
    have := eqvGen_leftMap φ σ ((h0.symm _ _).trans _ _ _ h1)
    unfold leftT
    rw [leftMap_fst φ (decode _), leftMap_fst φ (decode (if (1 : Fin 2) = 0 then _ else _))]
    exact this
  · intro a ha a' ha' i i' h
    have hd := leftMap_inj φ (hselU a ha i) (hselU a' ha' i') h
    have hc : (if i = 0 then lo σ a else hi σ a) = (if i' = 0 then lo σ a' else hi σ a') := by
      rw [← code_decode (if i = 0 then lo σ a else hi σ a), hd, code_decode]
    have hm := hselm a ha i
    have hm' := hselm a' ha' i'
    have hd1 : (decode (if i = 0 then lo σ a else hi σ a)).1 =
        (decode (if i' = 0 then lo σ a' else hi σ a')).1 := by rw [hd]
    rw [← hd1] at hm'
    have haa : a = a' := by
      rw [← rep_of_mem_Es ha, ← rep_of_mem_Es ha', ← rep_eq_of_mem hm, ← rep_eq_of_mem hm']
    subst haa
    refine ⟨rfl, ?_⟩
    have hne := (mem_junction_Es.mp ha).2.2
    have hlh := lo_ne_hi hne
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases i' with rfl | rfl
    · rfl
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at hc
      exact absurd hc hlh
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at hc
      exact absurd hc.symm hlh
    · rfl
  · intro p hp hs
    obtain ⟨q, hqU, hqs, rfl⟩ := leftMap_surj φ hp hs
    have hc : code q ∈ threadEnds P M' σ q.1 := code_mem_threadEnds.mpr ⟨self_mem_thread hqU, hqs⟩
    have hne : (threadEnds P M' σ q.1).Nonempty := ⟨_, hc⟩
    set a := rep σ q.1
    have ha : a ∈ (junction P M' σ).Es := rep_mem_Es hqU hne
    have hte : threadEnds P M' σ a = threadEnds P M' σ q.1 := threadEnds_rep hqU
    have hc' : code q ∈ threadEnds P M' σ a := by rw [hte]; exact hc
    have hnea : (threadEnds P M' σ a).Nonempty := ⟨_, hc'⟩
    refine ⟨a, ha, ?_⟩
    rcases (mem_threadEnds_iff hnea).mp hc' with h | h
    · refine ⟨0, ?_⟩
      unfold leftT
      rw [ite_eq_left rfl, ← h, decode_code]
    · refine ⟨1, ?_⟩
      unfold leftT
      rw [ite_eq_right (by decide), ← h, decode_code]

end Left

end JunctionAux
end PrimitiveSnark
end GraphPuzzles
