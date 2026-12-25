module

public import GraphPuzzles.PrimitiveSnark.JunctionBasic
public import GraphPuzzles.FinGraph.FinGraphIsoMk

@[expose] public section

/-!
# Recognising a junction

`recognition`: a closed graph `Γ` is isomorphic to the junction `M * N` as soon as there are a
bijection `fv` of the vertices and a bijection `T` from the half-edges of `Γ` onto the ends at
vertices of the disjoint union, compatible with `fv`, such that the two ends of every edge of
`Γ` lie in one thread.  (The thread then has no further ends at vertices, since it has exactly
two.)  Applications:

* `exists_iso_junction_pole'`: `G = M_X * M_Y` for the natural bijection of free ends;
* `attachPole_iso'`: the explicit junction `attachPole` with a pole-like multipole;
* `junction_iso_left'`: an isomorphism of the left multipole induces an isomorphism of
  junctions.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace JunctionAux

open Finset FinGraph

section Recognition

variable {M N : FinGraph} {σ : freeEnds M ≃ freeEnds N}

/-- **Recognition of a junction.** -/
theorem recognition {Γ : FinGraph} (hcl : Γ.IsClosed) (fv : ℕ → ℕ)
    (hV : ∀ v ∈ Γ.Vs, fv v ∈ (junction M N σ).Vs)
    (hVsurj : ∀ x ∈ (junction M N σ).Vs, ∃ v ∈ Γ.Vs, fv v = x)
    (hVinj : ∀ u ∈ Γ.Vs, ∀ v ∈ Γ.Vs, fv u = fv v → u = v)
    (T : ℕ → Fin 2 → ℕ × Fin 2)
    (hTmem : ∀ e ∈ Γ.Es, ∀ i, (T e i).1 ∈ unionEdges M N)
    (hTend : ∀ e ∈ Γ.Es, ∀ i, tagEnd M N (T e i).1 (T e i).2 = some (fv (Γ.ends e i)))
    (hTconn : ∀ e ∈ Γ.Es, Relation.EqvGen (Glued M N σ) (T e 0).1 (T e 1).1)
    (hTinj : ∀ e ∈ Γ.Es, ∀ e' ∈ Γ.Es, ∀ i i', T e i = T e' i' → e = e' ∧ i = i')
    (hTsurj : ∀ p : ℕ × Fin 2, p.1 ∈ unionEdges M N → (tagEnd M N p.1 p.2).isSome →
      ∃ e ∈ Γ.Es, ∃ i, T e i = p) :
    Nonempty (Iso Γ (junction M N σ)) := by
  have hmem1 : ∀ e ∈ Γ.Es, ∀ i, (T e i).1 ∈ thread M N σ (T e 0).1 := by
    intro e he i
    rcases fin2_cases i with rfl | rfl
    · exact self_mem_thread (hTmem e he 0)
    · exact mem_thread.mpr ⟨hTmem e he 1, hTconn e he⟩
  have hcode : ∀ e ∈ Γ.Es, ∀ i, code (T e i) ∈ threadEnds M N σ (T e 0).1 := by
    intro e he i
    rw [code_mem_threadEnds]
    exact ⟨hmem1 e he i, by rw [hTend e he i]; rfl⟩
  have hne01 : ∀ e ∈ Γ.Es, code (T e 0) ≠ code (T e 1) := by
    intro e he h
    have := (hTinj e he e he 0 1 (code_inj h)).2
    exact absurd this (by decide)
  have hpair : ∀ e ∈ Γ.Es,
      threadEnds M N σ (rep σ (T e 0).1) = {code (T e 0), code (T e 1)} := by
    intro e he
    rw [threadEnds_rep (hTmem e he 0)]
    exact threadEnds_eq_of_two (hcode e he 0) (hcode e he 1) (hne01 e he)
  have hcv : ∀ e ∈ Γ.Es, ∀ i, codeVertex M N (code (T e i)) = fv (Γ.ends e i) := by
    intro e he i
    rw [codeVertex_code, hTend e he i]
    rfl
  refine ⟨Iso.mk'' hcl fv (fun e ↦ rep σ (T e 0).1) hV hVsurj hVinj ?_ ?_ ?_ ?_⟩
  · intro e he
    exact rep_mem_Es (hTmem e he 0) ⟨_, hcode e he 0⟩
  · intro a ha
    obtain ⟨c, hc⟩ := (mem_junction_Es.mp ha).2.2
    have hc' := mem_threadEnds.mp hc
    obtain ⟨e, he, i, hei⟩ := hTsurj (decode c) (thread_subset a hc'.1) hc'.2
    refine ⟨e, he, ?_⟩
    have h1 : (T e i).1 ∈ thread M N σ a := by rw [hei]; exact hc'.1
    have h0 : (T e 0).1 ∈ thread M N σ a := by
      have e1 := thread_eq_of_mem h1
      have e2 := thread_eq_of_mem (hmem1 e he i)
      rw [← e1, e2]
      exact self_mem_thread (hTmem e he 0)
    show rep σ (T e 0).1 = a
    rw [rep_eq_of_mem h0, rep_of_mem_Es ha]
  · intro d hd e he h
    have hpd := hpair d hd
    rw [h, hpair e he] at hpd
    have hd0 : code (T d 0) ∈ ({code (T e 0), code (T e 1)} : Finset ℕ) := by
      rw [hpd]; exact mem_insert_self _ _
    rw [mem_insert, mem_singleton] at hd0
    rcases hd0 with h' | h'
    · exact (hTinj d hd e he 0 0 (code_inj h')).1
    · exact (hTinj d hd e he 0 1 (code_inj h')).1
  · intro e he
    have hp := hpair e he
    have hne : (threadEnds M N σ (rep σ (T e 0).1)).Nonempty := by
      rw [hp]; exact insert_nonempty _ _
    rw [junction_ends_zero hne, junction_ends_one hne]
    have hlo := lo_mem hne
    have hhi := hi_mem hne
    have hlh := lo_ne_hi hne
    rw [hp, mem_insert, mem_singleton] at hlo hhi
    rcases hlo with h₁ | h₁ <;> rcases hhi with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hlh
    · left; rw [h₁, h₂, hcv e he 0, hcv e he 1]; exact ⟨rfl, rfl⟩
    · right; rw [h₁, h₂, hcv e he 0, hcv e he 1]; exact ⟨rfl, rfl⟩
    · exact absurd (h₁.trans h₂.symm) hlh

end Recognition

/-! ## The junction of the two poles of a partition -/

section Pole

variable {G : FinGraph}

theorem mem_freeEnds_pole {X : Finset ℕ} {h : ℕ × Fin 2} :
    h ∈ freeEnds (G.pole X) ↔ h.1 ∈ G.bd X ∧ G.ends h.1 h.2 ∉ X := by
  rw [mem_freeEnds, pole_Es, pole_ends, pole_Vs, mem_union]
  constructor
  · rintro ⟨he | he, hn⟩
    · exact absurd ((mem_edgesIn.mp he).2 h.2) hn
    · exact ⟨he, hn⟩
  · rintro ⟨he, hn⟩
    exact ⟨Or.inr he, hn⟩

theorem bd_ends_iff {X : Finset ℕ} {e : ℕ} (he : e ∈ G.bd X) (i : Fin 2) :
    G.ends e i ∉ X ↔ G.ends e (Fin.rev i) ∈ X := by
  have h := (mem_bd.mp he).2
  rcases fin2_cases i with rfl | rfl
  · show G.ends e 0 ∉ X ↔ G.ends e 1 ∈ X
    tauto
  · show G.ends e 1 ∉ X ↔ G.ends e 0 ∈ X
    tauto

theorem mem_pole_Es_of_end {X : Finset ℕ} {e : ℕ} (he : e ∈ G.Es) {i : Fin 2}
    (hi : G.ends e i ∈ X) : e ∈ (G.pole X).Es := by
  rw [pole_Es, mem_union]
  by_cases h : G.ends e (Fin.rev i) ∈ X
  · left
    refine mem_edgesIn.mpr ⟨he, fun j ↦ ?_⟩
    rcases fin2_eq_or_rev i j with rfl | rfl
    · exact hi
    · exact h
  · right
    refine mem_bd.mpr ⟨he, fun hiff ↦ h ?_⟩
    rcases fin2_cases i with rfl | rfl
    · exact hiff.mp hi
    · exact hiff.mpr hi

theorem pole_Es_subset (X : Finset ℕ) : (G.pole X).Es ⊆ G.Es := by
  rw [pole_Es]
  exact union_subset (edgesIn_subset X) (bd_subset X)

theorem rev_mem_freeEnds_compl (hcl : G.IsClosed) {X : Finset ℕ} {h : ℕ × Fin 2}
    (hh : h ∈ freeEnds (G.pole X)) : (h.1, Fin.rev h.2) ∈ freeEnds (G.pole (G.Vs \ X)) := by
  rw [mem_freeEnds_pole] at hh ⊢
  refine ⟨by rw [bd_compl hcl]; exact hh.1, ?_⟩
  rw [mem_sdiff, not_and, not_not]
  intro _
  exact (bd_ends_iff hh.1 h.2).mp hh.2

theorem rev_mem_freeEnds_of_compl (hcl : G.IsClosed) {X : Finset ℕ} {h : ℕ × Fin 2}
    (hh : h ∈ freeEnds (G.pole (G.Vs \ X))) : (h.1, Fin.rev h.2) ∈ freeEnds (G.pole X) := by
  rw [mem_freeEnds_pole] at hh ⊢
  rw [bd_compl hcl] at hh
  refine ⟨hh.1, ?_⟩
  have h1 := hh.2
  rw [mem_sdiff, not_and, not_not] at h1
  have hin : G.ends h.1 h.2 ∈ X := h1 (hcl _ (bd_subset X hh.1) _)
  exact (bd_ends_iff hh.1 (Fin.rev h.2)).mpr (by rw [fin2_rev_rev]; exact hin)

variable (G) in
/-- The natural bijection of free ends of `M_X` and `M_Y`. -/
def natEquiv (hcl : G.IsClosed) (X : Finset ℕ) :
    freeEnds (G.pole X) ≃ freeEnds (G.pole (G.Vs \ X)) where
  toFun h := ⟨(h.1.1, Fin.rev h.1.2), rev_mem_freeEnds_compl hcl h.2⟩
  invFun h := ⟨(h.1.1, Fin.rev h.1.2), rev_mem_freeEnds_of_compl hcl h.2⟩
  left_inv h := Subtype.ext (by simp)
  right_inv h := Subtype.ext (by simp)

/-- `G = M_X * M_Y` for the natural bijection. -/
theorem exists_iso_junction_pole' (hcl : G.IsClosed) {X : Finset ℕ} (hX : X ⊆ G.Vs) :
    Nonempty (Iso G (junction (G.pole X) (G.pole (G.Vs \ X)) (natEquiv G hcl X))) := by
  classical
  set Y := G.Vs \ X with hY
  have hYV : ∀ v ∈ G.Vs, v ∉ X → v ∈ Y := fun v hv hn ↦ mem_sdiff.mpr ⟨hv, hn⟩
  refine recognition hcl (fun v ↦ if v ∈ X then tagL v else tagR v) ?_ ?_ ?_
    (fun e i ↦ if G.ends e i ∈ X then (tagL e, i) else (tagR e, i)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [junction_Vs]
    by_cases h : v ∈ X
    · rw [ite_eq_left h]; exact mem_union_left _ (mem_image_of_mem _ h)
    · rw [ite_eq_right h]; exact mem_union_right _ (mem_image_of_mem _ (hYV v hv h))
  · intro x hx
    rw [junction_Vs, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact ⟨v, hX hv, by rw [ite_eq_left (show v ∈ X from hv)]⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      have hv' := mem_sdiff.mp hv
      exact ⟨v, hv'.1, by rw [ite_eq_right hv'.2]⟩
  · intro u _ v _ h
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp only [hu, hv, ite_true, ite_false] at h
    · exact tagL_inj h
    · exact absurd h (tagL_ne_tagR _ _)
    · exact absurd h.symm (tagL_ne_tagR _ _)
    · exact tagR_inj h
  · intro e he i
    by_cases h : G.ends e i ∈ X
    · rw [ite_eq_left h]; exact tagL_mem_unionEdges (mem_pole_Es_of_end he h)
    · rw [ite_eq_right h]
      exact tagR_mem_unionEdges (mem_pole_Es_of_end he (hYV _ (hcl e he i) h))
  · intro e he i
    by_cases h : G.ends e i ∈ X
    · simp only [ite_eq_left h]
      rw [tagEnd_tagL]
      simp [h]
    · simp only [ite_eq_right h]
      rw [tagEnd_tagR]
      simp [h, hcl e he i]
  · intro e he
    have glue : ∀ j : Fin 2, G.ends e j ∈ X → G.ends e (Fin.rev j) ∉ X →
        Glued (G.pole X) (G.pole Y) (natEquiv G hcl X) (tagL e) (tagR e) := by
      intro j hj hj'
      have hb : e ∈ G.bd X := by
        rw [mem_bd]
        refine ⟨he, fun hiff ↦ hj' ?_⟩
        rcases fin2_cases j with rfl | rfl
        · exact hiff.mp hj
        · exact hiff.mpr hj
      have hf : (e, Fin.rev j) ∈ freeEnds (G.pole X) := mem_freeEnds_pole.mpr ⟨hb, hj'⟩
      exact ⟨⟨_, hf⟩, Or.inl ⟨rfl, rfl⟩⟩
    by_cases h0 : G.ends e 0 ∈ X <;> by_cases h1 : G.ends e 1 ∈ X <;>
      simp only [h0, h1, ite_true, ite_false]
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (glue 0 h0 h1)
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (glue 1 h1 h0))
    · exact Relation.EqvGen.refl _
  · intro e _ e' _ i i' h
    by_cases h0 : G.ends e i ∈ X <;> by_cases h1 : G.ends e' i' ∈ X <;>
      simp only [h0, h1, ite_true, ite_false, Prod.mk.injEq] at h
    · exact ⟨tagL_inj h.1, h.2⟩
    · exact absurd h.1 (tagL_ne_tagR _ _)
    · exact absurd h.1.symm (tagL_ne_tagR _ _)
    · exact ⟨tagR_inj h.1, h.2⟩
  · intro p hp hs
    rcases mem_unionEdges.mp hp with ⟨h0, he⟩ | ⟨h1, he⟩
    · have hp' : p = (tagL (p.1 / 2), p.2) := Prod.ext (tagL_of_even h0).symm rfl
      rw [hp', tagEnd_tagL] at hs
      simp only [pole_ends, pole_Vs] at hs
      split_ifs at hs with hv
      · refine ⟨p.1 / 2, pole_Es_subset X he, p.2, ?_⟩
        simp only [ite_eq_left hv]
        exact hp'.symm
      · simp only [hv, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs
    · have hp' : p = (tagR (p.1 / 2), p.2) := Prod.ext (tagR_of_odd h1).symm rfl
      rw [hp', tagEnd_tagR] at hs
      simp only [pole_ends, pole_Vs] at hs
      split_ifs at hs with hv
      · refine ⟨p.1 / 2, pole_Es_subset _ he, p.2, ?_⟩
        simp only [ite_eq_right (mem_sdiff.mp hv).2]
        exact hp'.symm
      · simp only [hv, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs

end Pole

end JunctionAux
end PrimitiveSnark
end GraphPuzzles
