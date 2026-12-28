module

public import GraphPuzzles.FiveFlowOddness.SuppressBasic

@[expose] public section

/-!
# Suppressing one vertex of degree two: the even edge set and its components
-/

namespace GraphPuzzles.FiveFlowOddness.Suppress

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {e₁ : E} {i₁ : Fin 2} {e₂ : E} {i₂ : Fin 2}

/-- The edges of `F` in the suppressed graph. -/
def suppF (F : Finset E) (e₂ : E) : Finset {e : E // e ≠ e₂} :=
  Finset.univ.filter fun e ↦ e.1 ∈ F

omit [DecidableEq V] in
theorem mem_suppF {F : Finset E} {e : {e : E // e ≠ e₂}} : e ∈ suppF F e₂ ↔ e.1 ∈ F := by
  simp [suppF]

/-- An even edge set uses both or none of the two edges at `w`. -/
theorem mem_iff (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} (hF : G.IsEvenEdgeSet F) :
    e₁ ∈ F ↔ e₂ ∈ F := by
  have h := hF w
  rw [incidence_eq_hsum, hsum_self D] at h
  by_cases h1 : e₁ ∈ F <;> by_cases h2 : e₂ ∈ F <;> simp_all

theorem even_supp (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} (hF : G.IsEvenEdgeSet F) :
    (supp G D.y e₂).IsEvenEdgeSet (suppF F e₂) := by
  intro x
  rw [incidence_eq_hsum]
  simp only [mem_suppF]
  rw [hsum_supp D (fun e _ ↦ if e ∈ F then (1 : F₂) else 0) (by simp only [mem_iff D hF]) x,
    ← incidence_eq_hsum]
  exact hF x.1

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_symm {F : Finset E} {a b : V} (h : FConn G F a b) : FConn G F b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    exact .head ⟨e, he, h.symm⟩ ih

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_edge {F : Finset E} {e : E} (he : e ∈ F) (i : Fin 2) :
    FConn G F (G.endAt e i) (G.endAt e (Fin.rev i)) := by
  refine .single ⟨e, he, ?_⟩
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem fconn_proj (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} {a b : V} (h : FConn G F a b) :
    FConn (supp G D.y e₂) (suppF F e₂) (proj D.y a) (proj D.y b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    by_cases h2 : e = e₂
    · subst h2
      have hp := proj_ends D
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [← hp]
      · rwa [hp]
    · refine ih.tail ⟨⟨e, h2⟩, mem_suppF.mpr he, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

theorem fconn_end (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} (hF : G.IsEvenEdgeSet F)
    {e : E} (he : e ∈ F) (j : Fin 2) : FConn G F (G.endAt e j) (proj D.y (G.endAt e j)).1 := by
  by_cases h : G.endAt e j = w
  · have h2 : e₂ ∈ F := by
      rcases D.only _ _ h with h | h
      · exact (mem_iff D hF).mp (h.1 ▸ he)
      · exact h.1 ▸ he
    rw [h, proj_self]
    have := fconn_edge (G := G) h2 i₂
    rwa [D.h₂] at this
  · rw [proj_of_ne _ h]
    exact .refl

theorem fconn_lift (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} (hF : G.IsEvenEdgeSet F)
    {a b : {x : V // x ≠ w}} (h : FConn (supp G D.y e₂) (suppF F e₂) a b) :
    FConn G F a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    have he' := mem_suppF.mp he
    have key : FConn G F (proj D.y (G.endAt e.1 0)).1 (proj D.y (G.endAt e.1 1)).1 :=
      ((fconn_symm (fconn_end D hF he' 0)).trans (fconn_edge he' 0)).trans (fconn_end D hF he' 1)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans key
    · exact ih.trans (fconn_symm key)

theorem fconn_iff (D : Deg2 G w e₁ i₁ e₂ i₂) {F : Finset E} (hF : G.IsEvenEdgeSet F)
    (a b : {x : V // x ≠ w}) :
    FConn (supp G D.y e₂) (suppF F e₂) a b ↔ FConn G F a.1 b.1 := by
  refine ⟨fconn_lift D hF, fun h ↦ ?_⟩
  have := fconn_proj D h
  rwa [proj_of_ne _ a.2, proj_of_ne _ b.2] at this

/-- The vertices of `K` other than `w`. -/
def restr (w : V) (K : Finset V) : Finset {x : V // x ≠ w} :=
  Finset.univ.filter fun x ↦ x.1 ∈ K

theorem cubicCount_restr (D : Deg2 G w e₁ i₁ e₂ i₂) (hw : G.degree w = 2) (K : Finset V) :
    cubicCount (supp G D.y e₂) (restr w K) = cubicCount G K := by
  unfold cubicCount
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx
    simpa [restr, degree_supp D] using hx
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hne : x ≠ w := by
      rintro rfl
      rw [hw] at hx'
      exact absurd hx'.2 (by decide)
    exact ⟨⟨x, hne⟩, by simpa [restr, degree_supp D] using hx', rfl⟩

/-- Suppression does not create components with an odd number of vertices of degree three. -/
theorem oddComps₃_supp_le (D : Deg2 G w e₁ i₁ e₂ i₂) (hw : G.degree w = 2) {F : Finset E}
    (hF : G.IsEvenEdgeSet F) :
    (oddComps₃ (supp G D.y e₂) (suppF F e₂)).card ≤ (oddComps₃ G F).card := by
  classical
  refine (Finset.card_le_card (t := (oddComps₃ G F).image (restr w)) ?_).trans
    Finset.card_image_le
  intro K hK
  obtain ⟨hK, hodd⟩ := Finset.mem_filter.mp hK
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hK
  have hr : restr w (comp G F a.1) = comp (supp G D.y e₂) (suppF F e₂) a := by
    ext b
    simp [restr, comp, fconn_iff D hF]
  refine Finset.mem_image.mpr ⟨comp G F a.1, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, hr⟩
  rwa [← cubicCount_restr D hw, hr]

end GraphPuzzles.FiveFlowOddness.Suppress
