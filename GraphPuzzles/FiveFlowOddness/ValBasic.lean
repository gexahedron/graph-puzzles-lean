module

public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain

@[expose] public section

/-!
# Parities for the edges outside `F \ N`, and balanced signs

For an even edge set `F` of a cubic graph and a frame `N`, the vertices of odd degree in the
edge set `(F \ N)ᶜ` are the vertices missed by `N`. So a vertex set that no edge of `(F \ N)ᶜ`
leaves contains an even number of them. This gives the balanced signs.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Val

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F N : Finset E}

omit [DecidableEq E] in
/-- The degree in an edge set as a sum over its edges. -/
theorem degreeIn_eq_sum (S : Finset E) (w : V) :
    G.degreeIn S w = ∑ e ∈ S, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
/-- The binary boundary is the degree modulo two. -/
theorem boundary_eq_degreeIn (S : Finset E) (w : V) :
    G.boundary S w = (G.degreeIn S w : F₂) := by
  rw [degreeIn_eq_sum]
  unfold LoopMultigraph.boundary
  push_cast
  rfl

omit [DecidableEq E] in
/-- In a cubic graph every vertex has odd degree in the full edge set. -/
theorem boundary_univ (hcubic : ∀ w, G.degree w = 3) (w : V) :
    G.boundary Finset.univ w = 1 := by
  have h : G.degreeIn Finset.univ w = 3 := by
    rw [degreeIn_eq_sum, ← Forest.degree_eq_sum, hcubic]
  rw [boundary_eq_degreeIn, h]
  decide

/-- In a cubic graph every vertex has odd degree outside an even edge set. -/
theorem boundary_compl (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F) (w : V) :
    G.boundary Fᶜ w = 1 := by
  have h : G.boundary Fᶜ w + G.boundary F w = G.boundary Finset.univ w :=
    Finset.sum_compl_add_sum F _
  have h0 : G.boundary F w = 0 := hF w
  rw [h0, add_zero, boundary_univ hcubic] at h
  exact h

omit [DecidableEq V] in
theorem compl_sdiff_eq (hN : N ⊆ F) : (F \ N)ᶜ = Fᶜ ∪ N := by
  ext e
  have := @hN e
  simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- The vertices of odd degree outside `F \ N` are those missed by `N`. -/
theorem boundary_outer (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) (w : V) :
    G.boundary (F \ N)ᶜ w = if w ∈ terminals G N then 1 else 0 := by
  have hd : Disjoint Fᶜ N := Finset.disjoint_left.mpr fun e he hn ↦
    Finset.mem_compl.mp he (hN.sub hn)
  have h : G.boundary (F \ N)ᶜ w = G.boundary Fᶜ w + G.boundary N w := by
    rw [compl_sdiff_eq hN.sub]
    exact Finset.sum_union hd
  rw [h, boundary_compl hcubic hF, boundary_eq_degreeIn N]
  have h1 := hN.matching w
  by_cases h0 : G.degreeIn N w = 0
  · simp [terminals, h0]
  · have h2 : G.degreeIn N w = 1 := by omega
    simp only [terminals, Finset.mem_filter, Finset.mem_univ, true_and, h2]
    decide

/-- The number of edges outside `F \ N` leaving a vertex set has the parity of the number of
vertices missed by `N` in it. -/
theorem crossCard_parity (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) (Y : Finset V) :
    crossCard G (F \ N)ᶜ Y % 2 = (Y ∩ terminals G N).card % 2 := by
  have h := Forest.sum_boundary G Y (F \ N)ᶜ
  rw [Finset.sum_congr rfl fun w _ ↦ boundary_outer hcubic hF hN w, Finset.sum_boole,
    Finset.filter_mem_eq_inter] at h
  exact ((ZMod.natCast_eq_natCast_iff' _ _ 2).mp h).symm

/-- No edge outside `F \ N` leaves the set. -/
def IsClosedSet (G : LoopMultigraph V E) (F N : Finset E) (Y : Finset V) : Prop :=
  ∀ e, e ∉ F \ N → ¬ Crosses G Y e

theorem crossCard_eq_zero_iff (Y : Finset V) :
    crossCard G (F \ N)ᶜ Y = 0 ↔ IsClosedSet G F N Y := by
  unfold crossCard IsClosedSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_compl]

omit [DecidableEq V] in
theorem IsClosedSet.univ : IsClosedSet G F N Finset.univ := fun e _ ↦ by simp [Crosses]

theorem IsClosedSet.compl {Y : Finset V} (h : IsClosedSet G F N Y) : IsClosedSet G F N Yᶜ :=
  fun e he hc ↦ h e he ((ShoreFlow.crosses_compl e).mp hc)

theorem IsClosedSet.inter {Y Z : Finset V} (hY : IsClosedSet G F N Y)
    (hZ : IsClosedSet G F N Z) : IsClosedSet G F N (Y ∩ Z) := by
  intro e he hc
  have h1 := hY e he
  have h2 := hZ e he
  unfold Crosses at hc h1 h2
  simp only [Finset.mem_inter] at hc
  tauto

/-- A closed set contains an even number of the vertices missed by `N`. -/
theorem IsClosedSet.even (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {Y : Finset V} (hY : IsClosedSet G F N Y) :
    (Y ∩ terminals G N).card % 2 = 0 := by
  rw [← crossCard_parity hcubic hF hN, (crossCard_eq_zero_iff Y).mpr hY]

/-- The sign `+1` on `x`, `y` and `-1` on the other vertices of `T`. -/
def pairSign (T : Finset V) (x y w : V) : ℤ :=
  if w = x ∨ w = y then 1 else if w ∈ T then -1 else 0

omit [Fintype V] in
/-- A sum of a function supported on `T`, as a sum over `T`. -/
theorem sum_eq_sum_terminals {T : Finset V} {b : V → ℤ} (hb : ∀ w, w ∉ T → b w = 0)
    (Y : Finset V) : ∑ w ∈ Y, b w = ∑ w ∈ T, if w ∈ Y then b w else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  refine (Finset.sum_subset Finset.inter_subset_left fun w h1 h2 ↦ hb w fun h ↦ ?_).symm
  exact h2 (Finset.mem_inter.mpr ⟨h1, h⟩)

omit [Fintype V] in
theorem card_inter_eq_sum (T Y : Finset V) :
    (Y ∩ T).card = ∑ w ∈ T, if w ∈ Y then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- Two missed vertices: opposite signs. -/
theorem balanced_two (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {x y : V} (hxy : x ≠ y) (hT : terminals G N = {x, y}) :
    IsBalanced G F N (pairSign (terminals G N) x x) := by
  have hmem : ∀ w, G.degreeIn N w = 0 ↔ w ∈ terminals G N := fun w ↦ by simp [terminals]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun Y hY ↦ ?_⟩
  · rw [hmem] at hw
    unfold pairSign
    split_ifs <;> simp
  · rw [Ne, hmem] at hw
    have : w ≠ x := fun h ↦ hw (by simp [hT, h])
    simp [pairSign, hw, this]
  · have he := IsClosedSet.even hcubic hF hN hY
    rw [card_inter_eq_sum, hT, Finset.sum_pair hxy] at he
    rw [sum_eq_sum_terminals (T := {x, y}), Finset.sum_pair hxy, hT]
    · by_cases h1 : x ∈ Y <;> by_cases h2 : y ∈ Y <;>
        simp [h1, h2, pairSign, hxy.symm] at he ⊢
    · intro w hw
      have : w ≠ x := fun h ↦ hw (by simp [h])
      simp [pairSign, hT, this] at hw ⊢
      exact hw

/-- Four missed vertices: the sign `+1` on `x`, `y` and `-1` on `z`, `t` is balanced unless a
closed set contains `x`, `y` and neither `z` nor `t`. -/
theorem balanced_four (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {x y z t : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z)
    (hyt : y ≠ t) (hzt : z ≠ t) (hT : terminals G N = {x, y, z, t})
    (hno : ∀ Y, IsClosedSet G F N Y → x ∈ Y → y ∈ Y → z ∉ Y → t ∉ Y → False) :
    IsBalanced G F N (pairSign (terminals G N) x y) := by
  have hmem : ∀ w, G.degreeIn N w = 0 ↔ w ∈ terminals G N := fun w ↦ by simp [terminals]
  have hoff : ∀ w, w ∉ terminals G N → pairSign (terminals G N) x y w = 0 := by
    intro w hw
    have h1 : w ≠ x := fun h ↦ hw (by simp [hT, h])
    have h2 : w ≠ y := fun h ↦ hw (by simp [hT, h])
    simp [pairSign, hw, h1, h2]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ hoff w (by rwa [Ne, hmem] at hw), fun Y hY ↦ ?_⟩
  · rw [hmem] at hw
    unfold pairSign
    split_ifs <;> simp
  · have he := IsClosedSet.even hcubic hF hN hY
    have h1 := hno Y hY
    have h2 := hno Yᶜ (IsClosedSet.compl hY)
    simp only [Finset.mem_compl, not_not] at h2
    have hsum : ∀ {A : Type} [AddCommMonoid A] (f : V → A),
        ∑ w ∈ ({x, y, z, t} : Finset V), f w = f x + (f y + (f z + f t)) := by
      intro A _ f
      rw [Finset.sum_insert (by simp [hxy, hxz, hxt]), Finset.sum_insert (by simp [hyz, hyt]),
        Finset.sum_pair hzt]
    have vx : pairSign (terminals G N) x y x = 1 := by simp [pairSign]
    have vy : pairSign (terminals G N) x y y = 1 := by simp [pairSign]
    have vz : pairSign (terminals G N) x y z = -1 := by
      simp [pairSign, hT, hxz.symm, hyz.symm]
    have vt : pairSign (terminals G N) x y t = -1 := by
      simp [pairSign, hT, hxt.symm, hyt.symm]
    rw [card_inter_eq_sum, hT, hsum] at he
    rw [sum_eq_sum_terminals hoff, hT, hsum, ← hT, vx, vy, vz, vt]
    by_cases a1 : x ∈ Y <;> by_cases a2 : y ∈ Y <;> by_cases a3 : z ∈ Y <;>
      by_cases a4 : t ∈ Y <;> simp [a1, a2, a3, a4] at he h1 h2 ⊢

/-- Two different pairings with four missed vertices cannot both be cut out by closed sets. -/
theorem not_both (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {x y z t : V} (hT : terminals G N = {x, y, z, t})
    {Y Z : Finset V} (hY : IsClosedSet G F N Y) (hZ : IsClosedSet G F N Z)
    (h1 : x ∈ Y) (h2 : z ∉ Y) (h3 : t ∉ Y) (h4 : x ∈ Z) (h5 : y ∉ Z) : False := by
  have he := IsClosedSet.even hcubic hF hN (hY.inter hZ)
  have : Y ∩ Z ∩ terminals G N = {x} := by
    ext w
    simp only [hT, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, rfl | rfl | rfl | rfl⟩
      · rfl
      · exact absurd b h5
      · exact absurd a h2
      · exact absurd a h3
    · rintro rfl
      exact ⟨⟨h1, h4⟩, Or.inl rfl⟩
  rw [this, Finset.card_singleton] at he
  omega

end Val
end FiveFlowOddness
end GraphPuzzles
