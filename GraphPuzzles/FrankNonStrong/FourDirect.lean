module

public import GraphPuzzles.FrankNonStrong.FourPatterns

@[expose] public section

/-!
# Cyclic 4-edge cuts: directions of two-coloured paths and circuits

* `direct_one`, `direct_two`: directions with prescribed values at one or two vertices;
* `directs_val`, `directs_zero`, `directs_star`: the values of a direction.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S : Finset V} {c : E → Fin 3} {a b : Fin 3} {U : E → ℤ}

theorem directs_comm (h : Directs G S c a b U) : Directs G S c b a U := by
  refine ⟨⟨fun e he ↦ h.1.1 e fun h' ↦ he ?_, fun e he ↦ h.1.2 e ?_⟩, h.2⟩ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at * <;> tauto

theorem directs_neg (h : Directs G S c a b U) : Directs G S c a b fun e ↦ -U e := by
  refine ⟨⟨fun e he ↦ by simp [h.1.1 e he], fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rcases h.1.2 e he with h | h <;> simp [h]
  · rw [divergence_neg, h.2 v hv, neg_zero]

theorem directs_val (h : Directs G S c a b U) {e : E} (he : Meets G S e)
    (hc : c e = a ∨ c e = b) : U e = 1 ∨ U e = -1 :=
  h.1.2 e (by simp [he, hc])

theorem directs_zero (h : Directs G S c a b U) {e : E} (h1 : c e ≠ a) (h2 : c e ≠ b) : U e = 0 :=
  h.1.1 e (by simp [h1, h2])

theorem directs_zero' (h : Directs G S c a b U) {e : E} (h1 : ¬ Meets G S e) : U e = 0 :=
  h.1.1 e (by simp [h1])

theorem valueAt_zero {e : E} {v : V} (h : U e = 0) : valueAt G U e v = 0 := by
  simp [valueAt, h]

theorem valueAt_pm {e : E} {v : V} (hv : AtVertex G e v) (h : U e = 1 ∨ U e = -1) :
    valueAt G U e v = 1 ∨ valueAt G U e v = -1 := by
  rcases valueAt_sign hv with h' | h' <;> rw [h'] <;> omega

/-- A value of an edge with a prescribed value at one of its ends. -/
theorem exists_sign {e : E} {v : V} (hv : AtVertex G e v) {y : ℤ} (hy : y = 1 ∨ y = -1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ U : E → ℤ, U e = s → valueAt G U e v = y := by
  rcases valueAt_sign hv with h | h
  · exact ⟨y, hy, fun U hU ↦ (h U).trans hU⟩
  · exact ⟨-y, by omega, fun U hU ↦ by rw [h, hU, neg_neg]⟩

theorem direct_one (hd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {e : E} {v : V} (hv : AtVertex G e v)
    (he : Meets G S e) (hce : c e = a ∨ c e = b) {y : ℤ} (hy : y = 1 ∨ y = -1) :
    ∃ U, Directs G S c a b U ∧ valueAt G U e v = y := by
  obtain ⟨s, hs, hs'⟩ := exists_sign hv hy
  obtain ⟨U, hU, h⟩ := (hd V E G S c a b hG.cubic hG.simple hc hab).1 {e} (fun _ ↦ s)
    (fun f hf ↦ by rw [Finset.mem_singleton.1 hf]; exact ⟨he, hce⟩)
    (fun f hf g hg _ ↦ (Finset.mem_singleton.1 hf).trans (Finset.mem_singleton.1 hg).symm)
    fun _ _ ↦ hs
  exact ⟨U, hU, hs' U (h e (Finset.mem_singleton_self e))⟩

theorem direct_two (hd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {e f : E} {v w : V} (hv : AtVertex G e v)
    (hw : AtVertex G f w) (he : Meets G S e) (hf : Meets G S f) (hce : c e = a ∨ c e = b)
    (hcf : c f = a ∨ c f = b) (h1 : ¬ SameKempe G S c a b e f) (h2 : ¬ SameKempe G S c a b f e)
    {y z : ℤ} (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    ∃ U, Directs G S c a b U ∧ valueAt G U e v = y ∧ valueAt G U f w = z := by
  obtain ⟨s, hs, hs'⟩ := exists_sign hv hy
  obtain ⟨t, ht, ht'⟩ := exists_sign hw hz
  have hne : f ≠ e := fun h ↦ h1 (h ▸ Relation.ReflTransGen.refl)
  obtain ⟨U, hU, h⟩ := (hd V E G S c a b hG.cubic hG.simple hc hab).1 {e, f}
    (fun g ↦ if g = e then s else t)
    (fun g hg ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨he, hce⟩
      · exact ⟨hf, hcf⟩)
    (fun g hg g' hg' hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg hg'
      rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
      · rfl
      · exact absurd hs h1
      · exact absurd hs h2
      · rfl)
    fun g _ ↦ by split_ifs <;> assumption
  refine ⟨U, hU, hs' U ?_, ht' U ?_⟩
  · simpa using h e (by simp)
  · simpa [hne] using h f (by simp)

/-- The values of a direction of the `XZ`-paths at a vertex. -/
theorem directs_star (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : ∀ v, G.degree v = 3)
    (hc : IsShoreColouring G S c) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (h : Directs G S c X Z U) {v : V} (hv : v ∈ S) {eX eZ : E} (h1 : AtVertex G eX v)
    (h2 : AtVertex G eZ v) (hX : c eX = X) (hZ : c eZ = Z) :
    valueAt G U eZ v = -valueAt G U eX v := by
  obtain ⟨s, hs, hu, hdiv⟩ := star hl h3 hc hv
  have h4 := hdiv U
  have eX' : eX = s X := by have := hu eX h1; rwa [hX] at this
  have eZ' : eZ = s Z := by have := hu eZ h2; rwa [hZ] at this
  have hy0 : valueAt G U (s Y) v = 0 := valueAt_zero (directs_zero h
    (by rw [(hs Y).2]; exact hXY.symm) (by rw [(hs Y).2]; exact hYZ))
  rw [h.2 v hv, sum_colours _ hXY hXZ hYZ, ← eX', ← eZ', hy0] at h4
  omega

/-- The two ends of a path of two colours have opposite values. -/
theorem direct_opp (hd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) (hU : Directs G S c a b U) {e f : E}
    (he : e ∈ ports G S) (hf : f ∈ ports G S) (hef : e ≠ f) (hce : c e = a ∨ c e = b)
    (h : SameKempe G S c a b e f) :
    valueAt G U f (innerEnd G S f) = -valueAt G U e (innerEnd G S e) := by
  have := ((hd V E G S c a b hG.cubic hG.simple hc hab).2 U hU).2.2 e he f hf hef hce h
  omega

end Four
end FrankNonStrong
end GraphPuzzles
