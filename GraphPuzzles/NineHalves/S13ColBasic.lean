module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.FrankPermutation.OddnessMain
public import GraphPuzzles.UniversalFlow.Covers
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Colour classes of a cubic graph

In a loopless cubic graph with a proper colouring of the edges by three colours every colour
class has degree one at every vertex, and its complement has degree two.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Col

open LoopMultigraph SixFlow Frank FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
/-- The degree in an edge set as a sum over its edges. -/
theorem degreeIn_sum (G : LoopMultigraph V E) (F : Finset E) (w : V) :
    G.degreeIn F w = ∑ e ∈ F,
      ((if G.endAt e 0 = w then 1 else 0) + if G.endAt e 1 = w then 1 else 0) := by
  unfold degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Fin.sum_univ_two]

/-- The edges of the colour `i`. -/
def colourClass (c : E → Fin 3) (i : Fin 3) : Finset E := Finset.univ.filter fun e ↦ c e = i

omit [DecidableEq E] in
theorem mem_colourClass {c : E → Fin 3} {i : Fin 3} {e : E} : e ∈ colourClass c i ↔ c e = i := by
  simp [colourClass]

omit [DecidableEq E] in
/-- The degrees of the three colour classes add up to the degree. -/
theorem sum_degreeIn_colourClass (G : LoopMultigraph V E) (c : E → Fin 3) (w : V) :
    ∑ i, G.degreeIn (colourClass c i) w = G.degree w := by
  have h : G.degree w = G.degreeIn Finset.univ w :=
    Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w)
  rw [h, degreeIn_sum]
  simp only [degreeIn_sum, colourClass]
  exact Finset.sum_fiberwise _ _ _

omit [DecidableEq E] in
/-- Every colour class is a perfect matching. -/
theorem degreeIn_colourClass (hcub : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {c : E → Fin 3} (hc : IsEdgeColouring G c)
    (i : Fin 3) (w : V) : G.degreeIn (colourClass c i) w = 1 := by
  have hle : ∀ i, G.degreeIn (colourClass c i) w ≤ 1 := by
    intro i
    unfold degreeIn
    refine Finset.card_le_one.2 ?_
    rintro ⟨e, j⟩ h ⟨e', j'⟩ h'
    simp only [Finset.mem_filter, Finset.mem_product, mem_colourClass, Finset.mem_univ,
      and_true] at h h'
    obtain rfl : e = e' := by
      by_contra hne
      exact hc e e' hne j j' (h.2.trans h'.2.symm) (h.1.trans h'.1.symm)
    have hjj := h.2.trans h'.2.symm
    fin_cases j <;> fin_cases j' <;>
      first | rfl | exact absurd hjj (hl e) | exact absurd hjj.symm (hl e)
  have hsum := sum_degreeIn_colourClass G c w
  rw [hcub w, Fin.sum_univ_three] at hsum
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- The complement of a colour class is a 2-factor. -/
theorem degreeIn_compl_colourClass (hcub : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {c : E → Fin 3} (hc : IsEdgeColouring G c)
    (i : Fin 3) (w : V) : G.degreeIn (colourClass c i)ᶜ w = 2 := by
  have h := Iso.degreeIn_add_compl G (colourClass c i) w
  rw [degreeIn_colourClass hcub hl hc, hcub] at h
  omega

end S13Col
end NineHalves
end GraphPuzzles
