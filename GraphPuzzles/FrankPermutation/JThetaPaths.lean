module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.FiveFlowOddness.ValBasic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The three perfect matchings given by three paths

For a matching `M` with `IsTheta G M p q idx odd c` and a path number `i`, the edge set
`pick M idx odd i` consists of the odd edges of the path `i` and the even edges of the other two
paths. It is a perfect matching, and a cut that separates `p` from `q` meets `pick M idx odd i` or
`pick M idx odd j` if `i ≠ j`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JTheta

open LoopMultigraph Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The odd edges of the path `i` and the even edges of the other two paths. -/
def pick (M : Finset E) (idx : E → Fin 3) (odd : E → Bool) (i : Fin 3) : Finset E :=
  Finset.univ.filter fun e ↦ e ∉ M ∧ (odd e = true ↔ idx e = i)

/-- The degree in a set of edges outside `M`, given by a condition on the number of the path and
the parity, is the sum of the degrees in the classes. -/
theorem degreeIn_classes (G : LoopMultigraph V E) (M : Finset E) (idx : E → Fin 3)
    (odd : E → Bool) (P : Fin 3 → Bool → Bool) (v : V) :
    G.degreeIn (Finset.univ.filter fun e ↦ e ∉ M ∧ P (idx e) (odd e) = true) v =
      ∑ x : Fin 3 × Bool, if P x.1 x.2 = true then
        G.degreeIn (pathClass M idx odd x.1 x.2) v else 0 := by
  simp only [Val.degreeIn_eq_sum]
  rw [← Finset.sum_fiberwise _ (fun e ↦ (idx e, odd e))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨j, b⟩ := x
  split_ifs with h
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [pathClass, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by rw [h2, h3]; exact h⟩, h2, h3⟩
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at he
    obtain ⟨⟨-, h1⟩, h2, h3⟩ := he
    rw [h2, h3] at h1
    exact absurd h1 h

variable {G : LoopMultigraph V E} {M : Finset E} {p q : V} {idx : E → Fin 3} {odd : E → Bool}
  {c : V → Bool}

theorem pick_perfect (h : IsTheta G M p q idx odd c) (i : Fin 3) :
    G.IsPerfectMatching (pick M idx odd i) := by
  intro v
  have h1 := degreeIn_classes G M idx odd (fun j b ↦ decide (b = true ↔ j = i)) v
  simp only [decide_eq_true_eq] at h1
  unfold pick
  rw [h1]
  by_cases hv : v = p ∨ v = q
  · simp only [h.ends v hv]
    clear h1
    revert i
    decide
  · obtain ⟨i', hi'⟩ := h.inner v (fun h ↦ hv (.inl h)) (fun h ↦ hv (.inr h))
    simp only [hi']
    clear h1 hi'
    revert i i'
    decide

theorem pick_disjoint (i : Fin 3) : Disjoint M (pick M idx odd i) := by
  rw [Finset.disjoint_left]
  intro e he h
  exact (Finset.mem_filter.mp h).2.1 he

/-- The vertices missed by `M` are `p` and `q`. -/
theorem missed_eq (hdeg : ∀ v, G.degree v = 3) (h : IsTheta G M p q idx odd c) :
    missed G M = {p, q} := by
  ext v
  have h1 := degreeIn_classes G M idx odd (fun _ _ ↦ true) v
  have h2 : G.degreeIn M v + G.degreeIn Mᶜ v = 3 := by
    rw [← hdeg v, ← G.degreeIn_univ' v, Val.degreeIn_eq_sum, Val.degreeIn_eq_sum,
      Val.degreeIn_eq_sum, Finset.sum_add_sum_compl]
  have h3 : (Finset.univ.filter fun e ↦ e ∉ M ∧ true = true) = Mᶜ := by
    ext e; simp
  rw [h3] at h1
  simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hv : v = p ∨ v = q
  · simp only [h.ends v hv] at h1
    have h4 : G.degreeIn Mᶜ v = 3 := h1.trans (by decide)
    exact iff_of_true (by omega) hv
  · obtain ⟨i', hi'⟩ := h.inner v (fun h ↦ hv (.inl h)) (fun h ↦ hv (.inr h))
    simp only [hi'] at h1
    have h4 : G.degreeIn Mᶜ v = 2 := h1.trans (by clear h1 hi'; revert i'; decide)
    exact iff_of_false (by omega) hv

/-- A cut that separates `p` from `q` contains an edge of each of the paths. -/
theorem exists_crossing (h : IsTheta G M p q idx odd c) {Y : Finset V} (hp : p ∈ Y)
    (hq : q ∉ Y) (i : Fin 3) : ∃ e, Crosses G Y e ∧ e ∉ M ∧ idx e = i := by
  by_contra hcon
  push Not at hcon
  have hS := Forest.sum_boundary G Y
    (Finset.univ.filter fun e ↦ e ∉ M ∧ decide (idx e = i) = true)
  have h0 : (Finset.univ.filter fun e ↦ e ∉ M ∧ decide (idx e = i) = true).filter
      (Crosses G Y) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at he
    exact hcon e hc he.1 he.2
  rw [h0, Finset.card_empty, Nat.cast_zero, Finset.sum_eq_single_of_mem p hp] at hS
  · rw [Val.boundary_eq_degreeIn, degreeIn_classes G M idx odd (fun j _ ↦ decide (j = i))] at hS
    simp only [decide_eq_true_eq, h.ends p (.inl rfl)] at hS
    clear h0 hcon
    revert i
    decide
  · intro v hv hvp
    obtain ⟨i', hi'⟩ := h.inner v hvp (fun h' ↦ hq (h' ▸ hv))
    rw [Val.boundary_eq_degreeIn, degreeIn_classes G M idx odd (fun j _ ↦ decide (j = i))]
    simp only [decide_eq_true_eq, hi']
    clear h0 hcon hS hi'
    revert i i'
    decide

/-- A cut that separates `p` from `q` is disjoint from at most one of the three matchings. -/
theorem exists_mem_pick (h : IsTheta G M p q idx odd c) {Y : Finset V} (hp : p ∈ Y)
    (hq : q ∉ Y) {i j : Fin 3} (hij : i ≠ j) :
    ∃ e, Crosses G Y e ∧ (e ∈ pick M idx odd i ∨ e ∈ pick M idx odd j) := by
  obtain ⟨e, he, heM, hei⟩ := exists_crossing h hp hq i
  refine ⟨e, he, ?_⟩
  simp only [pick, Finset.mem_filter, Finset.mem_univ, true_and, hei]
  cases odd e
  · exact .inr ⟨heM, by simp [hij]⟩
  · exact .inl ⟨heM, by simp⟩

end JTheta
end FrankPermutation
end GraphPuzzles
