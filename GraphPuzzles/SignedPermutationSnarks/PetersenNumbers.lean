module

public import GraphPuzzles.SignedPermutationSnarks.Defs
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Flow numbers of the signed Petersen graph

A proof of the exceptional case used in Corollary 1.3, the value from
Theorem 5 of Kompišová and Máčajová (2022). The absolute edge values are
the fifteen pairwise distances among six points on the real line.
-/

namespace GraphPuzzles.SignedPermutationSnarks

open SignedFlowSix

namespace PetersenNumbers

private def a : Fin 5 → Fin 10 := ![0, 1, 2, 3, 4]
private def b : Fin 5 → Fin 10 := ![5, 6, 7, 8, 9]
private def outer : Fin 5 → Fin 15 := ![0, 1, 2, 3, 4]
private def spoke : Fin 5 → Fin 15 := ![5, 6, 7, 8, 9]
private def inner : Fin 5 → Fin 15 := ![10, 11, 12, 13, 14]

private def incident (v : Fin 10) : Finset (Fin 15 × Fin 2) :=
  Finset.univ.filter fun h ↦ LoopMultigraph.petersen.endAt h.1 h.2 = v

set_option maxHeartbeats 1000000 in
private theorem outerEdges (i : Fin 5) :
    incident (a i) = {(outer i, 0), (outer (i - 1), 1), (spoke i, 0)} := by
  revert i
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem innerEdges (i : Fin 5) :
    incident (b i) = {(inner i, 0), (inner (i - 2), 1), (spoke i, 1)} := by
  revert i
  decide +kernel

/-- At the outer vertex both negative rim edges contribute their first value.
At the inner vertex one rim edge and the spoke contribute the opposite value. -/
private theorem vertexLaws (φ : Fin 15 → Fin 2 → ℝ)
    (ends : ∀ e : Fin 15, φ e 1 = -(pSigma.sgn e) * φ e 0) :
    (∀ v : Fin 10, pSigma.sumAt φ v = 0) ↔
      (∀ i, φ (outer i) 0 + (φ (outer (i - 1)) 0 + φ (spoke i) 0) = 0) ∧
      (∀ i, φ (inner i) 0 + (-φ (inner (i - 2)) 0 + -φ (spoke i) 0) = 0) := by
  have hs : ∀ i, pSigma.neg (outer i) = true ∧ pSigma.neg (inner i) = false ∧
      pSigma.neg (spoke i) = false := by decide
  have ha (i : Fin 5) : pSigma.sumAt φ (a i) =
      φ (outer i) 0 + (φ (outer (i - 1)) 0 + φ (spoke i) 0) := by
    change (∑ h ∈ incident (a i), φ h.1 h.2) = _
    have hn : ∀ j, (outer j, (0 : Fin 2)) ∉
        ({(outer (j - 1), 1), (spoke j, 0)} : Finset (Fin 15 × Fin 2)) := by decide
    have hm : ∀ j, (outer (j - 1), (1 : Fin 2)) ∉
        ({(spoke j, 0)} : Finset (Fin 15 × Fin 2)) := by decide
    rw [outerEdges, Finset.sum_insert (hn i), Finset.sum_insert (hm i), Finset.sum_singleton]
    simp only [ends, SG.sgn, (hs _).1, ↓reduceIte, neg_neg, one_mul]
  have hb (i : Fin 5) : pSigma.sumAt φ (b i) =
      φ (inner i) 0 + (-φ (inner (i - 2)) 0 + -φ (spoke i) 0) := by
    change (∑ h ∈ incident (b i), φ h.1 h.2) = _
    have hn : ∀ j, (inner j, (0 : Fin 2)) ∉
        ({(inner (j - 2), 1), (spoke j, 1)} : Finset (Fin 15 × Fin 2)) := by decide
    have hm : ∀ j, (inner (j - 2), (1 : Fin 2)) ∉
        ({(spoke j, 1)} : Finset (Fin 15 × Fin 2)) := by decide
    rw [innerEdges, Finset.sum_insert (hn i), Finset.sum_insert (hm i), Finset.sum_singleton]
    simp only [ends, SG.sgn, (hs _).2.1, (hs _).2.2, Bool.false_eq_true, ↓reduceIte,
      neg_mul, one_mul]
  constructor
  · intro h
    exact ⟨fun i ↦ (ha i).symm.trans (h _), fun i ↦ (hb i).symm.trans (h _)⟩
  · rintro ⟨h, g⟩ v
    have cover : ∀ w : Fin 10, ∃ i, w = a i ∨ w = b i := by decide
    obtain ⟨i, rfl | rfl⟩ := cover v
    · exact (ha i).trans (h i)
    · exact (hb i).trans (g i)

/-- Six pairwise separated points contain five consecutive gaps in increasing order. -/
private theorem span (p : Fin 6 → ℝ) (r : ℝ)
    (h : ∀ i j, i ≠ j → 1 ≤ |p i - p j| ∧ |p i - p j| ≤ r - 1) : 6 ≤ r := by
  classical
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hm := (h i j hne).1
    rw [hij, sub_self, abs_zero] at hm
    exact (not_le_of_gt zero_lt_one) hm
  let S := Finset.univ.image p
  have hc : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let q := S.orderEmbOfFin hc
  have gap (i j : Fin 6) (hij : i < j) : 1 ≤ q j - q i ∧ q j - q i ≤ r - 1 := by
    have hm : q i < q j := q.strictMono hij
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hc i)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hc j)
    have hne : v ≠ u := fun h' ↦ (ne_of_gt hm) (hv.symm.trans ((congrArg p h').trans hu))
    have hg := h v u hne
    rw [hu, hv, abs_of_pos (sub_pos.mpr hm)] at hg
    exact hg
  linarith only [(gap 0 1 (by decide)).1, (gap 1 2 (by decide)).1,
    (gap 2 3 (by decide)).1, (gap 3 4 (by decide)).1, (gap 4 5 (by decide)).1,
    (gap 0 5 (by decide)).2]

/-- If the inner currents are yᵢ, then the spokes carry yᵢ − yᵢ₋₂.
The quantities xᵢ + yᵢ − yᵢ₋₁ alternate in sign on an odd cycle,
so the outer currents xᵢ are yᵢ₋₁ − yᵢ. -/
private theorem differences (φ : Fin 15 → Fin 2 → ℝ) (h : pSigma.IsFlow φ) :
    (∀ i, φ (outer i) 0 = φ (inner (i - 1)) 0 - φ (inner i) 0) ∧
    (∀ i, φ (spoke i) 0 = φ (inner i) 0 - φ (inner (i - 2)) 0) := by
  obtain ⟨ha, hb⟩ := (vertexLaws φ h.ends).mp h.vertex
  let d := fun i ↦ φ (outer i) 0 + φ (inner i) 0 - φ (inner (i - 1)) 0
  have alt (i : Fin 5) : d i + d (i - 1) = 0 := by
    have eq : ∀ j : Fin 5, j - 1 - 1 = j - 2 := by decide
    unfold d
    rw [eq]
    linarith only [ha i, hb i]
  have zero (i : Fin 5) : d i = 0 := by
    have eq : ∀ j : Fin 5, j - 1 - 1 - 1 - 1 - 1 = j := by decide
    have last := alt (i - 1 - 1 - 1 - 1)
    rw [eq] at last
    linarith only [alt i, alt (i - 1), alt (i - 1 - 1), alt (i - 1 - 1 - 1), last]
  constructor
  · intro i
    have hz := zero i
    unfold d at hz
    linarith only [hz]
  · intro i
    linarith only [hb i]

/-- Every pair of points among 0 and the five inner currents has an edge
whose absolute value equals their distance. -/
theorem six_le (r : ℝ) (h : pSigma.HasCircularFlow r) : 6 ≤ r := by
  obtain ⟨-, φ, hf, hb⟩ := h
  obtain ⟨ho, hs⟩ := differences φ hf
  let y := fun i ↦ φ (inner i) 0
  let ok := fun t : ℝ ↦ 1 ≤ |t| ∧ |t| ≤ r - 1
  have rev (x z : ℝ) (hz : ok (x - z)) : ok (z - x) := by
    unfold ok at *
    rwa [abs_sub_comm]
  have adj (i : Fin 5) : ok (y i - y (i - 1)) := by
    apply rev
    unfold y
    rw [← ho i]
    exact hb _
  have star (i : Fin 5) : ok (y i - y (i - 2)) := by
    unfold y
    rw [← hs i]
    exact hb _
  apply span (Fin.cons (0 : ℝ) y)
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact fun h' ↦ (h' rfl).elim
  · intro _
    simp only [Fin.cons_zero, Fin.cons_succ, zero_sub, abs_neg]
    exact hb _
  · intro _
    simp only [Fin.cons_zero, Fin.cons_succ, sub_zero]
    exact hb _
  · rename_i i j
    intro hne
    simp only [Fin.cons_succ]
    have cases : ∀ u v : Fin 5, u ≠ v → v = u - 1 ∨ v = u - 2 ∨ u = v - 1 ∨ u = v - 2 :=
      by decide
    rcases cases i j (fun h' ↦ hne (congrArg Fin.succ h')) with e | e | e | e
    · rw [e]
      exact adj i
    · rw [e]
      exact star i
    · rw [e]
      exact rev _ _ (adj j)
    · rw [e]
      exact rev _ _ (star j)

/-- For the reverse inequality take the inner currents to be 1, 2, 3, 4, 5.
The first five entries are the negative rim and the next five the spokes. -/
theorem six_flow : pSigma.HasNZFlow 6 := by
  let z : Fin 15 → ℤ := ![4, -1, -1, -1, -1, -3, -3, 2, 2, 2, 1, 2, 3, 4, 5]
  let φ : Fin 15 → Fin 2 → ℝ := fun e j ↦
    if j = 0 then z e else -(pSigma.sgn e) * (z e : ℝ)
  have he (e : Fin 15) : φ e 1 = -(pSigma.sgn e) * φ e 0 := by simp [φ]
  refine ⟨by decide, φ, ⟨he, (vertexLaws φ he).mpr ?_⟩, ?_⟩
  · have ha : ∀ i, z (outer i) + (z (outer (i - 1)) + z (spoke i)) = 0 := by decide
    have hb : ∀ i, z (inner i) + (-z (inner (i - 2)) + -z (spoke i)) = 0 := by decide
    constructor
    · intro i
      simp only [φ, ↓reduceIte]
      exact_mod_cast ha i
    · intro i
      simp only [φ, ↓reduceIte]
      exact_mod_cast hb i
  · intro e
    have bound : ∀ j, 1 ≤ |z j| ∧ |z j| ≤ 5 := by decide
    refine ⟨⟨z e, rfl⟩, ?_⟩
    simp only [φ, ↓reduceIte]
    norm_num
    exact_mod_cast bound e

private theorem toCircular (k : ℕ) (h : pSigma.HasNZFlow k) :
    pSigma.HasCircularFlow k := by
  obtain ⟨hk, φ, hf, hb⟩ := h
  exact ⟨by exact_mod_cast hk, φ, hf, fun e ↦ (hb e).2⟩

end PetersenNumbers

open PetersenNumbers

/-- The signed Petersen graph with one negative pentagon has flow number
and circular flow number both equal to six. -/
theorem petersenNumbers : pSigma.IsFlowNumber 6 ∧ pSigma.IsCircularFlowNumber 6 := by
  have circ : pSigma.HasCircularFlow 6 := by
    simpa using toCircular 6 six_flow
  constructor
  · refine ⟨six_flow, ?_⟩
    intro k hk
    have h := six_le k (toCircular k hk)
    exact_mod_cast h
  · exact ⟨fun r hr ↦ six_le r hr, fun _ h ↦ h circ⟩

end GraphPuzzles.SignedPermutationSnarks
