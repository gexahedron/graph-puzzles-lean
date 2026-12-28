module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.FiveFlowOddness.IsoBasic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Two marks: values of a signed assignment at a vertex, and only exits

`ov G w e v` is the value of `w` on `e` in the direction leaving `v` (zero if `e` has no end at
`v`); the divergence is its sum over the edges. For a graph without loops the arc of `e` leaves
`v` if this value is positive and enters `v` if it is negative. If the arc of `e` is the only exit
of `X`, the weight entering `X` is the total weight of the other edges of the cut.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMarks

open LoopMultigraph Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The value of `w` on `e` in the direction leaving `v`. -/
def ov (G : LoopMultigraph V E) (w : E → ℤ) (e : E) (v : V) : ℤ :=
  (if G.endAt e 0 = v then w e else 0) - (if G.endAt e 1 = v then w e else 0)

omit [DecidableEq E] in
theorem div_eq (w : E → ℤ) (v : V) : divergence G w v = ∑ e, ov G w e v := rfl

omit [DecidableEq E] in
theorem tail_iff (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {w : E → ℤ} {e : E} (hw : w e ≠ 0) (v : V) :
    tail G (orientationOf w) e = v ↔ 0 < ov G w e v := by
  have h := hl e
  unfold tail orientationOf ov
  by_cases hn : w e < 0
  · simp only [hn, ↓reduceIte]
    by_cases h1 : G.endAt e 1 = v
    · have h0 : G.endAt e 0 ≠ v := fun h0 ↦ h (h0.trans h1.symm)
      simp only [h1, h0, ↓reduceIte, true_iff]; omega
    · simp only [h1, ↓reduceIte, false_iff]; split_ifs <;> omega
  · simp only [hn, ↓reduceIte]
    by_cases h0 : G.endAt e 0 = v
    · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h (h0.trans h1.symm)
      simp only [h1, h0, ↓reduceIte, true_iff]; omega
    · simp only [h0, ↓reduceIte, false_iff]; split_ifs <;> omega

omit [DecidableEq E] in
theorem head_iff (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {w : E → ℤ} {e : E} (hw : w e ≠ 0) (v : V) :
    head G (orientationOf w) e = v ↔ ov G w e v < 0 := by
  have h := hl e
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  unfold head orientationOf ov
  by_cases hn : w e < 0
  · simp only [hn, ↓reduceIte, r1]
    by_cases h0 : G.endAt e 0 = v
    · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h (h0.trans h1.symm)
      simp only [h1, h0, ↓reduceIte, true_iff]; omega
    · simp only [h0, ↓reduceIte, false_iff]; split_ifs <;> omega
  · simp only [hn, ↓reduceIte, r0]
    by_cases h1 : G.endAt e 1 = v
    · have h0 : G.endAt e 0 ≠ v := fun h0 ↦ h (h0.trans h1.symm)
      simp only [h1, h0, ↓reduceIte, true_iff]; omega
    · simp only [h1, ↓reduceIte, false_iff]; split_ifs <;> omega

omit [DecidableEq E] in
theorem leaves_ov (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {w : E → ℤ} {e : E} {v : V}
    (h : Leaves G w e v) : 0 < ov G w e v := by
  have h' := hl e
  unfold ov
  rcases h with ⟨h0, hw⟩ | ⟨h1, hw⟩
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega
  · have h0 : G.endAt e 0 ≠ v := fun h0 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega

omit [DecidableEq E] in
theorem enters_ov (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {w : E → ℤ} {e : E} {v : V}
    (h : Enters G w e v) : ov G w e v < 0 := by
  have h' := hl e
  unfold ov
  rcases h with ⟨h1, hw⟩ | ⟨h0, hw⟩
  · have h0 : G.endAt e 0 ≠ v := fun h0 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega

omit [DecidableEq E] in
/-- The two ends of an edge see opposite values. -/
theorem ov_joins (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (w : E → ℤ) {e : E} {x y : V}
    (h : RemovableCircuits.Bridge.Joins G e x y) : ov G w e x = - ov G w e y := by
  have h' := hl e
  unfold ov
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h', h'.symm]

omit [DecidableEq E] in
theorem ov_fOf (F U : E → ℤ) (e : E) (v : V) :
    ov G (fOf F U) e v = ov G F e v + 2 * ov G U e v := by
  unfold ov fOf; split_ifs <;> ring

omit [DecidableEq E] in
theorem ov_gOf (F U : E → ℤ) (e : E) (v : V) :
    ov G (gOf F U) e v = 2 * ov G F e v - ov G U e v := by
  unfold ov gOf; split_ifs <;> ring

omit [DecidableEq E] in
theorem div_fOf (F U : E → ℤ) (v : V) :
    divergence G (fOf F U) v = divergence G F v + 2 * divergence G U v := by
  simp only [div_eq, ov_fOf, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq E] in
theorem div_gOf (F U : E → ℤ) (v : V) :
    divergence G (gOf F U) v = 2 * divergence G F v - divergence G U v := by
  simp only [div_eq, ov_gOf, Finset.sum_sub_distrib, Finset.mul_sum]

omit [DecidableEq E] in
/-- If `w` vanishes on the cut of `X`, its divergences over `X` have the sum zero. -/
theorem sum_div_eq_zero {w : E → ℤ} {X : Finset V} (h : ∀ e, Crosses G X e → w e = 0) :
    ∑ v ∈ X, divergence G w v = 0 := by
  simp only [div_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have he := h e
  unfold ov
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  unfold Crosses at he
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1] at he ⊢ <;>
    exact he

/-- If the arc of `e` is the only exit of `X`, the weight entering `X` is the total weight of the
other edges of the cut. -/
theorem outWeight_compl {w : E → ℤ} {X : Finset V} {e : E}
    (h : IsOnlyExit G (orientationOf w) X e) :
    outWeight G w Xᶜ = ∑ e' ∈ (Finset.univ.filter (Crosses G X)).erase e, |w e'| := by
  have hs : (Finset.univ.filter (Crosses G X)).erase e =
      Finset.univ.filter fun e' ↦ e' ≠ e ∧ Crosses G X e' := by
    ext e'; simp
  rw [hs, Finset.sum_filter]
  unfold outWeight
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hx : IsExit G (orientationOf w) X e' ↔ e' = e :=
    ⟨h.2 e', fun he ↦ he ▸ h.1⟩
  unfold IsExit tail head orientationOf at hx
  simp only [Finset.mem_compl, not_not, Crosses]
  by_cases h0 : G.endAt e' 0 ∈ X <;> by_cases h1 : G.endAt e' 1 ∈ X <;>
    by_cases hw : w e' < 0 <;> simp [h0, h1, hw, r0, r1] at hx ⊢ <;> simp [hx]
  · rw [abs_of_neg hw]; omega
  · subst hx; omega
  · subst hx; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- An arc of a strong orientation that is not deletable is the only exit of some set. -/
theorem exists_onlyExit (hse : StrongExitStatement.{u, v}) {o : Orientation E} (hs : IsStrong G o)
    {e : E} (h : ¬ IsDeletable G o e) : ∃ X : Finset V, IsOnlyExit G o X e := by
  obtain ⟨h1, h2⟩ := hse V E G o
  rw [h2 e] at h
  push Not at h
  obtain ⟨X, hX, hX', h⟩ := h
  obtain ⟨e', he'⟩ := h1.1 hs X hX hX'
  have hall : ∀ e'', IsExit G o X e'' → e'' = e := fun e'' h'' ↦ by
    by_contra hne
    exact h e'' hne h''
  exact ⟨X, hall e' he' ▸ he', hall⟩

omit [DecidableEq E] in
/-- The local test in terms of the values at the vertices. -/
theorem passes_of (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {w : E → ℤ} (hw : ∀ e, w e ≠ 0) {e : E}
    (h1 : ∀ v, 0 < ov G w e v → ∃ e', e' ≠ e ∧ 0 < ov G w e' v)
    (h2 : ∀ v, ov G w e v < 0 → ∃ e', e' ≠ e ∧ ov G w e' v < 0) :
    PassesLocal G (orientationOf w) e := by
  constructor
  · obtain ⟨e', hne, h⟩ := h1 _ ((tail_iff hl (hw e) _).1 rfl)
    exact ⟨e', hne, (tail_iff hl (hw e') _).2 h⟩
  · obtain ⟨e', hne, h⟩ := h2 _ ((head_iff hl (hw e) _).1 rfl)
    exact ⟨e', hne, (head_iff hl (hw e') _).2 h⟩

omit [DecidableEq E] in
theorem abs_ov (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (w : E → ℤ) {e : E} {v : V}
    (h : ov G w e v ≠ 0) : |ov G w e v| = |w e| := by
  have h' := hl e
  unfold ov at h ⊢
  by_cases h0 : G.endAt e 0 = v
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h' (h0.trans h1.symm)
    simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = v
    · simp [h0, h1]
    · simp [h0, h1] at h

end FMarks
end FrankPermutation
end GraphPuzzles
