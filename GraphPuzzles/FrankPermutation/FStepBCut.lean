module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.Core.Tactics

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Lane `fstepb`: only exits and weights

General lemmas for the proof of Lemma 4.3 (`fr:twostep`): an arc that is not deletable is the only
exit of a set, the number of edges of a cut with a single exit is bounded by the weight entering,
and divergences of elementary assignments.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An arc of a strong orientation that is not deletable is the only exit of some set. -/
theorem exists_onlyExit (h : StrongExitStatement.{u, v}) (G : LoopMultigraph V E)
    (o : Orientation E) (hs : IsStrong G o) (e : E) (hd : ¬ IsDeletable G o e) :
    ∃ X, IsOnlyExit G o X e := by
  obtain ⟨h1, h2⟩ := h V E G o
  rw [h2 e] at hd
  push Not at hd
  obtain ⟨X, hX, hX', hall⟩ := hd
  obtain ⟨e', he'⟩ := h1.1 hs X hX hX'
  have key : ∀ e', IsExit G o X e' → e' = e := fun e' he' ↦ by
    by_contra hne
    exact hall e' hne he'
  exact ⟨X, key e' he' ▸ he', key⟩

/-- The arc of an edge with positive value. -/
theorem exit_pos {G : LoopMultigraph V E} {w : E → ℤ} {X : Finset V} {e : E} (h : 0 < w e) :
    IsExit G (orientationOf w) X e ↔ G.endAt e 0 ∈ X ∧ G.endAt e 1 ∉ X := by
  have : ¬ w e < 0 := by omega
  simp [IsExit, tail, head, orientationOf, this, Fin.rev]

/-- The arc of an edge with negative value. -/
theorem exit_neg {G : LoopMultigraph V E} {w : E → ℤ} {X : Finset V} {e : E} (h : w e < 0) :
    IsExit G (orientationOf w) X e ↔ G.endAt e 1 ∈ X ∧ G.endAt e 0 ∉ X := by
  simp [IsExit, tail, head, orientationOf, h, Fin.rev]

theorem tail_pos {G : LoopMultigraph V E} {w : E → ℤ} {e : E} (h : 0 < w e) :
    tail G (orientationOf w) e = G.endAt e 0 := by
  have : ¬ w e < 0 := by omega
  simp [tail, orientationOf, this]

theorem head_pos {G : LoopMultigraph V E} {w : E → ℤ} {e : E} (h : 0 < w e) :
    head G (orientationOf w) e = G.endAt e 1 := by
  have : ¬ w e < 0 := by omega
  simp [head, orientationOf, this, Fin.rev]

theorem tail_neg {G : LoopMultigraph V E} {w : E → ℤ} {e : E} (h : w e < 0) :
    tail G (orientationOf w) e = G.endAt e 1 := by
  simp [tail, orientationOf, h]

theorem head_neg {G : LoopMultigraph V E} {w : E → ℤ} {e : E} (h : w e < 0) :
    head G (orientationOf w) e = G.endAt e 0 := by
  simp [head, orientationOf, h, Fin.rev]

/-- The term of an edge in the weight entering `X`. -/
theorem enter_term {G : LoopMultigraph V E} {w : E → ℤ} {X : Finset V} {e : E}
    (hw : ∀ e, w e ≠ 0) (ho : IsOnlyExit G (orientationOf w) X e) (e' : E) :
    (if Crosses G X e' then |w e'| else 0) ≤
      (if e' = e then |w e| else 0) +
      ((if G.endAt e' 0 ∈ Xᶜ ∧ G.endAt e' 1 ∉ Xᶜ then max (w e') 0 else 0) +
        (if G.endAt e' 1 ∈ Xᶜ ∧ G.endAt e' 0 ∉ Xᶜ then max (-w e') 0 else 0)) := by
  by_cases hee : e' = e
  · subst hee
    simp only [↓reduceIte]
    have h1 := le_max_right (w e') 0
    have h2 := le_max_right (-w e') 0
    have h3 := abs_nonneg (w e')
    split_ifs <;> omega
  · have hne := ho.2 e'
    simp only [hee, imp_false] at hne
    simp only [hee, ↓reduceIte, Finset.mem_compl, not_not, Crosses]
    rcases lt_or_gt_of_ne (hw e') with h | h
    · rw [exit_neg h] at hne
      rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by omega : 0 ≤ -w e')]
      split_ifs <;> first | omega | tauto
    · rw [exit_pos h] at hne
      rw [abs_of_pos h, max_eq_left h.le, max_eq_right (by omega : -w e' ≤ 0)]
      split_ifs <;> first | omega | tauto

/-- If the arc of `e` is the only exit of `X`, the cut has at most one edge more than the weight
entering `X`. -/
theorem cutCard_le {G : LoopMultigraph V E} {w : E → ℤ} {X : Finset V} {e : E}
    (hw : ∀ e, w e ≠ 0) (ho : IsOnlyExit G (orientationOf w) X e) :
    (cutCard G X : ℤ) ≤ 1 + outWeight G w Xᶜ := by
  have h : (cutCard G X : ℤ) = ∑ e', if Crosses G X e' then (1 : ℤ) else 0 := by
    simp [cutCard]
  have h1 : (1 : ℤ) = ∑ e', if e' = e then (1 : ℤ) else 0 := by simp
  rw [h, h1, outWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e' _ ↦ ?_
  have ht := enter_term hw ho e'
  have h3 : 1 ≤ |w e'| := Int.one_le_abs (hw e')
  have h4 := le_max_right (w e') 0
  have h5 := le_max_right (-w e') 0
  by_cases hee : e' = e
  · simp only [hee, ↓reduceIte] at *
    split_ifs <;> omega
  · simp only [hee, ↓reduceIte] at *
    split_ifs at * <;> omega

/-- The same with an entrance `e₁` of larger weight. -/
theorem cutCard_add_le {G : LoopMultigraph V E} {w : E → ℤ} {X : Finset V} {e e₁ : E}
    (hw : ∀ e, w e ≠ 0) (ho : IsOnlyExit G (orientationOf w) X e) (hc : Crosses G X e₁)
    (hne : e₁ ≠ e) : (cutCard G X : ℤ) + |w e₁| ≤ 2 + outWeight G w Xᶜ := by
  have h : (cutCard G X : ℤ) = ∑ e', if Crosses G X e' then (1 : ℤ) else 0 := by
    simp [cutCard]
  have h1 : (1 : ℤ) = ∑ e', if e' = e then (1 : ℤ) else 0 := by simp
  have h2 : |w e₁| - 1 = ∑ e', if e' = e₁ then |w e₁| - 1 else 0 := by simp
  have key : (∑ e', if Crosses G X e' then (1 : ℤ) else 0) +
      (∑ e', if e' = e₁ then |w e₁| - 1 else 0) ≤
      (∑ e', if e' = e then (1 : ℤ) else 0) + outWeight G w Xᶜ := by
    rw [outWeight, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e' _ ↦ ?_
    have ht := enter_term hw ho e'
    have h3 : 1 ≤ |w e'| := Int.one_le_abs (hw e')
    have h4 := le_max_right (w e') 0
    have h5 := le_max_right (-w e') 0
    by_cases hee : e' = e
    · subst hee
      simp only [Ne.symm hne, ↓reduceIte] at *
      split_ifs <;> omega
    · by_cases he1 : e' = e₁
      · subst he1
        simp only [hee, hc, ↓reduceIte] at *
        omega
      · simp only [hee, he1, ↓reduceIte] at *
        split_ifs at * <;> omega
  rw [← h, ← h1, ← h2] at key
  omega

/-- The indicator of an edge. -/
def one (e₀ : E) (e : E) : ℤ := if e = e₀ then 1 else 0

theorem one_self (e₀ : E) : one e₀ e₀ = 1 := by simp [one]

theorem one_ne {e₀ e : E} (h : e ≠ e₀) : one e₀ e = 0 := by simp [one, h]

theorem div_one (G : LoopMultigraph V E) (e₀ : E) (v : V) : divergence G (one e₀) v =
    (if G.endAt e₀ 0 = v then 1 else 0) - if G.endAt e₀ 1 = v then 1 else 0 := by
  unfold divergence one
  rw [Finset.sum_eq_single e₀]
  · simp
  · intro e _ he
    simp [he]
  · simp

theorem sum_div_one (G : LoopMultigraph V E) (e₀ : E) (X : Finset V) :
    ∑ v ∈ X, divergence G (one e₀) v =
      (if G.endAt e₀ 0 ∈ X then 1 else 0) - if G.endAt e₀ 1 ∈ X then 1 else 0 := by
  simp [div_one, Finset.sum_sub_distrib]

/-- The divergence is linear. -/
theorem div_comb (G : LoopMultigraph V E) (a b c d : ℤ) (w₁ w₂ w₃ w₄ : E → ℤ) (v : V) :
    divergence G (fun e ↦ a * w₁ e + b * w₂ e + c * w₃ e + d * w₄ e) v =
      a * divergence G w₁ v + b * divergence G w₂ v + c * divergence G w₃ v +
        d * divergence G w₄ v := by
  unfold divergence
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- A property that holds at `i` and fails at `j` changes between `i` and `j`. -/
theorem exists_change {p : ℕ → Prop} {i j : ℕ} (hij : i ≤ j) (hi : p i) (hj : ¬ p j) :
    ∃ m, i ≤ m ∧ m < j ∧ p m ∧ ¬ p (m + 1) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ t, i + t ≤ j → p (i + t) := by
    intro t
    induction t with
    | zero => exact fun _ ↦ hi
    | succ t ih => exact fun h ↦ hcon (i + t) (by omega) (by omega) (ih (by omega))
  have h := key (j - i) (by omega)
  rw [Nat.add_sub_cancel' hij] at h
  exact hj h

end FStepB
end FrankPermutation
end GraphPuzzles
