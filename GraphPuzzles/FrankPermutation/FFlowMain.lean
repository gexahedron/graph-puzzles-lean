module

public import GraphPuzzles.FrankPermutation.FrankStatements
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Weights and divergences of signed edge assignments

* `outWeightStatement`: the identities for weights and divergences, with Lemma 2.6(ii);
* `flowStatement`: Lemma 2.6 (i) and (iii);
* `weightsStatement`: Lemma 2.7;
* `unitLocalStatement`: a unit arc of a cubic graph passes the local test where the divergence is
  zero.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FFlow

open LoopMultigraph Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- The tail, the head and the weight of an edge, by the sign of its value. -/
theorem ends_cases (G : LoopMultigraph V E) (w : E → ℤ) (e : E) :
    (0 ≤ w e ∧ tail G (orientationOf w) e = G.endAt e 0 ∧
      head G (orientationOf w) e = G.endAt e 1 ∧ |w e| = w e) ∨
    (w e < 0 ∧ tail G (orientationOf w) e = G.endAt e 1 ∧
      head G (orientationOf w) e = G.endAt e 0 ∧ |w e| = -w e) := by
  by_cases h : w e < 0
  · refine Or.inr ⟨h, ?_, ?_, abs_of_neg h⟩ <;> simp only [tail, head, orientationOf, h, ↓reduceIte]
    rfl
  · refine Or.inl ⟨not_lt.1 h, ?_, ?_, abs_of_nonneg (not_lt.1 h)⟩ <;>
      simp only [tail, head, orientationOf, h, ↓reduceIte]
    rfl

variable [DecidableEq V]

/-- The weight leaving `X` is the total weight of the exits of `X`. -/
theorem outWeight_eq (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    outWeight G w X = ∑ e, if tail G (orientationOf w) e ∈ X ∧ head G (orientationOf w) e ∉ X
      then |w e| else 0 := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases ends_cases G w e with ⟨h, ht, hh, ha⟩ | ⟨h, ht, hh, ha⟩ <;> rw [ht, hh, ha]
  · rw [max_eq_left h, max_eq_right (by omega : -w e ≤ 0)]
    simp
  · rw [max_eq_right h.le, max_eq_left (by omega : 0 ≤ -w e)]
    simp

/-- The divergence is the weight of the arcs leaving `v` minus that of the arcs entering `v`. -/
theorem divergence_eq (G : LoopMultigraph V E) (w : E → ℤ) (v : V) :
    divergence G w v = ∑ e, ((if tail G (orientationOf w) e = v then |w e| else 0) -
      if head G (orientationOf w) e = v then |w e| else 0) := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases ends_cases G w e with ⟨h, ht, hh, ha⟩ | ⟨h, ht, hh, ha⟩ <;> rw [ht, hh, ha]
  split_ifs <;> ring

theorem crosses_iff (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) (e : E) :
    Crosses G X e ↔
      (tail G (orientationOf w) e ∈ X ∧ head G (orientationOf w) e ∉ X) ∨
        (tail G (orientationOf w) e ∉ X ∧ head G (orientationOf w) e ∈ X) := by
  unfold Crosses
  rcases ends_cases G w e with ⟨_, ht, hh, _⟩ | ⟨_, ht, hh, _⟩ <;> rw [ht, hh]
  tauto

theorem outWeight_nonneg (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    0 ≤ outWeight G w X := by
  rw [outWeight_eq]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem outWeight_sub (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    outWeight G w X - outWeight G w Xᶜ = ∑ v ∈ X, divergence G w v := by
  simp only [divergence_eq]
  rw [Finset.sum_comm, outWeight_eq, outWeight_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_compl, not_not]
  by_cases h1 : tail G (orientationOf w) e ∈ X <;> by_cases h2 : head G (orientationOf w) e ∈ X <;>
    simp [h1, h2]

theorem cutCard_le (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) (hw : ∀ e, w e ≠ 0) :
    (cutCard G X : ℤ) ≤ outWeight G w X + outWeight G w Xᶜ := by
  rw [outWeight_eq, outWeight_eq, ← Finset.sum_add_distrib, cutCard, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h := Int.one_le_abs (hw e)
  simp only [crosses_iff G w X e, Finset.mem_compl, not_not]
  by_cases h1 : tail G (orientationOf w) e ∈ X <;> by_cases h2 : head G (orientationOf w) e ∈ X <;>
    simp [h1, h2, h]

theorem outWeight_of_only (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) (e : E)
    (he : IsOnlyExit G (orientationOf w) X e) : outWeight G w X = |w e| := by
  rw [outWeight_eq, Finset.sum_eq_single e]
  · exact ite_eq_left_of_eq_true _ _ (eq_true he.1)
  · intro e' _ hne
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (he.2 e' h))
  · exact fun h ↦ absurd (Finset.mem_univ e) h

theorem outWeight_of_none (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V)
    (h : ¬ ∃ e, IsExit G (orientationOf w) X e) : outWeight G w X = 0 := by
  rw [outWeight_eq]
  exact Finset.sum_eq_zero fun e _ ↦
    ite_eq_right_of_eq_false _ _ (eq_false fun he ↦ h ⟨e, he⟩)

theorem outWeightStatement : OutWeightStatement.{u, v} := by
  intro V E _ _ _ _ G w X
  refine ⟨outWeight_nonneg G w X, outWeight_sub G w X, cutCard_le G w X, fun _ e he ↦ ?_⟩
  have h1 := outWeight_of_only G w X e he
  have h2 := outWeight_sub G w X
  exact ⟨h1, by omega⟩

theorem flowStatement (hexit : StrongExitStatement.{u, v}) : FlowStatement.{u, v} := by
  intro V E _ _ _ _ G w h3 hw
  obtain ⟨hstrong, hdel⟩ := hexit V E G (orientationOf w)
  have hcut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 3 ≤ cutCard G X := by
    intro X hX hX'
    refine h3 X hX ?_
    by_contra hcon
    push Not at hcon
    exact hX' (Finset.eq_univ_iff_forall.2 hcon)
  have hi : (∀ X : Finset V, |∑ v ∈ X, divergence G w v| ≤ 2) →
      IsStrong G (orientationOf w) := by
    intro hdiv
    refine hstrong.2 fun X hX hX' ↦ ?_
    by_contra hno
    have h1 := outWeight_of_none G w X hno
    have h2 := outWeight_sub G w X
    have h4 := cutCard_le G w X hw
    have h5 := hcut X hX hX'
    have h6 := (abs_le.1 (hdiv X)).1
    omega
  refine ⟨hi, fun hzero ↦ ?_⟩
  have hs : IsStrong G (orientationOf w) := hi fun X ↦ by
    rw [Finset.sum_eq_zero fun v _ ↦ hzero v]; norm_num
  refine ⟨hs, fun e he ↦ (hdel e).2 fun X hX hX' ↦ ?_⟩
  by_contra hno
  have honly : ∀ e', IsExit G (orientationOf w) X e' → e' = e := fun e' he' ↦ by
    by_contra hne
    exact hno ⟨e', hne, he'⟩
  obtain ⟨e₀, he₀⟩ := hstrong.1 hs X hX hX'
  have hex : IsExit G (orientationOf w) X e := honly e₀ he₀ ▸ he₀
  have h1 := outWeight_of_only G w X e ⟨hex, honly⟩
  have h2 := outWeight_sub G w X
  rw [Finset.sum_eq_zero fun v _ ↦ hzero v] at h2
  have h4 := cutCard_le G w X hw
  have h5 := hcut X hX hX'
  omega

theorem weightsStatement : WeightsStatement := by
  intro F U hF hU h
  rcases hF with rfl | rfl | rfl <;> rcases hU with rfl | rfl | rfl <;>
    first | exact absurd h (by decide) | norm_num

/-- In a cubic graph three arc ends, tails and heads together, lie at every vertex. -/
theorem arc_ends (G : LoopMultigraph V E) (w : E → ℤ) (v : V) :
    G.degree v = ∑ e, ((if tail G (orientationOf w) e = v then 1 else 0) +
      if head G (orientationOf w) e = v then 1 else 0) := by
  rw [Forest.degree_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases ends_cases G w e with ⟨_, ht, hh, _⟩ | ⟨_, ht, hh, _⟩ <;> rw [ht, hh]
  exact Nat.add_comm _ _

/-- The common counting argument: `p` marks the arcs at one side of a vertex, `q` those at the
other side. If `e` is the only arc marked by `p`, has weight one, and there are three marks, then
the two weights differ. -/
theorem count_ne (w : E → ℤ) (hw : ∀ e, w e ≠ 0) (p q : E → Prop) [DecidablePred p]
    [DecidablePred q] (h3 : ∑ e, ((if p e then 1 else 0) + if q e then 1 else 0) = 3) (e : E)
    (he : |w e| = 1) (hp : p e) (honly : ∀ e', p e' → e' = e) :
    ∑ e', (if p e' then |w e'| else 0) < ∑ e', if q e' then |w e'| else 0 := by
  have hone : ∀ f : E → ℤ, ∑ e', (if p e' then f e' else 0) = f e := fun f ↦ by
    rw [Finset.sum_eq_single e]
    · exact ite_eq_left_of_eq_true _ _ (eq_true hp)
    · intro e' _ hne
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne (honly e' h))
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  have h3' : ∑ e', (if p e' then (1 : ℤ) else 0) + ∑ e', (if q e' then (1 : ℤ) else 0) = 3 := by
    rw [← Finset.sum_add_distrib]
    exact_mod_cast h3
  have hle : ∑ e', (if q e' then (1 : ℤ) else 0) ≤ ∑ e', if q e' then |w e'| else 0 := by
    refine Finset.sum_le_sum fun e' _ ↦ ?_
    split_ifs
    · exact Int.one_le_abs (hw e')
    · exact le_rfl
  have h1 := hone fun _ ↦ 1
  have h2 := hone fun e' ↦ |w e'|
  omega

theorem unitLocalStatement : UnitLocalStatement.{u, v} := by
  intro V E _ _ _ _ G w hdeg hw e he
  have h3 := fun v ↦ (arc_ends G w v).symm.trans (hdeg v)
  constructor
  · intro hdiv
    by_contra hno
    have hlt := count_ne w hw _ _ (h3 (tail G (orientationOf w) e)) e he rfl fun e' h ↦ by
      by_contra hne
      exact hno ⟨e', hne, h⟩
    rw [divergence_eq, Finset.sum_sub_distrib] at hdiv
    omega
  · intro hdiv
    by_contra hno
    have h3' := h3 (head G (orientationOf w) e)
    simp only [Nat.add_comm (if tail G (orientationOf w) _ = _ then 1 else 0)] at h3'
    have hlt := count_ne w hw _ _ h3' e he rfl fun e' h ↦ by
      by_contra hne
      exact hno ⟨e', hne, h⟩
    rw [divergence_eq, Finset.sum_sub_distrib] at hdiv
    omega

end FFlow
end FrankPermutation
end GraphPuzzles
