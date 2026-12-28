module

public import GraphPuzzles.SignedFlowSix.Statements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Vertex sums in frames and rings

`SG.sumAt` as an iterated sum, and its values for `frame P Q` and `ring k P` at each kind of
vertex: the sum of the part plus the contributions of the new edges.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Piece

open LoopMultigraph

theorem sumAt_eq (S : SG) (φ : S.E → Fin 2 → ℝ) (v : S.V) :
    S.sumAt φ v = ∑ e, ∑ i, if S.graph.endAt e i = v then φ e i else 0 := by
  unfold SG.sumAt
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem frame_sumAt (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ)
    (v : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) :
    (frame P Q).S.sumAt φ v =
      (∑ j : Fin 7, ∑ i, if frameEnd P Q j i = v then φ (.inl j) i else 0) +
      ((∑ e : P.S.E, ∑ i, if (.inr (.inl (P.S.graph.endAt e i)) : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) = v
          then φ (.inr (.inl e)) i else 0) +
       (∑ e : Q.S.E, ∑ i, if (.inr (.inr (Q.S.graph.endAt e i)) : Fin 4 ⊕ (P.S.V ⊕ Q.S.V)) = v
          then φ (.inr (.inr e)) i else 0)) := by
  refine (sumAt_eq (frame P Q).S φ v).trans ((Fintype.sum_sum_type _).trans ?_)
  congr 1
  exact Fintype.sum_sum_type _

theorem frame_sumAt_s (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) :
    (frame P Q).S.sumAt φ (.inl 0) = φ (.inl 0) 0 + φ (.inl 1) 0 := by
  rw [frame_sumAt]
  simp [Fin.sum_univ_succ, frameEnd]

theorem frame_sumAt_p (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) :
    (frame P Q).S.sumAt φ (.inl 1) = φ (.inl 0) 1 + φ (.inl 2) 0 + φ (.inl 4) 0 := by
  rw [frame_sumAt]
  simp [Fin.sum_univ_succ, frameEnd, add_assoc]

theorem frame_sumAt_f (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) :
    (frame P Q).S.sumAt φ (.inl 2) = φ (.inl 2) 1 + φ (.inl 3) 1 := by
  rw [frame_sumAt]
  simp [Fin.sum_univ_succ, frameEnd]

theorem frame_sumAt_q (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) :
    (frame P Q).S.sumAt φ (.inl 3) = φ (.inl 1) 1 + φ (.inl 3) 0 + φ (.inl 6) 1 := by
  rw [frame_sumAt]
  simp [Fin.sum_univ_succ, frameEnd, add_assoc]

theorem frame_sumAt_left (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) (v : P.S.V) :
    (frame P Q).S.sumAt φ (.inr (.inl v)) =
      P.S.sumAt (fun e i ↦ φ (.inr (.inl e)) i) v +
        ((if v = P.s then φ (.inl 4) 1 else 0) + (if v = P.f then φ (.inl 5) 0 else 0)) := by
  rw [frame_sumAt, sumAt_eq]
  simp [Fin.sum_univ_succ, frameEnd, eq_comm (a := v)]
  ring

theorem frame_sumAt_right (P Q : TT) (φ : Fin 7 ⊕ (P.S.E ⊕ Q.S.E) → Fin 2 → ℝ) (v : Q.S.V) :
    (frame P Q).S.sumAt φ (.inr (.inr v)) =
      Q.S.sumAt (fun e i ↦ φ (.inr (.inr e)) i) v +
        ((if v = Q.s then φ (.inl 5) 1 else 0) + (if v = Q.f then φ (.inl 6) 0 else 0)) := by
  rw [frame_sumAt, sumAt_eq]
  simp [Fin.sum_univ_succ, frameEnd, eq_comm (a := v)]
  ring

theorem ring_part_sum {k : ℕ} (P : Fin k → TT) (φ : (ring k P).E → Fin 2 → ℝ) (i : Fin k)
    (v : (P i).S.V) :
    (∑ e : (Σ i : Fin k, (P i).S.E), ∑ j,
      if (⟨e.1, (P e.1).S.graph.endAt e.2 j⟩ : Σ i : Fin k, (P i).S.V) = ⟨i, v⟩
        then φ (.inl e) j else 0) =
      (P i).S.sumAt (fun e j ↦ φ (.inl ⟨i, e⟩) j) v := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i, sumAt_eq]
  · simp
  · intro i' _ hne
    simp [hne]
  · simp

theorem ring_sumAt {k : ℕ} (P : Fin k → TT) (φ : (ring k P).E → Fin 2 → ℝ) (i : Fin k)
    (v : (P i).S.V) :
    (ring k P).sumAt φ ⟨i, v⟩ =
      (P i).S.sumAt (fun e j ↦ φ (.inl ⟨i, e⟩) j) v +
        ((if v = (P i).f then φ (.inr i) 0 else 0) +
         (if v = (P i).s then φ (.inr ((finRotate k).symm i)) 1 else 0)) := by
  refine (sumAt_eq (ring k P) φ ⟨i, v⟩).trans ((Fintype.sum_sum_type _).trans ?_)
  refine congrArg₂ (· + ·) (ring_part_sum P φ i v) ?_
  refine (Finset.sum_congr rfl fun i' _ ↦ Fin.sum_univ_two _).trans
    (Finset.sum_add_distrib.trans ?_)
  have A : (∑ i' : Fin k, if (⟨i', (P i').f⟩ : Σ i : Fin k, (P i).S.V) = ⟨i, v⟩
      then φ (.inr i') 0 else 0) = if v = (P i).f then φ (.inr i) 0 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [eq_comm (a := v)]
    · intro i' _ hne
      simp [hne]
    · simp
  have B : (∑ i' : Fin k,
      if (⟨finRotate k i', (P (finRotate k i')).s⟩ : Σ i : Fin k, (P i).S.V) = ⟨i, v⟩
        then φ (.inr i') 1 else 0) =
      if v = (P i).s then φ (.inr ((finRotate k).symm i)) 1 else 0 := by
    rw [Finset.sum_eq_single ((finRotate k).symm i)]
    · have h : ∀ i' : Fin k, i' = i →
          ((⟨i', (P i').s⟩ : Σ i : Fin k, (P i).S.V) = ⟨i, v⟩ ↔ v = (P i).s) := by
        rintro _ rfl
        simp [eq_comm (a := v)]
      exact if_congr (h _ (Equiv.apply_symm_apply _ _)) rfl rfl
    · intro i' _ hne
      refine ite_eq_right fun h ↦ hne ?_
      rw [← (Sigma.mk.inj h).1, Equiv.symm_apply_apply]
    · simp
  exact congrArg₂ (· + ·) A B

end Piece
end SignedFlowSix
end GraphPuzzles
