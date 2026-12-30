module

public import GraphPuzzles.NineHalves.S2DistMain
public import GraphPuzzles.NineHalves.S4Statements

@[expose] public section

/-! # Parity at an inactive label -/

namespace GraphPuzzles
namespace NineHalves
namespace S4Par

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- Adjacency to `t`, in terms of the successor and the predecessor of `t`. -/
theorem adj_iff (c : Bool) (t u : Fin n) : F.Adj c t u ↔ u = F.succ c t ∨ u = F.pred c t := by
  rw [Frame.Adj, S2Dist.succ_eq_iff F c (u := u) (v := t), eq_comm (a := F.succ c t)]

theorem pathDist_succ (c : Bool) (t u : Fin n) :
    F.pathDist c t (F.succ c t) u = F.dist c u t := by
  simp only [Frame.pathDist, ↓reduceIte]

theorem pathDist_pred (hn : 3 ≤ n) (c : Bool) (t u : Fin n) :
    F.pathDist c t (F.pred c t) u = F.dist c t u := by
  simp only [Frame.pathDist, S2Dist.succ_ne_pred F c hn t, ↓reduceIte]

/-- The label `t` is active if and only if one of its four choices is admissible. -/
theorem isActive_iff (hn : 3 ≤ n) (t : Fin n) : F.IsActive t ↔
    (Even (F.dist false (F.succ true t) t) ∧ Even (F.dist true (F.succ false t) t)) ∨
    (Even (F.dist false t (F.succ true t)) ∧ Even (F.dist true (F.pred false t) t)) ∨
    (Even (F.dist false (F.pred true t) t) ∧ Even (F.dist true t (F.succ false t))) ∨
    (Even (F.dist false t (F.pred true t)) ∧ Even (F.dist true t (F.pred false t))) := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
    rw [adj_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [Frame.IsAdmissible, pathDist_succ, pathDist_pred F hn] at h <;> tauto
  · have hs (c : Bool) : F.Adj c t (F.succ c t) := (adj_iff F c t _).2 (.inl rfl)
    have hp (c : Bool) : F.Adj c t (F.pred c t) := (adj_iff F c t _).2 (.inr rfl)
    rintro (h | h | h | h)
    · exact ⟨_, _, ⟨hs true, hs false⟩, by
        simpa only [Frame.IsAdmissible, pathDist_succ] using h⟩
    · exact ⟨_, _, ⟨hs true, hp false⟩, by
        simpa only [Frame.IsAdmissible, pathDist_succ, pathDist_pred F hn] using h⟩
    · exact ⟨_, _, ⟨hp true, hs false⟩, by
        simpa only [Frame.IsAdmissible, pathDist_succ, pathDist_pred F hn] using h⟩
    · exact ⟨_, _, ⟨hp true, hp false⟩, by
        simpa only [Frame.IsAdmissible, pathDist_pred F hn] using h⟩

/-- The parity rule for all frames with an odd number `n ≥ 3` of labels. -/
theorem not_isActive_iff (hn : 3 ≤ n) (hodd : Odd n) (t : Fin n) : ¬ F.IsActive t ↔
    F.dist false t (F.succ true t) % 2 = F.dist false (F.pred true t) t % 2 ∧
    F.dist true t (F.succ false t) % 2 = F.dist true (F.pred false t) t % 2 ∧
    F.dist false t (F.succ true t) % 2 ≠ F.dist true t (F.succ false t) % 2 := by
  have h2 : 2 ≤ n := by omega
  have h1 := S2Dist.dist_add_dist F false (S2Dist.succ_ne F true h2 t)
  have h3 := S2Dist.dist_add_dist F false (S2Dist.pred_ne F true h2 t)
  have h4 := S2Dist.dist_add_dist F true (S2Dist.succ_ne F false h2 t)
  have h5 := S2Dist.dist_add_dist F true (S2Dist.pred_ne F false h2 t)
  rw [isActive_iff F hn]
  simp only [Nat.even_iff]
  rw [Nat.odd_iff] at hodd
  omega

/-- For `n = 1` the only label is active, and condition (iii) fails. -/
theorem isActive_of_one (hn : n = 1) (t : Fin n) : F.IsActive t := by
  have h0 (c : Bool) (u v : Fin n) : F.dist c u v = 0 := by
    have := S2Dist.dist_lt F c u v
    omega
  have hs (c : Bool) : F.succ c t = t := ((S2Dist.dist_eq_zero F c _ _).1 (h0 c t _)).symm
  refine ⟨t, t, ⟨.inl (hs true), .inl (hs false)⟩, ?_, ?_⟩ <;>
    simp [Frame.pathDist, h0]

/-- The same statement without a hypothesis: the case `n = 1`, which v1 Lemma 2.2 excludes, is
checked directly. -/
theorem acParity_unconditional : AcParityStatement := fun n _ F _ hodd t ↦ by
  by_cases hn : n = 1
  · have h1 := S2Dist.dist_lt F false t (F.succ true t)
    have h2 := S2Dist.dist_lt F true t (F.succ false t)
    exact ⟨fun h ↦ absurd (isActive_of_one F hn t) h, fun h ↦ absurd h.2.2 (by omega)⟩
  · refine not_isActive_iff F ?_ hodd t
    rw [Nat.odd_iff] at hodd
    omega

end S4Par
end NineHalves
end GraphPuzzles
