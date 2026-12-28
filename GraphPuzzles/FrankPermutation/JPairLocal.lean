module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.RemovableCircuits.TaitColour
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The edges at a vertex of the model, and sums of divergences over a part of the block
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {n : ℕ}

/-- The rim edge that arrives at a vertex. -/
def inE (x : Bool × Fin n) : PEdge n := .inl (x.1, (finRotate n).symm x.2)

/-- The spoke at a vertex. -/
def spE (π : Equiv.Perm (Fin n)) (x : Bool × Fin n) : PEdge n := .inr (lab π x)

/-- The sign of the spoke at a vertex of the rim `b`. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

theorem rot_val (i : Fin n) : (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [Cover.finRotate_eq_sh]
  have := i.isLt
  simp only [sh]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem prv_val (i : Fin n) :
    ((finRotate n).symm i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  rw [Equiv.symm_apply_apply, rot_val]
  have := j.isLt
  by_cases h : j.val + 1 = n
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]

theorem div_perm (π : Equiv.Perm (Fin n)) (w : PEdge n → ℤ) (x : Bool × Fin n) :
    divergence (permGraph π) w x = w (.inl x) - w (inE x) + sg x.1 * w (spE π x) := by
  have key : ∀ e : PEdge n,
      ((if (permGraph π).endAt e 0 = x then w e else 0) -
        (if (permGraph π).endAt e 1 = x then w e else 0)) =
      (if e = Sum.inl x then w e else 0) - (if e = inE x then w e else 0) +
      (if e = spE π x then sg x.1 * w e else 0) := by
    obtain ⟨b, i⟩ := x
    rintro (⟨b', j⟩ | j)
    · change (if (b', j) = (b, i) then _ else _) - (if (b', finRotate n j) = (b, i) then _ else _)
        = _
      simp only [inE, spE, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, ite_false,
        Equiv.eq_symm_apply, add_zero]
    · change (if (false, j) = (b, i) then _ else _) - (if (true, π j) = (b, i) then _ else _) = _
      cases b <;> simp [lab, inE, spE, sg, Equiv.eq_symm_apply]
      split_ifs <;> simp
  unfold divergence
  rw [Finset.sum_congr rfl fun e _ ↦ key e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem deg_perm (π : Equiv.Perm (Fin n)) (S : Finset (PEdge n)) (x : Bool × Fin n) :
    (permGraph π).degreeIn S x = (if Sum.inl x ∈ S then 1 else 0) +
      (if inE x ∈ S then 1 else 0) + (if spE π x ∈ S then 1 else 0) :=
  Tait.degreeIn_eq π S x

/-- The sum of the divergences over a set `W` of vertices of the block, if only boundary edges
leave `W`. The positions `d`, `f`, `l` are the last one before the block, the first one and the
last one of the block. -/
theorem sum_div {k m : ℕ} (π : Equiv.Perm (Fin (k + m))) (hk : 0 < k) (hm : 0 < m)
    (d f l : Fin (k + m)) (hd : d.val + 1 = k) (hf : f.val = k) (hl : l.val + 1 = k + m)
    (w : PEdge (k + m) → ℤ) (W : Finset (Bool × Fin (k + m))) (hW : ∀ v ∈ W, k ≤ v.2.val)
    (h : ∀ e, w e ≠ 0 → (∀ b, e ≠ .inl (b, d)) → (∀ b, e ≠ .inl (b, l)) →
      ((permGraph π).endAt e 0 ∈ W ↔ (permGraph π).endAt e 1 ∈ W)) :
    ∑ v ∈ W, divergence (permGraph π) w v =
      ∑ b : Bool, ((if (b, l) ∈ W then w (.inl (b, l)) else 0) -
        (if (b, f) ∈ W then w (.inl (b, d)) else 0)) := by
  have e1 : ∑ v ∈ W, divergence (permGraph π) w v = ∑ e, ((if (permGraph π).endAt e 0 ∈ W
      then w e else 0) - (if (permGraph π).endAt e 1 ∈ W then w e else 0)) := by
    unfold divergence
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have e2 : ∀ e, (∀ b, e ≠ .inl (b, d)) → (∀ b, e ≠ .inl (b, l)) →
      ((if (permGraph π).endAt e 0 ∈ W then w e else 0) -
        (if (permGraph π).endAt e 1 ∈ W then w e else 0)) = 0 := by
    intro e h1 h2
    by_cases h0 : w e = 0
    · simp [h0]
    · simp only [h e h0 h1 h2, sub_self]
  rw [e1, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (k + m)))), add_zero]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hne : d ≠ l := fun h ↦ by have := congrArg Fin.val h; omega
    rw [Fintype.sum_eq_add d l hne]
    · have r1 : finRotate _ d = f := Fin.ext (by rw [rot_val]; split_ifs <;> omega)
      have r2 : (b, finRotate _ l) ∉ W := fun h ↦ by
        have := hW _ h
        simp only [rot_val, hl, ↓reduceIte] at this
        omega
      have r3 : (b, d) ∉ W := fun h ↦ by have := hW _ h; dsimp only at this; omega
      change ((if (b, d) ∈ W then _ else _) - (if (b, finRotate _ d) ∈ W then _ else _)) +
        ((if (b, l) ∈ W then _ else _) - (if (b, finRotate _ l) ∈ W then _ else _)) = _
      simp only [r1, r2, r3, ↓reduceIte]
      ring
    · rintro i ⟨h1, h2⟩
      exact e2 _ (by simp [h1]) (by simp [h2])
  · intro i _
    exact e2 _ (by simp) (by simp)

end JPair
end FrankPermutation
end GraphPuzzles
