module

public import GraphPuzzles.FrankPermutation.FrankStatementsBridge
public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.Circuits.OrdinaryCircuit
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Three paths in the model, given by tables

The matching and the three paths of Lemma 13.8 of *Graph Puzzles IV.9* are recorded by one number
for each edge of `permGraph π`: `0` for an edge of the matching, `2j + 1` for an edge with an odd
number on the path `j`, and `2j + 2` for an edge with an even number on the path `j`. The numbers
are given by functions of the position on a rim. `hasTheta_of_table` reduces `HasTheta` to
arithmetic of these functions.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JApart

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

/-- An odd and an even edge of one path. -/
def Two (x y : ℕ) : Prop :=
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) ∨ (x = 5 ∧ y = 6) ∨
    (x = 6 ∧ y = 5)

/-- The numbers of the three edges at an inner vertex. -/
def Inner (x y z : ℕ) : Prop := (x = 0 ∧ Two y z) ∨ (y = 0 ∧ Two x z) ∨ (z = 0 ∧ Two x y)

/-- The numbers of the three edges at an end of the paths. -/
def Ends (x y z : ℕ) : Prop :=
  (x = 1 ∧ y = 3 ∧ z = 5) ∨ (x = 1 ∧ y = 5 ∧ z = 3) ∨ (x = 3 ∧ y = 1 ∧ z = 5) ∨
    (x = 3 ∧ y = 5 ∧ z = 1) ∨ (x = 5 ∧ y = 1 ∧ z = 3) ∨ (x = 5 ∧ y = 3 ∧ z = 1)

/-- The path of an edge with the number `x`. -/
def pth (x : ℕ) : Fin 3 := ⟨(x - 1) / 2 % 3, Nat.mod_lt _ (by decide)⟩

/-- Whether an edge with the number `x` belongs to the class `(j, b)`. -/
def cls (j : Fin 3) (b : Bool) (x : ℕ) : ℕ :=
  if x ≠ 0 ∧ pth x = j ∧ decide (x % 2 = 1) = b then 1 else 0

theorem Inner.cls {x y z : ℕ} (h : Inner x y z) :
    ∃ i, ∀ j b, cls j b x + cls j b y + cls j b z = if j = i then 1 else 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

theorem Ends.cls {x y z : ℕ} (h : Ends x y z) :
    ∀ j b, cls j b x + cls j b y + cls j b z = if b then 1 else 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- Whether an edge with the number `x` belongs to the matching. -/
def mat (x : ℕ) : ℕ := if x = 0 then 1 else 0

theorem Inner.mat {x y z : ℕ} (h : Inner x y z) : mat x + mat y + mat z = 1 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

theorem Ends.mat {x y z : ℕ} (h : Ends x y z) : mat x + mat y + mat z = 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

/-- The position before `i` on a rim of length `n`. -/
def prv (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

/-- The position after `i` on a rim of length `n`. -/
def nxt (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

variable {n : ℕ}

theorem symm_val (i : Fin n) : ((finRotate n).symm i).val = prv n i.val := by
  have h := Tait.rotate_val ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h
  have h1 := ((finRotate n).symm i).isLt
  have h2 := i.isLt
  unfold prv
  split_ifs at h ⊢ <;> omega

/-- The number of an edge, from the numbers `r b i` of the rim edges and `s i` of the spokes. -/
def code (r : Bool → ℕ → ℕ) (s : ℕ → ℕ) : PEdge n → ℕ
  | .inl (b, i) => r b i.val
  | .inr i => s i.val

/-- A table of numbers gives the matching and the three paths. The function `s` numbers the spokes
by their labels and `t` by their positions on the second rim. -/
theorem hasTheta_of_table (π : Equiv.Perm (Fin n)) (r : Bool → ℕ → ℕ) (s t : ℕ → ℕ)
    (col : Bool → ℕ → Bool) (p q : Bool × Fin n) (hpq : p ≠ q)
    (hst : ∀ u, s u.val = t (π u).val)
    (hA : ∀ i : Fin n, if (false, i) = p ∨ (false, i) = q then
      Ends (r false i.val) (r false (prv n i.val)) (s i.val) else
      Inner (r false i.val) (r false (prv n i.val)) (s i.val))
    (hB : ∀ i : Fin n, if (true, i) = p ∨ (true, i) = q then
      Ends (r true i.val) (r true (prv n i.val)) (t i.val) else
      Inner (r true i.val) (r true (prv n i.val)) (t i.val))
    (hR : ∀ b, ∀ i : Fin n, r b i.val ≠ 0 → col b i.val ≠ col b (nxt n i.val))
    (hS : ∀ u, s u.val ≠ 0 → col false u.val ≠ col true (π u).val) :
    HasTheta (permGraph π) := by
  classical
  let M : Finset (PEdge n) := Finset.univ.filter fun e ↦ code r s e = 0
  let idx : PEdge n → Fin 3 := fun e ↦ pth (code r s e)
  let odd : PEdge n → Bool := fun e ↦ decide (code r s e % 2 = 1)
  let c : Bool × Fin n → Bool := fun v ↦ col v.1 v.2.val
  -- the three numbers at a vertex
  let x : Bool × Fin n → ℕ := fun v ↦ r v.1 v.2.val
  let y : Bool × Fin n → ℕ := fun v ↦ r v.1 (prv n v.2.val)
  let z : Bool × Fin n → ℕ := fun v ↦ s (spokeAt π v).val
  have hz : ∀ i, z (true, i) = t i.val := fun i ↦ by
    simp only [z, spokeAt, hst, Equiv.apply_symm_apply]
  have hend : ∀ v, v = p ∨ v = q → Ends (x v) (y v) (z v) := by
    rintro ⟨b, i⟩ hv
    cases b
    · have := hA i
      simp only [hv, ↓reduceIte] at this
      exact this
    · have := hB i
      simp only [hv, ↓reduceIte] at this
      rw [← hz] at this
      exact this
  have hinn : ∀ v, v ≠ p → v ≠ q → Inner (x v) (y v) (z v) := by
    rintro ⟨b, i⟩ h1 h2
    have hv := not_or.2 ⟨h1, h2⟩
    cases b
    · have := hA i
      simp only [hv, ↓reduceIte] at this
      exact this
    · have := hB i
      simp only [hv, ↓reduceIte] at this
      rw [← hz] at this
      exact this
  have ind_cls : ∀ j b e, Cover.ind (pathClass M idx odd j b) e = cls j b (code r s e) := by
    intro j b e
    simp only [Cover.ind, pathClass, M, idx, odd, cls, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq]
  have ind_mat : ∀ e, Cover.ind M e = mat (code r s e) := by
    intro e
    simp only [Cover.ind, M, mat, Finset.mem_filter, Finset.mem_univ, true_and]
  have degP : ∀ j b v, (permGraph π).degreeIn (pathClass M idx odd j b) v =
      cls j b (x v) + cls j b (y v) + cls j b (z v) := by
    rintro j b ⟨b', i⟩
    rw [Cover.degreeIn_perm, ind_cls, ind_cls, ind_cls]
    simp only [code, symm_val, x, y, z]
  have degM : ∀ v, (permGraph π).degreeIn M v = mat (x v) + mat (y v) + mat (z v) := by
    rintro ⟨b', i⟩
    rw [Cover.degreeIn_perm, ind_mat, ind_mat, ind_mat]
    simp only [code, symm_val, x, y, z]
  have degE : ∀ v, (permGraph π).degreeIn M v + (if v = p then 1 else 0) +
      (if v = q then 1 else 0) = 1 := by
    intro v
    rw [degM]
    by_cases h1 : v = p
    · have h2 : v ≠ q := fun h ↦ hpq (h1 ▸ h)
      rw [(hend v (.inl h1)).mat]; simp [h1, hpq]
    by_cases h2 : v = q
    · rw [(hend v (.inr h2)).mat]; simp [h2, hpq.symm]
    · rw [(hinn v h1 h2).mat]; simp [h1, h2]
  refine ⟨M, p, q, idx, odd, c, ?_, ?_, ?_, hpq, ?_, ?_⟩
  · intro v
    have := degE v
    omega
  · have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Bool × Fin n)) = _)
      fun v _ ↦ degE v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, LoopMultigraph.sum_degreeIn] at h
    simpa using h
  · intro e he
    have he' : code r s e ≠ 0 := by simpa [M] using he
    rcases e with ⟨b, i⟩ | i
    · have := hR b i he'
      simpa only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, c, Tait.rotate_val, nxt]
        using this
    · exact hS i he'
  · intro v h1 h2
    obtain ⟨i, hi⟩ := (hinn v h1 h2).cls
    exact ⟨i, fun j b ↦ by rw [degP]; exact hi j b⟩
  · intro v hv j b
    rw [degP]; exact (hend v hv).cls j b

end JApart
end FrankPermutation
end GraphPuzzles
