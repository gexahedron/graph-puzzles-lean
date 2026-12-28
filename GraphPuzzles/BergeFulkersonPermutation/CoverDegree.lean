module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# Degrees in the model graph

The edges at a vertex of `permGraph π` are the rim edge leaving it, the rim edge arriving at it
and its spoke. Consequences: the parity of the number of spokes of a perfect matching, and
the cover of a model with rims of even length.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Cover

open LoopMultigraph RemovableCircuits

variable {n : ℕ}

/-- The indicator of an edge set. -/
def ind (M : Finset (PEdge n)) (e : PEdge n) : ℕ := if e ∈ M then 1 else 0

theorem ind_le (M : Finset (PEdge n)) (e : PEdge n) : ind M e ≤ 1 := by
  unfold ind; split_ifs <;> omega

theorem ind_eq_one {M : Finset (PEdge n)} {e : PEdge n} : ind M e = 1 ↔ e ∈ M := by
  unfold ind; split_ifs with h <;> simp [h]

/-- The degree of an edge set at a vertex of the model. -/
theorem degreeIn_perm (π : Equiv.Perm (Fin n)) (M : Finset (PEdge n)) (b : Bool) (q : Fin n) :
    (permGraph π).degreeIn M (b, q) = ind M (.inl (b, q)) +
      ind M (.inl (b, (finRotate n).symm q)) + ind M (.inr (spokeAt π (b, q))) := by
  have h : (permGraph π).degreeIn M (b, q) = ∑ e : PEdge n, ∑ i : Fin 2,
      if (permGraph π).endAt e i = (b, q) ∧ e ∈ M then 1 else 0 := by
    unfold degreeIn
    rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    congr 1
    ext x
    simp [and_comm]
  rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : ∀ i, finRotate n i = q ↔ i = (finRotate n).symm q := fun i ↦
    (Equiv.eq_symm_apply _).symm
  have e2 : ∀ i, π i = q ↔ i = π.symm q := fun i ↦ (Equiv.eq_symm_apply _).symm
  cases b <;>
    simp [-finRotate_apply, Finset.sum_add_distrib, ite_and, e1, e2, ind, spokeAt] <;> rfl

theorem finRotate_eq_sh (i : Fin n) : finRotate n i = sh i 1 := by
  obtain _ | n := n
  · exact i.elim0
  · apply Fin.ext
    simp [sh, Fin.val_add]

theorem sh_sh (i : Fin n) (a b : ℕ) : sh (sh i a) b = sh i (a + b) := by
  apply Fin.ext
  simp [sh, Nat.add_assoc]

theorem rot_symm_sh (i : Fin n) (k : ℕ) : (finRotate n).symm (sh i (k + 1)) = sh i k := by
  rw [Equiv.symm_apply_eq, finRotate_eq_sh, sh_sh]

theorem off_sh (i : Fin n) {k : ℕ} (hk : k < n) : off i (sh i k) = k := by
  have hi := i.isLt
  have e : i.val + k + (n - i.val) = k + n := by omega
  simp only [off, sh, Nat.mod_add_mod, e, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem sh_off (i j : Fin n) : sh i (off i j) = j := by
  have hi := i.isLt
  apply Fin.ext
  have e : i.val + (j.val + (n - i.val)) = j.val + n := by omega
  simp only [off, sh, Nat.add_mod_mod, e, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem sh_zero (i : Fin n) : sh i 0 = i := by
  apply Fin.ext
  simp [sh, Nat.mod_eq_of_lt i.isLt]

theorem sh_inj (i : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n) : sh i a = sh i b ↔ a = b :=
  ⟨fun h ↦ by rw [← off_sh i ha, h, off_sh i hb], fun h ↦ by rw [h]⟩

theorem mem_spokes {M : Finset (PEdge n)} {j : Fin n} :
    j ∈ spokes M ↔ (Sum.inr j : PEdge n) ∈ M := by
  simp [spokes]

/-- A perfect matching has an odd number of spokes if the rims are odd. -/
theorem spokes_odd {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) (hn : n % 2 = 1) : (spokes M).card % 2 = 1 := by
  have h1 : ∑ i : Fin n, (permGraph π).degreeIn M (false, i) = n := by
    simp [fun i ↦ hM (false, i)]
  simp only [degreeIn_perm, Finset.sum_add_distrib, spokeAt] at h1
  rw [Equiv.sum_comp (finRotate n).symm fun q ↦ ind M (.inl (false, q))] at h1
  have h2 : (spokes M).card = ∑ i : Fin n, ind M (.inr i) := by
    rw [spokes, Finset.card_filter]
    rfl
  omega

/-- Multiplicities of a list of edge sets. -/
theorem card_filter_six (M : Fin 6 → Finset (PEdge n)) (e : PEdge n) :
    (Finset.univ.filter fun k ↦ e ∈ M k).card = ind (M 0) e + ind (M 1) e + ind (M 2) e +
      ind (M 3) e + ind (M 4) e + ind (M 5) e := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  rfl

/-- All spokes. -/
def allSpokes (n : ℕ) : Finset (PEdge n) := Finset.univ.filter fun e ↦ e.isRight = true

/-- The rim edges starting at the positions of residue `c` modulo two. -/
def altRim (n c : ℕ) : Finset (PEdge n) :=
  Finset.univ.filter fun e ↦ ∃ x, e = .inl x ∧ x.2.val % 2 = c

theorem rot_symm_parity (hn : n % 2 = 0) (q : Fin n) :
    ((finRotate n).symm q).val % 2 = (q.val + 1) % 2 := by
  obtain ⟨p, rfl⟩ := (finRotate n).surjective q
  rw [Equiv.symm_apply_apply, finRotate_eq_sh]
  have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  simp only [sh]
  have := Nat.mod_mod_of_dvd (p.val + 1) h2
  omega

theorem allSpokes_perfect (π : Equiv.Perm (Fin n)) :
    (permGraph π).IsPerfectMatching (allSpokes n) := by
  rintro ⟨b, q⟩
  rw [degreeIn_perm]
  simp [ind, allSpokes]

theorem altRim_perfect (π : Equiv.Perm (Fin n)) (hn : n % 2 = 0) {c : ℕ} (hc : c < 2) :
    (permGraph π).IsPerfectMatching (altRim n c) := by
  rintro ⟨b, q⟩
  have h := rot_symm_parity hn q
  rw [degreeIn_perm]
  simp only [ind, altRim, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
    exists_eq_left', reduceCtorEq, false_and, exists_false, ↓reduceIte]
  split_ifs <;> omega

/-- **Rims of even length**: the model is 3-edge-colourable; take every colour twice. -/
theorem modelEvenStatement : ModelEvenStatement := by
  intro n π hn _
  refine ⟨![allSpokes n, allSpokes n, altRim n 0, altRim n 0, altRim n 1, altRim n 1], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact allSpokes_perfect π
    · exact allSpokes_perfect π
    · exact altRim_perfect π hn (by omega)
    · exact altRim_perfect π hn (by omega)
    · exact altRim_perfect π hn (by omega)
    · exact altRim_perfect π hn (by omega)
  · intro e
    refine (card_filter_six _ e).trans ?_
    change ind (allSpokes n) e + ind (allSpokes n) e + ind (altRim n 0) e + ind (altRim n 0) e +
      ind (altRim n 1) e + ind (altRim n 1) e = 2
    rcases e with x | j
    · simp only [ind, allSpokes, altRim, Finset.mem_filter, Finset.mem_univ, true_and,
        Sum.inl.injEq, exists_eq_left', Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    · simp [ind, allSpokes, altRim]

end Cover
end BergeFulkersonPermutation
end GraphPuzzles
