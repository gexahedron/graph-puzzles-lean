module

public import GraphPuzzles.SignedPermutationSnarks.LiftGraph

@[expose] public section

/-!
# Lemma 2.7: the model graph is simple and cubic

The three edge ends at the vertex `(b, i)` of `permGraph π` are the end `0` of `inl (b, i)`, the
end `1` of `inl (b, i - 1)` and one end of a spoke.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Lift

open LoopMultigraph RemovableCircuits

theorem rot_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := congrArg Fin.val h
  rw [coe_finRotate] at h1
  split_ifs at h1 with h2
  · have := congrArg Fin.val h2
    rw [Fin.val_last] at this
    omega
  · omega

theorem rot_rot_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := congrArg Fin.val h
  simp only [coe_finRotate, Fin.ext_iff, Fin.val_last] at h1
  split_ifs at h1 <;> omega

variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem perm_loopless (hn : 3 ≤ n) (e : (Bool × Fin n) ⊕ Fin n) :
    (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := by
  rcases e with ⟨b, i⟩ | i
  · intro h
    exact rot_ne hn i (congrArg Prod.snd h).symm
  · intro h
    exact Bool.false_ne_true (congrArg Prod.fst h)

theorem perm_simple (hn : 3 ≤ n) (h h' : ((Bool × Fin n) ⊕ Fin n) × Fin 2)
    (h1 : (permGraph π).endAt h.1 h.2 = (permGraph π).endAt h'.1 h'.2)
    (h2 : (permGraph π).endAt h.1 (1 - h.2) = (permGraph π).endAt h'.1 (1 - h'.2)) : h = h' := by
  obtain ⟨e, i⟩ := h
  obtain ⟨e', j⟩ := h'
  have hr := rot_rot_ne hn
  unfold permGraph at h1 h2
  generalize finRotate n = f at h1 h2 hr
  rcases e with ⟨b, a⟩ | a <;> rcases e' with ⟨c, d⟩ | d <;>
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    simp at h1 h2 ⊢ <;> grind

/-- The spoke end at a vertex. -/
def spokeEnd (v : Bool × Fin n) : ((Bool × Fin n) ⊕ Fin n) × Fin 2 :=
  if v.1 then (.inr (π.symm v.2), 1) else (.inr v.2, 0)

theorem perm_ends (v : Bool × Fin n) :
    ends (permGraph π) v =
      {(.inl v, 0), (.inl (v.1, (finRotate n).symm v.2), 1), spokeEnd π v} := by
  obtain ⟨b, i⟩ := v
  ext ⟨e, j⟩
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, spokeEnd]
  unfold permGraph
  generalize finRotate n = f
  rcases e with ⟨c, d⟩ | d <;> rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
    cases b <;> simp [Equiv.eq_symm_apply]

theorem perm_cubic (v : Bool × Fin n) : (ends (permGraph π) v).card = 3 := by
  rw [perm_ends, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · obtain ⟨b, i⟩ := v
    cases b <;> simp [spokeEnd]
  · obtain ⟨b, i⟩ := v
    cases b <;> simp [spokeEnd]

end Lift
end SignedPermutationSnarks
end GraphPuzzles
