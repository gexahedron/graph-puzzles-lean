module

public import GraphPuzzles.FrankPermutation.FrankStatements
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Cuts of a cyclic order

Along a rim the positions at which a set is entered and left are equinumerous. A set without an
entrance is empty or everything, a set with exactly one entrance is an interval.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FCuts

open BergeFulkersonPermutation

variable {n : ℕ}

/-- The positions before an entrance of `I`. -/
def ins (I : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i ∉ I ∧ finRotate n i ∈ I

/-- The positions before an exit of `I`. -/
def outs (I : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i ∈ I ∧ finRotate n i ∉ I

theorem card_ins (I : Finset (Fin n)) : (ins I).card = (outs I).card := by
  have h1 : ∑ i : Fin n, (if finRotate n i ∈ I then 1 else 0) =
      ∑ i : Fin n, if i ∈ I then 1 else 0 :=
    Equiv.sum_comp (finRotate n) fun i ↦ if i ∈ I then 1 else 0
  have h2 : ∑ i : Fin n, ((if i ∉ I ∧ finRotate n i ∈ I then 1 else 0) +
      if i ∈ I then 1 else 0) =
      ∑ i : Fin n, ((if i ∈ I ∧ finRotate n i ∉ I then 1 else 0) +
        if finRotate n i ∈ I then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ I <;> by_cases h' : finRotate n i ∈ I <;>
      simp only [h, h', not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h2
  unfold ins outs
  rw [Finset.card_filter, Finset.card_filter]
  omega

/-- The number of cut positions is twice the number of entrances. -/
theorem card_cross (I : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ (i ∈ I ∧ finRotate n i ∉ I) ∨ (i ∉ I ∧ finRotate n i ∈ I)) :
    (Finset.univ.filter p).card = 2 * (ins I).card := by
  have h : Finset.univ.filter p = outs I ∪ ins I := by
    ext i
    simp only [outs, ins, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hp]
  rw [h, Finset.card_union_of_disjoint, card_ins, two_mul]
  refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
  exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2.1

/-- A property kept by each step holds everywhere. -/
theorem all_of_step {p : Fin n → Prop} (h : ∀ i, p i → p (finRotate n i)) {s : Fin n} (hs : p s)
    (i : Fin n) : p i := by
  have key : ∀ k, p (sh s k) := by
    intro k
    induction k with
    | zero => rwa [Cover.sh_zero]
    | succ k ih =>
      have := h _ ih
      rwa [Cover.finRotate_eq_sh, Cover.sh_sh] at this
  rw [← Cover.sh_off s i]
  exact key _

/-- A set without an entrance is empty or everything. -/
theorem trivial_of_ins {I : Finset (Fin n)} (h : (ins I).card = 0) :
    (∀ i, i ∈ I) ∨ ∀ i, i ∉ I := by
  have h1 : ∀ i, i ∈ I → finRotate n i ∈ I := by
    rw [card_ins] at h
    intro i hi
    by_contra hc
    have : i ∈ outs I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hc⟩
    rw [Finset.card_eq_zero.1 h] at this
    exact Finset.notMem_empty _ this
  by_cases he : ∃ s, s ∈ I
  · obtain ⟨s, hs⟩ := he
    exact .inl fun i ↦ all_of_step (p := fun i ↦ i ∈ I) h1 hs i
  · exact .inr fun i hi ↦ he ⟨i, hi⟩

/-- A set with exactly one entrance is an interval. -/
theorem interval_of_ins {I : Finset (Fin n)} (h : (ins I).card = 1) : IsInterval I := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
  have ht1 : t ∉ I ∧ finRotate n t ∈ I := by
    have : t ∈ ins I := by rw [ht]; exact Finset.mem_singleton_self t
    exact (Finset.mem_filter.1 this).2
  have huniq : ∀ i, i ∉ I → finRotate n i ∈ I → i = t := by
    intro i h1 h2
    have : i ∈ ins I := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    rw [ht] at this
    exact Finset.mem_singleton.1 this
  have hn : 0 < n := t.pos
  set s := finRotate n t with hs
  have hst : sh s (n - 1) = t := by
    rw [hs, Cover.finRotate_eq_sh, Cover.sh_sh]
    apply Fin.ext
    have : t.val + (1 + (n - 1)) = t.val + n := by omega
    simp only [sh, this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  have hex : ∃ k, sh s k ∉ I := ⟨n - 1, by rw [hst]; exact ht1.1⟩
  classical
  have hl : sh s (Nat.find hex) ∉ I := Nat.find_spec hex
  have hle : Nat.find hex ≤ n - 1 := Nat.find_min' hex (by rw [hst]; exact ht1.1)
  have hlow : ∀ k, k < Nat.find hex → sh s k ∈ I := fun k hk ↦ not_not.1 (Nat.find_min hex hk)
  have hhigh : ∀ k, Nat.find hex ≤ k → k < n → sh s k ∉ I := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ ↦ hl
    | succ k _ ih =>
      intro hkn hc
      have h1 := huniq (sh s k) (ih (by omega))
        (by rwa [Cover.finRotate_eq_sh, Cover.sh_sh])
      rw [← hst] at h1
      have := (Cover.sh_inj s (by omega) (by omega)).1 h1
      omega
  refine ⟨s, Nat.find hex, Nat.pos_of_ne_zero fun h0 ↦ ?_, by omega, fun i ↦ ?_⟩
  · rw [h0, Cover.sh_zero] at hl
    exact hl ht1.2
  · constructor
    · intro hi
      by_contra hc
      refine hhigh (off s i) (not_lt.1 hc) (Nat.mod_lt _ hn) ?_
      rwa [Cover.sh_off]
    · intro hi
      have := hlow _ hi
      rwa [Cover.sh_off] at this

end FCuts
end FrankPermutation
end GraphPuzzles
