module

public import GraphPuzzles.PfaffianPermutation.STestsRow

@[expose] public section

/-!
# Section 4.2 and the last rule of Section 4.3

`groupStatement`: a state that represents an arrangement passes the test of the group sums, and
the number `bound s` is at most the number of unplaced labels. `representedStatement`: every parity
that occurs in a gap is represented by a candidate.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace STests

open Search BergeFulkersonPermutation

variable {n : ℕ}

theorem posA_inj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : Function.Injective (posA π p) :=
  fun _ _ h ↦ Fifteen.off_inj _ h

theorem posB_inj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : Function.Injective (posB π p) :=
  fun _ _ h ↦ π.injective (Fifteen.off_inj _ h)

theorem posA_surj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : ∀ k < n, ∃ x, posA π p x = k :=
  fun _ hk ↦ Fifteen.exists_off _ hk

theorem posB_surj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) : ∀ k < n, ∃ x, posB π p x = k :=
  fun _ hk ↦ by
    obtain ⟨y, hy⟩ := Fifteen.exists_off (π (p 0)) hk
    exact ⟨π.symm y, by simpa [posB] using hy⟩

theorem countA {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (h : Rep π p γ s) (g : ℕ) : Cmp g s.a (groupCount p s.k γ g) :=
  row_count (posA_inj π p) (fun _ ↦ Fifteen.off_lt _ _) (posA_surj π p) (Fifteen.off_self _)
    h.coreA h.groupA g

theorem countB {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (h : Rep π p γ s) (g : ℕ) : Cmp g s.b (groupCount p s.k γ g) :=
  row_count (posB_inj π p) (fun _ ↦ Fifteen.off_lt _ _) (posB_surj π p) (Fifteen.off_self _)
    h.coreB h.groupB g

theorem groupOne_of {s : State} {g N : ℕ} (ha : Cmp g s.a N) (hb : Cmp g s.b N) :
    groupOne s g = true := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  simp only [groupOne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨by omega, ?_⟩
  by_cases e : wsum g s.a = wsum g s.b
  · exact Or.inl e
  · right
    split_ifs with h
    · by_contra h'
      have := a3 (by simpa using h')
      omega
    · by_contra h'
      have := b3 (by simpa using h')
      omega

theorem foldl_le (F G : ℕ → ℕ) (h : ∀ g, F g ≤ G g) (k : ℕ) :
    (List.range k).foldl (fun t g ↦ t + F g) 0 ≤ ∑ g ∈ Finset.range k, G g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    exact Nat.add_le_add ih (h k)

open Classical in
/-- The groups below `k` contain at most the unplaced labels. -/
theorem sum_groupCount {p : ℕ → Fin n} {k : ℕ} (hp : ∀ i < k, ∀ j < k, p i = p j → i = j)
    (γ : Fin n → ℕ) (m : ℕ) : k + ∑ g ∈ Finset.range m, groupCount p k γ g ≤ n := by
  have h1 : ((Finset.range k).image p).card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hp i hi j hj e
  have h2 : ∑ g ∈ Finset.range m, groupCount p k γ g =
      ((Finset.range m).biUnion fun g ↦
        Finset.univ.filter fun x ↦ Unplaced p k x ∧ γ x = g).card := by
    rw [Finset.card_biUnion]
    · rfl
    · intro g _ g' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter] at hx hx'
      exact hne (hx.2.2.symm.trans hx'.2.2)
  have h3 : Disjoint ((Finset.range k).image p) ((Finset.range m).biUnion fun g ↦
        Finset.univ.filter fun x ↦ Unplaced p k x ∧ γ x = g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hx'
    obtain ⟨i, hi, e⟩ := hx
    obtain ⟨g, -, -, hu, -⟩ := hx'
    exact hu i hi e
  have h4 := Finset.card_le_univ (((Finset.range k).image p) ∪ ((Finset.range m).biUnion fun g ↦
        Finset.univ.filter fun x ↦ Unplaced p k x ∧ γ x = g))
  rw [Finset.card_union_of_disjoint h3, h1, ← h2, Fintype.card_fin] at h4
  exact h4

/-- **Section 4.2.** -/
theorem groupStatement : GroupStatement := by
  intro n π p γ s h
  constructor
  · rw [groupOK, List.all_eq_true]
    exact fun g _ ↦ groupOne_of (countA h g) (countB h g)
  · have h1 := foldl_le (fun g ↦ max (wsum g s.a) (wsum g s.b)) (groupCount p s.k γ)
      (fun g ↦ max_le (countA h g).1 (countB h g).1) s.k
    have h2 := sum_groupCount h.inj γ s.k
    unfold bound
    omega

/-- **Section 4.3**, the last rule. -/
theorem representedStatement : RepresentedStatement := by
  intro n π p γ s h ys hy
  simp only [represented, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  constructor
  · intro u hu
    by_cases hw : u.w = 0
    · exact Or.inl hw
    · refine Or.inr fun q hq ↦ ?_
      obtain ⟨x, hx, hg, e⟩ := row_gap (fun _ ↦ Fifteen.off_lt _ _) (posA_surj π p) h.coreA hu hw hq
      obtain ⟨y, hy', hd⟩ := hy.2 x hx
      have := desc_gap (posA_inj π p) h.inj h.coreA hx hg hd.rowA
      exact ⟨y, hy', this.1, this.2.trans e⟩
  · intro u hu
    by_cases hw : u.w = 0
    · exact Or.inl hw
    · refine Or.inr fun q hq ↦ ?_
      obtain ⟨x, hx, hg, e⟩ := row_gap (fun _ ↦ Fifteen.off_lt _ _) (posB_surj π p) h.coreB hu hw hq
      obtain ⟨y, hy', hd⟩ := hy.2 x hx
      have := desc_gap (posB_inj π p) h.inj h.coreB hx hg hd.rowB
      exact ⟨y, hy', this.1, this.2.trans e⟩

end STests
end PfaffianPermutation
end GraphPuzzles
