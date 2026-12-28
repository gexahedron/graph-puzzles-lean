module

public import GraphPuzzles.PfaffianPermutation.SignPairs
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# Supports and perfect matchings of the model

The spokes of a perfect matching of `permGraph π` form a support (`support_of_matching`), and
every support arises in this way (`matching_of_support`), for rims of odd length.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Sign

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem rot_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [Cover.finRotate_eq_sh]
  have := i.isLt
  simp only [sh]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The number of members of `T` up to the slot `j`. -/
def cnt (T : Finset (Fin n)) (j : ℕ) : ℕ := (T.filter fun z ↦ z.val ≤ j).card

theorem cnt_zero (T : Finset (Fin n)) (h : 0 < n) :
    cnt T 0 = if (⟨0, h⟩ : Fin n) ∈ T then 1 else 0 := by
  unfold cnt
  split_ifs with h0
  · rw [Finset.card_eq_one]
    refine ⟨⟨0, h⟩, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨-, h⟩
      omega
    · intro hz
      have : z = ⟨0, h⟩ := Fin.ext hz
      exact ⟨this ▸ h0, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hz'
    have : z = ⟨0, h⟩ := Fin.ext (by simpa using hz')
    exact h0 (this ▸ hz)

theorem cnt_succ (T : Finset (Fin n)) {j : ℕ} (h : j + 1 < n) :
    cnt T (j + 1) = cnt T j + if (⟨j + 1, h⟩ : Fin n) ∈ T then 1 else 0 := by
  unfold cnt
  have e : (T.filter fun z ↦ z.val ≤ j + 1) =
      (T.filter fun z ↦ z.val ≤ j) ∪ T.filter fun z ↦ z = ⟨j + 1, h⟩ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Fin.ext_iff, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  rw [e, Finset.card_union_of_disjoint, Finset.filter_eq' T, apply_ite Finset.card]
  · simp
  · rw [Finset.disjoint_filter]
    rintro z - h1 rfl
    simp at h1

theorem cnt_last (T : Finset (Fin n)) : cnt T (n - 1) = T.card := by
  unfold cnt
  rw [Finset.filter_true_of_mem]
  intro z _
  have := z.isLt
  omega

theorem cnt_between {T : Finset (Fin n)} {x y : Fin n} (hy : y ∈ T) (hxy : x < y) :
    cnt T y.val = cnt T x.val + (T.filter fun z ↦ x < z ∧ z < y).card + 1 := by
  unfold cnt
  have e : (T.filter fun z ↦ z.val ≤ y.val) =
      insert y ((T.filter fun z ↦ z.val ≤ x.val) ∪ T.filter fun z ↦ x < z ∧ z < y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, ← and_or_left]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : z = y
      · exact .inl h
      · refine .inr ⟨h1, ?_⟩
        rw [Fin.lt_def, Fin.lt_def]
        have := Fin.val_ne_of_ne h
        omega
    · rw [Fin.lt_def] at hxy
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hy, le_rfl⟩
      · refine ⟨h1, ?_⟩
        rw [Fin.lt_def, Fin.lt_def] at h2
        omega
  rw [e, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_filter]
    intro z _ h1 h2
    have := Fin.lt_def.1 h2.1
    omega
  · have := Fin.lt_def.1 hxy
    simp only [Finset.mem_union, Finset.mem_filter, lt_irrefl, and_false, or_false, not_and]
    intro _
    omega

theorem altRow_iff (T : Finset (Fin n)) :
    AltRow T ↔ ∀ x ∈ T, ∀ y ∈ T, (x.val + cnt T x.val) % 2 = (y.val + cnt T y.val) % 2 := by
  constructor
  · intro h x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have h1 := h x hx y hy hxy
      have h2 := cnt_between hy hxy
      have := Fin.lt_def.1 hxy
      omega
    · rfl
    · have h1 := h y hy x hx hxy
      have h2 := cnt_between hx hxy
      have := Fin.lt_def.1 hxy
      omega
  · intro h x hx y hy hxy
    have h1 := h x hx y hy
    have h2 := cnt_between hy hxy
    have := Fin.lt_def.1 hxy
    omega

theorem rot_symm_succ {j : ℕ} (h : j + 1 < n) :
    (finRotate n).symm ⟨j + 1, h⟩ = ⟨j, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [rot_val]
  simp only
  split_ifs <;> omega

theorem rot_symm_zero (h : 0 < n) :
    (finRotate n).symm ⟨0, h⟩ = ⟨n - 1, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [rot_val]
  simp only
  split_ifs <;> omega

/-- The slots left free by a matching along a row form an alternating set. -/
theorem altRow_of_row (r : Fin n → ℕ) (T : Finset (Fin n))
    (hr : ∀ q, r q + r ((finRotate n).symm q) + (if q ∈ T then 1 else 0) = 1) : AltRow T := by
  rw [altRow_iff]
  have key : ∀ (j : ℕ) (hj : j < n), (r ⟨j, hj⟩ + j + cnt T j) % 2 =
      (r ⟨0, by omega⟩ + cnt T 0) % 2 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hr ⟨j + 1, hj⟩
      rw [rot_symm_succ] at h2
      rw [cnt_succ T hj]
      omega
  intro x hx y hy
  have h1 := key x.val x.isLt
  have h2 := key y.val y.isLt
  have h3 := hr x
  have h4 := hr y
  simp only [hx, hy, ↓reduceIte] at h3 h4
  have h5 : r ⟨x.val, x.isLt⟩ = 0 := by simp only [Fin.eta]; omega
  have h6 : r ⟨y.val, y.isLt⟩ = 0 := by simp only [Fin.eta]; omega
  omega

/-- An alternating set of odd size is the set of slots left free by a matching along the row. -/
theorem row_of_altRow (hn : n % 2 = 1) {T : Finset (Fin n)} (hT : T.card % 2 = 1)
    (h : AltRow T) : ∃ r : Fin n → ℕ, (∀ q, r q ≤ 1) ∧
      ∀ q, r q + r ((finRotate n).symm q) + (if q ∈ T then 1 else 0) = 1 := by
  rw [altRow_iff] at h
  obtain ⟨t, ht⟩ : T.Nonempty := by
    rw [← Finset.card_pos]
    omega
  refine ⟨fun q ↦ (q.val + cnt T q.val + (t.val + cnt T t.val)) % 2,
    fun q ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), ?_⟩
  rintro ⟨j, hj⟩
  have h0 : (⟨j, hj⟩ : Fin n) ∈ T → (j + cnt T j) % 2 = (t.val + cnt T t.val) % 2 :=
    fun hq ↦ h _ hq t ht
  obtain _ | j := j
  · rw [rot_symm_zero hj]
    simp only [cnt_last]
    have h1 := cnt_zero T hj
    split_ifs at h1 ⊢ with h2
    · have := h0 h2
      omega
    · omega
  · rw [rot_symm_succ hj]
    simp only
    have h1 := cnt_succ T hj
    split_ifs at h1 ⊢ with h2
    · have := h0 h2
      omega
    · omega

theorem mem_image_iff (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (q : Fin n) :
    q ∈ S.image π ↔ π.symm q ∈ S := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    simpa using hx
  · intro h
    exact Finset.mem_image.2 ⟨_, h, by simp⟩

/-- The slots of a set of labels on the row `b`. -/
def rowSet (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (b : Bool) : Finset (Fin n) :=
  if b then S.image π else S

theorem mem_rowSet (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (b : Bool) (q : Fin n) :
    q ∈ rowSet π S b ↔ spokeAt π (b, q) ∈ S := by
  cases b
  · rfl
  · exact mem_image_iff π S q

theorem card_rowSet (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (b : Bool) :
    (rowSet π S b).card = S.card := by
  cases b
  · rfl
  · exact Finset.card_image_of_injective _ π.injective

/-- The condition at the vertices of the row `b`. -/
theorem row_matching {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) (b : Bool) (q : Fin n) :
    Cover.ind M (.inl (b, q)) + Cover.ind M (.inl (b, (finRotate n).symm q)) +
      (if q ∈ rowSet π (spokes M) b then 1 else 0) = 1 := by
  have h := hM (b, q)
  rw [Cover.degreeIn_perm] at h
  simpa only [mem_rowSet, Cover.mem_spokes, Cover.ind] using h

theorem support_of_matching (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) : IsSupport π (spokes M) :=
  ⟨Cover.spokes_odd hM hn, altRow_of_row _ _ (row_matching hM false),
    altRow_of_row _ _ (row_matching hM true)⟩

theorem matching_of_support (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsSupport π S) :
    ∃ M : Finset (PEdge n), (permGraph π).IsPerfectMatching M ∧ spokes M = S := by
  have h : ∀ b, ∃ r : Fin n → ℕ, (∀ q, r q ≤ 1) ∧
      ∀ q, r q + r ((finRotate n).symm q) + (if q ∈ rowSet π S b then 1 else 0) = 1 := by
    intro b
    apply row_of_altRow hn
    · rw [card_rowSet]
      exact hS.1
    · cases b
      · exact hS.2.1
      · exact hS.2.2
  choose r hr1 hr using h
  let M : Finset (PEdge n) :=
    Finset.univ.filter fun e ↦ Sum.elim (fun x ↦ r x.1 x.2) (fun x ↦ if x ∈ S then 1 else 0) e = 1
  have hind : ∀ b q, Cover.ind M (.inl (b, q)) = r b q := by
    intro b q
    have := hr1 b q
    simp only [Cover.ind, M, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl]
    split_ifs <;> omega
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨b, q⟩
    rw [Cover.degreeIn_perm, hind, hind, ← hr b q]
    simp only [mem_rowSet]
    simp [Cover.ind, M]
  · ext x
    simp [spokes, M]

/-- The number of rim edges of a perfect matching on each row. -/
theorem card_row {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) (b : Bool) :
    2 * (Finset.univ.filter fun q : Fin n ↦ (Sum.inl (b, q) : PEdge n) ∈ M).card +
      (spokes M).card = n := by
  have h1 : ∑ q : Fin n, (Cover.ind M (.inl (b, q)) +
      Cover.ind M (.inl (b, (finRotate n).symm q)) +
      (if q ∈ rowSet π (spokes M) b then 1 else 0)) = n := by
    rw [Finset.sum_congr rfl fun q _ ↦ row_matching hM b q]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate n).symm fun q ↦ Cover.ind M (.inl (b, q)), ← Finset.card_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, card_rowSet] at h1
  rw [Finset.card_filter]
  change 2 * ∑ q, Cover.ind M (.inl (b, q)) + _ = n
  omega

end Sign
end PfaffianPermutation
end GraphPuzzles
