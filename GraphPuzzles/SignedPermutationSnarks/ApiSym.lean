module

public import GraphPuzzles.SignedPermutationSnarks.ApiBlock

@[expose] public section

/-!
# Basic lemmas: the symmetries of strips
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic successor and predecessor -/

theorem succ_mod_eq {r n : ℕ} (h : r < n) : (r + 1) % n = if r + 1 = n then 0 else r + 1 := by
  split_ifs with h'
  · rw [h', Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem pred_mod_eq {r n : ℕ} (h : r < n) : (r + n - 1) % n = if r = 0 then n - 1 else r - 1 := by
  split_ifs with h'
  · rw [h', Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show r + n - 1 = r - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem succ_pred_mod {r n : ℕ} (h : r < n) : ((r + n - 1) % n + 1) % n = r := by
  rw [Nat.mod_add_mod, show r + n - 1 + 1 = r + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt h]

theorem pred_succ_mod {r n : ℕ} (h : r < n) : ((r + 1) % n + n - 1) % n = r := by
  rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod, show r + 1 + (n - 1) = r + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem idxOf_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.reverse.idxOf i = l.length - 1 - l.idxOf i := by
  have h := List.idxOf_lt_length_iff.mpr hi
  apply idxOf_eq_of_getElem? (List.nodup_reverse.mpr hl)
  rw [List.getElem?_reverse (by omega),
    show l.length - 1 - (l.length - 1 - l.idxOf i) = l.idxOf i by omega]
  exact getElem?_idxOf_of_mem hi

theorem idxOf_rotate {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) {r : ℕ}
    (hr : r ≤ l.length) : (l.rotate r).idxOf i = (l.idxOf i + l.length - r) % l.length := by
  have h := List.idxOf_lt_length_iff.mpr hi
  apply idxOf_eq_of_getElem? (List.nodup_rotate.mpr hl)
  rw [List.getElem?_rotate (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
    Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt h]
  exact getElem?_idxOf_of_mem hi

namespace Strip

variable (T : Strip ι)

/-! ## `revA`, `revB` -/

@[simp] theorem revA_α : T.revA.α = T.α.reverse := rfl

@[simp] theorem revA_β : T.revA.β = T.β := rfl

@[simp] theorem revA_ρ : T.revA.ρ = T.ρ := rfl

@[simp] theorem revB_α : T.revB.α = T.α := rfl

@[simp] theorem revB_β : T.revB.β = T.β.reverse := rfl

@[simp] theorem revB_ρ : T.revB.ρ = T.ρ := rfl

@[simp] theorem revA_len : T.revA.len = T.len := List.length_reverse

@[simp] theorem revB_len : T.revB.len = T.len := rfl

@[simp] theorem revA_labels : T.revA.labels = T.labels := List.toFinset_reverse

@[simp] theorem revB_labels : T.revB.labels = T.labels := rfl

@[simp] theorem revA_rkB (i : ι) : T.revA.rkB i = T.rkB i := rfl

@[simp] theorem revB_rkA (i : ι) : T.revB.rkA i = T.rkA i := rfl

@[simp] theorem revA_revA : T.revA.revA = T := ext' (List.reverse_reverse _) rfl rfl

@[simp] theorem revB_revB : T.revB.revB = T := ext' rfl (List.reverse_reverse _) rfl

theorem revA_swap : T.revA.swap = T.swap.revB := rfl

theorem revB_swap : T.revB.swap = T.swap.revA := rfl

theorem revA_revB : T.revA.revB = T.revB.revA := rfl

theorem mem_revA_α {i : ι} : i ∈ T.revA.α ↔ i ∈ T.α := List.mem_reverse

variable {T}

theorem revA_rkA {i : ι} (h : i ∈ T.α) : T.revA.rkA i = T.len - 1 - T.rkA i :=
  idxOf_reverse T.nodup h

theorem revB_rkB {i : ι} (h : i ∈ T.α) : T.revB.rkB i = T.len - 1 - T.rkB i := by
  rw [← length_β]; exact idxOf_reverse T.nodup_β (T.mem_β_iff.mpr h)

theorem IsBlockAt.revA {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    T.revA.IsBlockAt J (T.len - p - J.card) q := by
  have h1 := h.leA
  refine isBlockAt_of_bounds h.nonempty (by rw [revA_labels]; exact h.subset) ?_
    fun i hi ↦ ⟨h.le_rkB hi, h.rkB_lt hi⟩
  intro i hi
  rw [revA_rkA (h.mem_α hi)]
  have h2 := h.le_rkA hi
  have h3 := h.rkA_lt hi
  omega

theorem IsBlockAt.revB {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    T.revB.IsBlockAt J p (T.len - q - J.card) := by
  have := h.swap.revA.swap
  rwa [len_swap] at this

variable (T)

theorem isBlock_revA_iff {J : Finset ι} : T.revA.IsBlock J ↔ T.IsBlock J := by
  constructor
  · rintro ⟨p, q, h⟩
    have := h.revA
    rw [revA_revA] at this
    exact this.isBlock
  · rintro ⟨p, q, h⟩
    exact h.revA.isBlock

theorem isBlock_revB_iff {J : Finset ι} : T.revB.IsBlock J ↔ T.IsBlock J := by
  rw [← isBlock_swap_iff, revB_swap, isBlock_revA_iff, isBlock_swap_iff]

theorem isPrimitive_revA_iff : T.revA.IsPrimitive ↔ T.IsPrimitive := by
  simp only [IsPrimitive, isBlock_revA_iff, revA_len]

theorem isPrimitive_revB_iff : T.revB.IsPrimitive ↔ T.IsPrimitive := by
  simp only [IsPrimitive, isBlock_revB_iff, revB_len]

@[simp] theorem ratioClass_revA (τ : ℤˣ) : T.revA.ratioClass τ = T.ratioClass τ := by
  rw [ratioClass, revA_labels]; rfl

@[simp] theorem ratioClass_revB (τ : ℤˣ) : T.revB.ratioClass τ = T.ratioClass τ := rfl

/-! ## `negRho` -/

@[simp] theorem negRho_α : T.negRho.α = T.α := rfl

@[simp] theorem negRho_β : T.negRho.β = T.β := rfl

@[simp] theorem negRho_ρ (i : ι) : T.negRho.ρ i = -T.ρ i := rfl

@[simp] theorem negRho_len : T.negRho.len = T.len := rfl

@[simp] theorem negRho_labels : T.negRho.labels = T.labels := rfl

@[simp] theorem negRho_rkA (i : ι) : T.negRho.rkA i = T.rkA i := rfl

@[simp] theorem negRho_rkB (i : ι) : T.negRho.rkB i = T.rkB i := rfl

@[simp] theorem negRho_negRho : T.negRho.negRho = T :=
  ext' rfl rfl (funext fun i ↦ neg_neg (T.ρ i))

theorem negRho_swap : T.negRho.swap = T.swap.negRho := rfl

theorem negRho_isBlockAt_iff {J : Finset ι} {p q : ℕ} :
    T.negRho.IsBlockAt J p q ↔ T.IsBlockAt J p q := Iff.rfl

theorem isPrimitive_negRho_iff : T.negRho.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem ratioClass_negRho (τ : ℤˣ) : T.negRho.ratioClass τ = T.ratioClass (-τ) := by
  ext i
  rw [mem_ratioClass, mem_ratioClass, negRho_ρ, negRho_α, neg_eq_iff_eq_neg]

/-! ## `rotA`, `rotB` -/

variable (ε : ℤˣ)

@[simp] theorem rotA_α : (T.rotA ε).α = T.α.rotate 1 := rfl

@[simp] theorem rotA_β : (T.rotA ε).β = T.β := rfl

@[simp] theorem rotB_α : (T.rotB ε).α = T.α := rfl

@[simp] theorem rotB_β : (T.rotB ε).β = T.β.rotate 1 := rfl

@[simp] theorem rotA_len : (T.rotA ε).len = T.len := List.length_rotate _ _

@[simp] theorem rotB_len : (T.rotB ε).len = T.len := rfl

theorem mem_rotA_α {i : ι} : i ∈ (T.rotA ε).α ↔ i ∈ T.α := List.mem_rotate

@[simp] theorem rotA_labels : (T.rotA ε).labels = T.labels := by
  ext i; rw [mem_labels, mem_rotA_α, mem_labels]

@[simp] theorem rotB_labels : (T.rotB ε).labels = T.labels := rfl

@[simp] theorem rotA_rkB (i : ι) : (T.rotA ε).rkB i = T.rkB i := rfl

@[simp] theorem rotB_rkA (i : ι) : (T.rotB ε).rkA i = T.rkA i := rfl

theorem rotA_swap : (T.rotA ε).swap = T.swap.rotB ε := rfl

theorem rotB_swap : (T.rotB ε).swap = T.swap.rotA ε := rfl

variable {T}

theorem rotA_rkA {i : ι} (h : i ∈ T.α) : (T.rotA ε).rkA i = (T.rkA i + T.len - 1) % T.len :=
  idxOf_rotate T.nodup h (len_pos_of_mem h)

theorem rotB_rkB {i : ι} (h : i ∈ T.α) : (T.rotB ε).rkB i = (T.rkB i + T.len - 1) % T.len := by
  have := rotA_rkA (T := T.swap) ε (T.mem_swap_α.mpr h)
  rw [len_swap] at this
  exact this

/-- The first label of the first row gets the last `α`-rank. -/
theorem rotA_rkA_of_eq_zero {i : ι} (h : i ∈ T.α) (h0 : T.rkA i = 0) :
    (T.rotA ε).rkA i = T.len - 1 := by
  rw [rotA_rkA ε h, pred_mod_eq (Strip.rkA_lt h)]; simp only [h0, ↓reduceIte]

/-- The other labels lose one rank. -/
theorem rotA_rkA_of_pos {i : ι} (h : i ∈ T.α) (h0 : 0 < T.rkA i) :
    (T.rotA ε).rkA i = T.rkA i - 1 := by
  rw [rotA_rkA ε h, pred_mod_eq (Strip.rkA_lt h)]; simp only [h0.ne', ↓reduceIte]

theorem rotB_rkB_of_eq_zero {i : ι} (h : i ∈ T.α) (h0 : T.rkB i = 0) :
    (T.rotB ε).rkB i = T.len - 1 := by
  rw [rotB_rkB ε h, pred_mod_eq (Strip.rkB_lt h)]; simp only [h0, ↓reduceIte]

theorem rotB_rkB_of_pos {i : ι} (h : i ∈ T.α) (h0 : 0 < T.rkB i) :
    (T.rotB ε).rkB i = T.rkB i - 1 := by
  rw [rotB_rkB ε h, pred_mod_eq (Strip.rkB_lt h)]; simp only [h0.ne', ↓reduceIte]

variable (T)

theorem rotA_ρ (i : ι) :
    (T.rotA ε).ρ i = if T.α.head? = some i then ε * T.ρ i else T.ρ i := rfl

theorem rotB_ρ (i : ι) :
    (T.rotB ε).ρ i = if T.β.head? = some i then ε * T.ρ i else T.ρ i := rfl

variable {T}

theorem rotA_ρ_of_eq_zero {i : ι} (h : i ∈ T.α) (h0 : T.rkA i = 0) :
    (T.rotA ε).ρ i = ε * T.ρ i := by
  simp only [rotA_ρ, T.head?_α_iff.mpr ⟨h, h0⟩, ↓reduceIte]

theorem rotA_ρ_of_pos {i : ι} (h0 : 0 < T.rkA i) : (T.rotA ε).ρ i = T.ρ i := by
  have : ¬ T.α.head? = some i := fun h ↦ by have := (T.head?_α_iff.mp h).2; omega
  simp only [rotA_ρ, this, ↓reduceIte]

theorem rotB_ρ_of_eq_zero {i : ι} (h : i ∈ T.α) (h0 : T.rkB i = 0) :
    (T.rotB ε).ρ i = ε * T.ρ i := by
  simp only [rotB_ρ, T.head?_β_iff.mpr ⟨h, h0⟩, ↓reduceIte]

theorem rotB_ρ_of_pos {i : ι} (h0 : 0 < T.rkB i) : (T.rotB ε).ρ i = T.ρ i := by
  have : ¬ T.β.head? = some i := fun h ↦ by have := (T.head?_β_iff.mp h).2; omega
  simp only [rotB_ρ, this, ↓reduceIte]

variable (T)

@[simp] theorem rotA_one_ρ : (T.rotA 1).ρ = T.ρ := by
  funext i; rw [rotA_ρ, one_mul, ite_self]

@[simp] theorem rotB_one_ρ : (T.rotB 1).ρ = T.ρ := by
  funext i; rw [rotB_ρ, one_mul, ite_self]

@[simp] theorem ratioClass_rotA_one (τ : ℤˣ) : (T.rotA 1).ratioClass τ = T.ratioClass τ := by
  rw [ratioClass, rotA_labels, rotA_one_ρ]; rfl

@[simp] theorem ratioClass_rotB_one (τ : ℤˣ) : (T.rotB 1).ratioClass τ = T.ratioClass τ := by
  rw [ratioClass, rotB_labels, rotB_one_ρ]; rfl

theorem rotA_rotB (εA εB : ℤˣ) : (T.rotA εA).rotB εB = (T.rotB εB).rotA εA := by
  refine ext' rfl rfl (funext fun i ↦ ?_)
  by_cases hA : T.α.head? = some i <;> by_cases hB : T.β.head? = some i <;>
    simp only [rotA_ρ, rotB_ρ, rotA_β, rotB_α, hA, hB, ↓reduceIte, mul_left_comm]

/-! ### Iterated rotations -/

theorem rotA_iterate_β (n : ℕ) : ((fun U : Strip ι ↦ U.rotA ε)^[n] T).β = T.β := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', rotA_β, ih]

theorem rotA_iterate_α (n : ℕ) :
    ((fun U : Strip ι ↦ U.rotA ε)^[n] T).α = T.α.rotate n := by
  induction n with
  | zero => exact (List.rotate_zero _).symm
  | succ n ih => rw [Function.iterate_succ_apply', rotA_α, ih, List.rotate_rotate]

theorem rotB_iterate_α (n : ℕ) : ((fun U : Strip ι ↦ U.rotB ε)^[n] T).α = T.α := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', rotB_α, ih]

theorem rotB_iterate_β (n : ℕ) :
    ((fun U : Strip ι ↦ U.rotB ε)^[n] T).β = T.β.rotate n := by
  induction n with
  | zero => exact (List.rotate_zero _).symm
  | succ n ih => rw [Function.iterate_succ_apply', rotB_β, ih, List.rotate_rotate]

theorem rotA_iterate_len (n : ℕ) : ((fun U : Strip ι ↦ U.rotA ε)^[n] T).len = T.len := by
  rw [← length_α, rotA_iterate_α, List.length_rotate, length_α]

theorem rotB_iterate_len (n : ℕ) : ((fun U : Strip ι ↦ U.rotB ε)^[n] T).len = T.len := by
  rw [← length_α, rotB_iterate_α, length_α]

theorem rotA_iterate_labels (n : ℕ) :
    ((fun U : Strip ι ↦ U.rotA ε)^[n] T).labels = T.labels := by
  ext i; rw [mem_labels, rotA_iterate_α, List.mem_rotate, mem_labels]

theorem rotB_iterate_labels (n : ℕ) :
    ((fun U : Strip ι ↦ U.rotB ε)^[n] T).labels = T.labels := by
  ext i; rw [mem_labels, rotB_iterate_α, mem_labels]

end Strip
end SignedPermutationSnarks
end GraphPuzzles
