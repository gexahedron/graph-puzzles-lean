module

public import GraphPuzzles.SignedPermutationSnarks.ApiRestrict

@[expose] public section

/-!
# Basic lemmas: deletion and contraction of a block
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem filter_eq_singleton {l : List ι} (hl : l.Nodup) {P : ι → Bool} {r : ι} (hr : r ∈ l)
    (h : ∀ a ∈ l, P a = true ↔ a = r) : l.filter P = [r] := by
  rw [← List.perm_singleton, List.perm_ext_iff_of_nodup (hl.filter _) (List.nodup_singleton r)]
  intro a
  rw [List.mem_filter, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact (h a h1).mp h2
  · rintro rfl
    exact ⟨hr, (h a hr).mpr rfl⟩

namespace Strip

variable (T : Strip ι)

/-! ## `setRatio` -/

@[simp] theorem setRatio_α (r : ι) (τ : ℤˣ) : (T.setRatio r τ).α = T.α := rfl

@[simp] theorem setRatio_β (r : ι) (τ : ℤˣ) : (T.setRatio r τ).β = T.β := rfl

@[simp] theorem setRatio_len (r : ι) (τ : ℤˣ) : (T.setRatio r τ).len = T.len := rfl

@[simp] theorem setRatio_rkA (r : ι) (τ : ℤˣ) (i : ι) : (T.setRatio r τ).rkA i = T.rkA i := rfl

@[simp] theorem setRatio_rkB (r : ι) (τ : ℤˣ) (i : ι) : (T.setRatio r τ).rkB i = T.rkB i := rfl

@[simp] theorem setRatio_labels (r : ι) (τ : ℤˣ) : (T.setRatio r τ).labels = T.labels := rfl

@[simp] theorem setRatio_ρ_self (r : ι) (τ : ℤˣ) : (T.setRatio r τ).ρ r = τ := by
  simp [setRatio]

theorem setRatio_ρ_of_ne {r i : ι} (h : i ≠ r) (τ : ℤˣ) : (T.setRatio r τ).ρ i = T.ρ i := by
  simp [setRatio, h]

theorem setRatio_isBlockAt_iff {r : ι} {τ : ℤˣ} {J : Finset ι} {p q : ℕ} :
    (T.setRatio r τ).IsBlockAt J p q ↔ T.IsBlockAt J p q := Iff.rfl

theorem setRatio_self (r : ι) : T.setRatio r (T.ρ r) = T :=
  ext' rfl rfl (Function.update_eq_self r T.ρ)

/-! ## `erase` and `contract` for any set of labels -/

@[simp] theorem erase_ρ (J : Finset ι) : (T.erase J).ρ = T.ρ := rfl

theorem erase_swap (J : Finset ι) : T.swap.erase J = (T.erase J).swap := by
  rw [erase, labels_swap]; rfl

theorem mem_erase_α {J : Finset ι} {i : ι} : i ∈ (T.erase J).α ↔ i ∈ T.α ∧ i ∉ J := by
  rw [erase, mem_restrict_α, Finset.mem_sdiff, mem_labels]; tauto

theorem labels_erase (J : Finset ι) : (T.erase J).labels = T.labels \ J := by
  ext i; rw [mem_labels, mem_erase_α, Finset.mem_sdiff, mem_labels]

@[simp] theorem contract_ρ_self (J : Finset ι) (r : ι) (τ : ℤˣ) : (T.contract J r τ).ρ r = τ :=
  setRatio_ρ_self _ r τ

theorem contract_ρ_of_ne (J : Finset ι) {r i : ι} (h : i ≠ r) (τ : ℤˣ) :
    (T.contract J r τ).ρ i = T.ρ i :=
  setRatio_ρ_of_ne _ h τ

theorem contract_swap (J : Finset ι) (r : ι) (τ : ℤˣ) :
    T.swap.contract J r τ = (T.contract J r τ).swap := by
  rw [contract, labels_swap]; rfl

theorem mem_contract_α {J : Finset ι} {r : ι} {τ : ℤˣ} (hr : r ∈ T.α) {i : ι} :
    i ∈ (T.contract J r τ).α ↔ i = r ∨ (i ∈ T.α ∧ i ∉ J) := by
  rw [contract, setRatio_α, mem_restrict_α, Finset.mem_insert, Finset.mem_sdiff, mem_labels]
  constructor
  · rintro ⟨h, rfl | h'⟩
    · exact Or.inl rfl
    · exact Or.inr h'
  · rintro (rfl | h)
    · exact ⟨hr, Or.inl rfl⟩
    · exact ⟨h.1, Or.inr h⟩

theorem labels_contract {J : Finset ι} {r : ι} {τ : ℤˣ} (hr : r ∈ T.α) :
    (T.contract J r τ).labels = insert r (T.labels \ J) := by
  ext i
  rw [mem_labels, mem_contract_α T hr, Finset.mem_insert, Finset.mem_sdiff, mem_labels]

variable {T} {J : Finset ι} {p q : ℕ}

/-! ## The rows after deletion or contraction of a block -/

namespace IsBlockAt

theorem filter_split (P : ι → Bool) (k : ℕ)
    (h1 : ∀ i ∈ T.α, T.rkA i < p → P i = true) (h2 : ∀ i ∈ T.α, p + k ≤ T.rkA i → P i = true) :
    T.α.filter P = T.α.take p ++ ((T.segA p k).filter P ++ T.α.drop (p + k)) := by
  conv_lhs => rw [T.α_eq_append p k]
  rw [List.filter_append, List.filter_append]
  congr 1
  · rw [List.filter_eq_self]
    intro a ha
    have := (mem_take_iff_idxOf T.nodup p a).mp ha
    exact h1 a this.1 this.2
  · congr 1
    rw [List.filter_eq_self]
    intro a ha
    have := (mem_drop_iff_idxOf T.nodup (p + k) a).mp ha
    exact h2 a this.1 this.2

/-- The first row of `T - J`. -/
theorem erase_α (h : T.IsBlockAt J p q) :
    (T.erase J).α = T.α.take p ++ T.α.drop (p + J.card) := by
  have hout : ∀ i ∈ T.α, i ∉ J → decide (i ∈ T.labels \ J) = true := fun i hi hJ ↦ by
    rw [decide_eq_true_eq, Finset.mem_sdiff, mem_labels]; exact ⟨hi, hJ⟩
  rw [erase, Strip.restrict_α, filter_split (p := p) _ J.card
    (fun i hi h' ↦ hout i hi fun hJ ↦ by have := h.le_rkA hJ; omega)
    (fun i hi h' ↦ hout i hi fun hJ ↦ by have := h.rkA_lt hJ; omega)]
  have : (T.segA p J.card).filter (· ∈ T.labels \ J) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [decide_eq_true_eq, Finset.mem_sdiff, not_and_not_right]
    exact fun _ ↦ h.mem_iff_A.mpr (T.mem_segA.mp ha)
  rw [this, List.nil_append]

/-- The second row of `T - J`. -/
theorem erase_β (h : T.IsBlockAt J p q) :
    (T.erase J).β = T.β.take q ++ T.β.drop (q + J.card) := by
  have := h.swap.erase_α
  rwa [erase_swap] at this

/-- The first row of `T /_τ J`. -/
theorem contract_α (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) :
    (T.contract J r τ).α = T.α.take p ++ r :: T.α.drop (p + J.card) := by
  have hout : ∀ i ∈ T.α, i ∉ J → decide (i ∈ insert r (T.labels \ J)) = true := fun i hi hJ ↦ by
    rw [decide_eq_true_eq, Finset.mem_insert, Finset.mem_sdiff, mem_labels]
    exact Or.inr ⟨hi, hJ⟩
  rw [contract, setRatio_α, Strip.restrict_α, filter_split (p := p) _ J.card
    (fun i hi h' ↦ hout i hi fun hJ ↦ by have := h.le_rkA hJ; omega)
    (fun i hi h' ↦ hout i hi fun hJ ↦ by have := h.rkA_lt hJ; omega)]
  have : (T.segA p J.card).filter (· ∈ insert r (T.labels \ J)) = [r] := by
    refine filter_eq_singleton (T.segA_nodup _ _) (T.mem_segA.mpr (h.mem_iff_A.mp hr)) ?_
    intro a ha
    have haJ : a ∈ J := h.mem_iff_A.mpr (T.mem_segA.mp ha)
    rw [decide_eq_true_eq, Finset.mem_insert, Finset.mem_sdiff]
    exact or_iff_left fun h' ↦ h'.2 haJ
  rw [this, List.singleton_append]

/-- The second row of `T /_τ J`. -/
theorem contract_β (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) :
    (T.contract J r τ).β = T.β.take q ++ r :: T.β.drop (q + J.card) := by
  have := h.swap.contract_α hr τ
  rwa [contract_swap] at this

/-! ## Lengths and ranks -/

theorem len_erase (h : T.IsBlockAt J p q) : (T.erase J).len = T.len - J.card := by
  have := h.leA
  rw [← length_α, h.erase_α, List.length_append, List.length_take, List.length_drop, length_α]
  omega

theorem len_contract (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) :
    (T.contract J r τ).len = T.len - J.card + 1 := by
  have := h.leA
  rw [← length_α, h.contract_α hr, List.length_append, List.length_cons, List.length_take,
    List.length_drop, length_α]
  omega

/-- Labels before the block keep their `α`-rank in `T - J`. -/
theorem rkA_erase_of_lt (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α) (hp : T.rkA i < p) :
    (T.erase J).rkA i = T.rkA i := by
  have := h.leA
  apply rkA_eq_of_getElem?
  rw [h.erase_α, List.getElem?_append_left (by rw [List.length_take, length_α]; omega),
    List.getElem?_take_of_lt hp, getElem?_rkA hi]

/-- Labels after the block: the `α`-rank in `T - J` is smaller by `|J|`. -/
theorem rkA_erase_of_le (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α)
    (hp : p + J.card ≤ T.rkA i) : (T.erase J).rkA i = T.rkA i - J.card := by
  have := h.leA
  have hl : (T.α.take p).length = p := by rw [List.length_take, length_α]; omega
  apply rkA_eq_of_getElem?
  rw [h.erase_α, List.getElem?_append_right (by omega), hl, List.getElem?_drop,
    show p + J.card + (T.rkA i - J.card - p) = T.rkA i by omega, getElem?_rkA hi]

theorem rkB_erase_of_lt (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α) (hq : T.rkB i < q) :
    (T.erase J).rkB i = T.rkB i := by
  have := h.swap.rkA_erase_of_lt (T.mem_swap_α.mpr hi) hq
  rwa [erase_swap] at this

theorem rkB_erase_of_le (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α)
    (hq : q + J.card ≤ T.rkB i) : (T.erase J).rkB i = T.rkB i - J.card := by
  have := h.swap.rkA_erase_of_le (T.mem_swap_α.mpr hi) hq
  rwa [erase_swap] at this

/-- The `α`-rank of the new label. -/
theorem rkA_contract_self (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) :
    (T.contract J r τ).rkA r = p := by
  have := h.leA
  have hl : (T.α.take p).length = p := by rw [List.length_take, length_α]; omega
  apply rkA_eq_of_getElem?
  rw [h.contract_α hr, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

theorem rkB_contract_self (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) :
    (T.contract J r τ).rkB r = q := by
  have := h.swap.rkA_contract_self hr τ
  rwa [contract_swap] at this

/-- Labels before the block keep their `α`-rank in `T /_τ J`. -/
theorem rkA_contract_of_lt (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) {i : ι}
    (hi : i ∈ T.α) (hp : T.rkA i < p) : (T.contract J r τ).rkA i = T.rkA i := by
  have := h.leA
  apply rkA_eq_of_getElem?
  rw [h.contract_α hr, List.getElem?_append_left (by rw [List.length_take, length_α]; omega),
    List.getElem?_take_of_lt hp, getElem?_rkA hi]

/-- Labels after the block: the `α`-rank in `T /_τ J` is smaller by `|J| - 1`. -/
theorem rkA_contract_of_le (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) {i : ι}
    (hi : i ∈ T.α) (hp : p + J.card ≤ T.rkA i) :
    (T.contract J r τ).rkA i = T.rkA i - (J.card - 1) := by
  have := h.leA
  have hc := h.card_pos
  have hl : (T.α.take p).length = p := by rw [List.length_take, length_α]; omega
  apply rkA_eq_of_getElem?
  rw [h.contract_α hr, List.getElem?_append_right (by omega), hl,
    show T.rkA i - (J.card - 1) - p = (T.rkA i - J.card - p) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_drop,
    show p + J.card + (T.rkA i - J.card - p) = T.rkA i by omega, getElem?_rkA hi]

theorem rkB_contract_of_lt (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) {i : ι}
    (hi : i ∈ T.α) (hq : T.rkB i < q) : (T.contract J r τ).rkB i = T.rkB i := by
  have := h.swap.rkA_contract_of_lt hr τ (T.mem_swap_α.mpr hi) hq
  rwa [contract_swap] at this

theorem rkB_contract_of_le (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) {i : ι}
    (hi : i ∈ T.α) (hq : q + J.card ≤ T.rkB i) :
    (T.contract J r τ).rkB i = T.rkB i - (J.card - 1) := by
  have := h.swap.rkA_contract_of_le hr τ (T.mem_swap_α.mpr hi) hq
  rwa [contract_swap] at this

theorem mem_contract (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J) (τ : ℤˣ) {i : ι} :
    i ∈ (T.contract J r τ).α ↔ i = r ∨ (i ∈ T.α ∧ i ∉ J) :=
  T.mem_contract_α (h.mem_α hr)

end IsBlockAt

end Strip
end SignedPermutationSnarks
end GraphPuzzles
