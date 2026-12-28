module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# Supports and perfect matchings

One row at a time. `ct T m` is the number of slots of `T` before the position `m`. The set `T`
alternates in parity if and only if `t + ct T t` has the same parity for all `t` in `T`
(`altRow_iff`). For a set `T` of odd size on a row of odd length this holds if and only if the
other slots can be paired by edges of the rim (`altRow_of_rim`, `exists_rim`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Basic

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation BergeFulkersonPermutation.Cover

variable {n : ℕ}

/-- The number of slots of `T` before the position `m`. -/
def ct (T : Finset (Fin n)) (m : ℕ) : ℕ := (T.filter fun z ↦ z.val < m).card

theorem ct_succ (T : Finset (Fin n)) (q : Fin n) :
    ct T (q.val + 1) = ct T q.val + if q ∈ T then 1 else 0 := by
  unfold ct
  split_ifs with h
  · have e : (T.filter fun z ↦ z.val < q.val + 1) =
        insert q (T.filter fun z ↦ z.val < q.val) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : z.val = q.val
        · exact .inl h3
        · exact .inr ⟨h1, by omega⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Fin.ext h1 ▸ h, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [e, Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]
    congr 1
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : z.val ≠ q.val := fun e ↦ h (Fin.ext e ▸ h1)
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

theorem ct_zero (T : Finset (Fin n)) : ct T 0 = 0 := by simp [ct]

theorem ct_top (T : Finset (Fin n)) : ct T n = T.card := by simp [ct]

theorem ct_between (T : Finset (Fin n)) {x y : Fin n} (hx : x ∈ T) (h : x < y) :
    ct T y.val = ct T x.val + 1 + (T.filter fun z ↦ x < z ∧ z < y).card := by
  have h' : x.val < y.val := h
  have e : (T.filter fun z ↦ z.val < y.val) =
      (T.filter fun z ↦ z.val < x.val + 1) ∪ T.filter fun z ↦ x < z ∧ z < y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Fin.lt_def]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : z.val < x.val + 1
      · exact .inl ⟨h1, h3⟩
      · exact .inr ⟨h1, by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, h3⟩
  have h1 := ct_succ T x
  simp only [hx, ↓reduceIte] at h1
  rw [← h1]
  unfold ct
  rw [e, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro z h1 h2
  simp only [Finset.mem_filter, Fin.lt_def] at h1 h2
  omega

theorem altRow_iff (T : Finset (Fin n)) :
    AltRow T ↔ ∀ x ∈ T, ∀ y ∈ T, (x.val + ct T x.val) % 2 = (y.val + ct T y.val) % 2 := by
  constructor
  · intro h x hx y hy
    rcases lt_trichotomy x y with l | rfl | l
    · have h1 := h x hx y hy l
      have h2 := ct_between T hx l
      have h3 : x.val < y.val := l
      omega
    · rfl
    · have h1 := h y hy x hx l
      have h2 := ct_between T hy l
      have h3 : y.val < x.val := l
      omega
  · intro h x hx y hy l
    have h1 := h x hx y hy
    have h2 := ct_between T hx l
    have h3 : x.val < y.val := l
    omega

theorem rot_symm_val (q : Fin n) :
    ((finRotate n).symm q).val = if q.val = 0 then n - 1 else q.val - 1 := by
  obtain ⟨p, rfl⟩ := (finRotate n).surjective q
  rw [Equiv.symm_apply_apply, finRotate_eq_sh]
  have hp := p.isLt
  have e : (sh p 1).val = (p.val + 1) % n := rfl
  by_cases h : p.val + 1 = n
  · rw [h, Nat.mod_self] at e
    split_ifs
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    split_ifs <;> omega

/-- Rim edges that match all slots outside `T` force the parity condition. -/
theorem altRow_of_rim (T : Finset (Fin n)) (r : Fin n → ℕ)
    (h : ∀ q, r q + r ((finRotate n).symm q) + (if q ∈ T then 1 else 0) = 1) : AltRow T := by
  have key : ∀ m (hm : m < n), (m + ct T (m + 1) + r ⟨m, hm⟩) % 2 =
      (ct T 1 + r ⟨0, by omega⟩) % 2 := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h ⟨m + 1, hm⟩
      have h3 := ct_succ T ⟨m + 1, hm⟩
      have e : (finRotate n).symm ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
        apply Fin.ext
        rw [rot_symm_val]
        simp
      rw [e] at h2
      simp only at h3
      omega
  have key' : ∀ x ∈ T, (x.val + ct T x.val + 1) % 2 =
      (ct T 1 + r ⟨0, x.pos⟩) % 2 := by
    intro x hx
    have h1 := key x.val x.isLt
    have h2 := h x
    have h3 := ct_succ T x
    simp only [hx, ↓reduceIte] at h2 h3
    have h4 : r ⟨x.val, x.isLt⟩ = 0 := by
      change r x = 0
      omega
    omega
  rw [altRow_iff]
  intro x hx y hy
  have h1 := key' x hx
  have h2 := key' y hy
  omega

/-- The parity condition gives rim edges that match all slots outside `T`. -/
theorem exists_rim (hn : n % 2 = 1) (T : Finset (Fin n)) (hT : T.card % 2 = 1) (h : AltRow T) :
    ∃ r : Fin n → ℕ, (∀ q, r q ≤ 1) ∧
      ∀ q, r q + r ((finRotate n).symm q) + (if q ∈ T then 1 else 0) = 1 := by
  rw [altRow_iff] at h
  obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨fun q ↦ (q.val + ct T (q.val + 1) + (t.val + ct T t.val + 1)) % 2,
    fun q ↦ by dsimp only; omega, fun q ↦ ?_⟩
  have h1 := ct_succ T q
  have hq := q.isLt
  simp only [rot_symm_val]
  by_cases h0 : q.val = 0
  · have e : n - 1 + 1 = n := by omega
    simp only [h0, ↓reduceIte, e, ct_top]
    rw [h0, ct_zero] at h1
    by_cases hqT : q ∈ T
    · have h2 := h q hqT t ht
      rw [h0, ct_zero] at h2
      simp only [hqT, ↓reduceIte] at h1 ⊢
      omega
    · simp only [hqT, ↓reduceIte] at h1 ⊢
      omega
  · have e : q.val - 1 + 1 = q.val := by omega
    simp only [h0, ↓reduceIte, e]
    by_cases hqT : q ∈ T
    · have h2 := h q hqT t ht
      simp only [hqT, ↓reduceIte] at h1 ⊢
      omega
    · simp only [hqT, ↓reduceIte] at h1 ⊢
      omega

end Basic
end PfaffianPermutation
end GraphPuzzles
