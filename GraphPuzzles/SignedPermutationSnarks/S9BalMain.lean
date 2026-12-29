module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# The balance system (Lemma 9.3)

`s9BalanceStatement`: a closed current system for the signs `(1, -1)` exists if and only if the
balance system of the all-negative form is solvable, for each choice of the two directions.

For the directions of the rows the translation is explicit: `φ_i = x_{j+1}` for the label `i` of
`α`-rank `j`, and `ψ_i = (-1)^k y_{k+1}` for the label `i` of `β`-rank `k`. The other directions
follow from the invariance of `Closed` and of the bits under `revA` and `revB`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Bal

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic predecessors -/

omit [DecidableEq ι] in
theorem getD_of_lt (l : List ι) (i₀ : ι) {j : ℕ} (h : j < l.length) : l.getD j i₀ = l[j] := by
  simp [h]

theorem pred_mod {k n : ℕ} (hk : k < n) :
    (k + n - 1) % n = if k = 0 then n - 1 else k - 1 := by
  split_ifs with h
  · subst h
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show k + n - 1 = k - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem idxOf_cycPrev {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycPrev l i) = if l.idxOf i = 0 then l.length - 1 else l.idxOf i - 1 := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  rw [← pred_mod hk]
  have hm : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold cycPrev
  rw [getD_of_lt _ _ hm]
  exact hl.idxOf_getElem _ hm

theorem cycPrev_mem {l : List ι} {i : ι} (hi : i ∈ l) : cycPrev l i ∈ l := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hm : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold cycPrev
  rw [getD_of_lt _ _ hm]
  exact List.getElem_mem hm

/-- The label before the gap `j` in the cyclic order given by `l`. -/
def gapLabel (l : List ι) (i₀ : ι) (j : ℕ) : ι := l.getD ((j + l.length - 1) % l.length) i₀

omit [DecidableEq ι] in
theorem gapLabel_mem {l : List ι} (i₀ : ι) (h : 0 < l.length) (j : ℕ) :
    gapLabel l i₀ j ∈ l := by
  have hm : (j + l.length - 1) % l.length < l.length := Nat.mod_lt _ h
  unfold gapLabel
  rw [getD_of_lt _ _ hm]
  exact List.getElem_mem hm

theorem gapLabel_succ {l : List ι} (i₀ : ι) {i : ι} (hi : i ∈ l) :
    gapLabel l i₀ (l.idxOf i + 1) = i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  unfold gapLabel
  rw [show l.idxOf i + 1 + l.length - 1 = l.idxOf i + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk, getD_of_lt _ _ hk]
  exact List.getElem_idxOf hk

theorem gapLabel_idxOf {l : List ι} (i₀ : ι) {i : ι} (hi : i ∈ l) :
    gapLabel l i₀ (l.idxOf i) = cycPrev l i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hm : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold gapLabel cycPrev
  rw [getD_of_lt _ _ hm, getD_of_lt _ _ hm]

omit [DecidableEq ι] in
theorem gapLabel_zero (l : List ι) (i₀ : ι) (h : 0 < l.length) :
    gapLabel l i₀ 0 = gapLabel l i₀ l.length := by
  unfold gapLabel
  rw [show l.length + l.length - 1 = 0 + l.length - 1 + l.length by omega, Nat.add_mod_right]

/-! ## Changes of the bits -/

theorem isBalance_congr {P P' : List ι} {R R' : ι → Bool} {φ ψ : ι → ZMod 5}
    (h : ∀ i ∈ P, R i = R' i) (hb : IsBalance P P' R φ ψ) : IsBalance P P' R' φ ψ := by
  intro i hi
  rw [← h i hi]
  exact hb i hi

/-- Flipping all bits is compensated by the sign of `φ`. -/
theorem isBalance_flip {P P' : List ι} {R : ι → Bool} {φ ψ : ι → ZMod 5}
    (hb : IsBalance P P' R φ ψ) : IsBalance P P' (fun i ↦ !R i) (fun i ↦ -φ i) ψ := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := hb i hi
  refine ⟨neg_ne_zero.mpr h1, h2, fun h ↦ h3 (neg_injective h), ?_⟩
  rw [h4]
  cases h : R i <;> simp [h] <;> ring

theorem exists_isBalance_bne (P P' : List ι) (R : ι → Bool) (c : Bool) :
    (∃ φ ψ, IsBalance P P' (fun i ↦ R i != c) φ ψ) ↔ ∃ φ ψ, IsBalance P P' R φ ψ := by
  cases c
  · simp
  · constructor
    · rintro ⟨φ, ψ, h⟩
      exact ⟨_, _, isBalance_congr (fun i _ ↦ by simp) (isBalance_flip h)⟩
    · rintro ⟨φ, ψ, h⟩
      exact ⟨_, _, isBalance_congr (fun i _ ↦ by simp) (isBalance_flip h)⟩

/-! ## The directions of the rows -/

/-- The sign in the balance equation for the raw bits. -/
theorem rawBit_sign (T : Strip ι) (i : ι) :
    (if T.rawBit i then (1 : ZMod 5) else -1) = (-1) ^ T.rkB i * sg (T.ρ i) := by
  unfold Strip.rawBit
  rcases Int.units_eq_one_or (T.ρ i) with h | h <;>
    rcases Nat.even_or_odd (T.rkB i) with hk | hk
  · simp [h, hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk, sg]
  · simp [h, hk.neg_one_pow, hk, sg]
  · simp [h, hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk, sg]
  · simp [h, hk.neg_one_pow, hk, sg]

theorem sq_pow_neg_one (k : ℕ) : ((-1 : ZMod 5) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

theorem pow_neg_one_ne (k : ℕ) : ((-1 : ZMod 5) ^ k) ≠ 0 := by
  intro h
  have := sq_pow_neg_one k
  rw [h] at this
  revert this
  decide

theorem mul_ne_zero_five : ∀ {a b : ZMod 5}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide

theorem balance_of_closed (T : Strip ι) (hodd : Odd T.len) (h : T.Closed 1 (-1)) :
    ∃ φ ψ, IsBalance T.α T.β T.rawBit φ ψ := by
  obtain ⟨x, y, hcs, hx, hy⟩ := h
  have hx' : x 0 = x T.len := by simpa [sg] using hx
  have hy' : y 0 = -y T.len := by simpa [sg] using hy
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  refine ⟨fun i ↦ x (T.rkA i + 1), fun i ↦ (-1) ^ T.rkB i * y (T.rkB i + 1), fun i hi ↦ ?_⟩
  have hiB : i ∈ T.β := T.perm.mem_iff.mp hi
  have hA : T.rkA i < T.len := List.idxOf_lt_length_iff.mpr hi
  have hB : T.rkB i < T.len := hlen ▸ List.idxOf_lt_length_iff.mpr hiB
  have eA : x (T.rkA (cycPrev T.α i) + 1) = x (T.rkA i) := by
    have e : T.rkA (cycPrev T.α i) = if T.rkA i = 0 then T.len - 1 else T.rkA i - 1 :=
      idxOf_cycPrev T.nodup hi
    rw [e]
    split_ifs with h0
    · rw [h0, hx', Nat.sub_add_cancel (by omega)]
    · rw [Nat.sub_add_cancel (by omega)]
  have eB : (-1) ^ T.rkB (cycPrev T.β i) * y (T.rkB (cycPrev T.β i) + 1) =
      -((-1) ^ T.rkB i * y (T.rkB i)) := by
    have e : T.rkB (cycPrev T.β i) = if T.rkB i = 0 then T.len - 1 else T.rkB i - 1 := by
      rw [← hlen]
      exact idxOf_cycPrev (T.perm.nodup_iff.mp T.nodup) hiB
    rw [e]
    split_ifs with h0
    · rw [h0, hy', Nat.sub_add_cancel (by omega)]
      have : Even (T.len - 1) := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      rw [this.neg_one_pow]; ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
      ring
  refine ⟨hcs.x_ne _ (by omega), mul_ne_zero_five (pow_neg_one_ne _) (hcs.y_ne _ (by omega)), ?_, ?_⟩
  · simp only [eA]
    exact hcs.step i hi
  · simp only [eA, eB]
    rw [rawBit_sign, mul_assoc, ← hcs.ratio i hi]
    ring

theorem closed_of_balance (T : Strip ι) (hodd : Odd T.len) {φ ψ : ι → ZMod 5}
    (h : IsBalance T.α T.β T.rawBit φ ψ) : T.Closed 1 (-1) := by
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have hpos : 0 < T.len := hodd.pos
  obtain ⟨i₀, -⟩ := List.exists_mem_of_length_pos hpos
  have mB : ∀ j, gapLabel T.β i₀ j ∈ T.α := fun j ↦
    T.perm.mem_iff.mpr (gapLabel_mem i₀ (by omega) j)
  refine ⟨fun j ↦ φ (gapLabel T.α i₀ j), fun k ↦ -((-1) ^ k * ψ (gapLabel T.β i₀ k)),
    ⟨fun j _ ↦ (h _ (gapLabel_mem i₀ hpos j)).1,
      fun k _ ↦ neg_ne_zero.mpr (mul_ne_zero_five (pow_neg_one_ne _) (h _ (mB k)).2.1), ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have hiB : i ∈ T.β := T.perm.mem_iff.mp hi
    obtain ⟨-, -, -, h4⟩ := h i hi
    have a1 : gapLabel T.α i₀ (T.rkA i + 1) = i := gapLabel_succ i₀ hi
    have a2 : gapLabel T.α i₀ (T.rkA i) = cycPrev T.α i := gapLabel_idxOf i₀ hi
    have b1 : gapLabel T.β i₀ (T.rkB i + 1) = i := gapLabel_succ i₀ hiB
    have b2 : gapLabel T.β i₀ (T.rkB i) = cycPrev T.β i := gapLabel_idxOf i₀ hiB
    simp only [a1, a2, b1, b2]
    rw [rawBit_sign] at h4
    calc _ = (-1) ^ T.rkB i * (ψ i + ψ (cycPrev T.β i)) := by rw [pow_succ]; ring
      _ = ((-1) ^ T.rkB i * (-1) ^ T.rkB i) * (sg (T.ρ i) * (φ i - φ (cycPrev T.α i))) := by
        rw [h4]; ring
      _ = _ := by rw [sq_pow_neg_one, one_mul]
  · intro i hi
    have a1 : gapLabel T.α i₀ (T.rkA i + 1) = i := gapLabel_succ i₀ hi
    have a2 : gapLabel T.α i₀ (T.rkA i) = cycPrev T.α i := gapLabel_idxOf i₀ hi
    simp only [a1, a2]
    exact (h i hi).2.2.1
  · have e : gapLabel T.α i₀ 0 = gapLabel T.α i₀ T.len := gapLabel_zero T.α i₀ hpos
    simp [e, sg]
  · have e : gapLabel T.β i₀ 0 = gapLabel T.β i₀ T.len := by
      rw [← hlen]; exact gapLabel_zero T.β i₀ (by omega)
    simp [e, sg, hodd.neg_one_pow]

/-- **Lemma 9.3** for the directions of the rows. No assumed statement is needed. -/
theorem closed_iff_balance (T : Strip ι) (hodd : Odd T.len) :
    T.Closed 1 (-1) ↔ ∃ φ ψ, IsBalance T.α T.β T.bitR φ ψ := by
  refine Iff.trans ?_ (exists_isBalance_bne T.α T.β T.rawBit _).symm
  exact ⟨balance_of_closed T hodd, fun ⟨_, _, h⟩ ↦ closed_of_balance T hodd h⟩

/-! ## All directions -/

theorem exists_isBalance_congr {P P' : List ι} {R R' : ι → Bool} (h : ∀ i ∈ P, R i = R' i) :
    (∃ φ ψ, IsBalance P P' R φ ψ) ↔ ∃ φ ψ, IsBalance P P' R' φ ψ :=
  ⟨fun ⟨φ, ψ, hb⟩ ↦ ⟨φ, ψ, isBalance_congr h hb⟩,
    fun ⟨φ, ψ, hb⟩ ↦ ⟨φ, ψ, isBalance_congr (fun i hi ↦ (h i hi).symm) hb⟩⟩

theorem closed_iff_balance_dirB (hC : ClosedSymStatement) (hS : S9BitSymStatement)
    (T : Strip ι) (d' : Bool) (hodd : Odd T.len) :
    T.Closed 1 (-1) ↔ ∃ φ ψ, IsBalance T.α (dirRow d' T.β) T.bitR φ ψ := by
  cases d'
  · rw [← (hC ι T 1 (-1)).2.2.2.1, closed_iff_balance T.revB hodd]
    exact exists_isBalance_congr fun i hi ↦ (hS ι T hodd i hi).2.2.2.1
  · exact closed_iff_balance T hodd

/-- **Lemma 9.3**, for each choice of the directions of the two rims. -/
theorem s9BalanceStatement (hC : ClosedSymStatement) (hS : S9BitSymStatement) :
    S9BalanceStatement := by
  intro ι _ T d d' hodd _
  cases d
  · have hodd' : Odd T.revA.len := by
      have e : T.revA.len = T.len := List.length_reverse
      rwa [e]
    rw [← (hC ι T 1 (-1)).2.2.1, closed_iff_balance_dirB hC hS T.revA d' hodd']
    exact exists_isBalance_congr fun i hi ↦
      (hS ι T hodd i (List.mem_reverse.mp hi)).2.2.1
  · exact closed_iff_balance_dirB hC hS T d' hodd

end S9Bal
end SignedPermutationSnarks
end GraphPuzzles
