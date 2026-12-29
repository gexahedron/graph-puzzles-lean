module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.5: from a solution of the segment problem to a current system

The label `r = β₁` gets the increment `2`, every other label `i` the increment `ε i`; the currents
are `x j = 2 + 2 ∑ δ` and `y k = 3 + 2 ∑ ρ δ`, which are the paper's `2 x̃_j`, `2 ỹ_k` and
`-2 z̃_k` modulo `5`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Split

variable {ι : Type} [DecidableEq ι]

theorem sum_take_idxOf (l : List ι) (f : ι → ℤ) {i : ι} (hi : i ∈ l) :
    ((l.take (l.idxOf i + 1)).map f).sum = ((l.take (l.idxOf i)).map f).sum + f i := by
  rw [List.take_add_one, List.getElem?_idxOf hi]
  simp

/-- The increments: `2` for `r` and `ε i` for the other labels. -/
def inc (r : ι) (ε : ι → ℤ) (i : ι) : ℤ := if i = r then 2 else ε i

theorem sum_inc {r : ι} (ε : ι → ℤ) {l : List ι} (h : r ∉ l) (j : ℕ) :
    ((l.take j).map (inc r ε)).sum = ((l.take j).map ε).sum := by
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have : i ≠ r := fun h' ↦ h (h' ▸ List.mem_of_mem_take hi)
  simp [inc, this]

omit [DecidableEq ι] in
theorem sum_signed (ρ : ι → ℤˣ) (f : ι → ℤ) (u : ℤˣ) {l : List ι} (h : ∀ i ∈ l, ρ i = u) (j : ℕ) :
    ((l.take j).map (fun i ↦ (ρ i : ℤ) * f i)).sum = (u : ℤ) * ((l.take j).map f).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_of_mem_take hi)]

theorem cast_ne {z : ℤ} (h : ¬ (5 : ℤ) ∣ z) : ((z : ℤ) : ZMod 5) ≠ 0 := fun h' ↦
  h ((ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp h')

theorem cast_eq {z w : ℤ} (h : (5 : ℤ) ∣ z - w) : ((z : ℤ) : ZMod 5) = ((w : ℤ) : ZMod 5) := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - w) 5).mpr h
  push_cast at this
  exact sub_eq_zero.mp this

/-- A solution of the segment problem gives a current system with boundary `(2, 1; 3, 1)`. -/
theorem extends_of_solution (T : Strip ι) (r : ι) (L R B₁ B₂ : List ι) (a : ℤ)
    (hα : T.α = L ++ r :: R) (hβ : T.β = r :: (B₁ ++ B₂)) (hr : T.ρ r = 1)
    (h₁ : ∀ i ∈ B₁, T.ρ i = 1) (h₂ : ∀ i ∈ B₂, T.ρ i = -1) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hL : (Seg.mk 1 L (1 + a)).Solved ε)
    (hR : (Seg.mk (3 + a) R 3).Solved ε) (hB₁ : (Seg.mk 1 B₁ 2).Solved ε)
    (hB₂ : (Seg.mk 3 B₂ 2).Solved ε) : T.Extends 2 1 3 1 := by
  have hnd := T.nodup
  have hnd' := T.perm.nodup_iff.mp T.nodup
  rw [hα] at hnd
  rw [hβ] at hnd'
  have hrL : r ∉ L := fun h ↦ (List.nodup_append.mp hnd).2.2 r h r (by simp) rfl
  have hrR : r ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hrB := (List.nodup_cons.mp hnd').1
  have hrB₁ : r ∉ B₁ := fun h ↦ hrB (by simp [h])
  have hrB₂ : r ∉ B₂ := fun h ↦ hrB (by simp [h])
  have hlen : T.len = L.length + (R.length + 1) := by simp [Strip.len, hα]
  have hlen' : T.len = B₁.length + B₂.length + 1 := by
    rw [Strip.len, T.perm.length_eq, hβ]; simp
  have hrr : inc r ε r = 2 := by simp [inc]
  -- the sums in the two rows
  have hA1 : ∀ j, j ≤ L.length →
      ((T.α.take j).map (inc r ε)).sum = ((L.take j).map ε).sum := by
    intro j hj
    rw [hα, List.take_append_of_le_length hj, sum_inc ε hrL]
  have hA2 : ∀ j, ((T.α.take (L.length + (j + 1))).map (inc r ε)).sum =
      a + 2 + ((R.take j).map ε).sum := by
    intro j
    have h1 := (hL L.length le_rfl).2.2 rfl
    have h2 := sum_inc ε hrL L.length
    simp only [List.take_length] at h1 h2
    rw [hα, List.take_length_add_append, List.take_succ_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, hrr, sum_inc ε hrR, h2]
    linarith
  have hB1 : ∀ k, k ≤ B₁.length →
      ((T.β.take (k + 1)).map (fun i ↦ (T.ρ i : ℤ) * inc r ε i)).sum =
        2 + ((B₁.take k).map ε).sum := by
    intro k hk
    rw [hβ, List.take_succ_cons, List.take_append_of_le_length hk, List.map_cons, List.sum_cons,
      sum_signed _ _ 1 h₁, sum_inc ε hrB₁, hrr, hr]
    simp
  have hB2 : ∀ k,
      ((T.β.take (B₁.length + k + 1)).map (fun i ↦ (T.ρ i : ℤ) * inc r ε i)).sum =
        3 - ((B₂.take k).map ε).sum := by
    intro k
    have h1 := (hB₁ B₁.length le_rfl).2.2 rfl
    have h2 := sum_signed T.ρ (inc r ε) 1 h₁ B₁.length
    rw [sum_inc ε hrB₁] at h2
    simp only [List.take_length] at h1 h2
    rw [hβ, List.take_succ_cons, List.take_length_add_append, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, sum_signed _ _ (-1) h₂, sum_inc ε hrB₂, hrr, hr, h2]
    push_cast
    linarith
  refine ⟨fun j ↦ ((2 + 2 * ((T.α.take j).map (inc r ε)).sum : ℤ) : ZMod 5),
    fun k ↦ ((3 + 2 * ((T.β.take k).map (fun i ↦ (T.ρ i : ℤ) * inc r ε i)).sum : ℤ) : ZMod 5),
    ⟨?_, ?_, ?_, ?_⟩, by simp, ?_, by simp, ?_⟩
  · intro j hj
    refine cast_ne ?_
    by_cases h : j ≤ L.length
    · rw [hA1 j h]
      have := hL j h
      dsimp only at this
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = L.length + (k + 1) := ⟨j - L.length - 1, by omega⟩
      rw [hA2 k]
      have := hR k (by simp only; omega)
      dsimp only at this
      omega
  · intro j hj
    refine cast_ne ?_
    rcases j with _ | j
    · simp
    · by_cases h : j ≤ B₁.length
      · rw [hB1 j h]
        have := hB₁ j h
        dsimp only at this
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = B₁.length + k := ⟨j - B₁.length, by omega⟩
        rw [hB2 k]
        have := hB₂ k (by simp only; omega)
        dsimp only at this
        omega
  · intro i hi
    simp only [Strip.rkA, Strip.rkB]
    rw [sum_take_idxOf _ _ hi, sum_take_idxOf _ _ (T.perm.mem_iff.mp hi)]
    simp only [sg]
    push_cast
    ring
  · intro i hi h
    simp only [Strip.rkA] at h
    rw [sum_take_idxOf _ _ hi] at h
    have h' : ((2 * inc r ε i : ℤ) : ZMod 5) = 0 := by
      push_cast at h ⊢
      refine Eq.trans ?_ (sub_eq_zero.mpr h)
      ring
    refine cast_ne ?_ h'
    unfold inc
    split_ifs
    · norm_num
    · rcases hε i with h | h <;> rw [h] <;> norm_num
  · have h1 := (hR R.length le_rfl).2.2 rfl
    dsimp only at h1 ⊢
    rw [hlen, hA2]
    refine (cast_eq (w := 1) ?_).trans (by simp)
    omega
  · have h1 := (hB₂ B₂.length le_rfl).2.2 rfl
    dsimp only at h1 ⊢
    rw [hlen', hB2]
    refine (cast_eq (w := 1) ?_).trans (by simp)
    omega

end Split
end SignedPermutationSnarks
end GraphPuzzles
