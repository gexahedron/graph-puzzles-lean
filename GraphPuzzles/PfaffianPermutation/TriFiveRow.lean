module

public import GraphPuzzles.PfaffianPermutation.TriFiveStatements
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1: five slots on a row, and an outside label
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

open BergeFulkersonPermutation BergeFulkersonPermutation.Cover RemovableCircuits

variable {n : ℕ}

/-- The distances from another slot. -/
theorem off_base (r i x : Fin n) :
    off i x = if off r i ≤ off r x then off r x - off r i else off r x + n - off r i := by
  have := r.isLt
  have := i.isLt
  have := x.isLt
  rw [Basic.off_eq i x, Basic.off_eq r i, Basic.off_eq r x]
  split_ifs <;> omega

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem off_self (i : Fin n) : off i i = 0 := by simp [Basic.off_eq]

theorem off_pos {i j : Fin n} (h : i ≠ j) : 0 < off i j := by
  rcases Nat.eq_zero_or_pos (off i j) with e | e
  · have := sh_off i j
    rw [e, sh_zero] at this
    exact absurd this h
  · exact e

theorem off_inj (r : Fin n) {x y : Fin n} (h : off r x = off r y) : x = y := by
  rw [← sh_off r x, h, sh_off]

/-- Subtraction in `Fin 5`. -/
theorem sub_val (i j : Fin 5) :
    (j - i).val = if i.val ≤ j.val then j.val - i.val else j.val + 5 - i.val := by
  revert i j; decide

variable {g : Fin 5 → Fin n}

/-- The cyclic order of the five slots. -/
theorem row_lt (hg : StrictMono fun j ↦ off (g 0) (g j)) (i j q : Fin 5) :
    off (g i) (g j) < off (g i) (g q) ↔ (j - i).val < (q - i).val := by
  have h1 := hg.le_iff_le (a := i) (b := j)
  have h2 := hg.le_iff_le (a := i) (b := q)
  have h3 := hg.lt_iff_lt (a := j) (b := q)
  have b1 := off_lt (g 0) (g i)
  have b2 := off_lt (g 0) (g j)
  have b3 := off_lt (g 0) (g q)
  rw [off_base (g 0) (g i) (g j), off_base (g 0) (g i) (g q), sub_val, sub_val]
  simp only [Fin.le_def, Fin.lt_def] at h1 h2 h3
  have := i.isLt
  have := j.isLt
  have := q.isLt
  split_ifs <;> omega

/-- The interval of another slot. -/
theorem row_out (hg : StrictMono fun j ↦ off (g 0) (g j)) {s : Fin n} (hs : ∀ j, s ≠ g j) :
    ∃ k : Fin 5, ∀ i j : Fin 5, off (g i) (g j) < off (g i) s ↔ (j - i).val ≤ (k - i).val := by
  let T : Finset (Fin 5) := Finset.univ.filter fun j ↦ off (g 0) (g j) < off (g 0) s
  have h0 : (0 : Fin 5) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [off_self]
    exact off_pos (hs 0).symm
  have hK := T.max'_mem ⟨0, h0⟩
  have hle : ∀ j, off (g 0) (g j) < off (g 0) s ↔ j ≤ T.max' ⟨0, h0⟩ := by
    intro j
    constructor
    · intro h
      exact T.le_max' j (by simp [T, h])
    · intro h
      exact lt_of_le_of_lt (hg.le_iff_le.2 h) (Finset.mem_filter.1 hK).2
  refine ⟨T.max' ⟨0, h0⟩, fun i j ↦ ?_⟩
  generalize T.max' ⟨0, h0⟩ = k at hle
  have h1 := hg.le_iff_le (a := i) (b := j)
  have h2 := hle i
  have h3 := hle j
  have b1 := off_lt (g 0) (g i)
  have b2 := off_lt (g 0) (g j)
  have b3 := off_lt (g 0) s
  have n1 : off (g 0) (g i) ≠ off (g 0) s := fun h ↦ hs i (off_inj _ h).symm
  rw [off_base (g 0) (g i) (g j), off_base (g 0) (g i) s, sub_val, sub_val]
  simp only [Fin.le_def] at h1 h2 h3
  have := i.isLt
  have := j.isLt
  have := k.isLt
  split_ifs <;> omega

/-- The enumeration of the places of an outside label: `k` is its interval of `A`, `p` the number
of its interval of `B` in the order of `B`, and `N` the set of its neighbours on the cycle. -/
theorem enumeration : ∀ k p : Fin 5, ∀ N0 N1 N2 N3 N4 : Bool,
    (∀ i j : Fin 5, i ≠ j → ((((j - i).val ≤ (k - i).val ↔ (3 * j - 3 * i).val ≤ (p - 3 * i).val)) ↔
      ((if j = i + 1 ∨ i = j + 1 then 1 else 0) + (![N0, N1, N2, N3, N4] j).toNat +
        (![N0, N1, N2, N3, N4] i).toNat) % 2 = 1)) →
    (∀ i : Fin 5, ¬ (![N0, N1, N2, N3, N4] i = true ∧ ![N0, N1, N2, N3, N4] (i + 1) = true)) →
    (2 * p = k + 1 ∨ 2 * p = k + 2 ∨ 2 * p = k + 3) ∧ ![N0, N1, N2, N3, N4] (2 * p + 1) = true := by
  decide +kernel

variable {π : Equiv.Perm (Fin n)} {f : Fin 5 → Fin n}

theorem Frame.inj (F : Frame π f) {i j : Fin 5} (h : f i = f j) : i = j :=
  F.reads.1.injective (by simp only [h])

theorem Frame.not_tri (F : Frame π f) {x y z : Fin n} (h1 : Agree π x y) (h2 : Agree π y z)
    (h3 : Agree π x z) : False :=
  F.noTri ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, z, Finset.mem_univ _, h1, h2, h3⟩

/-- The triple rule. -/
theorem triple_rule (hn : n % 2 = 1) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ((off x y < off x z ↔ off (π x) (π y) < off (π x) (π z)) ↔
      ((if Agree π x y then 1 else 0) + (if Agree π y z then 1 else 0) +
        (if Agree π z x then 1 else 0)) % 2 = 1) := by
  rw [← Basic.count_triple π hn hxy hyz hxz]
  exact triple n π hn x y z hxy hyz hxz

/-- The slots of the cycle on `B` in the order of `B`. -/
def rB (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (j : Fin 5) : Fin n := π (f (2 * j))

theorem Frame.monoB (F : Frame π f) : StrictMono fun j ↦ off (rB π f 0) (rB π f j) := by
  have h := F.reads.2
  have e : ∀ j : Fin 5, rowB5 j = 2 * j := by decide
  simp only [e] at h
  exact h

theorem two_three (i : Fin 5) : 2 * (3 * i) = i := by revert i; decide

theorem rB_three (i : Fin 5) : rB π f (3 * i) = π (f i) := by rw [rB, two_three]

/-- The place of an outside label. -/
theorem Frame.outside (F : Frame π f) {t : Fin n} (ht : ∀ i, t ≠ f i) :
    ∃ k p : Fin 5, (∀ i j : Fin 5, off (f i) (f j) < off (f i) t ↔ (j - i).val ≤ (k - i).val) ∧
      (∀ i j : Fin 5, off (rB π f i) (rB π f j) < off (rB π f i) (π t) ↔
        (j - i).val ≤ (p - i).val) ∧
      (2 * p = k + 1 ∨ 2 * p = k + 2 ∨ 2 * p = k + 3) ∧ Agree π t (f (2 * p + 1)) := by
  obtain ⟨k, hk⟩ := row_out F.reads.1 ht
  obtain ⟨p, hp⟩ := row_out F.monoB (s := π t) fun j h ↦ ht _ (π.injective h)
  let N : Fin 5 → Bool := fun i ↦ decide (Agree π t (f i))
  have hN : ![N 0, N 1, N 2, N 3, N 4] = N := by
    funext i; fin_cases i <;> rfl
  have key := enumeration k p (N 0) (N 1) (N 2) (N 3) (N 4)
  rw [hN] at key
  have := key ?_ ?_
  · exact ⟨k, p, hk, hp, this.1, of_decide_eq_true this.2⟩
  · intro i j hij
    have h := triple_rule (π := π) F.odd (fun h ↦ hij (F.inj h)) (ht j).symm (ht i).symm
    have h' := hp (3 * i) (3 * j)
    rw [rB_three, rB_three] at h'
    rw [hk, h', if_congr (F.adj i j) rfl rfl] at h
    rw [h]
    have e1 : (if Agree π (f j) t then 1 else 0) = (N j).toNat := by
      simp only [Basic.agree_symm π F.odd (f j) t, N]
      by_cases c : Agree π t (f j) <;> simp [c]
    have e2 : (if Agree π t (f i) then 1 else 0) = (N i).toNat := by
      simp only [N]
      by_cases c : Agree π t (f i) <;> simp [c]
    rw [e1, e2]
  · rintro i ⟨h1, h2⟩
    exact F.not_tri (of_decide_eq_true h1) ((F.adj i (i + 1)).2 (Or.inl rfl))
      (of_decide_eq_true h2)

end TriFive
end PfaffianPermutation
end GraphPuzzles
