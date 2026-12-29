module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Colourings of strips (Lemma 2.3 (b))

Explicit proper `3`-edge-colourings of the display of a strip of even length, and of a strip of
odd length with two labels that are both `A`-adjacent and `B`-adjacent.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Col

theorem pred_mod {n r : ℕ} (h : r < n) : (r + n - 1) % n = if r = 0 then n - 1 else r - 1 := by
  split_ifs with h0
  · subst h0
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show r + n - 1 = r - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem succ_mod {n r : ℕ} (h : r < n) : (r + 1) % n = if r + 1 = n then 0 else r + 1 := by
  split_ifs with h0
  · rw [h0, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Colours of a rim of even length. -/
def evenCol (k : ℕ) : Fin 3 := if k % 2 = 0 then 0 else 1

theorem evenCol_ne_two (k : ℕ) : 2 ≠ evenCol k := by
  unfold evenCol
  split_ifs <;> decide

theorem evenCol_ne {n r : ℕ} (hn : Even n) (h : r < n) :
    evenCol r ≠ evenCol ((r + n - 1) % n) := by
  obtain ⟨m, hm⟩ := hn
  rw [pred_mod h]
  unfold evenCol
  split_ifs <;> first | decide | (exfalso; omega)

/-- Colours of a rim of odd length `n`: the edge number `p` has the colour `2`, and the other
edges have alternately the colours `x` and `y`, beginning with `x` after the edge `p`. -/
def oddCol (n p : ℕ) (x y : Fin 3) (k : ℕ) : Fin 3 :=
  if k = p then 2 else if (if p ≤ k then k - p else k + n - p) % 2 = 1 then x else y

/-- The colour of the spoke at the position `r` of the rim coloured by `oddCol`. -/
def oddSpoke (n p : ℕ) (x y : Fin 3) (r : ℕ) : Fin 3 :=
  if r = p then x else if r = (p + 1) % n then y else 2

theorem oddCol_proper {n p r : ℕ} {x y : Fin 3} (hn : Odd n) (hn3 : 2 ≤ n) (hp : p < n)
    (hr : r < n) (hxy : x ≠ y) (hx : x ≠ 2) (hy : y ≠ 2) :
    oddCol n p x y r ≠ oddCol n p x y ((r + n - 1) % n) ∧
      oddSpoke n p x y r ≠ oddCol n p x y r ∧
      oddSpoke n p x y r ≠ oddCol n p x y ((r + n - 1) % n) := by
  obtain ⟨m, hm⟩ := hn
  rw [pred_mod hr]
  unfold oddSpoke oddCol
  rw [succ_mod hp]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    first
    | assumption
    | exact hxy.symm
    | exact hx.symm
    | exact hy.symm
    | (exfalso; omega)

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

theorem rkA_lt {i : ι} (h : i ∈ T.α) : T.rkA i < T.len := List.idxOf_lt_length_iff.mpr h

theorem rkB_lt {i : ι} (h : i ∈ T.α) : T.rkB i < T.len := by
  have h1 : T.rkB i < T.β.length := List.idxOf_lt_length_iff.mpr (T.perm.mem_iff.mp h)
  rwa [← T.perm.length_eq] at h1

theorem rkA_inj {i j : ι} (hi : i ∈ T.α) (h : T.rkA i = T.rkA j) : i = j :=
  (List.idxOf_inj hi).mp h

theorem rkB_inj {i j : ι} (hi : i ∈ T.α) (h : T.rkB i = T.rkB j) : i = j :=
  (List.idxOf_inj (T.perm.mem_iff.mp hi)).mp h

theorem colourable_of_even (hn : Even T.len) : T.Colourable :=
  ⟨evenCol, evenCol, fun _ ↦ 2, fun _ hi ↦
    ⟨⟨evenCol_ne hn (rkA_lt T hi), evenCol_ne_two _, evenCol_ne_two _⟩,
      ⟨evenCol_ne hn (rkB_lt T hi), evenCol_ne_two _, evenCol_ne_two _⟩⟩⟩

/-- The labels `i`, `j` are consecutive in the first row and adjacent in the second. -/
theorem colourable_of_succ (hn : Odd T.len) (hn2 : 2 ≤ T.len) {i j : ι} (hi : i ∈ T.α)
    (hj : j ∈ T.α) (hA : (T.rkA i + 1) % T.len = T.rkA j)
    (hB : (T.rkB i + 1) % T.len = T.rkB j ∨ (T.rkB j + 1) % T.len = T.rkB i) :
    T.Colourable := by
  have hij : i ≠ j := by
    rintro rfl
    have h := rkA_lt T hi
    rw [succ_mod h] at hA
    split_ifs at hA <;> omega
  have sA : ∀ l ∈ T.α, (if l = i then 0 else if l = j then 1 else 2 : Fin 3) =
      oddSpoke T.len (T.rkA i) 0 1 (T.rkA l) := by
    intro l hl
    have e1 : l = i ↔ T.rkA l = T.rkA i := ⟨fun h ↦ h ▸ rfl, rkA_inj T hl⟩
    have e2 : l = j ↔ T.rkA l = T.rkA j := ⟨fun h ↦ h ▸ rfl, rkA_inj T hl⟩
    simp only [oddSpoke, hA, e1, e2]
  have f1 : ∀ l ∈ T.α, (l = i ↔ T.rkB l = T.rkB i) := fun l hl ↦ ⟨fun h ↦ h ▸ rfl, rkB_inj T hl⟩
  have f2 : ∀ l ∈ T.α, (l = j ↔ T.rkB l = T.rkB j) := fun l hl ↦ ⟨fun h ↦ h ▸ rfl, rkB_inj T hl⟩
  rcases hB with hB | hB
  · refine ⟨oddCol T.len (T.rkA i) 0 1, oddCol T.len (T.rkB i) 0 1,
      fun l ↦ if l = i then 0 else if l = j then 1 else 2, fun l hl ↦ ⟨?_, ?_⟩⟩
    · simp only [sA l hl]
      exact oddCol_proper hn hn2 (rkA_lt T hi) (rkA_lt T hl) (by decide) (by decide) (by decide)
    · have sB : (if l = i then 0 else if l = j then 1 else 2 : Fin 3) =
          oddSpoke T.len (T.rkB i) 0 1 (T.rkB l) := by
        simp only [oddSpoke, hB, f1 l hl, f2 l hl]
      simp only [sB]
      exact oddCol_proper hn hn2 (rkB_lt T hi) (rkB_lt T hl) (by decide) (by decide) (by decide)
  · refine ⟨oddCol T.len (T.rkA i) 0 1, oddCol T.len (T.rkB j) 1 0,
      fun l ↦ if l = i then 0 else if l = j then 1 else 2, fun l hl ↦ ⟨?_, ?_⟩⟩
    · simp only [sA l hl]
      exact oddCol_proper hn hn2 (rkA_lt T hi) (rkA_lt T hl) (by decide) (by decide) (by decide)
    · have sB : (if l = i then 0 else if l = j then 1 else 2 : Fin 3) =
          oddSpoke T.len (T.rkB j) 1 0 (T.rkB l) := by
        have hne : T.rkB i ≠ T.rkB j := fun h ↦ hij (rkB_inj T hi h)
        simp only [oddSpoke, hB, f1 l hl, f2 l hl]
        split_ifs <;> first | rfl | (exfalso; omega)
      simp only [sB]
      exact oddCol_proper hn hn2 (rkB_lt T hj) (rkB_lt T hl) (by decide) (by decide) (by decide)

theorem colourable_of_commonAdj (hn : Odd T.len) (hn2 : 2 ≤ T.len) {i j : ι}
    (hA : T.AAdj i j) (hB : T.BAdj i j) : T.Colourable := by
  obtain ⟨hi, hj, -, hA⟩ := hA
  obtain ⟨-, -, -, hB⟩ := hB
  rw [← T.perm.length_eq] at hB
  rcases hA with hA | hA
  · exact colourable_of_succ T hn hn2 hi hj hA hB
  · exact colourable_of_succ T hn hn2 hj hi hA hB.symm

theorem adj_of_three {n r s : ℕ} (hn : n = 3) (hr : r < 3) (hs : s < 3) (h : r ≠ s) :
    (r + 1) % n = s ∨ (s + 1) % n = r := by
  subst hn
  omega

theorem colourable_of_three (hn : T.len = 3) : T.Colourable := by
  have hl : T.α.length = 3 := hn
  have hi : T.α[0] ∈ T.α := List.getElem_mem _
  have hj : T.α[1] ∈ T.α := List.getElem_mem _
  have hne : T.α[0] ≠ T.α[1] := fun h ↦ by
    have := (T.nodup.getElem_inj_iff).mp h
    omega
  have hB : T.β.length = 3 := by rw [← T.perm.length_eq, hl]
  refine colourable_of_commonAdj T (hn ▸ by decide) (by omega) (i := T.α[0]) (j := T.α[1])
    ⟨hi, hj, hne, ?_⟩ ⟨T.perm.mem_iff.mp hi, T.perm.mem_iff.mp hj, hne, ?_⟩
  · exact adj_of_three hl (hn ▸ rkA_lt T hi) (hn ▸ rkA_lt T hj) fun h ↦ hne (rkA_inj T hi h)
  · exact adj_of_three hB (hn ▸ rkB_lt T hi) (hn ▸ rkB_lt T hj) fun h ↦ hne (rkB_inj T hi h)

end Col
end SignedPermutationSnarks
end GraphPuzzles
