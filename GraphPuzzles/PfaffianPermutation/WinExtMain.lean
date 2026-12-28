module

public import GraphPuzzles.PfaffianPermutation.WinExtList
public import GraphPuzzles.PfaffianPermutation.CircuitRow

@[expose] public section

/-!
# Completeness of the extension of windows

Section 5.1 of *Graph Puzzles IV.8*, "A window of length `k` is extended by a label `x_k` as
follows": a window with at least two labels that occurs is one of the extensions of its front.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinExt

open RemovableCircuits BergeFulkersonPermutation Missing Win WinSpec

variable {n m : ℕ}

/-! ### One row -/

section Row

variable {h : Fin (m + 1) → Fin n} {s : ℕ → Fin n} {codes ord : List ℕ}

theorem code_lt {x : Fin n} {c : ℕ} (hc : CodeAt h x c) : c < 2 * (m + 1) := by
  obtain ⟨j, -, rfl⟩ := hc
  have := j.isLt
  omega

theorem code_mono (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {x y : Fin n} {c d : ℕ}
    (hx : CodeAt h x c) (hy : CodeAt h y d) (hxy : off (h 0) x < off (h 0) y) :
    c / 2 ≤ d / 2 := by
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  have h1 := (inStretch_iff hm H).mp hj.2
  have h2 := (inStretch_iff hm H).mp hk.2
  have h3 : j ≤ k := by
    by_contra hcon
    have := stop_le H (not_le.mp hcon)
    omega
  rw [Fin.le_def] at h3
  omega

theorem mate_code (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {x y : Fin n} {c d : ℕ}
    (hx : CodeAt h x c) (hy : CodeAt h y d) (hxy : MateA h x y) : c % 2 = 0 ∧ d = c + 1 := by
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  obtain ⟨i, h1, h2, h3, h4⟩ := hxy
  obtain rfl := stretch_unique hm H hj.2 h1.2
  obtain rfl := stretch_unique hm H hk.2 h2.2
  omega

theorem mate_off (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {x y : Fin n}
    (hxy : MateA h x y) : off (h 0) y = off (h 0) x + 1 := by
  have h1 := Circuit.mate_rotate hxy
  have h2 := (Circuit.mates_out hm H (Or.inl hxy)).2.1
  have h3 : off (h 0) y ≠ 0 := fun h0 ↦
    h2 ⟨0, Cuts.off_inj (r := h 0) (by rw [h0, Cuts.off_self])⟩
  have h4 := Cuts.off_rotate (h 0) x
  rw [h1] at h4
  split_ifs at h4 <;> omega

theorem nodup (R : RowOccurs h s codes ord) : ord.Nodup := R.perm.nodup_iff.mpr List.nodup_range

theorem mem_ord (R : RowOccurs h s codes ord) {i : ℕ} : i ∈ ord ↔ i < codes.length := by
  rw [R.perm.mem_iff, List.mem_range]

/-- Mates are neighbours in the order of the row. -/
theorem mates_adjacent (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))
    (R : RowOccurs h s codes ord) {i j : ℕ} (hi : i < codes.length) (hj : j < codes.length)
    (hij : MatesA h (s i) (s j)) : adjacent ord i j = true := by
  simp only [adjacent, Bool.or_eq_true, beq_iff_eq]
  rcases hij with hij | hij
  · obtain ⟨p, t, hl⟩ := neighbours (key := fun i ↦ off (h 0) (s i)) R.sorted
      ((mem_ord R).mpr hi) ((mem_ord R).mpr hj) (mate_off hm H hij)
    exact Or.inl (idxOf_succ (nodup R) hl)
  · obtain ⟨p, t, hl⟩ := neighbours (key := fun i ↦ off (h 0) (s i)) R.sorted
      ((mem_ord R).mpr hj) ((mem_ord R).mpr hi) (mate_off hm H hij)
    exact Or.inr (idxOf_succ (nodup R) hl)

/-- The row on which the last two labels are mates. -/
theorem mate_row (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))
    (R : RowOccurs h s codes ord) {k : ℕ} (hk : codes.length = k + 2)
    (hij : MatesA h (s k) (s (k + 1))) :
    otherSlot (codes.getD k 0) = codes.getD (k + 1) 0 ∧
      insertAt (k + 1) k (codes.getD k 0 % 2 == 0) (ord.filter (· < k + 1)) = ord := by
  have c1 := R.code k (by omega)
  have c2 := R.code (k + 1) (by omega)
  have m1 : k ∈ ord := (mem_ord R).mpr (by omega)
  have m2 : k + 1 ∈ ord := (mem_ord R).mpr (by omega)
  have hle : ∀ z ∈ ord, z ≤ k + 1 := fun z hz ↦ by
    have := (mem_ord R).mp hz
    omega
  generalize codes.getD k 0 = c at c1 ⊢
  generalize codes.getD (k + 1) 0 = d at c2 ⊢
  rcases hij with hij | hij
  · obtain ⟨h1, h2⟩ := mate_code hm H c1 c2 hij
    obtain ⟨p, t, hl⟩ := neighbours (key := fun i ↦ off (h 0) (s i)) R.sorted m1 m2
      (mate_off hm H hij)
    refine ⟨by simp [otherSlot, h1, h2], ?_⟩
    exact insertAt_filter (p := p) (t := t) (nodup R) hle (Nat.lt_succ_self k) (by simpa [h1])
  · obtain ⟨h1, h2⟩ := mate_code hm H c2 c1 hij
    have h3 : c % 2 = 1 := by omega
    obtain ⟨p, t, hl⟩ := neighbours (key := fun i ↦ off (h 0) (s i)) R.sorted m2 m1
      (mate_off hm H hij)
    refine ⟨by simp only [otherSlot, beq_iff_eq]; split_ifs <;> omega, ?_⟩
    exact insertAt_filter (p := p) (t := t) (nodup R) hle (Nat.lt_succ_self k) (by simpa [h3])

theorem gapSorted_row (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))
    (R : RowOccurs h s codes ord) : gapSorted codes ord = true := by
  refine gapSorted_of (R.sorted.imp_of_mem fun {a b} ha hb hab ↦ ?_)
  exact code_mono hm H (R.code a ((mem_ord R).mp ha)) (R.code b ((mem_ord R).mp hb)) hab

end Row

/-! ### Both rows -/

/-- The row `r` of a window that occurs. -/
theorem row_of {π : Equiv.Perm (Fin n)} {f : Fin (m + 1) → Fin n} {q : Fin (m + 1) → Fin (m + 1)}
    (hA : Anchored π f q) {y : ℕ → Fin n} {w : WinSpec.Win} (hw : WinOccurs π f q y w) {r : ℕ}
    (hr : r < 2) : ∃ (h : Fin (m + 1) → Fin n) (s : ℕ → Fin n),
      (StrictMono fun j ↦ off (h 0) (h j)) ∧ RowOccurs h s (w.conf.codes r) (w.conf.ord r) ∧
        ∀ i, i + 1 < w.len → (w.row + i) % 2 = r → MatesA h (s i) (s (i + 1)) := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · refine ⟨f, y, hA.reads.1, hw.conf.onA, fun i hi h0 ↦ ?_⟩
    have := hw.mates i hi
    rw [h0] at this
    exact this
  · refine ⟨rowB π f q, fun i ↦ π (y i), hA.reads.2, hw.conf.onB, fun i hi h0 ↦ ?_⟩
    have := hw.mates i hi
    rw [h0] at this
    exact this

theorem front_ord (w : WinSpec.Win) (r : ℕ) :
    w.front.conf.ord r = (w.conf.ord r).filter (· < w.len - 1) := by
  simp only [Conf.ord, Win.front, Conf.pick]
  split_ifs <;> exact pick_range _ _

/-- **Completeness of the extension** (Section 5.1). -/
theorem extend {π : Equiv.Perm (Fin n)} {f : Fin (m + 1) → Fin n} {q : Fin (m + 1) → Fin (m + 1)}
    (hA : Anchored π f q) {y : ℕ → Fin n} {w : WinSpec.Win} (hw : WinOccurs π f q y w)
    (hl : 2 ≤ w.len) : w ∈ extensions (rowList q) w.front := by
  obtain ⟨k, hk⟩ : ∃ k, w.len = k + 2 := ⟨w.len - 2, by omega⟩
  have hm := hA.two_le
  have hty : w.conf.types.length = k + 2 := hk
  have hcl : ∀ r, (w.conf.codes r).length = k + 2 := fun r ↦ by simp [Conf.codes, hty]
  have htypes : w.front.conf.types ++ [w.conf.types.getD (k + 1) (0, 0)] = w.conf.types := by
    have h1 : w.len - 1 = k + 1 := by omega
    simp only [Win.front, Conf.pick, h1]
    exact map_range_getD (0, 0) hty
  have hfl : w.front.len = k + 1 := by
    have := congrArg List.length htypes
    simp only [List.length_append, List.length_singleton, hty] at this
    unfold Win.len
    omega
  have hlast : ∀ r, codeOn r (w.conf.types.getD (k + 1) (0, 0)) =
      (w.conf.codes r).getD (k + 1) 0 := fun r ↦ by
    simp [Conf.codes, List.getD_eq_getElem?_getD, hty]
  have hcodes : ∀ r, w.front.conf.codes r ++ [(w.conf.codes r).getD (k + 1) 0] =
      w.conf.codes r := fun r ↦ by
    rw [← hlast r]
    have := congrArg (List.map (codeOn r)) htypes
    rw [List.map_append] at this
    exact this
  have hck : ∀ r, (w.front.conf.codes r).getD k 0 = (w.conf.codes r).getD k 0 := fun r ↦ by
    conv_rhs => rw [← hcodes r]
    have h1 : k < (w.front.conf.codes r).length := by
      have : w.front.conf.types.length = k + 1 := hfl
      simp [Conf.codes, this]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  have hord : ∀ r, w.front.conf.ord r = (w.conf.ord r).filter (· < k + 1) := fun r ↦ by
    rw [front_ord, hk]
    rfl
  have hrow : w.front.row = w.row := rfl
  obtain ⟨r, hr⟩ : ∃ r, r = (w.row + k) % 2 := ⟨_, rfl⟩
  have hr2 : r < 2 := by omega
  -- the row of the mates
  obtain ⟨h, s, H, R, M⟩ := row_of hA hw hr2
  obtain ⟨hc, ho⟩ := mate_row hm H R (hcl r) (M k (by omega) hr.symm)
  -- the other row
  obtain ⟨h', s', H', R', M'⟩ := row_of hA hw (r := 1 - r) (by omega)
  have hd : (w.conf.codes (1 - r)).getD (k + 1) 0 < 2 * (rowList q).length := by
    have := code_lt (R'.code (k + 1) (by rw [hcl]; omega))
    simpa [rowList] using this
  have hfree : w.conf.ord (1 - r) ∈
      freeOrders w.front (1 - r) ((w.conf.codes (1 - r)).getD (k + 1) 0) := by
    rw [freeOrders, List.mem_filter, hcodes, hfl, hord, hrow, Bool.and_eq_true, List.all_eq_true]
    refine ⟨mem_inserts (nodup R') (fun z hz ↦ ?_) ?_, gapSorted_row hm H' R', fun i hi ↦ ?_⟩
    · have := (mem_ord R').mp hz
      rw [hcl] at this
      omega
    · rw [mem_ord R', hcl]
      omega
    · rw [List.mem_range] at hi
      rw [Bool.or_eq_true]
      by_cases h0 : (w.row + i) % 2 = 1 - r
      · exact Or.inr (mates_adjacent hm H' R' (by rw [hcl]; omega) (by rw [hcl]; omega)
          (M' i (by omega) h0))
      · exact Or.inl (by simpa using h0)
  have hmo : mateOrder w.front r = w.conf.ord r := by
    simp only [mateOrder, hfl, Nat.add_sub_cancel, hck, hord]
    exact ho
  simp only [extensions, hfl, Nat.add_sub_cancel, hrow, ← hr, hck, hc, hmo]
  rw [List.mem_flatMap]
  refine ⟨_, List.mem_range.mpr hd, List.mem_map.mpr ⟨_, hfree, ?_⟩⟩
  rw [← hlast, ← hlast]
  have hw' : (⟨w.row, w.front.conf.types ++ [w.conf.types.getD (k + 1) (0, 0)], w.conf.ordA,
      w.conf.ordB⟩ : WinSpec.Win) = w := by rw [htypes]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · exact hw'
  · exact hw'

/-- A window with at least two labels that occurs is one of the extensions of its front. The
statement on the parts of a window is not needed. -/
theorem extendStatement : Win.ExtendStatement :=
  fun _ _ _ _ _ hA _ _ hw hl ↦ extend hA hw hl

end WinExt
end PfaffianPermutation
end GraphPuzzles
