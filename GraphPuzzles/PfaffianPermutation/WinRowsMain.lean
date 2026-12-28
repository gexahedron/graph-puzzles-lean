module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.PfaffianPermutation.MissingRow
public import GraphPuzzles.PfaffianPermutation.FifteenBasic

@[expose] public section

/-!
# The rows of a configuration that occurs

Section 5.1 of *Graph Puzzles IV.8*: the anchor with index `j` stands at a position of the parity
of `j`, a label at a position whose parity is given by its slot code. Hence the lists that the
specification builds (`WinSpec.rowSlots`) describe the two rows.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinRows

open RemovableCircuits BergeFulkersonPermutation WinSpec Win Missing

variable {n m : ℕ}

/-- The part of a row that belongs to the anchor `a` with index `j`. -/
def block (N : ℕ) (codes ord : List ℕ) (a j : ℕ) : List Slot :=
  ⟨a, j % 2⟩ :: (ord.filter fun x ↦ codes.getD x 0 / 2 == j).map fun x ↦
    ⟨N + x, (j + 1 + codes.getD x 0) % 2⟩

theorem rowSlots_eq (anchors codes ord : List ℕ) : rowSlots anchors codes ord =
    anchors.zipIdx.flatMap fun p ↦ block anchors.length codes ord p.1 p.2 := rfl

theorem mem_block {N : ℕ} {codes ord : List ℕ} {a j : ℕ} {t : Slot} :
    t ∈ block N codes ord a j ↔ t = ⟨a, j % 2⟩ ∨
      ∃ x ∈ ord, codes.getD x 0 / 2 = j ∧ t = ⟨N + x, (j + 1 + codes.getD x 0) % 2⟩ := by
  simp only [block, List.mem_cons, List.mem_map, List.mem_filter, beq_iff_eq, and_assoc,
    eq_comm (b := t)]

theorem mem_index {l : List ℕ} {a j : ℕ} (hm : (a, j) ∈ l.zipIdx) :
    ∃ hj : j < l.length, a = l[j] := by
  obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
  exact ⟨hj, h.symm⟩

section Row

variable {h : Fin (m + 1) → Fin n} {s : ℕ → Fin n} {anchors codes ord : List ℕ}

/-- A label with the code `c` lies in the gap with index `c / 2`. -/
theorem code_gap {x : Fin n} {c : ℕ} (hc : CodeAt h x c) (j : Fin (m + 1)) (hj : c / 2 = j.val) :
    InGapA h j x ∧ c = 2 * j.val + (off (h j) x + 1) % 2 := by
  obtain ⟨i, h1, h2⟩ := hc
  have : i = j := Fin.ext (by omega)
  exact this ▸ ⟨h1, h2⟩

/-- **One row.** -/
theorem row_describes (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))
    (hp : ∀ j, off (h 0) (h j) % 2 = j.val % 2) (hl : anchors.length = m + 1)
    (hperm : anchors.Perm (List.range (m + 1)))
    (ha : ∀ (j : ℕ) (hj : j < anchors.length), s anchors[j] = h ⟨j, hl ▸ hj⟩)
    (hR : RowOccurs h (fun x ↦ s (m + 1 + x)) codes ord) :
    Describes (h 0) s (m + 1 + codes.length) (rowSlots anchors codes ord) := by
  have hlt : ∀ x ∈ ord, x < codes.length := fun x hx ↦
    List.mem_range.mp (hR.perm.mem_iff.mp hx)
  -- the slots of a block lie in its stretch, at positions with the stated parities
  have hB : ∀ (j : ℕ) (hj : j < anchors.length), ∀ t ∈ block (m + 1) codes ord anchors[j] j,
      InStretch h ⟨j, hl ▸ hj⟩ (s t.pt) ∧ t.par = off (h 0) (s t.pt) % 2 := by
    intro j hj t ht
    rcases mem_block.mp ht with rfl | ⟨x, hx, hc, rfl⟩
    · simp only [ha j hj]
      exact ⟨stretch_self hm H _, (hp ⟨j, hl ▸ hj⟩).symm⟩
    · obtain ⟨h1, h2⟩ := code_gap (hR.code x (hlt x hx)) ⟨j, hl ▸ hj⟩ hc
      have h3 : InStretch h ⟨j, hl ▸ hj⟩ (s (m + 1 + x)) := h1.2
      refine ⟨h3, ?_⟩
      have h4 := ((inStretch_iff hm H).mp h3).1
      have h5 := hp ⟨j, hl ▸ hj⟩
      have h6 := off_base (h 0) (h ⟨j, hl ▸ hj⟩) (s (m + 1 + x))
      simp only [h4, ↓reduceIte] at h6
      simp only at h2 h5 ⊢
      omega
  have hsort : (rowSlots anchors codes ord).Pairwise
      fun a b ↦ off (h 0) (s a.pt) < off (h 0) (s b.pt) := by
    rw [rowSlots_eq, List.pairwise_flatMap, hl]
    constructor
    · rintro ⟨a, j⟩ hmem
      obtain ⟨hj, rfl⟩ := mem_index hmem
      rw [block, List.pairwise_cons, List.pairwise_map]
      constructor
      · intro t ht
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hx, hc⟩ := List.mem_filter.mp hx
        obtain ⟨h1, -⟩ := code_gap (hR.code x (hlt x hx)) ⟨j, hl ▸ hj⟩ (beq_iff_eq.mp hc)
        have h3 : InStretch h ⟨j, hl ▸ hj⟩ (s (m + 1 + x)) := h1.2
        have h4 := ((inStretch_iff hm H).mp h3).1
        have h6 := off_base (h 0) (h ⟨j, hl ▸ hj⟩) (s (m + 1 + x))
        simp only [h4, ↓reduceIte] at h6
        have h7 := h1.1
        simp only [ha j hj] at h7 ⊢
        omega
      · exact hR.sorted.filter _
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij t ht u hu
      simp only [List.getElem_zipIdx, Nat.zero_add] at ht hu
      rw [List.length_zipIdx] at hi hj
      have h1 := ((inStretch_iff hm H).mp (hB i hi t ht).1).2
      have h2 := ((inStretch_iff hm H).mp (hB j hj u hu).1).1
      have h3 := stop_le H (j := ⟨i, hl ▸ hi⟩) (k := ⟨j, hl ▸ hj⟩) hij
      omega
  refine ⟨?_, hsort, ?_⟩
  · refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun p ↦ ?_
    · rw [List.Nodup, List.pairwise_map]
      exact hsort.imp fun hab he ↦ by rw [he] at hab; exact lt_irrefl _ hab
    · rw [List.mem_map, List.mem_range, rowSlots_eq, hl]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨⟨a, j⟩, hmem, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨hj, rfl⟩ := mem_index hmem
        rcases mem_block.mp ht with rfl | ⟨x, hx, -, rfl⟩
        · have := List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hj))
          simp only
          omega
        · have := hlt x hx
          simp only
          omega
      · intro hpN
        have key : ∀ (j : ℕ) (hj : j < anchors.length), ∀ t ∈ block (m + 1) codes ord anchors[j] j,
            t ∈ anchors.zipIdx.flatMap fun p ↦ block (m + 1) codes ord p.1 p.2 := fun j hj t ht ↦
          List.mem_flatMap.mpr ⟨(anchors[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp), ht⟩
        by_cases hpm : p < m + 1
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hpm))
          exact ⟨_, key j hj _ (mem_block.mpr (Or.inl rfl)), rfl⟩
        · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hpm)
          have hx : x < codes.length := by omega
          obtain ⟨j, -, hj⟩ := hR.code x hx
          have hj' : codes.getD x 0 / 2 = j.val := by omega
          exact ⟨_, key j.val (by rw [hl]; exact j.isLt) _ (mem_block.mpr
            (Or.inr ⟨x, hR.perm.mem_iff.mpr (List.mem_range.mpr hx), hj', rfl⟩)), rfl⟩
  · intro t ht
    rw [rowSlots_eq, hl] at ht
    obtain ⟨⟨a, j⟩, hmem, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨hj, rfl⟩ := mem_index hmem
    exact (hB j hj t ht).2

end Row

/-- The rows that the specification builds from a configuration that occurs describe the slots of
the anchors and of the labels on both rows. -/
theorem rowsStatement : RowsStatement := by
  intro n m π f q hA y c hO
  have HA := hA.reads.1
  have HB : StrictMono fun j ↦ off (rowB π f q 0) (rowB π f q j) := hA.reads.2
  obtain ⟨hc, hAA, hAB⟩ := hA.support
  have hqi : Function.Injective q := fun a b hab ↦ hA.reads.2.injective (by simp only [hab])
  have hqs : Function.Surjective q := Finite.injective_iff_surjective.mp hqi
  have himg : Finset.univ.image (rowB π f q) = (Finset.univ.image f).image π := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, rowB]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨q j, hj⟩, fun ⟨j, hj⟩ ↦ (hqs j).elim fun k hk ↦ ⟨k, by rw [hk, hj]⟩⟩
  have hodd : (m + 1) % 2 = 1 := by rwa [Fifteen.card_list f _ HA] at hc
  have hlen : (rowList q).length = m + 1 := List.length_ofFn
  have hk : ∀ r, (c.codes r).length = c.types.length := fun r ↦ List.length_map _
  have hpt : ∀ x, point f y (m + 1 + x) = y x := fun x ↦ by
    have h1 : ¬ m + 1 + x < m + 1 := by omega
    simp only [point, h1, ↓reduceDIte, Nat.add_sub_cancel_left]
  constructor
  · have h1 := row_describes (s := point f y) (anchors := List.range (rowList q).length)
      hA.two_le HA (Fifteen.list_of_altRow hA.odd hodd f HA hAA) (by simp [hlen])
      (by rw [hlen]) (fun j hj ↦ by
        have : j < m + 1 := by simpa [hlen] using hj
        simp [point, this]) (by simpa only [hpt] using hO.onA)
    rwa [hk] at h1
  · have h1 := row_describes (h := rowB π f q) (s := fun p ↦ π (point f y p))
      (anchors := rowList q) hA.two_le HB
      (Fifteen.list_of_altRow hA.odd hodd (rowB π f q) HB (by rw [himg]; exact hAB)) hlen
      (by
        refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun p ↦ ?_
        · exact List.nodup_ofFn.mpr (Fin.val_injective.comp hqi)
        · simp only [rowList, List.mem_ofFn, List.mem_range]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (q j).isLt,
            fun hp ↦ (hqs ⟨p, hp⟩).elim fun k hk ↦ ⟨k, by rw [hk]⟩⟩)
      (fun j hj ↦ by
        have h1 : (rowList q)[j] = (q ⟨j, hlen ▸ hj⟩).val := List.getElem_ofFn _
        simp only [point, h1, Fin.is_lt, ↓reduceDIte, Fin.eta, rowB])
      (by simpa only [hpt] using hO.onB)
    rwa [hk] at h1

end WinRows
end PfaffianPermutation
end GraphPuzzles
