module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.PfaffianPermutation.CircuitRow
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# Reading some labels on one row

The slots `h 0, …, h m` of the anchors cut a row into stretches. Distinct slots outside the anchors
have one list of slot codes and one order, and a part of the slots has the corresponding parts of
both.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinRead

open RemovableCircuits BergeFulkersonPermutation Win Missing

variable {n m : ℕ} {h : Fin (m + 1) → Fin n}

theorem getD_lt {α : Type*} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [hi]

theorem getD_map_lt {α β : Type*} (g : α → β) {l : List α} {i : ℕ} (d : α) (e : β)
    (hi : i < l.length) : (l.map g).getD i e = g (l.getD i d) := by
  simp [hi]

theorem codeAt_unique (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {x : Fin n} {c d : ℕ}
    (hc : CodeAt h x c) (hd : CodeAt h x d) : c = d := by
  obtain ⟨j, hj, rfl⟩ := hc
  obtain ⟨k, hk, rfl⟩ := hd
  rw [stretch_unique hm H hj.2 hk.2]

theorem codeAt_exists (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {x : Fin n}
    (hx : x ∉ Set.range h) : ∃ c, CodeAt h x c := by
  obtain ⟨j, hj⟩ := stretch_exists hm H x
  refine ⟨_, j, ⟨Nat.pos_of_ne_zero fun h0 ↦ hx ⟨j, ?_⟩, hj⟩, rfl⟩
  exact Cuts.off_inj (r := h j) (by rw [h0, Cuts.off_self])

/-- The members of the order of a row. -/
theorem mem_ord {s : ℕ → Fin n} {codes ord : List ℕ} (hr : RowOccurs h s codes ord) {i : ℕ} :
    i ∈ ord ↔ i < codes.length := by
  rw [hr.perm.mem_iff, List.mem_range]

/-- Only the slots below the number of codes matter. -/
theorem row_congr {s s' : ℕ → Fin n} {codes ord : List ℕ} (hr : RowOccurs h s codes ord)
    (hs : ∀ i < codes.length, s i = s' i) : RowOccurs h s' codes ord where
  code i hi := hs i hi ▸ hr.code i hi
  perm := hr.perm
  sorted := hr.sorted.imp_of_mem fun {a b} ha hb hab ↦ by
    rwa [← hs a ((mem_ord hr).mp ha), ← hs b ((mem_ord hr).mp hb)]

/-- **Uniqueness on one row.** -/
theorem row_unique (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) {s : ℕ → Fin n}
    {codes ord codes' ord' : List ℕ} (hr : RowOccurs h s codes ord)
    (hr' : RowOccurs h s codes' ord') (hl : codes'.length = codes.length) :
    codes' = codes ∧ ord' = ord := by
  constructor
  · refine List.ext_getElem hl fun i h1 h2 ↦ ?_
    have h3 := codeAt_unique hm H (hr'.code i h1) (hr.code i h2)
    rwa [getD_lt _ h1, getD_lt _ h2] at h3
  · refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ absurd h1 h2.asymm) hr'.sorted hr.sorted ?_
    exact (hl ▸ hr'.perm).trans hr.perm.symm

/-- **Existence on one row.** -/
theorem row_exists (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j)) (k : ℕ) (s : ℕ → Fin n)
    (hs : ∀ i < k, s i ∉ Set.range h) (hi : ∀ i < k, ∀ j < k, s i = s j → i = j) :
    ∃ codes ord : List ℕ, codes.length = k ∧ RowOccurs h s codes ord := by
  classical
  have hC : ∀ i, ∃ c, i < k → CodeAt h (s i) c := by
    intro i
    by_cases hik : i < k
    · obtain ⟨c, hc⟩ := codeAt_exists hm H (hs i hik)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hik⟩
  choose C hC using hC
  let r : ℕ → ℕ → Prop := fun i j ↦ off (h 0) (s i) ≤ off (h 0) (s j)
  have : Std.Total r := ⟨fun a b ↦ le_total _ _⟩
  have : IsTrans ℕ r := ⟨fun a b c ↦ le_trans⟩
  have hp := List.perm_insertionSort r (List.range k)
  refine ⟨(List.range k).map C, (List.range k).insertionSort r, by simp, ?_, by simpa using hp, ?_⟩
  · intro i hik
    have hik' : i < k := by simpa using hik
    rw [getD_lt _ hik]
    simpa using hC i hik'
  · have hn : ((List.range k).insertionSort r).Nodup := hp.nodup_iff.mpr List.nodup_range
    refine ((List.pairwise_insertionSort r (List.range k)).and hn).imp_of_mem ?_
    intro a b ha hb hab
    rw [hp.mem_iff, List.mem_range] at ha hb
    exact lt_of_le_of_ne hab.1 fun he ↦ hab.2 (hi a ha b hb (Cuts.off_inj he))

/-- **A part of the slots of one row.** -/
theorem row_pick {s : ℕ → Fin n} {codes ord ls : List ℕ} (hr : RowOccurs h s codes ord)
    (hn : ls.Nodup) (hl : ∀ x ∈ ls, x < codes.length) :
    RowOccurs h (fun i ↦ s (ls.getD i 0)) (ls.map fun x ↦ codes.getD x 0)
      ((ord.filter ls.contains).map ls.idxOf) := by
  have hmem : ∀ x, x ∈ ord.filter ls.contains ↔ x ∈ ls := by
    intro x
    rw [List.mem_filter, List.contains_iff_mem, mem_ord hr]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hl x hx, hx⟩⟩
  have hidx : ∀ x ∈ ls, ls.getD (ls.idxOf x) 0 = x := by
    intro x hx
    rw [getD_lt _ (List.idxOf_lt_length_iff.mpr hx), List.getElem_idxOf]
  have hs : ((ord.filter ls.contains).map ls.idxOf).Pairwise fun i j ↦
      off (h 0) (s (ls.getD i 0)) < off (h 0) (s (ls.getD j 0)) := by
    rw [List.pairwise_map]
    refine (hr.sorted.filter _).imp_of_mem fun {a b} ha hb hab ↦ ?_
    rwa [hidx a ((hmem a).mp ha), hidx b ((hmem b).mp hb)]
  refine ⟨fun i hi ↦ ?_, ?_, hs⟩
  · have hi' : i < ls.length := by simpa using hi
    rw [getD_map_lt _ 0 _ hi']
    refine hr.code _ (hl _ ?_)
    rw [getD_lt _ hi']
    exact List.getElem_mem hi'
  · rw [List.length_map]
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun a ↦ ?_
    · exact hs.imp fun {a b} hab he ↦ by
        rw [he] at hab
        exact lt_irrefl _ hab
    · rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact List.idxOf_lt_length_iff.mpr ((hmem x).mp hx)
      · intro ha
        exact ⟨ls[a], (hmem _).mpr (List.getElem_mem ha), hn.idxOf_getElem a ha⟩

end WinRead
end PfaffianPermutation
end GraphPuzzles
