module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Signed permutation snarks: counting boundary edges and breaks (Section 10)

`s10BdStatement` is equation (78). `s10BreakBoundStatement` is the count of breaks used three times
in the proof of Lemma 10.6: a break is given by its first label on `C_B`; it leaves `X`, or its
first or its second label lies in `Y`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cnt

variable {ι : Type} [DecidableEq ι]

theorem nodup_β (T : Strip ι) : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

/-- The number of `B`-edges with exactly one end in `X`. -/
theorem card_crossB (hC : S10CrossStatement) (T : Strip ι) {X : Finset ι} (hX : X ⊆ T.labels) :
    (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ cycNext T.β i ∈ X)).card = 2 * S10runs T.β X := by
  have h := (hC ι T.β X (nodup_β T) (by rwa [Strip.toFinset_β])).1
  rwa [Strip.toFinset_β] at h

theorem s10BdStatement (hC : S10CrossStatement) : S10BdStatement := by
  intro ι _ T X hX
  have key : ∀ Y ⊆ T.labels, T.S10bd Y = 2 * S10runs T.α Y + 2 * S10runs T.β Y := by
    intro Y hY
    rw [Strip.S10bd, card_crossB hC T hY]
    exact congrArg (· + _) (hC ι T.α Y T.nodup hY).1
  refine ⟨key X hX, ?_⟩
  have hA := (hC ι T.α X T.nodup hX).2.1
  have hB := (hC ι T.β X (nodup_β T) (by rwa [Strip.toFinset_β])).2.1
  rw [Strip.toFinset_β] at hB
  rw [key X hX, key _ Finset.sdiff_subset, hB]
  exact congrArg (fun a ↦ 2 * a + _) hA

theorem idxOf_cycNext {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycNext l i) = (l.idxOf i + 1) % l.length := by
  have h : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (List.length_pos_of_mem hi)
  rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, hl.idxOf_getElem]

theorem cycNext_mem {l : List ι} {i : ι} (hi : i ∈ l) : cycNext l i ∈ l := by
  have h : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (List.length_pos_of_mem hi)
  rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem cycNext_inj {l : List ι} (hl : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l)
    (h : cycNext l i = cycNext l j) : i = j := by
  have h' : l.idxOf i + 1 ≡ l.idxOf j + 1 [MOD l.length] := by
    have := congrArg l.idxOf h
    rwa [idxOf_cycNext hl hi, idxOf_cycNext hl hj] at this
  have h2 := (Nat.ModEq.add_right_cancel' 1 h').eq_of_lt_of_lt
    (List.idxOf_lt_length_iff.mpr hi) (List.idxOf_lt_length_iff.mpr hj)
  exact (List.idxOf_inj hi).mp h2

theorem cycAdj_cycNext {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {i : ι} (hi : i ∈ l) :
    Strip.CycAdj l i (cycNext l i) := by
  refine ⟨hi, cycNext_mem hi, fun h ↦ ?_, .inl (idxOf_cycNext hl hi).symm⟩
  have h1 := idxOf_cycNext hl hi
  rw [← h] at h1
  have hlt := List.idxOf_lt_length_iff.mpr hi
  rcases Nat.lt_or_ge (l.idxOf i + 1) l.length with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h1; omega
  · rw [show l.idxOf i + 1 = l.length by omega, Nat.mod_self] at h1; omega

/-- Breaks, counted by their first labels. -/
theorem breaks_le (hB : S9BreakBitStatement) {T : Strip ι} (hT : Odd T.len) :
    T.breaks ≤ (T.labels.filter fun i ↦ T.bitR i = T.bitR (cycNext T.β i)).card := by
  classical
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  refine Finset.card_le_card_of_surjOn T.rkB ?_
  intro k hk
  obtain ⟨hk, hb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
  have hk' : k < T.β.length := hlen ▸ Finset.mem_range.mp hk
  have hr : T.rkB T.β[k] = k := (nodup_β T).idxOf_getElem k hk'
  have hm : T.β[k] ∈ T.α := T.perm.mem_iff.mpr (List.getElem_mem hk')
  refine ⟨T.β[k], Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hm, ((hB ι T hT).1 _ hm).mp ?_⟩), hr⟩
  rwa [hr]

theorem s10BreakBoundStatement (hB : S9BreakBitStatement) (hC : S10CrossStatement) :
    S10BreakBoundStatement := by
  intro ι _ T X Y hT h5 hX hbr
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have memβ : ∀ {i}, i ∈ T.labels → i ∈ T.β := fun hi ↦
    T.perm.mem_iff.mp (List.mem_toFinset.mp hi)
  have hsub : (T.labels.filter fun i ↦ T.bitR i = T.bitR (cycNext T.β i)) ⊆
      (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ cycNext T.β i ∈ X)) ∪
        (Y ∪ T.labels.filter fun i ↦ cycNext T.β i ∈ Y) := by
    intro i hi
    obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
    have := hbr i _ (cycAdj_cycNext (nodup_β T) (by omega) (memβ hi)) hb
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hY : (T.labels.filter fun i ↦ cycNext T.β i ∈ Y).card ≤ Y.card :=
    Finset.card_le_card_of_injOn (cycNext T.β) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      fun i hi j hj h ↦ cycNext_inj (nodup_β T) (memβ (Finset.mem_filter.mp hi).1)
        (memβ (Finset.mem_filter.mp hj).1) h
  have h1 := (breaks_le hB hT).trans (Finset.card_le_card hsub)
  have h2 := Finset.card_union_le (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ cycNext T.β i ∈ X))
    (Y ∪ T.labels.filter fun i ↦ cycNext T.β i ∈ Y)
  have h3 := Finset.card_union_le Y (T.labels.filter fun i ↦ cycNext T.β i ∈ Y)
  rw [card_crossB hC T hX] at h2
  omega

end S10Cnt
end SignedPermutationSnarks
end GraphPuzzles
