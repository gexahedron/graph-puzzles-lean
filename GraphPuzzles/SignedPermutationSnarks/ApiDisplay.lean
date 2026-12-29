module

public import GraphPuzzles.SignedPermutationSnarks.ApiSym

@[expose] public section

/-!
# Basic lemmas: the display of a strip

Cyclic adjacency, common intervals and colourability do not depend on the cut form.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

namespace Strip

/-! ## Cyclic adjacency -/

theorem CycAdj.symm {l : List ι} {i j : ι} (h : CycAdj l i j) : CycAdj l j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

theorem cycAdj_comm {l : List ι} {i j : ι} : CycAdj l i j ↔ CycAdj l j i :=
  ⟨CycAdj.symm, CycAdj.symm⟩

theorem CycAdj.ne {l : List ι} {i j : ι} (h : CycAdj l i j) : i ≠ j := h.2.2.1

theorem cycAdj_rotate_one {l : List ι} (hl : l.Nodup) {i j : ι} :
    CycAdj (l.rotate 1) i j ↔ CycAdj l i j := by
  rw [CycAdj, CycAdj, List.mem_rotate, List.mem_rotate, List.length_rotate]
  refine and_congr_right fun hi ↦ and_congr_right fun hj ↦ and_congr_right fun hne ↦ ?_
  have h1 := List.idxOf_lt_length_iff.mpr hi
  have h2 := List.idxOf_lt_length_iff.mpr hj
  have h3 : l.idxOf i ≠ l.idxOf j := fun e ↦ hne (idxOf_injOn l hi hj e)
  rw [idxOf_rotate hl hi (by omega), idxOf_rotate hl hj (by omega), succ_pred_mod h1,
    succ_pred_mod h2, pred_mod_eq h1, pred_mod_eq h2, succ_mod_eq h1, succ_mod_eq h2]
  split_ifs <;> omega

theorem cycAdj_reverse {l : List ι} (hl : l.Nodup) {i j : ι} :
    CycAdj l.reverse i j ↔ CycAdj l i j := by
  rw [CycAdj, CycAdj, List.mem_reverse, List.mem_reverse, List.length_reverse]
  refine and_congr_right fun hi ↦ and_congr_right fun hj ↦ and_congr_right fun _ ↦ ?_
  have h1 := List.idxOf_lt_length_iff.mpr hi
  have h2 := List.idxOf_lt_length_iff.mpr hj
  rw [idxOf_reverse hl hi, idxOf_reverse hl hj, succ_mod_eq h1, succ_mod_eq h2,
    succ_mod_eq (by omega), succ_mod_eq (by omega)]
  split_ifs <;> omega

variable (T : Strip ι) {i j : ι} (ε : ℤˣ)

variable {T} in
theorem AAdj.symm (h : T.AAdj i j) : T.AAdj j i := CycAdj.symm h

variable {T} in
theorem BAdj.symm (h : T.BAdj i j) : T.BAdj j i := CycAdj.symm h

/-- `A`-adjacency by ranks. -/
theorem aAdj_iff : T.AAdj i j ↔ i ∈ T.α ∧ j ∈ T.α ∧ i ≠ j ∧
    ((T.rkA i + 1) % T.len = T.rkA j ∨ (T.rkA j + 1) % T.len = T.rkA i) := Iff.rfl

/-- `B`-adjacency by ranks. -/
theorem bAdj_iff : T.BAdj i j ↔ i ∈ T.α ∧ j ∈ T.α ∧ i ≠ j ∧
    ((T.rkB i + 1) % T.len = T.rkB j ∨ (T.rkB j + 1) % T.len = T.rkB i) := by
  rw [BAdj, CycAdj, mem_β_iff, mem_β_iff, length_β]; rfl

@[simp] theorem aAdj_swap : T.swap.AAdj i j ↔ T.BAdj i j := Iff.rfl

@[simp] theorem bAdj_swap : T.swap.BAdj i j ↔ T.AAdj i j := Iff.rfl

@[simp] theorem aAdj_rotA : (T.rotA ε).AAdj i j ↔ T.AAdj i j := cycAdj_rotate_one T.nodup

@[simp] theorem bAdj_rotA : (T.rotA ε).BAdj i j ↔ T.BAdj i j := Iff.rfl

@[simp] theorem aAdj_rotB : (T.rotB ε).AAdj i j ↔ T.AAdj i j := Iff.rfl

@[simp] theorem bAdj_rotB : (T.rotB ε).BAdj i j ↔ T.BAdj i j := cycAdj_rotate_one T.nodup_β

@[simp] theorem aAdj_revA : T.revA.AAdj i j ↔ T.AAdj i j := cycAdj_reverse T.nodup

@[simp] theorem bAdj_revA : T.revA.BAdj i j ↔ T.BAdj i j := Iff.rfl

@[simp] theorem aAdj_revB : T.revB.AAdj i j ↔ T.AAdj i j := Iff.rfl

@[simp] theorem bAdj_revB : T.revB.BAdj i j ↔ T.BAdj i j := cycAdj_reverse T.nodup_β

@[simp] theorem aAdj_negRho : T.negRho.AAdj i j ↔ T.AAdj i j := Iff.rfl

@[simp] theorem bAdj_negRho : T.negRho.BAdj i j ↔ T.BAdj i j := Iff.rfl

theorem noCommonAdj_swap : T.swap.NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [NoCommonAdj, aAdj_swap, bAdj_swap, and_comm]

theorem noCommonAdj_rotA : (T.rotA ε).NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [NoCommonAdj, aAdj_rotA, bAdj_rotA]

theorem noCommonAdj_rotB : (T.rotB ε).NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [NoCommonAdj, aAdj_rotB, bAdj_rotB]

theorem noCommonAdj_revA : T.revA.NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [NoCommonAdj, aAdj_revA, bAdj_revA]

theorem noCommonAdj_revB : T.revB.NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [NoCommonAdj, aAdj_revB, bAdj_revB]

theorem noCommonAdj_negRho : T.negRho.NoCommonAdj ↔ T.NoCommonAdj := Iff.rfl

/-! ## Arcs -/

/-- An arc is an initial segment of a rotation of the list. -/
theorem isCycArc_iff_isRotated {l : List ι} {J : Finset ι} : IsCycArc l J ↔
    J.Nonempty ∧ J.card < l.length ∧ ∃ l', l ~r l' ∧ (l'.take J.card).toFinset = J := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, h⟩
    exact ⟨_, ⟨r, rfl⟩, h⟩
  · rintro ⟨_, ⟨r, rfl⟩, h⟩
    exact ⟨r, h⟩

theorem IsCycArc.of_isRotated {l l' : List ι} {J : Finset ι} (h : IsCycArc l J) (hr : l ~r l') :
    IsCycArc l' J := by
  rw [isCycArc_iff_isRotated] at h ⊢
  obtain ⟨h1, h2, l'', h3, h4⟩ := h
  exact ⟨h1, by rwa [← hr.perm.length_eq], l'', hr.symm.trans h3, h4⟩

theorem isCycArc_congr {l l' : List ι} {J : Finset ι} (hr : l ~r l') :
    IsCycArc l J ↔ IsCycArc l' J :=
  ⟨fun h ↦ h.of_isRotated hr, fun h ↦ h.of_isRotated hr.symm⟩

theorem isCycArc_rotate {l : List ι} {J : Finset ι} (r : ℕ) :
    IsCycArc (l.rotate r) J ↔ IsCycArc l J :=
  (isCycArc_congr ⟨r, rfl⟩).symm

theorem IsCycArc.reverse {l : List ι} {J : Finset ι} (h : IsCycArc l J) :
    IsCycArc l.reverse J := by
  rw [isCycArc_iff_isRotated] at h ⊢
  obtain ⟨h1, h2, l', h3, h4⟩ := h
  have hlen := h3.perm.length_eq
  refine ⟨h1, by rwa [List.length_reverse], (l'.take J.card).reverse ++ (l'.drop J.card).reverse,
    ?_, ?_⟩
  · refine h3.reverse.trans ?_
    conv_lhs => rw [← List.take_append_drop J.card l', List.reverse_append]
    exact List.isRotated_append
  · rw [List.take_left' (by rw [List.length_reverse, List.length_take]; omega),
      List.toFinset_reverse, h4]

theorem isCycArc_reverse {l : List ι} {J : Finset ι} : IsCycArc l.reverse J ↔ IsCycArc l J :=
  ⟨fun h ↦ by have := h.reverse; rwa [List.reverse_reverse] at this, fun h ↦ h.reverse⟩

theorem IsCycArc.subset {l : List ι} {J : Finset ι} (h : IsCycArc l J) : J ⊆ l.toFinset := by
  obtain ⟨-, -, r, h⟩ := h
  intro i hi
  rw [← h, List.mem_toFinset] at hi
  exact List.mem_toFinset.mpr (List.mem_rotate.mp (List.mem_of_mem_take hi))

/-- The complement of an arc is an arc. -/
theorem IsCycArc.compl {l : List ι} (hl : l.Nodup) {J : Finset ι} (h : IsCycArc l J) :
    IsCycArc l (l.toFinset \ J) := by
  have hsub := h.subset
  have hcard : (l.toFinset \ J).card = l.length - J.card := by
    rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hl]
  rw [isCycArc_iff_isRotated] at h ⊢
  obtain ⟨h1, h2, l', h3, h4⟩ := h
  have hlen := h3.perm.length_eq
  have hpos := h1.card_pos
  have hl' : l'.Nodup := h3.perm.nodup_iff.mp hl
  refine ⟨by rw [← Finset.card_pos]; omega, by omega, l'.drop J.card ++ l'.take J.card, ?_, ?_⟩
  · refine h3.trans ?_
    conv_lhs => rw [← List.take_append_drop J.card l']
    exact List.isRotated_append
  · rw [List.take_left' (by rw [List.length_drop]; omega)]
    ext i
    rw [List.mem_toFinset, Finset.mem_sdiff, List.mem_toFinset, h3.perm.mem_iff,
      mem_drop_iff_idxOf hl']
    conv_rhs => rw [← h4]
    rw [List.mem_toFinset, mem_take_iff_idxOf hl']
    refine and_congr_right fun hi ↦ ?_
    rw [not_and, not_lt]
    exact ⟨fun h _ ↦ h, fun h ↦ h hi⟩

/-- Membership in an arc, by ranks: the labels of `J` have the cyclic ranks
`r, r + 1, …, r + |J| - 1`. -/
theorem IsCycArc.exists_rank {l : List ι} (hl : l.Nodup) {J : Finset ι} (h : IsCycArc l J) :
    ∃ r, r < l.length ∧
      ∀ i, i ∈ J ↔ i ∈ l ∧ (l.idxOf i + l.length - r) % l.length < J.card := by
  obtain ⟨-, h2, r, h⟩ := h
  have hlt : r % l.length < l.length := Nat.mod_lt _ (by omega)
  refine ⟨r % l.length, hlt, fun i ↦ ?_⟩
  rw [← List.rotate_mod] at h
  conv_lhs => rw [← h]
  rw [List.mem_toFinset, mem_take_iff_idxOf (List.nodup_rotate.mpr hl), List.mem_rotate]
  exact and_congr_right fun hi ↦ by rw [idxOf_rotate hl hi hlt.le]

/-! ## Common intervals -/

variable {J : Finset ι}

variable {T} in
theorem IsCommonInterval.nonempty (h : T.IsCommonInterval J) : J.Nonempty := h.1.1

variable {T} in
theorem IsCommonInterval.card_lt (h : T.IsCommonInterval J) : J.card < T.len := h.1.2.1

variable {T} in
theorem IsCommonInterval.subset (h : T.IsCommonInterval J) : J ⊆ T.labels := h.1.subset

@[simp] theorem isCommonInterval_swap : T.swap.IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_comm

@[simp] theorem isCommonInterval_rotA : (T.rotA ε).IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr (isCycArc_rotate 1) Iff.rfl

@[simp] theorem isCommonInterval_rotB : (T.rotB ε).IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr Iff.rfl (isCycArc_rotate 1)

@[simp] theorem isCommonInterval_revA : T.revA.IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr isCycArc_reverse Iff.rfl

@[simp] theorem isCommonInterval_revB : T.revB.IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr Iff.rfl isCycArc_reverse

@[simp] theorem isCommonInterval_negRho : T.negRho.IsCommonInterval J ↔ T.IsCommonInterval J :=
  Iff.rfl

@[simp] theorem isNontrivialCI_swap : T.swap.IsNontrivialCI J ↔ T.IsNontrivialCI J := by
  rw [IsNontrivialCI, IsNontrivialCI, isCommonInterval_swap, len_swap]

@[simp] theorem isNontrivialCI_rotA : (T.rotA ε).IsNontrivialCI J ↔ T.IsNontrivialCI J := by
  rw [IsNontrivialCI, IsNontrivialCI, isCommonInterval_rotA, rotA_len]

@[simp] theorem isNontrivialCI_rotB : (T.rotB ε).IsNontrivialCI J ↔ T.IsNontrivialCI J := by
  rw [IsNontrivialCI, IsNontrivialCI, isCommonInterval_rotB, rotB_len]

@[simp] theorem isNontrivialCI_revA : T.revA.IsNontrivialCI J ↔ T.IsNontrivialCI J := by
  rw [IsNontrivialCI, IsNontrivialCI, isCommonInterval_revA, revA_len]

@[simp] theorem isNontrivialCI_revB : T.revB.IsNontrivialCI J ↔ T.IsNontrivialCI J := by
  rw [IsNontrivialCI, IsNontrivialCI, isCommonInterval_revB, revB_len]

@[simp] theorem isNontrivialCI_negRho : T.negRho.IsNontrivialCI J ↔ T.IsNontrivialCI J := Iff.rfl

variable {T}

theorem card_compl (h : J ⊆ T.labels) : (T.labels \ J).card = T.len - J.card := by
  rw [Finset.card_sdiff_of_subset h, card_labels]

/-- The complement of a common interval is a common interval. -/
theorem IsCommonInterval.compl (h : T.IsCommonInterval J) :
    T.IsCommonInterval (T.labels \ J) := by
  refine ⟨h.1.compl T.nodup, ?_⟩
  have := h.2.compl T.nodup_β
  rwa [toFinset_β] at this

theorem IsNontrivialCI.compl (h : T.IsNontrivialCI J) : T.IsNontrivialCI (T.labels \ J) := by
  have h1 := card_compl h.1.subset
  have h2 := h.2.1
  have h3 := h.2.2
  exact ⟨h.1.compl, by omega, by omega⟩

/-- A block that does not contain all labels is a common interval. -/
theorem IsBlockAt.isCommonInterval {p q : ℕ} (h : T.IsBlockAt J p q) (hlt : J.card < T.len) :
    T.IsCommonInterval J := by
  have key : ∀ {U : Strip ι} {p q : ℕ}, U.IsBlockAt J p q → J.card < U.len →
      IsCycArc U.α J := by
    intro U p q h hlt
    have h1 := h.leA
    refine ⟨h.nonempty, hlt, p, ?_⟩
    rw [List.rotate_eq_drop_append_take (by rw [length_α]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, length_α]; omega)]
    exact h.segA_toFinset
  exact ⟨key h hlt, key h.swap (by rwa [len_swap])⟩

theorem IsBlock.isCommonInterval (h : T.IsBlock J) (hlt : J.card < T.len) :
    T.IsCommonInterval J := by
  obtain ⟨p, q, h⟩ := h
  exact h.isCommonInterval hlt

variable (T)

/-! ## Colourability -/

/-- The conditions of `Strip.Colourable` on one row: with the spoke colours `cS`, the edges of
the cyclic row `l` can be coloured. -/
def RowColourable (l : List ι) (cS : ι → Fin 3) : Prop :=
  ∃ c : ℕ → Fin 3, ∀ i ∈ l,
    c (l.idxOf i) ≠ c ((l.idxOf i + l.length - 1) % l.length) ∧ cS i ≠ c (l.idxOf i) ∧
      cS i ≠ c ((l.idxOf i + l.length - 1) % l.length)

theorem colourable_iff : T.Colourable ↔ ∃ cS, RowColourable T.α cS ∧ RowColourable T.β cS := by
  constructor
  · rintro ⟨cA, cB, cS, h⟩
    refine ⟨cS, ⟨cA, fun i hi ↦ (h i hi).1⟩, cB, fun i hi ↦ ?_⟩
    rw [length_β]
    exact (h i (T.mem_β_iff.mp hi)).2
  · rintro ⟨cS, ⟨cA, hA⟩, cB, hB⟩
    rw [length_β] at hB
    exact ⟨cA, cB, cS, fun i hi ↦ ⟨hA i hi, hB i (T.mem_β_iff.mpr hi)⟩⟩

theorem rowColourable_rotate_one {l : List ι} (hl : l.Nodup) {cS : ι → Fin 3} :
    RowColourable (l.rotate 1) cS ↔ RowColourable l cS := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨fun k ↦ c ((k + l.length - 1) % l.length), fun i hi ↦ ?_⟩
    have h1 := List.idxOf_lt_length_iff.mpr hi
    have := h i (List.mem_rotate.mpr hi)
    rwa [List.length_rotate, idxOf_rotate hl hi (by omega)] at this
  · rintro ⟨c, h⟩
    refine ⟨fun k ↦ c ((k + 1) % l.length), fun i hi ↦ ?_⟩
    have hi := List.mem_rotate.mp hi
    have h1 := List.idxOf_lt_length_iff.mpr hi
    rw [List.length_rotate, idxOf_rotate hl hi (by omega)]
    simp only [succ_pred_mod h1, succ_pred_mod (Nat.mod_lt (l.idxOf i + l.length - 1)
      (Nat.zero_lt_of_lt h1))]
    exact h i hi

theorem RowColourable.reverse {l : List ι} (hl : l.Nodup) {cS : ι → Fin 3}
    (h : RowColourable l cS) : RowColourable l.reverse cS := by
  obtain ⟨c, h⟩ := h
  refine ⟨fun k ↦ c (if k + 1 = l.length then l.length - 1 else l.length - 2 - k),
    fun i hi ↦ ?_⟩
  have hi := List.mem_reverse.mp hi
  have h1 := List.idxOf_lt_length_iff.mpr hi
  have h2 := h i hi
  rw [List.length_reverse, idxOf_reverse hl hi, pred_mod_eq (by omega)]
  rw [pred_mod_eq h1] at h2
  have e1 : (if l.length - 1 - l.idxOf i + 1 = l.length then l.length - 1
      else l.length - 2 - (l.length - 1 - l.idxOf i)) =
      if l.idxOf i = 0 then l.length - 1 else l.idxOf i - 1 := by
    split_ifs <;> omega
  have e2 : (if (if l.length - 1 - l.idxOf i = 0 then l.length - 1
        else l.length - 1 - l.idxOf i - 1) + 1 = l.length then l.length - 1
      else l.length - 2 - (if l.length - 1 - l.idxOf i = 0 then l.length - 1
        else l.length - 1 - l.idxOf i - 1)) = l.idxOf i := by
    split_ifs <;> omega
  simp only [e1, e2]
  exact ⟨h2.1.symm, h2.2.2, h2.2.1⟩

theorem rowColourable_reverse {l : List ι} (hl : l.Nodup) {cS : ι → Fin 3} :
    RowColourable l.reverse cS ↔ RowColourable l cS :=
  ⟨fun h ↦ by have := h.reverse (List.nodup_reverse.mpr hl); rwa [List.reverse_reverse] at this,
    fun h ↦ h.reverse hl⟩

@[simp] theorem colourable_swap : T.swap.Colourable ↔ T.Colourable := by
  simp only [colourable_iff, swap_α, swap_β, and_comm]

@[simp] theorem colourable_rotA : (T.rotA ε).Colourable ↔ T.Colourable := by
  simp only [colourable_iff, rotA_α, rotA_β, rowColourable_rotate_one T.nodup]

@[simp] theorem colourable_rotB : (T.rotB ε).Colourable ↔ T.Colourable := by
  simp only [colourable_iff, rotB_α, rotB_β, rowColourable_rotate_one T.nodup_β]

@[simp] theorem colourable_revA : T.revA.Colourable ↔ T.Colourable := by
  simp only [colourable_iff, revA_α, revA_β, rowColourable_reverse T.nodup]

@[simp] theorem colourable_revB : T.revB.Colourable ↔ T.Colourable := by
  simp only [colourable_iff, revB_α, revB_β, rowColourable_reverse T.nodup_β]

@[simp] theorem colourable_negRho : T.negRho.Colourable ↔ T.Colourable := Iff.rfl

end Strip
end SignedPermutationSnarks
end GraphPuzzles
