module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 6.2: erasing or replacing a common interval keeps uncolourability
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Col

open Strip

variable {ι : Type} [DecidableEq ι]

/-- `RowColourable` by positions. The edge before the position `k` has the index `k - 1`, or
`|l| - 1` if `k = 0`. -/
theorem rowColourable_iff {l : List ι} (hl : l.Nodup) {cS : ι → Fin 3} :
    RowColourable l cS ↔ ∃ c : ℕ → Fin 3, ∀ (k : ℕ) (hk : k < l.length),
      c k ≠ c (if k = 0 then l.length - 1 else k - 1) ∧ cS l[k] ≠ c k ∧
        cS l[k] ≠ c (if k = 0 then l.length - 1 else k - 1) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun k hk ↦ ?_⟩
    have := h l[k] (List.getElem_mem hk)
    rwa [hl.idxOf_getElem k hk, pred_mod_eq hk] at this
  · rintro ⟨c, h⟩
    refine ⟨c, fun i hi ↦ ?_⟩
    have h1 := List.idxOf_lt_length_iff.mpr hi
    have := h _ h1
    rwa [List.getElem_idxOf h1, ← pred_mod_eq h1] at this

theorem third : ∀ p c : Fin 3, c ≠ p → -(p + c) ≠ p ∧ -(p + c) ≠ c := by decide

/-- Part (a) on one row: insert an even number of labels at the beginning. The colour `c₀` of
their spokes differs from the colour `p` of the subdivided edge. -/
theorem row_even {s t : List ι} (hl : (s ++ t).Nodup) (hs : Even s.length) (ht : t ≠ [])
    {cS' : ι → Fin 3} (h : RowColourable t cS') :
    ∃ p : Fin 3, ∀ c₀ ≠ p, ∀ cS : ι → Fin 3, (∀ i ∈ s, cS i = c₀) → (∀ i ∈ t, cS i = cS' i) →
      RowColourable (s ++ t) cS := by
  obtain ⟨c, h⟩ := (rowColourable_iff (List.nodup_append.mp hl).2.1).mp h
  have ht := List.length_pos_iff.mpr ht
  refine ⟨c (t.length - 1), fun c₀ hc cS h1 h2 ↦ (rowColourable_iff hl).mpr
    ⟨fun k ↦ if k < s.length then (if k % 2 = 0 then -(c (t.length - 1) + c₀)
      else c (t.length - 1)) else c (k - s.length), fun k hk ↦ ?_⟩⟩
  obtain ⟨e1, e2⟩ := third _ _ hc
  rw [List.length_append] at hk ⊢
  have hs := Nat.even_iff.mp hs
  rcases Nat.lt_or_ge k s.length with hk1 | hk1
  · rw [List.getElem_append_left hk1, h1 _ (List.getElem_mem hk1)]
    have key : (if (if k = 0 then s.length + t.length - 1 else k - 1) < s.length then
        (if (if k = 0 then s.length + t.length - 1 else k - 1) % 2 = 0 then
          -(c (t.length - 1) + c₀) else c (t.length - 1))
        else c ((if k = 0 then s.length + t.length - 1 else k - 1) - s.length)) =
        if k % 2 = 0 then c (t.length - 1) else -(c (t.length - 1) + c₀) := by
      by_cases h0 : k = 0
      · subst h0
        have a1 : ¬ s.length + t.length - 1 < s.length := by omega
        have a2 : s.length + t.length - 1 - s.length = t.length - 1 := by omega
        simp only [↓reduceIte, a1, a2, Nat.zero_mod]
      · have a1 : k - 1 < s.length := by omega
        simp only [h0, ↓reduceIte, a1]
        rcases Nat.mod_two_eq_zero_or_one k with h3 | h3
        · have a2 : (k - 1) % 2 = 1 := by omega
          simp only [h3, a2, ↓reduceIte, one_ne_zero]
        · have a2 : (k - 1) % 2 = 0 := by omega
          simp only [h3, a2, ↓reduceIte, one_ne_zero]
    simp only [key]
    simp only [hk1, ↓reduceIte]
    split_ifs
    · exact ⟨e1, e2.symm, hc⟩
    · exact ⟨e1.symm, hc, e2.symm⟩
  · have hk2 : k - s.length < t.length := by omega
    rw [List.getElem_append_right hk1, h2 _ (List.getElem_mem hk2)]
    have key : (if (if k = 0 then s.length + t.length - 1 else k - 1) < s.length then
        (if (if k = 0 then s.length + t.length - 1 else k - 1) % 2 = 0 then
          -(c (t.length - 1) + c₀) else c (t.length - 1))
        else c ((if k = 0 then s.length + t.length - 1 else k - 1) - s.length)) =
        c (if k - s.length = 0 then t.length - 1 else k - s.length - 1) := by
      by_cases h0 : k = 0
      · have a1 : ¬ s.length + t.length - 1 < s.length := by omega
        have a2 : s.length + t.length - 1 - s.length = t.length - 1 := by omega
        have a3 : k - s.length = 0 := by omega
        simp only [h0, ↓reduceIte, a1, a2, Nat.zero_sub]
      · by_cases h3 : k = s.length
        · have a1 : k - 1 < s.length := by omega
          have a2 : (k - 1) % 2 = 1 := by omega
          have a3 : k - s.length = 0 := by omega
          simp only [h0, ↓reduceIte, a1, a2, a3, one_ne_zero]
        · have a1 : ¬ k - 1 < s.length := by omega
          have a2 : k - 1 - s.length = k - s.length - 1 := by omega
          have a3 : k - s.length ≠ 0 := by omega
          simp only [h0, ↓reduceIte, a1, a2, a3]
    simp only [key]
    simp only [Nat.not_lt.mpr hk1, ↓reduceIte]
    exact h _ hk2

/-- Part (b) on one row: replace the first label `r` by an odd number of labels with the same
spoke colour. -/
theorem row_odd {s t : List ι} {r : ι} (hl : (s ++ t).Nodup) (hr : (r :: t).Nodup)
    (hs : Odd s.length) (ht : t ≠ []) {cS' cS : ι → Fin 3} (h : RowColourable (r :: t) cS')
    (h1 : ∀ i ∈ s, cS i = cS' r) (h2 : ∀ i ∈ t, cS i = cS' i) :
    RowColourable (s ++ t) cS := by
  obtain ⟨c, h⟩ := (rowColourable_iff hr).mp h
  have ht := List.length_pos_iff.mpr ht
  refine (rowColourable_iff hl).mpr
    ⟨fun k ↦ if k < s.length then (if k % 2 = 0 then c 0 else c t.length)
      else c (k - s.length + 1), fun k hk ↦ ?_⟩
  rw [List.length_append] at hk ⊢
  have hs := Nat.odd_iff.mp hs
  rcases Nat.lt_or_ge k s.length with hk1 | hk1
  · rw [List.getElem_append_left hk1, h1 _ (List.getElem_mem hk1)]
    have h0 := h 0 (by simp)
    simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero] at h0
    obtain ⟨e1, e2, e3⟩ := h0
    have key : (if (if k = 0 then s.length + t.length - 1 else k - 1) < s.length then
        (if (if k = 0 then s.length + t.length - 1 else k - 1) % 2 = 0 then c 0 else c t.length)
        else c ((if k = 0 then s.length + t.length - 1 else k - 1) - s.length + 1)) =
        if k % 2 = 0 then c t.length else c 0 := by
      by_cases h0 : k = 0
      · subst h0
        have a1 : ¬ s.length + t.length - 1 < s.length := by omega
        have a2 : s.length + t.length - 1 - s.length + 1 = t.length := by omega
        simp only [↓reduceIte, a1, a2, Nat.zero_mod]
      · have a1 : k - 1 < s.length := by omega
        simp only [h0, ↓reduceIte, a1]
        rcases Nat.mod_two_eq_zero_or_one k with h3 | h3
        · have a2 : (k - 1) % 2 = 1 := by omega
          simp only [h3, a2, ↓reduceIte, one_ne_zero]
        · have a2 : (k - 1) % 2 = 0 := by omega
          simp only [h3, a2, ↓reduceIte, one_ne_zero]
    simp only [key]
    simp only [hk1, ↓reduceIte]
    split_ifs
    · exact ⟨e1, e2, e3⟩
    · exact ⟨e1.symm, e3, e2⟩
  · have hk2 : k - s.length < t.length := by omega
    have h0 := h (k - s.length + 1) (by simpa using hk2)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem_cons_succ] at h0
    rw [List.getElem_append_right hk1, h2 _ (List.getElem_mem hk2)]
    have hk0 : k ≠ 0 := by omega
    have key : (if k - 1 < s.length then (if (k - 1) % 2 = 0 then c 0 else c t.length)
        else c (k - 1 - s.length + 1)) = c (k - s.length) := by
      by_cases h3 : k = s.length
      · have a1 : k - 1 < s.length := by omega
        have a2 : (k - 1) % 2 = 0 := by omega
        have a3 : k - s.length = 0 := by omega
        simp only [↓reduceIte, a1, a2, a3]
      · have a1 : ¬ k - 1 < s.length := by omega
        have a2 : k - 1 - s.length + 1 = k - s.length := by omega
        simp only [↓reduceIte, a1, a2]
    simp only [hk0, ↓reduceIte, key]
    simp only [Nat.not_lt.mpr hk1, ↓reduceIte]
    exact h0

/-- A row that begins with the labels of the block `I`. -/
theorem row_split {l : List ι} {I : Finset ι} (hl : l.Nodup)
    (hI : (l.take I.card).toFinset = I) (hlt : I.card < l.length) :
    (l.take I.card).length = I.card ∧ l.drop I.card ≠ [] ∧ (∀ i ∈ l.take I.card, i ∈ I) ∧
      ∀ i ∈ l.drop I.card, i ∉ I := by
  refine ⟨by rw [List.length_take]; omega, fun h ↦ ?_, fun i hi ↦ ?_, fun i hi h ↦ ?_⟩
  · have := congrArg List.length h
    rw [List.length_drop, List.length_nil] at this
    omega
  · rw [← hI]; exact List.mem_toFinset.mpr hi
  · rw [← hI] at h
    have hd := (List.take_append_drop I.card l).symm ▸ hl
    exact (List.nodup_append.mp hd).2.2 i (List.mem_toFinset.mp h) i hi rfl

theorem avoid : ∀ p q : Fin 3, ∃ c, c ≠ p ∧ c ≠ q := by decide

variable {T : Strip ι} {I : Finset ι}

/-- Part (a): a colouring after erasing an even block gives a colouring. -/
theorem colourable_of_erase (hI : T.IsBlockAt I 0 0) (he : Even I.card) (hlt : I.card < T.len)
    (h : (T.erase I).Colourable) : T.Colourable := by
  obtain ⟨cS', hA, hB⟩ := (colourable_iff _).mp h
  rw [hI.erase_α, List.take_zero, List.nil_append, Nat.zero_add] at hA
  rw [hI.erase_β, List.take_zero, List.nil_append, Nat.zero_add] at hB
  obtain ⟨a1, a2, a3, a4⟩ := row_split T.nodup
    (by simpa only [segA, List.drop_zero] using hI.segA_toFinset) hlt
  obtain ⟨b1, b2, b3, b4⟩ := row_split T.nodup_β
    (by simpa only [segB, List.drop_zero] using hI.segB_toFinset) (by rwa [length_β])
  obtain ⟨p, hp⟩ := row_even (s := T.α.take I.card)
    (by rw [List.take_append_drop]; exact T.nodup) (a1.symm ▸ he) a2 hA
  obtain ⟨q, hq⟩ := row_even (s := T.β.take I.card)
    (by rw [List.take_append_drop]; exact T.nodup_β) (b1.symm ▸ he) b2 hB
  obtain ⟨c, hcp, hcq⟩ := avoid p q
  refine (colourable_iff T).mpr ⟨fun i ↦ if i ∈ I then c else cS' i, ?_, ?_⟩
  · have := hp c hcp (fun i ↦ if i ∈ I then c else cS' i)
      (fun i hi ↦ by simp only [a3 i hi, ↓reduceIte])
      (fun i hi ↦ by simp only [a4 i hi, ↓reduceIte])
    rwa [List.take_append_drop] at this
  · have := hq c hcq (fun i ↦ if i ∈ I then c else cS' i)
      (fun i hi ↦ by simp only [b3 i hi, ↓reduceIte])
      (fun i hi ↦ by simp only [b4 i hi, ↓reduceIte])
    rwa [List.take_append_drop] at this

/-- Part (b): a colouring after replacing an odd block by one label gives a colouring. -/
theorem colourable_of_contract (hI : T.IsBlockAt I 0 0) (ho : Odd I.card) (hlt : I.card < T.len)
    {r : ι} (hr : r ∈ I) {τ : ℤˣ} (h : (T.contract I r τ).Colourable) : T.Colourable := by
  obtain ⟨cS', hA, hB⟩ := (colourable_iff _).mp h
  have nA := (T.contract I r τ).nodup
  have nB := (T.contract I r τ).nodup_β
  rw [hI.contract_α hr, List.take_zero, List.nil_append, Nat.zero_add] at hA nA
  rw [hI.contract_β hr, List.take_zero, List.nil_append, Nat.zero_add] at hB nB
  obtain ⟨a1, a2, a3, a4⟩ := row_split T.nodup
    (by simpa only [segA, List.drop_zero] using hI.segA_toFinset) hlt
  obtain ⟨b1, b2, b3, b4⟩ := row_split T.nodup_β
    (by simpa only [segB, List.drop_zero] using hI.segB_toFinset) (by rwa [length_β])
  refine (colourable_iff T).mpr ⟨fun i ↦ if i ∈ I then cS' r else cS' i, ?_, ?_⟩
  · have := row_odd (s := T.α.take I.card) (cS := fun i ↦ if i ∈ I then cS' r else cS' i)
      (by rw [List.take_append_drop]; exact T.nodup) nA (a1.symm ▸ ho) a2 hA
      (fun i hi ↦ by simp only [a3 i hi, ↓reduceIte])
      (fun i hi ↦ by simp only [a4 i hi, ↓reduceIte])
    rwa [List.take_append_drop] at this
  · have := row_odd (s := T.β.take I.card) (cS := fun i ↦ if i ∈ I then cS' r else cS' i)
      (by rw [List.take_append_drop]; exact T.nodup_β) nB (b1.symm ▸ ho) b2 hB
      (fun i hi ↦ by simp only [b3 i hi, ↓reduceIte])
      (fun i hi ↦ by simp only [b4 i hi, ↓reduceIte])
    rwa [List.take_append_drop] at this

/-- **Lemma 6.2.** -/
theorem s6ColourStatement (hStructB : StructBStatement) : S6ColourStatement := by
  intro ι _ T I _ hT hI _
  refine ⟨fun he h3 ↦ ?_, fun ho h2 r hr τ ↦ ?_⟩
  · have hn : ¬ (T.erase I).Colourable :=
      fun h ↦ hT (colourable_of_erase hI he (by omega) h)
    obtain ⟨h4, h5, -⟩ := hStructB ι (T.erase I) (by rw [hI.len_erase]; omega) hn
    exact ⟨h4, h5, hn⟩
  · have hn : ¬ (T.contract I r τ).Colourable :=
      fun h ↦ hT (colourable_of_contract hI ho (by omega) hr h)
    obtain ⟨h4, h5, -⟩ := hStructB ι (T.contract I r τ) (by rw [hI.len_contract hr]; omega) hn
    exact ⟨h4, h5, hn⟩

end S6Col
end SignedPermutationSnarks
end GraphPuzzles
