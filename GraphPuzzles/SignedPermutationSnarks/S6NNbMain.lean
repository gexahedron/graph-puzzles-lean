module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Two rows of type N, Case 2 of the proof of Lemma 6.8

`s6NNbStatement`: if the second row begins with the label `s` of ratio `1`, then the quadruple
with two rows of type N extends. Let `a` be the first label of the first row. If the rank of `a`
in the second row is at least `2` (counted from `0`), this is the Claim. Otherwise the second row
begins with `s, a, c`, and the test that omits `c` is used.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6NNb

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- (P1) for the first places: in a primitive strip the two rows begin with different labels. -/
theorem first_ne (hT : T.IsPrimitive) (h4 : 4 ≤ T.len) {a b : ι} (ha : T.α[0]? = some a)
    (hb : T.β[0]? = some b) : a ≠ b := by
  rintro rfl
  have haα := T.mem_of_getElem?_α ha
  have hA := T.rkA_eq_of_getElem? ha
  have hB := T.rkB_eq_of_getElem? hb
  have hcard : (T.labels.erase a).card = T.len - 1 := by
    rw [Finset.card_erase_of_mem (T.mem_labels.2 haα), T.card_labels]
  have hbl : T.IsBlockAt (T.labels.erase a) 1 1 := by
    apply Strip.isBlockAt_of_bounds
    · apply Finset.card_pos.1; omega
    · exact Finset.erase_subset _ _
    · intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.1 hi
      have hiα := T.mem_labels.1 hi
      have h0 : T.rkA i ≠ T.rkA a := fun h ↦ hne ((T.rkA_inj hiα haα).1 h)
      have := T.rkA_lt hiα
      omega
    · intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.1 hi
      have hiα := T.mem_labels.1 hi
      have h0 : T.rkB i ≠ T.rkB a := fun h ↦ hne ((T.rkB_inj hiα haα).1 h)
      have := T.rkB_lt hiα
      omega
  rcases hT _ hbl.isBlock with h | h <;> omega

/-- (P2): in a primitive strip no two labels have consecutive ranks in both rows. -/
theorem no_pair (hT : T.IsPrimitive) (h4 : 4 ≤ T.len) {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α)
    (hne : i ≠ j) {p q : ℕ} (hiA : p ≤ T.rkA i ∧ T.rkA i < p + 2)
    (hjA : p ≤ T.rkA j ∧ T.rkA j < p + 2) (hiB : q ≤ T.rkB i ∧ T.rkB i < q + 2)
    (hjB : q ≤ T.rkB j ∧ T.rkB j < q + 2) : False := by
  have hcard : ({i, j} : Finset ι).card = 2 := Finset.card_pair hne
  have hbl : T.IsBlockAt {i, j} p q := by
    apply Strip.isBlockAt_of_bounds
    · exact ⟨i, by simp⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact T.mem_labels.2 hi
      · rw [Finset.mem_singleton.1 hx]; exact T.mem_labels.2 hj
    · intro x hx
      rw [hcard]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hiA
      · rw [Finset.mem_singleton.1 hx]; exact hjA
    · intro x hx
      rw [hcard]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hiB
      · rw [Finset.mem_singleton.1 hx]; exact hjB
  rcases hT _ hbl.isBlock with h | h <;> omega

/-- **Two rows of type N, Case 2.** -/
theorem s6NNbStatement (hOmit : S6OmitStatement) (hClaim : S6ClaimStatement) :
    S6NNbStatement := by
  intro ι _ T s hT hs
  have h4 := hT.four
  have hprim := hT.prim
  have hsα := T.mem_of_getElem?_β hs
  have hsB := T.rkB_eq_of_getElem? hs
  obtain ⟨a, ha⟩ : ∃ a, T.α[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem (show 0 < T.α.length by change 0 < T.len; omega)⟩
  have haα := T.mem_of_getElem?_α ha
  have haA := T.rkA_eq_of_getElem? ha
  have has : a ≠ s := first_ne hprim h4 ha hs
  have haB0 : T.rkB a ≠ 0 := fun h ↦ has ((T.rkB_inj haα hsα).1 (h.trans hsB.symm))
  by_contra hext
  by_cases h2 : 2 ≤ T.rkB a
  · exact (hClaim ι T s a s hT ha hs has (Or.inl ⟨h2, hext⟩)).1 rfl
  have haB : T.rkB a = 1 := by omega
  -- the second row begins with `s, a, c`; the first row begins with `a, a'`
  obtain ⟨c, hc⟩ : ∃ c, T.β[2]? = some c :=
    ⟨_, List.getElem?_eq_getElem (show 2 < T.β.length by rw [T.length_β]; omega)⟩
  obtain ⟨a', ha'⟩ : ∃ a', T.α[1]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (show 1 < T.α.length by change 1 < T.len; omega)⟩
  have hcα := T.mem_of_getElem?_β hc
  have hcB := T.rkB_eq_of_getElem? hc
  have ha'α := T.mem_of_getElem?_α ha'
  have ha'A := T.rkA_eq_of_getElem? ha'
  have hac : a ≠ c := by rintro rfl; omega
  have hcs : c ≠ s := by rintro rfl; omega
  have haa' : a ≠ a' := by rintro rfl; omega
  have ha's : a' ≠ s := by
    rintro rfl
    exact no_pair hprim h4 haα ha'α haa' (p := 0) (q := 0) (by omega) (by omega) (by omega)
      (by omega)
  have ha'c : a' ≠ c := by
    rintro rfl
    exact no_pair hprim h4 haα ha'α haa' (p := 0) (q := 1) (by omega) (by omega) (by omega)
      (by omega)
  have hcA0 : T.rkA c ≠ 0 := fun h ↦ hac ((T.rkA_inj haα hcα).1 (haA.trans h.symm))
  have hcA1 : T.rkA c ≠ 1 := fun h ↦ ha'c ((T.rkA_inj ha'α hcα).1 (ha'A.trans h.symm))
  have hcAlt := T.rkA_lt hcα
  have ha'B : 3 ≤ T.rkB a' := by
    have h0 : T.rkB a' ≠ T.rkB s := fun h ↦ ha's ((T.rkB_inj ha'α hsα).1 h)
    have h1 : T.rkB a' ≠ T.rkB a := fun h ↦ haa' ((T.rkB_inj ha'α haα).1 h).symm
    have h2 : T.rkB a' ≠ T.rkB c := fun h ↦ ha'c ((T.rkB_inj ha'α hcα).1 h)
    omega
  have hβa : T.β[1]? = some a := T.getElem?_β_iff.2 ⟨haα, haB⟩
  have hcB' : T.β.idxOf c = 2 := hcB
  have hcA' : T.α.idxOf c = T.rkA c := rfl
  -- the test that omits `c`, with the increment `2` in the second row
  rcases hOmit ι T s c true true true hT.isOne hT.even h4 hcα hcs
      (by unfold S6Place; simp only [and_true]; omega)
      (by unfold S6Place; right; left; omega)
      (fun _ _ ↦ hcA1) (fun h ↦ by simp at h) (fun h ↦ by simp at h)
      (fun _ ↦ by
        rw [hcB']
        refine ⟨fun _ _ h ↦ has (Option.some.inj (hβa.symm.trans h)), fun h ↦ ?_⟩
        exact absurd h (by decide)) with h | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB, hcost⟩
  · exact hext h
  have hBb := hB.before
  have hBa := hB.after
  have hBp := hB.prev
  have hBf := hB.first rfl (by omega) s hs
  have hAb := hA.before
  rw [hcB'] at hBb hBa hBp
  rw [hcA'] at hAb
  have hBa0 : ζB a = false := hBp (by omega) (by decide) a hβa
  have hAa1 : ζA a = true := hA.first rfl (by omega) a ha
  have hc3 : 1 ≤ c₃ := ((hBb (by omega)).1 (by decide)).1
  have hbudget : c₁ + c₂ + c₃ + c₄ + T.S6pay {c} s ζA ζB ≤ 6 := by
    have h1 : S6kval true true (T.rkA c) T.len ≤ 7 := by unfold S6kval; split_ifs <;> simp_all
    have h2 : S6kval true (!true) (T.rkB c) T.len = 3 := by rw [hcB]; rfl
    omega
  have hmem : ∀ i ∈ T.α, i ≠ c → i ≠ s → ζA i ≠ ζB i →
      i ∈ (T.labels \ {c}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i := by
    intro i hi hic his hne
    simp [hi, hic, his, hne]
  have ham := hmem a haα hac has (by simp [hAa1, hBa0])
  have hs1 : (ζB s).toNat = 1 := by rw [hBf]; rfl
  -- the remaining portions cost nothing
  have hpos := Finset.card_pos.2 ⟨a, ham⟩
  unfold Strip.S6pay at hbudget
  obtain ⟨hA0, hA2, -⟩ := (hAb (by omega)).2 rfl
  obtain ⟨hB0, hB2, -⟩ := (hBa (by rw [T.length_β]; omega)).2 rfl
  have hc1 : c₁ = 0 := by
    by_contra h
    have := hA2 h
    omega
  have hc4 : c₄ = 0 := by
    by_contra h
    have := hB2 h
    omega
  -- so `a'` disagrees as well
  have h1 : ζA a' = true := hA0 hc1 1 a' (by omega) (by omega) ha'
  have h2 : ζB a' = false := hB0 hc4 (T.rkB a') a' (by omega)
    (by rw [T.length_β]; exact T.rkB_lt ha'α) (T.getElem?_rkB ha'α)
  have ha'm := hmem a' ha'α ha'c ha's (by simp [h1, h2])
  have htwo := Finset.one_lt_card.2 ⟨a, ham, a', ha'm, haa'⟩
  omega

end S6NNb
end SignedPermutationSnarks
end GraphPuzzles
