module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Lemma 11.3, maximal sets, and Lemma 11.5 (a)

* `s11FewStatement`: the parities of the numbers of negative edges on the two rims, and the shape of
  a signature with fewer than five negative edges.
* `s11MaxStatement`: every balanced tight set is contained in a maximal set.
* `s11MoveAStatement`: the two marked `A`-edges of a state have no common end.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Few

/-! ## The next entry of a cyclic list -/

section Lists

variable {ι : Type} [DecidableEq ι] {l : List ι}

theorem cycNext_getElem (hl : l.Nodup) {k : ℕ} (hk : k < l.length) :
    cycNext l l[k] = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have hm : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp [cycNext, hl.idxOf_getElem, List.getD_eq_getElem?_getD, hm]

theorem cycNext_mem (hl : l.Nodup) {i : ι} (hi : i ∈ l) : cycNext l i ∈ l := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  rw [cycNext_getElem hl hk]
  exact List.getElem_mem _

theorem cycNext_inj (hl : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l)
    (h : cycNext l i = cycNext l j) : i = j := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hi
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hj
  rw [cycNext_getElem hl ha, cycNext_getElem hl hb, hl.getElem_inj_iff] at h
  have hab : a = b := by
    rcases Nat.lt_or_ge (a + 1) l.length with h1 | h1 <;>
      rcases Nat.lt_or_ge (b + 1) l.length with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have : b + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
    · have : a + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at h; omega
    · omega
  subst hab
  rfl

/-- The sum over a cyclic list does not change when the entries are replaced by the next ones. -/
theorem sum_cycNext (hl : l.Nodup) (g : ι → ZMod 2) :
    ∑ i ∈ l.toFinset, g (cycNext l i) = ∑ i ∈ l.toFinset, g i := by
  have hm : Set.MapsTo (cycNext l) (l.toFinset : Set ι) (l.toFinset : Set ι) := fun i hi ↦ by
    simpa using cycNext_mem hl (by simpa using hi)
  have hinj : Set.InjOn (cycNext l) (l.toFinset : Set ι) := fun i hi j hj h ↦
    cycNext_inj hl (by simpa using hi) (by simpa using hj) h
  exact Finset.sum_nbij (cycNext l) hm hinj
    (Finset.surjOn_of_injOn_of_card_le _ hm hinj le_rfl) fun _ _ ↦ rfl

/-- A function that does not change from an entry to the next one is constant. -/
theorem const_of_cycNext (hl : l.Nodup) {f : ι → Bool} (h : ∀ i ∈ l, f i = f (cycNext l i)) :
    ∀ i ∈ l, ∀ j ∈ l, f i = f j := by
  have key : ∀ k (hk : k < l.length), f l[k] = f (l[0]'(by omega)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 := h _ (List.getElem_mem (show k < l.length by omega))
      rw [cycNext_getElem hl (by omega)] at h1
      simp only [Nat.mod_eq_of_lt hk] at h1
      rw [← h1, ih]
  intro i hi j hj
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hi
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hj
  rw [key a ha, key b hb]

end Lists

/-! ## Parities -/

section Parity

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

theorem row_nodup (b : Bool) : (T.S11row b).Nodup := by
  cases b
  · exact T.nodup
  · exact T.perm.nodup_iff.1 T.nodup

theorem row_toFinset (b : Bool) : (T.S11row b).toFinset = T.labels := by
  cases b
  · rfl
  · exact (List.toFinset_eq_of_perm _ _ T.perm).symm

theorem numNeg_eq (b : Bool) (γ : ι → Bool) :
    T.S11numNeg b γ = (T.labels.filter fun i ↦ T.S11neg γ (b, i) = true).card := by
  symm
  refine Finset.card_bij (fun i _ ↦ (b, i)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp [Strip.S11marks, Strip.S11edges, hi.1, hi.2]
  · intro i _ j _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨b', i⟩ h
    simp only [Strip.S11marks, Strip.S11edges, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    exact ⟨i, by simp [h1, h2], rfl⟩

theorem card_marks (γ : ι → Bool) :
    (T.S11marks γ).card = T.S11numNeg false γ + T.S11numNeg true γ := by
  have h := Finset.card_filter_add_card_filter_not (s := T.S11marks γ) fun e ↦ e.1 = false
  simpa [Strip.S11numNeg] using h.symm

/-- The value of a bit in `ZMod 2`. -/
def bv (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bv_xor (a b : Bool) : bv (a != b) = bv a + bv b := by
  revert a b; decide

theorem bv_beq (a b : Bool) : bv (a == b) = 1 + bv a + bv b := by
  revert a b; decide

theorem numNeg_cast (b : Bool) (γ : ι → Bool) :
    (T.S11numNeg b γ : ZMod 2) = ∑ i ∈ T.labels, bv (T.S11neg γ (b, i)) := by
  rw [numNeg_eq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases T.S11neg γ (b, i) <;> simp [bv]

theorem sum_change (b : Bool) (f : ι → Bool) :
    ∑ i ∈ T.labels, (bv (f i) + bv (f (T.S11nxt b i))) = 0 := by
  have h := sum_cycNext (row_nodup T b) fun i ↦ bv (f i)
  rw [row_toFinset] at h
  rw [Finset.sum_add_distrib]
  change _ + ∑ i ∈ T.labels, bv (f (cycNext (T.S11row b) i)) = 0
  rw [h]
  exact CharTwo.add_self_eq_zero _

theorem even_numNeg_false (γ : ι → Bool) : Even (T.S11numNeg false γ) := by
  rw [← ZMod.natCast_eq_zero_iff_even, numNeg_cast, ← sum_change T false γ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Strip.S11neg, bv_xor]

theorem odd_numNeg_true (hn : Odd T.len) (γ : ι → Bool) : Odd (T.S11numNeg true γ) := by
  rw [← ZMod.natCast_eq_one_iff_odd, numNeg_cast]
  have hc : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
  have h1 : ∑ _i ∈ T.labels, (1 : ZMod 2) = 1 := by
    rw [Finset.sum_const, hc, nsmul_one]
    exact ZMod.natCast_eq_one_iff_odd.2 hn
  have h : ∑ i ∈ T.labels, bv (T.S11neg γ (true, i)) = ∑ i ∈ T.labels, ((1 : ZMod 2) +
      (bv (T.bitR i) + bv (T.bitR (T.S11nxt true i))) + (bv (γ i) + bv (γ (T.S11nxt true i)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Strip.S11neg, Bool.true_and, bv_xor, bv_beq]
    ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, sum_change, sum_change]
  simp

/-- If no `A`-edge is negative, then the signature is the original one. -/
theorem marks_of_numNeg_false (γ : ι → Bool) (h0 : T.S11numNeg false γ = 0) :
    T.S11marks γ = T.S11marks fun _ ↦ false := by
  rw [numNeg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hc := const_of_cycNext T.nodup (f := γ) fun i hi ↦ by
    have h := h0 (show i ∈ T.labels by simpa [Strip.labels] using hi)
    simpa [Strip.S11neg, Strip.S11nxt, Strip.S11row] using h
  refine Finset.filter_congr fun e he ↦ ?_
  have h2 : e.2 ∈ T.labels := (Finset.mem_product.1 he).2
  have h3 : T.S11nxt e.1 e.2 ∈ T.labels := by
    rw [← row_toFinset T e.1, List.mem_toFinset] at h2 ⊢
    exact cycNext_mem (row_nodup T e.1) h2
  have h4 := hc _ (List.mem_toFinset.1 h2) _ (List.mem_toFinset.1 h3)
  simp [Strip.S11neg, h4]

end Parity

/-- **Lemma 11.3.** -/
theorem s11FewStatement (hS : S11SwitchStatement) : S11FewStatement := by
  intro ι _ T hn _ γ
  have h1 := card_marks T γ
  have h2 := even_numNeg_false T γ
  have h3 := odd_numNeg_true T hn γ
  refine ⟨h1, h2, h3, fun hD h5 ↦ ?_⟩
  have h0 : T.S11numNeg false γ ≠ 0 := fun h0 ↦ by
    have h := (hS ι T hn).2.2
    rw [← marks_of_numNeg_false T γ h0] at h
    omega
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  have h6 : T.S11numNeg false γ = 2 := by omega
  have h7 : T.S11numNeg true γ = 1 := by omega
  exact ⟨h6, h7, by rw [Strip.S11IsState]; omega⟩

/-- Every balanced tight set is contained in a maximal set. -/
theorem s11MaxStatement : S11MaxStatement := by
  intro ι _ T X hX hX'
  have hfin : {N : Finset ι | T.S11Tight N ∧ T.S11Balanced N}.Finite :=
    (Finset.finite_toSet T.labels.powerset).subset fun N hN ↦ by simpa using hN.1.1
  obtain ⟨M, hXM, hM⟩ := hfin.exists_le_maximal (show X ∈ _ from ⟨hX, hX'⟩)
  exact ⟨M, ⟨hM.prop.1, hM.prop.2, fun N h1 h2 h ↦ (hM.eq_of_le ⟨h1, h2⟩ h).symm⟩, hXM⟩

/-- **Lemma 11.5 (a).** -/
theorem s11MoveAStatement (hS : S11SwitchStatement) (hN : S11NeighbourStatement) :
    S11MoveAStatement := by
  rintro ι _ T γ hG hst i hi ⟨hm1, hm2⟩
  have hfew := s11FewStatement hS ι T hG.odd (by have := hG.five; omega)
  have hst' : (T.S11marks γ).card = 3 := hst
  obtain ⟨hA, hB, -⟩ := (hfew γ).2.2.2 hG.breaks (by omega)
  have hi' := (hN ι T hG.five hG.simple i hi).1 false
  set c := T.S11nxt false i with hc
  have hbd := (hN ι T hG.five hG.simple c hi'.1).2.2.1
  rw [hi'.2.2.2.1] at hbd
  have hsw := (hS ι T hG.odd).1 γ {c}
  set γ' : ι → Bool := fun j ↦ γ j != decide (j ∈ ({c} : Finset ι)) with hγ'
  have hil : i ∈ T.labels := List.mem_toFinset.2 hi
  have hcl : c ∈ T.labels := List.mem_toFinset.2 hi'.1
  -- the marked `A`-edges are the two edges at `c`
  have hAeq : ({i, c} : Finset ι) = T.labels.filter fun j ↦ T.S11neg γ (false, j) = true := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_filter.2 ⟨hil, hm1⟩
      · rw [Finset.mem_singleton.1 hj]
        exact Finset.mem_filter.2 ⟨hcl, hm2⟩
    · rw [← numNeg_eq, hA, Finset.card_pair (Ne.symm hi'.2.2.2.2.1)]
  have hA' : T.S11numNeg false γ' = 0 := by
    rw [numNeg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hneg
    rw [hsw (false, j) (by simp [Strip.S11edges, hj]), hbd] at hneg
    have hj' : T.S11neg γ (false, j) = true ↔ j = i ∨ j = c := by
      have h := congrArg (j ∈ ·) hAeq
      simpa [hj] using h.symm
    by_cases h : j = i ∨ j = c
    · rw [hj'.2 h] at hneg
      rcases h with h | h <;> simp [h] at hneg
    · have h' : T.S11neg γ (false, j) = false := by simpa using mt hj'.1 h
      rw [h'] at hneg
      simp only [not_or] at h
      simp [h.1, h.2] at hneg
  have hB' : T.S11numNeg true γ' ≤ 3 := by
    rw [numNeg_eq] at hB ⊢
    have hsub : (T.labels.filter fun j ↦ T.S11neg γ' (true, j) = true) ⊆
        (T.labels.filter fun j ↦ T.S11neg γ (true, j) = true) ∪ {c, T.S11prv true c} := by
      intro j hj
      obtain ⟨hj, hneg⟩ := Finset.mem_filter.1 hj
      rw [hsw (true, j) (by simp [Strip.S11edges, hj]), hbd] at hneg
      by_cases h : j = c ∨ j = T.S11prv true c
      · exact Finset.mem_union_right _ (by simpa using h)
      · simp only [not_or] at h
        refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, ?_⟩)
        simpa [h.1, h.2] using hneg
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T.labels.filter fun j ↦ T.S11neg γ (true, j) = true)
      {c, T.S11prv true c}
    have h3 := Finset.card_le_two (a := c) (b := T.S11prv true c)
    omega
  have h := (hfew γ').2.2.2 hG.breaks (by have := (hfew γ').1; omega)
  omega

end S11Few
end SignedPermutationSnarks
end GraphPuzzles
