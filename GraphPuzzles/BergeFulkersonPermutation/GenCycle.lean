module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Mark systems on one circuit

A mark system on `Fin N` whose successor is `k ↦ k + 1` modulo `N`: the successor of a mark in
terms of positions, and the conditions of the parity test for a list of eight marks in
increasing order.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Gen

variable {N : ℕ} (S : MarkSystem (Fin N))

/-- The successor is `k ↦ k + 1` modulo `N`. -/
def IsCycle : Prop := ∀ k : Fin N, (S.next k).val = (k.val + 1) % N

variable {S}

theorem pow_val (hS : IsCycle S) (j : ℕ) (w : Fin N) :
    ((S.next ^ j) w).val = (w.val + j) % N := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt w.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hS, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- The position `z` lies strictly between `a` and `b` on the circuit, read from `a`. -/
def Btw (a z b : ℕ) : Prop := (a < b ∧ a < z ∧ z < b) ∨ (b ≤ a ∧ (a < z ∨ z < b))

/-- The forward distance in `(0, N]`. -/
def dist (N a b : ℕ) : ℕ := if a < b then b - a else b + N - a

theorem add_dist {a b : ℕ} (ha : a < N) (hb : b < N) : (a + dist N a b) % N = b := by
  unfold dist
  split_ifs with h
  · rw [show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [show a + (b + N - a) = b + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem pow_dist (hS : IsCycle S) (w z : Fin N) : (S.next ^ dist N w.val z.val) w = z :=
  Fin.ext (by rw [pow_val hS, add_dist w.isLt z.isLt])

/-- No mark lies strictly between a mark and the next one. -/
theorem nextMark_gap (hS : IsCycle S) {w w' : Fin N} (h : S.NextMark w w') :
    S.even w' = true ∧ ∀ z, S.even z = true → ¬ Btw w.val z.val w'.val := by
  obtain ⟨k, hk, hkw, he, hno⟩ := h
  refine ⟨he, fun z hz hb ↦ ?_⟩
  have h1 : (w.val + k) % N = w'.val := by rw [← pow_val hS, hkw]
  have hw := w.isLt
  have hz' := z.isLt
  have hw' := w'.isLt
  have hkd : dist N w.val w'.val ≤ k := by
    by_contra hlt
    unfold dist at hlt
    by_cases hc : w.val + k < N
    · rw [Nat.mod_eq_of_lt hc] at h1
      split_ifs at hlt <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega)] at h1
      rw [Nat.mod_eq_of_lt (by split_ifs at hlt <;> omega)] at h1
      split_ifs at hlt <;> omega
  have hj : 0 < dist N w.val z.val ∧ dist N w.val z.val < dist N w.val w'.val := by
    unfold dist
    unfold Btw at hb
    split_ifs <;> omega
  have := hno _ hj.1 (by omega)
  rw [pow_dist hS, hz] at this
  exact absurd this (by decide)

theorem nextMark_of_gap (hS : IsCycle S) {w w' : Fin N} (he : S.even w' = true)
    (h : ∀ z, S.even z = true → ¬ Btw w.val z.val w'.val) : S.NextMark w w' := by
  have hw := w.isLt
  have hw' := w'.isLt
  refine ⟨dist N w.val w'.val, by unfold dist; split_ifs <;> omega, pow_dist hS w w', he, ?_⟩
  intro j hj hlt
  by_contra hne
  refine h ((S.next ^ j) w) (by simpa using hne) ?_
  rw [pow_val hS]
  unfold dist at hlt
  unfold Btw
  by_cases hc : w.val + j < N
  · rw [Nat.mod_eq_of_lt hc]
    split_ifs at hlt <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by split_ifs at hlt <;> omega)]
    split_ifs at hlt <;> omega

theorem marked_of_mark (hS : IsCycle S) {z : Fin N} (hz : S.even z = true) : S.Marked :=
  fun w ↦ ⟨dist N w.val z.val, by rw [pow_dist hS, hz]⟩

theorem numMarks_eq {h : ℕ} {M : Fin h → Fin N} (hM : Function.Injective M)
    (he : ∀ w, S.even w = true ↔ ∃ j, M j = w) : S.numMarks = h := by
  have e : Fin h ≃ {w : Fin N // S.even w = true} :=
    Equiv.ofBijective (fun j ↦ ⟨M j, (he _).2 ⟨j, rfl⟩⟩)
      ⟨fun a b hab ↦ hM (congrArg Subtype.val hab), fun ⟨w, hw⟩ ↦ by
        obtain ⟨j, hj⟩ := (he w).1 hw
        exact ⟨j, Subtype.ext hj⟩⟩
  unfold MarkSystem.numMarks
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The letter of a mark of a two-label trial with four even paths. -/
def letter (j : Fin 8) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

theorem ofFn_eight {α : Type} (f : Fin 8 → α) :
    List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

theorem goodWord_ofFn (l : Fin 8 → Fin 4) (h : goodWord (List.ofFn l) = true) :
    (∀ k, l k ≠ l (k + 1)) ∧ ∃ x y, x ≠ y ∧
      (Finset.univ.filter fun k : Fin 8 ↦
        (l k = x ∧ l (k + 1) = y) ∨ (l k = y ∧ l (k + 1) = x)).card % 2 = 1 := by
  have hz : (List.ofFn l).zip ((List.ofFn l).rotate 1) =
      List.ofFn fun k : Fin 8 ↦ (l k, l (k + 1)) := by
    rw [ofFn_eight, ofFn_eight]
    rfl
  unfold goodWord at h
  rw [hz, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro k
    rw [List.all_eq_true] at h1
    simpa using h1 (l k, l (k + 1)) (List.mem_ofFn.2 ⟨k, rfl⟩)
  · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    obtain ⟨x, y, hxy, hc⟩ := h2
    refine ⟨x, y, hxy, ?_⟩
    rw [← hc, Finset.card_filter, Fin.sum_univ_eight]
    rw [ofFn_eight]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    congr 1
    omega

/-- The conditions of the parity test for eight marks: `M` lists the marks, the partner of the
mark `j` is the mark `j + 4`, and `o` lists them in increasing order. -/
theorem eight (hS : IsCycle S) {M : Fin 8 → Fin N}
    (he : ∀ w, S.even w = true ↔ ∃ j, M j = w) (hp : ∀ j, S.partner (M j) = M (j + 4))
    {o : Fin 8 → Fin 8} (ho : StrictMono fun k ↦ (M (o k)).val)
    (hg : goodWord (List.ofFn fun k ↦ letter (o k)) = true) :
    S.numMarks = 8 ∧ S.Marked ∧ S.Loopless ∧ S.OddPair := by
  have hoi : Function.Injective o := fun a b hab ↦ ho.injective (by simp only [hab])
  have hos : Function.Surjective o := Finite.surjective_of_injective hoi
  have hM : Function.Injective M := by
    intro a b hab
    obtain ⟨a, rfl⟩ := hos a
    obtain ⟨b, rfl⟩ := hos b
    rw [ho.injective (congrArg Fin.val hab)]
  have hev : ∀ j, S.even (M j) = true := fun j ↦ (he _).2 ⟨j, rfl⟩
  have hnext : ∀ k, S.NextMark (M (o k)) (M (o (k + 1))) := by
    intro k
    refine nextMark_of_gap hS (hev _) fun z hz hb ↦ ?_
    obtain ⟨j, rfl⟩ := (he z).1 hz
    obtain ⟨i, rfl⟩ := hos j
    have lt : ∀ a b, (M (o a)).val < (M (o b)).val ↔ a < b := fun a b ↦ ho.lt_iff_lt
    have le : ∀ a b, (M (o a)).val ≤ (M (o b)).val ↔ a ≤ b := fun a b ↦ ho.le_iff_le
    unfold Btw at hb
    simp only [lt, le] at hb
    clear hz
    revert hb
    revert i k
    decide
  have huniq : ∀ k w', S.NextMark (M (o k)) w' → w' = M (o (k + 1)) := by
    intro k w' h
    obtain ⟨h1, h2⟩ := nextMark_gap hS h
    obtain ⟨j, rfl⟩ := (he w').1 h1
    obtain ⟨i, rfl⟩ := hos j
    have h3 := h2 _ (hev (o (k + 1)))
    have lt : ∀ a b, (M (o a)).val < (M (o b)).val ↔ a < b := fun a b ↦ ho.lt_iff_lt
    have le : ∀ a b, (M (o a)).val ≤ (M (o b)).val ↔ a ≤ b := fun a b ↦ ho.le_iff_le
    unfold Btw at h3
    simp only [lt, le] at h3
    have : i = k + 1 := by
      clear h h2 h1
      revert h3
      revert i k
      decide
    rw [this]
  obtain ⟨g1, x, y, hxy, g2⟩ := goodWord_ofFn _ hg
  have hl4 : ∀ j, letter (j + 4) = letter j := by decide
  have hcls : ∀ (x : Fin 4) (j : Fin 8), letter j = x ↔
      j = Fin.castLE (by decide) x ∨ j = Fin.castLE (by decide) x + 4 := by decide
  refine ⟨numMarks_eq hM he, marked_of_mark hS (hev 0), ?_, ?_⟩
  · intro w w' hw h
    obtain ⟨j, rfl⟩ := (he w).1 hw
    obtain ⟨k, rfl⟩ := hos j
    rw [huniq k w' h, hp]
    refine ⟨fun e ↦ g1 k ?_, fun e ↦ g1 k ?_⟩
    · rw [hM e]
    · rw [hM e, hl4]
  · have hmem : ∀ (x : Fin 4) (j : Fin 8), (M j = M (Fin.castLE (by decide) x) ∨
        M j = S.partner (M (Fin.castLE (by decide) x))) ↔ letter j = x := by
      intro x j
      rw [hp, hM.eq_iff, hM.eq_iff, hcls]
    refine ⟨M (Fin.castLE (by decide) x), M (Fin.castLE (by decide) y), hev _, hev _, ?_, ?_, ?_⟩
    · intro e
      have := (hmem x _).1 (Or.inl e)
      exact hxy (this.symm.trans ((hcls y _).2 (Or.inl rfl)))
    · intro e
      have := (hmem x _).1 (Or.inr e)
      exact hxy (this.symm.trans ((hcls y _).2 (Or.inl rfl)))
    · rw [← g2, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      congr 1
      symm
      refine Nat.card_congr (Equiv.ofBijective (fun k ↦ ⟨M (o k.1), hev _, M (o (k.1 + 1)),
        hnext _, ?_⟩) ⟨?_, ?_⟩)
      · simp only [hmem]
        exact k.2
      · intro a b hab
        exact Subtype.ext (hoi (hM (congrArg Subtype.val hab)))
      · rintro ⟨w, hw, w', h, hc⟩
        obtain ⟨j, rfl⟩ := (he w).1 hw
        obtain ⟨k, rfl⟩ := hos j
        obtain rfl := huniq k w' h
        simp only [hmem] at hc
        exact ⟨⟨k, hc⟩, rfl⟩

end Gen
end BergeFulkersonPermutation
end GraphPuzzles
