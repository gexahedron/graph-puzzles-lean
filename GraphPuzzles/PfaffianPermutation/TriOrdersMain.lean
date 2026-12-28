module

public import GraphPuzzles.PfaffianPermutation.TriOrdersSearch
public import GraphPuzzles.PfaffianPermutation.BasicMain

@[expose] public section

/-!
# The two orders on an induced cycle of the agreement graph

`cycleOrdersStatement`: Section 3 of *Graph Puzzles IV.8*, first paragraph of "The two orders
on `C`". The rows are cut at the label `d 0`; `core` applies the enumeration of
`TriOrdersSearch.lean` to the positions of the labels.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriOrders

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

/-! ### Two integer-valued orders that obey the triple rule -/

/-- The order given by positions. -/
def ord (p : ℕ → ℕ) (i j : ℕ) : Bool := decide (p i < p j)

/-- The normal form, for positions `P`, `S` and a naming `g`. -/
def Normal (m s : ℕ) (P S g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ (∀ i < m, g i < m) ∧ (∀ i < m, ∀ j < m, i < j → P (g i) < P (g j)) ∧
    (∀ i < m, ∀ j < m, i < j → S (g (2 * i % m)) < S (g (2 * j % m))) ∧
    ∀ i < m, ∀ j < m, adj m 1 (g i) (g j) = adj m s i j

theorem normal_of_good {m s : ℕ} (hm : 0 < m) {L T : ℕ → ℕ → Bool} {P S g : ℕ → ℕ}
    (hL : ∀ i < m, ∀ j < m, L i j = ord P i j) (hT : ∀ i < m, ∀ j < m, T i j = ord S i j)
    (h : good m s L T g = true) : Normal m s P S g := by
  simp only [good, Bool.and_eq_true, allB_iff, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h0, h⟩ := h
  have hg : ∀ i < m, g i < m := fun i hi ↦ (h i hi).1
  refine ⟨h0, hg, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_,
    fun i hi j hj ↦ ((h i hi).2 j hj).1⟩
  · have := (((h i hi).2 j hj).2.resolve_left (fun q ↦ q hij)).1
    rw [hL _ (hg i hi) _ (hg j hj)] at this
    exact of_decide_eq_true this
  · have := (((h i hi).2 j hj).2.resolve_left (fun q ↦ q hij)).2
    rw [hT _ (hg _ (Nat.mod_lt _ hm)) _ (hg _ (Nat.mod_lt _ hm))] at this
    exact of_decide_eq_true this

/-- The rank of the label `i`. -/
def rank (m : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ := ((Finset.range m).filter fun j ↦ p j < p i).card

theorem rank_lt {m : ℕ} (p : ℕ → ℕ) {i : ℕ} (hi : i < m) : rank m p i < m := by
  have : rank m p i < (Finset.range m).card := by
    refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩)
    exact lt_irrefl _
  rwa [Finset.card_range] at this

theorem rank_mono {m : ℕ} (p : ℕ → ℕ) {i j : ℕ} (hi : i < m) (h : p i < p j) :
    rank m p i < rank m p j := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hs ↦ ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · have := hs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2

theorem rank_lt_iff {m : ℕ} (p : ℕ → ℕ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    rank m p i < rank m p j ↔ p i < p j := by
  refine ⟨fun h ↦ ?_, rank_mono p hi⟩
  by_contra h'
  rcases Nat.lt_or_ge (p j) (p i) with h1 | h1
  · have := rank_mono p hj h1
    omega
  · have e : p i = p j := by omega
    simp only [rank, e] at h
    exact lt_irrefl _ h

/-- The enumeration applied to positions `p`, `s` of the labels on the two rows. -/
theorem core {m st : ℕ} (hm : 0 < m) (hs : search m (test m st) (m - 1) [0] = true)
    {p s : ℕ → ℕ} (p0 : p 0 = 0) (s0 : s 0 = 0)
    (hp : ∀ i < m, ∀ j < m, p i = p j → i = j) (hq : ∀ i < m, ∀ j < m, s i = s j → i = j)
    (tri : ∀ i < m, ∀ j < m, ∀ k < m, i ≠ j → j ≠ k → i ≠ k →
      (cyc (ord p) i j k == cyc (ord s) i j k) = odd3 m i j k) :
    ∃ g : ℕ → ℕ, Normal m st p s g ∨ Normal m st s p g := by
  have r0 : rank m p 0 = 0 := by simp [rank, p0]
  have ht := search_sound (c := rank m p) (fun i hi ↦ rank_lt p hi) (fun i hi j hj e ↦ by
    refine hp i hi j hj ?_
    have h1 := rank_lt_iff p hi hj
    have h2 := rank_lt_iff p hj hi
    omega) (m - 1) 1 (by omega) (by simpa [r0] using hs)
  generalize hl : (List.range m).map (rank m p) = l at ht
  have hA : ∀ i < m, ∀ j < m, orderA l i j = ord p i j := by
    intro i hi j hj
    simp only [orderA, ord, ← hl, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some,
      rank_lt_iff p hi hj]
  have hB : ∀ i < m, ∀ j < m, orderB m (orderA l) i j = ord s i j := by
    intro i hi j hj
    unfold orderB
    split_ifs with h1 h2 h3
    · simp [ord, h1]
    · have := hq i hi j hj
      simp only [ord, h2, s0] at this ⊢
      exact (decide_eq_true (by omega)).symm
    · simp [ord, h3, s0]
    · rw [hA i hi j hj, ← tri 0 hm i hi j hj (Ne.symm h2) h1 (Ne.symm h3)]
      have a1 : 0 < p i := Nat.pos_of_ne_zero fun e ↦ h2 (hp i hi 0 hm (by omega))
      have a3 : 0 < s i := Nat.pos_of_ne_zero fun e ↦ h2 (hq i hi 0 hm (by omega))
      by_cases b1 : p i < p j <;> by_cases b2 : s i < s j <;>
        simp [cyc, ord, p0, s0, a1, a3, b1, b2]
  have hv : valid m (orderA l) (orderB m (orderA l)) = true := by
    simp only [valid, allB_iff]
    intro i hi j hj k hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rw [hB i hi j hj, hB j hj k hk, hB i hi k hk]
      by_cases b1 : s i < s j <;> by_cases b2 : s j < s k <;> simp [ord, b1, b2]
      omega
    · by_cases e1 : i = j
      · exact .inl (.inl (.inl e1))
      by_cases e2 : j = k
      · exact .inl (.inl (.inr e2))
      by_cases e3 : i = k
      · exact .inl (.inr e3)
      right
      rw [← tri i hi j hj k hk e1 e2 e3]
      simp only [cyc, hA i hi j hj, hA j hj k hk, hA k hk i hi, hB i hi j hj, hB j hj k hk,
        hB k hk i hi]
  simp only [test, hv, Bool.not_true, Bool.false_or, Bool.or_eq_true] at ht
  rcases ht with h | h
  · exact ⟨_, .inl (normal_of_good hm hA hB h)⟩
  · exact ⟨_, .inr (normal_of_good hm hB hA h)⟩

/-! ### Positions of labels -/

variable {n : ℕ}

theorem off_self (x : Fin n) : off x x = 0 := by simp [Basic.off_eq]

theorem off_inj {w x y : Fin n} (h : off w x = off w y) : x = y := by
  have := w.isLt
  have := x.isLt
  have := y.isLt
  apply Fin.ext
  simp only [Basic.off_eq] at h
  split_ifs at h <;> omega

/-- The cyclic order of three labels, read from the label `w`. -/
theorem cyc_off (w x y z : Fin n) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    off x y < off x z ↔ (off w x < off w y ∧ off w y < off w z) ∨
      (off w y < off w z ∧ off w z < off w x) ∨ (off w z < off w x ∧ off w x < off w y) := by
  have := Basic.val_ne hxy
  have := Basic.val_ne hyz
  have := Basic.val_ne hxz
  have := w.isLt
  have := x.isLt
  have := y.isLt
  have := z.isLt
  simp only [Basic.off_eq]
  split_ifs <;> omega

/-- `Agree` after an exchange of the rows. -/
theorem agree_inv (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    Agree π⁻¹ (π x) (π y) ↔ Agree π x y := by
  have e : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  simp only [Agree, e, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right fun _ ↦ eq_comm

theorem bool_rule {a b c : Prop} [Decidable a] [Decidable b] {A B C : Bool}
    (ha : a ↔ A = true) (hb : b ↔ B = true) (hc : c ↔ C = true) (h : (a ↔ b) ↔ c) :
    (A == B) = C := by
  rw [ha, hb, hc] at h
  revert h
  cases A <;> cases B <;> cases C <;> simp

theorem positions (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {m st : ℕ} (hm : 0 < m)
    (hs : search m (test m st) (m - 1) [0] = true) {d : ℕ → Fin n}
    (hd : IsInducedAgreeCycle π m d) :
    ∃ g : ℕ → ℕ,
      Normal m st (fun i ↦ off (d 0) (d i)) (fun i ↦ off (π (d 0)) (π (d i))) g ∨
      Normal m st (fun i ↦ off (π (d 0)) (π (d i))) (fun i ↦ off (d 0) (d i)) g := by
  obtain ⟨inj, ha⟩ := hd
  have ha' : ∀ i < m, ∀ j < m, (Agree π (d i) (d j) ↔ adj m 1 i j = true) := by
    intro i hi j hj
    rw [ha i hi j hj]
    simp [adj]
  refine core hm hs (off_self _) (off_self _) (fun i hi j hj e ↦ inj i hi j hj (off_inj e))
    (fun i hi j hj e ↦ inj i hi j hj (π.injective (off_inj e))) ?_
  intro i hi j hj k hk h1 h2 h3
  have n1 : d i ≠ d j := fun e ↦ h1 (inj i hi j hj e)
  have n2 : d j ≠ d k := fun e ↦ h2 (inj j hj k hk e)
  have n3 : d i ≠ d k := fun e ↦ h3 (inj i hi k hk e)
  have t := Basic.tripleStatement n π hn (d i) (d j) (d k) n1 n2 n3
  refine bool_rule ?_ ?_ ?_ t
  · rw [cyc_off (d 0) _ _ _ n1 n2 n3]
    simp [cyc, ord, or_assoc]
  · rw [cyc_off (π (d 0)) _ _ _ (π.injective.ne n1) (π.injective.ne n2) (π.injective.ne n3)]
    simp [cyc, ord, or_assoc]
  · rw [Basic.count_triple π hn n1 n2 n3]
    simp only [Basic.agree_symm π hn (d k) (d i), ha' i hi j hj, ha' j hj k hk, ha' i hi k hk, odd3]
    cases adj m 1 i j <;> cases adj m 1 j k <;> cases adj m 1 i k <;> simp

/-- The normal form as a reading of the arrangement, before or after an exchange of the rows. -/
theorem reading (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {m st : ℕ}
    (hs : search (m + 1) (test (m + 1) st) m [0] = true) {d : ℕ → Fin n}
    (hd : IsInducedAgreeCycle π (m + 1) d) (q : Fin (m + 1) → Fin (m + 1))
    (hq : ∀ i, (q i).val = 2 * i.val % (m + 1)) :
    ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧ ∃ f : Fin (m + 1) → Fin n, Reads π' f q ∧
      ∀ i j : Fin (m + 1), Agree π' (f i) (f j) ↔ adj (m + 1) st i j = true := by
  have ha : ∀ i < m + 1, ∀ j < m + 1, (Agree π (d i) (d j) ↔ adj (m + 1) 1 i j = true) := by
    intro i hi j hj
    rw [hd.2 i hi j hj]
    simp [adj]
  have q0 : (q 0).val = 0 := by simp [hq]
  obtain ⟨g, ⟨g0, gm, h1, h2, h3⟩ | ⟨g0, gm, h1, h2, h3⟩⟩ := positions π hn (by omega) hs hd
  · refine ⟨π, 1, .inl ⟨rfl, rfl⟩, fun i ↦ d (g i.val), ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩,
      fun i j ↦ ?_⟩
    · simpa [g0] using h1 i i.isLt j j.isLt hij
    · simpa [q0, g0, hq] using h2 i i.isLt j j.isLt hij
    · rw [ha _ (gm i i.isLt) _ (gm j j.isLt), h3 i i.isLt j j.isLt]
  · refine ⟨π⁻¹, π, .inr (.inr (.inl ⟨rfl, rfl⟩)), fun i ↦ π (d (g i.val)),
      ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun i j ↦ ?_⟩
    · simpa [g0] using h1 i i.isLt j j.isLt hij
    · simpa [q0, g0, hq] using h2 i i.isLt j j.isLt hij
    · rw [agree_inv, ha _ (gm i i.isLt) _ (gm j j.isLt), h3 i i.isLt j j.isLt]

/-- **Section 3, "The two orders on `C`"**, first enumeration. -/
theorem cycleOrdersStatement : CycleOrdersStatement := by
  intro n π hn d
  constructor
  · intro hd
    obtain ⟨π', σ, hv, f, hf, h⟩ := reading π hn search_five hd rowB5 (by decide)
    refine ⟨π', σ, hv, f, hf, fun i j ↦ (h i j).trans ?_⟩
    revert i j
    decide
  · intro hd
    obtain ⟨π', σ, hv, f, hf, h⟩ := reading π hn search_seven hd rowB7 (by decide)
    refine ⟨π', σ, hv, f, hf, fun i j ↦ (h i j).trans ?_⟩
    revert i j
    decide

end TriOrders
end PfaffianPermutation
end GraphPuzzles
