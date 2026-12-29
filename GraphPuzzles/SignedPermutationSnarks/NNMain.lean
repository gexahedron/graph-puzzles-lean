module

public import GraphPuzzles.SignedPermutationSnarks.NNFlow
public import GraphPuzzles.SignedPermutationSnarks.NNGraph

@[expose] public section

/-!
# Proposition 2.4: both rims negative

A perfect matching of the subdivided graph `H`, given by `WeightedStatement`, yields the matched
rim edges and the flow of `hasIntFlow_of_data`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace NN

open LoopMultigraph SignedFlowSix RemovableCircuits

variable {n : ℕ}

/-- The successor on the rim. -/
def nxt (v : Bool × Fin n) : Bool × Fin n := (v.1, finRotate n v.2)

theorem nxt_prv (v : Bool × Fin n) : nxt (prv v) = v := by
  simp [nxt, prv, -finRotate_apply, -finRotate_symm_apply]

theorem prv_nxt (v : Bool × Fin n) : prv (nxt v) = v := by
  simp [nxt, prv, -finRotate_apply, -finRotate_symm_apply]

theorem finRotate_val {m : ℕ} (j : Fin (m + 1)) :
    (finRotate (m + 1) j).val = if j.val = m then 0 else j.val + 1 := by
  refine (coe_finRotate j).trans ?_
  have h : j = Fin.last m ↔ j.val = m := by rw [Fin.ext_iff, Fin.val_last]
  by_cases h1 : j.val = m
  · simp only [h.2 h1, Fin.val_last, ↓reduceIte]
  · simp only [mt h.1 h1, h1, ↓reduceIte]

theorem finRotate_ne (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := congrArg Fin.val h
  rw [finRotate_val] at h1
  split_ifs at h1 <;> omega

theorem finRotate_finRotate_ne (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := congrArg Fin.val h
  rw [finRotate_val, finRotate_val] at h1
  split_ifs at h1 <;> omega

theorem nxt_ne_prv (hn : 3 ≤ n) (v : Bool × Fin n) : nxt v ≠ prv v := by
  intro h
  have h1 := congrArg nxt h
  rw [nxt_prv] at h1
  exact finRotate_finRotate_ne hn v.2 (congrArg Prod.snd h1)

/-- The neighbours of a vertex of the rim `false`. -/
theorem nbr_false (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (i : Fin n) (y : HV p)
    (h : 0 < hw π p (.inl (false, i)) y) :
    y = .inl (nxt (false, i)) ∨ y = .inl (prv (false, i)) ∨ y = mid π p i := by
  obtain ⟨v | j | j, h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (gw_pos _ _ _).1 h
  · left
    rw [← h2, ← Sum.inl.inj h1]
    rfl
  · right; left
    rw [← h1, ← Sum.inl.inj h2]
    exact congrArg Sum.inl (prv_nxt v).symm
  · right; right
    rw [← h2]
    simp only [hs, Sum.inl.injEq, Prod.mk.injEq, true_and] at h1
    rw [h1]
    rfl
  · cases hp : p j <;> simp [ht, mid, hp] at h2
  · cases hp : p j <;> simp [hs, mid, hp] at h1
  · simp [ht] at h2

/-- The neighbours of a vertex of the rim `true`. -/
theorem nbr_true (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (i : Fin n) (y : HV p)
    (h : 0 < hw π p (.inl (true, π i)) y) :
    y = .inl (nxt (true, π i)) ∨ y = .inl (prv (true, π i)) ∨
      (p i = false ∧ y = .inl (false, i)) ∨ (p i = true ∧ y = mid π p i) := by
  obtain ⟨v | j | j, h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (gw_pos _ _ _).1 h
  · left
    rw [← h2, ← Sum.inl.inj h1]
    rfl
  · right; left
    rw [← h1, ← Sum.inl.inj h2]
    exact congrArg Sum.inl (prv_nxt v).symm
  · simp [hs] at h1
  · right; right; left
    cases hp : p j
    · simp only [ht, mid, hp, Bool.false_eq_true, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq,
        true_and] at h2
      rw [← π.injective h2]
      exact ⟨hp, h1.symm⟩
    · simp [ht, mid, hp] at h2
  · exfalso
    cases hp : p j
    · simp [hwt, hp] at h0
    · simp [hs, mid, hp] at h1
  · right; right; right
    simp only [ht, Sum.inl.injEq, Prod.mk.injEq, true_and] at h2
    rw [← π.injective h2]
    cases hp : p j
    · simp [hwt, hp] at h0
    · exact ⟨rfl, h1.symm⟩

/-- The neighbours of a subdivision vertex. -/
theorem nbr_mid (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (i : Fin n) (hi : p i = true)
    (y : HV p) (h : 0 < hw π p (.inr ⟨i, hi⟩) y) :
    y = .inl (false, i) ∨ y = .inl (true, π i) := by
  obtain ⟨v | j | j, h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (gw_pos _ _ _).1 h
  · simp [hs] at h1
  · simp [ht] at h2
  · simp [hs] at h1
  · left
    cases hp : p j
    · simp [ht, mid, hp] at h2
    · simp only [ht, mid, hp, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h2
      rw [← h1, ← h2]
      rfl
  · right
    cases hp : p j
    · simp [hs, mid, hp] at h1
    · simp only [hs, mid, hp, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h1
      rw [← h2, ← h1]
      rfl
  · simp [ht] at h2

/-- `H` has no loops. -/
theorem hw_irrefl (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (a : HV p) :
    ¬ 0 < hw π p a a := by
  intro h
  obtain ⟨b, i⟩ | ⟨i, hi⟩ := a
  · have hne : ∀ v : Bool × Fin n, v ≠ nxt v := fun v h ↦
      finRotate_ne hn v.2 (congrArg Prod.snd h).symm
    have hne' : ∀ v : Bool × Fin n, v ≠ prv v := fun v h ↦ hne (prv v) (by rw [nxt_prv]; exact h.symm)
    cases b
    · obtain h | h | h := nbr_false π p i _ h
      · exact hne _ (Sum.inl.inj h)
      · exact hne' _ (Sum.inl.inj h)
      · cases hp : p i <;> simp [mid, hp] at h
    · obtain ⟨j, rfl⟩ := π.surjective i
      obtain h | h | ⟨-, h⟩ | ⟨hp, h⟩ := nbr_true π p j _ h
      · exact hne _ (Sum.inl.inj h)
      · exact hne' _ (Sum.inl.inj h)
      · simp at h
      · simp [mid, hp] at h
  · obtain h | h := nbr_mid π p i hi _ h <;> simp at h

/-- The matched rim edges of a perfect matching of `H`. -/
theorem exists_data (hW : WeightedStatement) (hC : ModelCutStatement) (hn : 3 ≤ n)
    (π : Equiv.Perm (Fin n)) (p : Fin n → Bool)
    (hq : Even ((Finset.univ : Finset (Fin n)).filter fun i ↦ p i = true).card) :
    ∃ r : Bool × Fin n → Bool, (∀ v, (r v && r (prv v)) = false) ∧
      ∀ i, xor (r (false, i) || r (prv (false, i))) (r (true, π i) || r (prv (true, π i))) =
        p i := by
  classical
  let H : SimpleGraph (HV p) :=
    { Adj := fun a b ↦ 0 < hw π p a b
      symm := ⟨fun a b h ↦ lt_of_lt_of_eq h (gw_symm (hs π p) (ht π p) (hwt p) a b)⟩
      loopless := ⟨hw_irrefl hn π p⟩ }
  have hcard : Even (Fintype.card (HV p)) := by
    rw [card_HV]
    exact (even_two_mul n).add hq
  obtain ⟨M, hM⟩ := hW (HV p) H (hw π p) 4 hcard (by decide) (gw_symm _ _ _) (fun _ _ ↦ Iff.rfl)
    (hw_deg π p) (hw_boundary hC hn π p hq)
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  have hex : ∀ v, ∃ w, M.Adj v w := fun v ↦ (hM v).exists
  have huni : ∀ {v w w'}, M.Adj v w → M.Adj v w' → w = w' := fun {v _ _} h h' ↦
    (hM v).unique h h'
  have hpos : ∀ {v w}, M.Adj v w → 0 < hw π p v w := fun h ↦ M.adj_sub h
  let r : Bool × Fin n → Bool := fun v ↦ decide (M.Adj (.inl v) (.inl (nxt v)))
  -- the end `v` is matched along a rim edge
  have hrim : ∀ v, (r v || r (prv v)) = true ↔
      M.Adj (.inl v) (.inl (nxt v)) ∨ M.Adj (.inl v) (.inl (prv v)) := by
    intro v
    simp only [r, Bool.or_eq_true, decide_eq_true_eq, nxt_prv]
    rw [M.adj_comm (.inl (prv v))]
  -- a vertex matched to `y`, where `y` is not on its rim, is not matched along a rim edge
  have hoff : ∀ v y, M.Adj (.inl v) y → (∀ j, y ≠ .inl (v.1, j)) →
      (r v || r (prv v)) = false := by
    intro v y h hy
    rw [← Bool.not_eq_true, hrim]
    rintro (h' | h')
    · exact hy _ (huni h h')
    · exact hy _ (huni h h')
  refine ⟨r, fun v ↦ ?_, fun i ↦ ?_⟩
  · rw [← Bool.not_eq_true, Bool.and_eq_true]
    rintro ⟨h1, h2⟩
    simp only [r, decide_eq_true_eq, nxt_prv] at h1 h2
    exact nxt_ne_prv hn v (Sum.inl.inj (huni h1 h2.symm))
  · obtain ⟨y, hy⟩ := hex (.inl (false, i))
    obtain ⟨z, hz⟩ := hex (.inl (true, π i))
    cases hp : p i
    · have hm : mid π p i = .inl (true, π i) := by simp [mid, hp]
      by_cases hs : M.Adj (.inl (false, i)) (.inl (true, π i))
      · rw [hoff _ _ hs (by simp), hoff _ _ hs.symm (by simp)]
        rfl
      · have h1 : (r (false, i) || r (prv (false, i))) = true := by
          rw [hrim]
          obtain h | h | h := nbr_false π p i y (hpos hy)
          · exact .inl (h ▸ hy)
          · exact .inr (h ▸ hy)
          · exact absurd (hm ▸ h ▸ hy) hs
        have h2 : (r (true, π i) || r (prv (true, π i))) = true := by
          rw [hrim]
          obtain h | h | ⟨-, h⟩ | ⟨h, -⟩ := nbr_true π p i z (hpos hz)
          · exact .inl (h ▸ hz)
          · exact .inr (h ▸ hz)
          · exact absurd (h ▸ hz).symm hs
          · rw [hp] at h
            exact absurd h (by decide)
        rw [h1, h2]
        rfl
    · have hm : mid π p i = .inr ⟨i, hp⟩ := by simp [mid, hp]
      obtain ⟨t, ht⟩ := hex (.inr ⟨i, hp⟩)
      obtain h | h := nbr_mid π p i hp t (hpos ht)
      · rw [h] at ht
        have h2 : (r (true, π i) || r (prv (true, π i))) = true := by
          rw [hrim]
          obtain h | h | ⟨h, -⟩ | ⟨-, h⟩ := nbr_true π p i z (hpos hz)
          · exact .inl (h ▸ hz)
          · exact .inr (h ▸ hz)
          · rw [hp] at h
            exact absurd h (by decide)
          · rw [h, hm] at hz
            have := huni ht hz.symm
            simp at this
        rw [hoff _ _ ht.symm (by simp), h2]
        rfl
      · rw [h] at ht
        have h1 : (r (false, i) || r (prv (false, i))) = true := by
          rw [hrim]
          obtain h | h | h := nbr_false π p i y (hpos hy)
          · exact .inl (h ▸ hy)
          · exact .inr (h ▸ hy)
          · rw [h, hm] at hy
            have := huni ht hy.symm
            simp at this
        rw [hoff _ _ ht.symm (by simp), h1]
        rfl

/-- **Proposition 2.4** (both rims negative), for the model display. -/
theorem nnStatement (hW : WeightedStatement) (hC : ModelCutStatement) : NNStatement := by
  intro n π neg hodd hn hA hB
  obtain ⟨x, hx, hq⟩ := exists_switch π neg hodd hA hB
  obtain ⟨r, hr, hs⟩ := exists_data hW hC hn π
    (fun i ↦ !xor (neg (.inr i)) (xor (x (false, i)) (x (true, π i)))) hq
  exact hasIntFlow_of_data π neg x hx r hr hs

end NN
end SignedPermutationSnarks
end GraphPuzzles
