module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Case 1 of Lemma 11.4

`s11CaseOneStatement`: if two balanced tight sets cover all labels but at most one, a state exists.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11One

section

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- The bits `γ`, changed at the labels of `Y`. -/
def flip (γ : ι → Bool) (Y : Finset ι) : ι → Bool := fun i ↦ γ i != decide (i ∈ Y)

/-- The number of negative edges in `R` after the switching `γ`. -/
def cnt (T : Strip ι) (γ : ι → Bool) (R : Finset (Bool × ι)) : ℕ :=
  (R.filter fun e ↦ T.S11neg γ e = true).card

theorem mem_bd {X : Finset ι} {e : Bool × ι} :
    e ∈ T.S11bd X ↔ e ∈ T.S11edges ∧ ¬ (e.2 ∈ X ↔ T.S11nxt e.1 e.2 ∈ X) := by
  simp [Strip.S11bd]

theorem mem_edges {e : Bool × ι} : e ∈ T.S11edges ↔ e.2 ∈ T.labels := by
  simp [Strip.S11edges]

/-- Switching at `Y` does not change the sign of an edge outside `∂Y`. -/
theorem neg_flip_of_notMem (hSw : S11SwitchStatement) (ho : Odd T.len) (γ : ι → Bool)
    {Y : Finset ι} {e : Bool × ι} (he : e ∈ T.S11edges) (h : e ∉ T.S11bd Y) :
    T.S11neg (flip γ Y) e = T.S11neg γ e := by
  have := (hSw ι T ho).1 γ Y e he
  rw [decide_eq_false h, Bool.bne_false] at this
  exact this

/-- Switching at `Y`, if necessary, makes at most half of the edges of `R ⊆ ∂Y` negative. -/
theorem exists_half (hSw : S11SwitchStatement) (ho : Odd T.len) (γ : ι → Bool)
    {Y : Finset ι} {R : Finset (Bool × ι)} (hR : R ⊆ T.S11bd Y) :
    ∃ γ', (γ' = γ ∨ γ' = flip γ Y) ∧ 2 * cnt T γ' R ≤ R.card := by
  have h1 : cnt T (flip γ Y) R = (R.filter fun e ↦ ¬ T.S11neg γ e = true).card := by
    unfold cnt
    congr 1
    refine Finset.filter_congr fun e he ↦ ?_
    have := (hSw ι T ho).1 γ Y e (mem_bd.1 (hR he)).1
    have h2 : T.S11neg (flip γ Y) e = !T.S11neg γ e := by
      rw [decide_eq_true (hR he), Bool.bne_true] at this
      exact this
    simp [h2]
  have h2 : cnt T γ R + cnt T (flip γ Y) R = R.card := by
    rw [h1]
    exact Finset.card_filter_add_card_filter_not _
  rcases le_total (cnt T γ R) (cnt T (flip γ Y) R) with h | h
  · exact ⟨γ, .inl rfl, by omega⟩
  · exact ⟨_, .inr rfl, by omega⟩

/-- The bits of a balanced set make the edges inside it positive. -/
theorem neg_of_bits {X : Finset ι} {κ γ : ι → Bool} (hκ : T.S11BitsFor X κ)
    (h : ∀ i ∈ X, γ i = κ i) {e : Bool × ι} (he : e ∈ T.S11edges) (hi : T.S11In X e) :
    T.S11neg γ e = false := by
  have h1 := hκ e he hi
  have h2 := h _ hi.1
  have h3 := h _ hi.2
  unfold Strip.S11neg at h1 ⊢
  beta_reduce at h1
  rw [h2, h3]
  revert h1
  generalize (e.1 && _) = x
  generalize κ e.2 = y
  generalize κ _ = z
  revert x y z
  decide

/-- There is a switching for which all edges inside `M` and inside `P` are positive. -/
theorem exists_start {M N P : Finset ι} (hM : T.S11Balanced M) (hN : T.S11Balanced N)
    (hP : P ⊆ N) (hd : ∀ i ∈ P, i ∉ M) :
    ∃ γ, ∀ e ∈ T.S11edges, T.S11In M e ∨ T.S11In P e → T.S11neg γ e = false := by
  obtain ⟨κ, hκ⟩ := hM
  obtain ⟨κ', hκ'⟩ := hN
  refine ⟨fun i ↦ if i ∈ M then κ i else κ' i, fun e he h ↦ ?_⟩
  rcases h with h | h
  · exact neg_of_bits hκ (fun i hi ↦ by simp [hi]) he h
  · exact neg_of_bits (X := P) (κ := κ') (fun e he h ↦ hκ' e he ⟨hP h.1, hP h.2⟩)
      (fun i hi ↦ by simp [hd i hi]) he h

/-- No label lies outside `M ∪ N`. -/
theorem few_of_cover (hSw : S11SwitchStatement) (ho : Odd T.len)
    (hn : ∀ i ∈ T.labels, ∀ b, T.S11nxt b i ∈ T.labels) {M N : Finset ι}
    (hM : T.S11Tight M) (hMb : T.S11Balanced M) (hNb : T.S11Balanced N)
    (hc : T.labels \ (M ∪ N) = ∅) : ∃ γ, (T.S11marks γ).card < 5 := by
  have hP : T.labels \ M ⊆ N := fun i hi ↦ by
    by_contra h
    have : i ∈ T.labels \ (M ∪ N) := by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hi ⊢
      tauto
    simp [hc] at this
  obtain ⟨γ₀, h₀⟩ := exists_start hMb hNb hP (by simp)
  have hb : T.S11bd M ⊆ T.S11bd (T.labels \ M) := fun e he ↦ by
    have h1 := mem_bd.1 he
    have h2 := mem_edges.1 h1.1
    have h3 := hn _ h2 e.1
    refine mem_bd.2 ⟨h1.1, ?_⟩
    simp only [Finset.mem_sdiff, h2, h3, true_and]
    tauto
  obtain ⟨γ, hγ, hhalf⟩ := exists_half hSw ho γ₀ hb
  have h6 := hM.2.2.2
  refine ⟨γ, lt_of_le_of_lt (Finset.card_le_card (t := (T.S11bd M).filter
    fun e ↦ T.S11neg γ e = true) fun e he ↦ ?_) (show cnt T γ (T.S11bd M) < 5 by omega)⟩
  obtain ⟨hE, hneg⟩ := Finset.mem_filter.1 he
  refine Finset.mem_filter.2 ⟨?_, hneg⟩
  by_contra hnot
  have h2 := mem_edges.1 hE
  have h3 := hn _ h2 e.1
  have hiff : e.2 ∈ M ↔ T.S11nxt e.1 e.2 ∈ M := by
    by_contra h; exact hnot (mem_bd.2 ⟨hE, h⟩)
  have hin : T.S11In M e ∨ T.S11In (T.labels \ M) e := by
    unfold Strip.S11In
    simp only [Finset.mem_sdiff, h2, h3, true_and]
    tauto
  have hnb : e ∉ T.S11bd (T.labels \ M) := fun h ↦ (mem_bd.1 h).2 (by
    simp only [Finset.mem_sdiff, h2, h3, true_and, hiff])
  have : T.S11neg γ e = false := by
    rcases hγ with rfl | rfl
    · exact h₀ e hE hin
    · rw [neg_flip_of_notMem hSw ho _ hE hnb, h₀ e hE hin]
  simp [this] at hneg

/-- One label `h` lies outside `M ∪ N`, and at least two of the edges at `h` end in `M`. -/
theorem few_of_two (hSw : S11SwitchStatement) (ho : Odd T.len)
    (hn : ∀ i ∈ T.labels, ∀ b, T.S11nxt b i ∈ T.labels ∧ T.S11nxt b i ≠ i) {M N : Finset ι} {h : ι}
    (hM : T.S11Tight M) (hMb : T.S11Balanced M) (hNb : T.S11Balanced N)
    (hc : T.labels \ (M ∪ N) = {h}) (h4 : (T.S11bd {h}).card = 4)
    (h2 : 2 ≤ (T.S11bd {h} ∩ T.S11bd M).card) : ∃ γ, (T.S11marks γ).card < 5 := by
  have hh : h ∈ T.labels \ (M ∪ N) := by simp [hc]
  have hhM : h ∉ M := fun h' ↦ (Finset.mem_sdiff.1 hh).2 (Finset.mem_union_left _ h')
  obtain ⟨P, hPdef⟩ : ∃ P, P = (T.labels \ M).erase h := ⟨_, rfl⟩
  have memP : ∀ i, i ∈ P ↔ i ≠ h ∧ i ∈ T.labels ∧ i ∉ M := by simp [hPdef]
  have hP : P ⊆ N := fun i hi ↦ by
    have hi := (memP i).1 hi
    by_contra hN
    have : i ∈ T.labels \ (M ∪ N) := by
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hc] at this
    exact hi.1 (by simpa using this)
  obtain ⟨γ₀, h₀⟩ := exists_start hMb hNb hP (fun i hi ↦ ((memP i).1 hi).2.2)
  -- the edges between `M` and `P`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.S11bd M \ T.S11bd {h} := ⟨_, rfl⟩
  have hQc : Q.card ≤ 4 := by
    have h6 := hM.2.2.2
    have := Finset.card_sdiff_add_card_inter (T.S11bd M) (T.S11bd {h})
    rw [Finset.inter_comm, ← hQ] at this
    omega
  have key : ∀ e ∈ T.S11edges, T.S11In M e ∨ T.S11In P e ∨ e ∈ Q ∨ e ∈ T.S11bd {h} := by
    intro e he
    have a := mem_edges.1 he
    have b := hn _ a e.1
    simp only [hQ, Finset.mem_sdiff, mem_bd, he, true_and, Strip.S11In, memP, a, b.1,
      Finset.mem_singleton]
    by_cases c1 : e.2 = h
    · have : T.S11nxt e.1 e.2 ≠ h := fun h' ↦ b.2 (h'.trans c1.symm)
      simp [c1] at this ⊢
      tauto
    · tauto
  have hQP : Q ⊆ T.S11bd P := fun e he ↦ by
    rw [hQ, Finset.mem_sdiff] at he
    have a := (mem_bd.1 he.1).1
    have b := mem_edges.1 a
    have c := hn _ b e.1
    have d := (mem_bd.1 he.1).2
    have f : e.2 = h ↔ T.S11nxt e.1 e.2 = h := by
      by_contra h'; exact he.2 (mem_bd.2 ⟨a, by simpa using h'⟩)
    have g : e.2 ≠ h := fun h' ↦ c.2 ((f.1 h').trans h'.symm)
    have g' : T.S11nxt e.1 e.2 ≠ h := fun h' ↦ g (f.2 h')
    refine mem_bd.2 ⟨a, ?_⟩
    simp only [memP, b, c.1, g, g', ne_eq, not_false_eq_true, true_and]
    tauto
  obtain ⟨γ₁, hγ₁, half₁⟩ := exists_half hSw ho γ₀ hQP
  obtain ⟨γ₂, hγ₂, half₂⟩ := exists_half hSw ho γ₁ (Finset.Subset.refl (T.S11bd {h}))
  have h₁ : ∀ e ∈ T.S11edges, T.S11In M e ∨ T.S11In P e → T.S11neg γ₁ e = false := by
    intro e he hi
    rcases hγ₁ with rfl | rfl
    · exact h₀ e he hi
    · rw [neg_flip_of_notMem hSw ho _ he, h₀ e he hi]
      intro hb
      have hb := (mem_bd.1 hb).2
      simp only [memP] at hb
      unfold Strip.S11In at hi
      simp only [memP] at hi
      tauto
  have h₂ : ∀ e ∈ T.S11edges, e ∉ T.S11bd {h} → T.S11neg γ₂ e = T.S11neg γ₁ e := by
    intro e he hi
    rcases hγ₂ with rfl | rfl
    · rfl
    · exact neg_flip_of_notMem hSw ho _ he hi
  refine ⟨γ₂, ?_⟩
  have hsub : T.S11marks γ₂ ⊆ (Q.filter fun e ↦ T.S11neg γ₁ e = true) ∪
      (T.S11bd {h}).filter fun e ↦ T.S11neg γ₂ e = true := by
    intro e he
    obtain ⟨he, hneg⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : e ∈ T.S11bd {h}
    · exact .inr ⟨hb, hneg⟩
    · have h3 := h₂ e he hb
      rw [hneg] at h3
      rcases key e he with k | k | k | k
      · simp [h₁ e he (.inl k)] at h3
      · simp [h₁ e he (.inr k)] at h3
      · exact .inl ⟨k, h3.symm⟩
      · exact absurd k hb
  have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change _ ≤ cnt T γ₁ Q + cnt T γ₂ (T.S11bd {h}) at h5
  omega

end

/-- **Lemma 11.4, Case 1.** -/
theorem s11CaseOneStatement (hFew : S11FewStatement) (hSw : S11SwitchStatement)
    (hNb : S11NeighbourStatement) : S11CaseOneStatement := by
  intro ι _ T M N hG hM hMb hN hNb' hc
  have ho := hG.odd
  have h5 := hG.five
  have hn : ∀ i ∈ T.labels, ∀ b, T.S11nxt b i ∈ T.labels ∧ T.S11nxt b i ≠ i := by
    intro i hi b
    have := (hNb ι T h5 hG.simple i (List.mem_toFinset.1 hi)).1 b
    exact ⟨List.mem_toFinset.2 this.1, this.2.2.2.2.1⟩
  suffices h : ∃ γ, (T.S11marks γ).card < 5 by
    obtain ⟨γ, hγ⟩ := h
    exact ⟨γ, ((hFew ι T ho (by omega) γ).2.2.2 hG.breaks hγ).2.2⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · exact few_of_cover hSw ho (fun i hi b ↦ (hn i hi b).1) hM hMb hNb' (Finset.card_eq_zero.1 h0)
  · obtain ⟨h, hh⟩ := Finset.card_eq_one.1 h1
    have hmem : h ∈ T.labels \ (M ∪ N) := by simp [hh]
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hmem
    have h4 := (hNb ι T h5 hG.simple h (List.mem_toFinset.1 hmem.1)).2.2.2
    have hcov : ∀ i ∈ T.labels, i ≠ h → i ∈ M ∨ i ∈ N := by
      intro i hi hne
      by_contra hno
      have : i ∈ T.labels \ (M ∪ N) := by
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [hh] at this
      exact hne (by simpa using this)
    have hsub : T.S11bd {h} ⊆ (T.S11bd {h} ∩ T.S11bd M) ∪ (T.S11bd {h} ∩ T.S11bd N) := by
      intro e he
      obtain ⟨a, b⟩ := mem_bd.1 he
      have c := mem_edges.1 a
      have d := (hn _ c e.1).1
      simp only [Finset.mem_union, Finset.mem_inter, he, true_and, mem_bd, a]
      simp only [Finset.mem_singleton] at b
      by_cases g : e.2 = h
      · have g' : T.S11nxt e.1 e.2 ≠ h := by tauto
        have := hcov _ d g'
        have m1 : e.2 ∉ M := g ▸ hmem.2.1
        have m2 : e.2 ∉ N := g ▸ hmem.2.2
        tauto
      · have g' : T.S11nxt e.1 e.2 = h := by tauto
        have := hcov _ c g
        have m1 : T.S11nxt e.1 e.2 ∉ M := g' ▸ hmem.2.1
        have m2 : T.S11nxt e.1 e.2 ∉ N := g' ▸ hmem.2.2
        tauto
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rcases Nat.lt_or_ge (T.S11bd {h} ∩ T.S11bd M).card 2 with hlt | hge
    · exact few_of_two hSw ho hn hN hNb' hMb (by rw [Finset.union_comm]; exact hh) h4 (by omega)
    · exact few_of_two hSw ho hn hM hMb hNb' hh h4 hge

end S11One
end SignedPermutationSnarks
end GraphPuzzles
