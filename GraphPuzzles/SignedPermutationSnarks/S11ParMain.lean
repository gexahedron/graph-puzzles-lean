module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: the two parts of a balanced tight set (Lemma 11.5 (b))

Let `X` be a balanced tight set with at least three labels that contains `t ≥ 1` marked edges of a
state. The bits of `X` for the state divide `X` into two parts `L`, `P`, the marked edges inside `X`
are the edges between them, and `|∂L| + |∂P| = 6 + 2t`. Hence `t ≥ 2`, and for `t = 2` one part is
a single label.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Par

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- Bits of `X` for the signature given by `γ`. -/
theorem neg_iff_of_bits {X : Finset ι} {κ : ι → Bool} (hκ : T.S11BitsFor X κ) (γ : ι → Bool)
    {e : Bool × ι} (he : e ∈ T.S11edges) (hX : T.S11In X e) :
    T.S11neg γ e = true ↔ (κ e.2 != γ e.2) ≠ (κ (T.S11nxt e.1 e.2) != γ (T.S11nxt e.1 e.2)) := by
  have h := hκ e he hX
  unfold Strip.S11neg at h ⊢
  beta_reduce at h
  revert h
  generalize (e.1 && (T.bitR e.2 == T.bitR (T.S11nxt e.1 e.2))) = a
  generalize κ e.2 = b
  generalize κ (T.S11nxt e.1 e.2) = c
  generalize γ e.2 = d
  generalize γ (T.S11nxt e.1 e.2) = f
  revert a b c d f
  decide

/-- **(parts)**: the boundaries of the two parts of `X`. -/
theorem card_bd_parts {X : Finset ι} {γ f : ι → Bool}
    (hf : ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ f e.2 ≠ f (T.S11nxt e.1 e.2))) :
    (T.S11bd (X.filter fun i ↦ f i = false)).card + (T.S11bd (X.filter fun i ↦ f i = true)).card
      = (T.S11bd X).card + 2 * T.S11tIn γ X := by
  unfold Strip.S11tIn Strip.S11marks Strip.S11bd
  rw [Finset.filter_filter]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h := hf e he
  unfold Strip.S11In at h ⊢
  simp only [Finset.mem_filter]
  by_cases h1 : e.2 ∈ X <;> by_cases h2 : T.S11nxt e.1 e.2 ∈ X <;>
    cases h3 : f e.2 <;> cases h4 : f (T.S11nxt e.1 e.2) <;> simp_all

/-- The case in which one part is a single label. -/
theorem single_part (hN : S11NeighbourStatement) (hG : T.S11Geo) {X : Finset ι} {γ f : ι → Bool}
    (hX : T.S11Tight X) (h3 : 3 ≤ X.card) (ht : T.S11tIn γ X = 2)
    (hf : ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ f e.2 ≠ f (T.S11nxt e.1 e.2)))
    {b : Bool} (h1 : (X.filter fun i ↦ f i = b).card = 1) :
    ∃ c ∈ X, (T.S11nbrs X c).card = 2 ∧ ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ e.2 = c ∨ T.S11nxt e.1 e.2 = c) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ i ∈ X, (f i = b ↔ i = c) := by
    intro i hi
    have := Finset.ext_iff.1 hc i
    simpa [hi] using this
  have hcX : c ∈ X := (Finset.mem_filter.1 (hc ▸ Finset.mem_singleton_self c)).1
  have hlab : ∀ i ∈ X, i ∈ T.α := fun i hi ↦ T.mem_labels.1 (hX.1 hi)
  have hmark : ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ e.2 = c ∨ T.S11nxt e.1 e.2 = c) := by
    intro e he hin
    rw [hf e he hin, ← hmem _ hin.1, ← hmem _ hin.2]
    have hne := ((hN ι T hG.five hG.simple e.2 (hlab _ hin.1)).1 e.1).2.2.2.2.1
    have hnb : ¬ (f e.2 = b ∧ f (T.S11nxt e.1 e.2) = b) := fun h ↦
      hne (((hmem _ hin.2).1 h.2).trans ((hmem _ hin.1).1 h.1).symm)
    revert hnb
    generalize f e.2 = p
    generalize f (T.S11nxt e.1 e.2) = q
    cases b <;> cases p <;> cases q <;> decide
  refine ⟨c, hcX, le_antisymm ?_ (hG.S2deg X hX h3 c hcX), hmark⟩
  have hsub : T.S11nbrs X c ⊆ ((T.S11marks γ).filter fun e ↦ T.S11In X e).image
      fun e ↦ if e.2 = c then T.S11nxt e.1 e.2 else e.2 := by
    intro j hj
    obtain ⟨hjX, hadj⟩ : j ∈ X ∧ T.S11HAdj c j := by simpa [Strip.S11nbrs] using hj
    have hb : ∃ b, Strip.CycAdj (T.S11row b) c j := hadj.elim (fun h ↦ ⟨false, h⟩)
      fun h ↦ ⟨true, h⟩
    obtain ⟨b', hb'⟩ := hb
    have hNc := (hN ι T hG.five hG.simple c (hlab c hcX)).1 b'
    have mk : ∀ i, i ∈ X → T.S11nxt b' i ∈ X → (i = c ∨ T.S11nxt b' i = c) →
        (b', i) ∈ (T.S11marks γ).filter fun e ↦ T.S11In X e := by
      intro i hi hi' h
      have he : (b', i) ∈ T.S11edges := by simp [Strip.S11edges, hlab i hi]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨he, (hmark _ he ⟨hi, hi'⟩).2 h⟩, hi, hi'⟩
    rw [Finset.mem_image]
    rcases (hNc.2.2.2.2.2.2.2 j).1 hb' with h | h
    · exact ⟨(b', c), mk c hcX (h ▸ hjX) (Or.inl rfl), by simp [h]⟩
    · have hn : T.S11nxt b' j = c := h ▸ hNc.2.2.1
      have hjc : j ≠ c := h ▸ hNc.2.2.2.2.2.1
      exact ⟨(b', j), mk j hjX (hn ▸ hcX) (Or.inr hn), by simp [hjc]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ht.le)

/-- **Lemma 11.5 (b), (parts) and conclusion (1)**. -/
theorem s11PartsStatement (hN : S11NeighbourStatement) : S11PartsStatement := by
  intro ι _ T γ X hG hS hX hB h3 h1
  obtain ⟨κ, hκ⟩ := hB
  obtain ⟨f, hf⟩ : ∃ f : ι → Bool, ∀ e ∈ T.S11edges, T.S11In X e →
      (T.S11neg γ e = true ↔ f e.2 ≠ f (T.S11nxt e.1 e.2)) :=
    ⟨fun i ↦ κ i != γ i, fun e he hin ↦ neg_iff_of_bits hκ γ he hin⟩
  have hsum := card_bd_parts hf
  rw [hX.2.2.2] at hsum
  have hle : T.S11tIn γ X ≤ 3 := (Finset.card_filter_le _ _).trans (le_of_eq hS)
  have hXl := hX.2.2.1
  have hpart : ∀ b, (X.filter fun i ↦ f i = b).Nonempty ∧
      4 ≤ (T.S11bd (X.filter fun i ↦ f i = b)).card ∧
      (2 ≤ (X.filter fun i ↦ f i = b).card →
        6 ≤ (T.S11bd (X.filter fun i ↦ f i = b)).card) := by
    intro b
    have hsub : (X.filter fun i ↦ f i = b) ⊆ T.labels := (Finset.filter_subset _ _).trans hX.1
    have hcard : (X.filter fun i ↦ f i = b).card ≤ X.card := Finset.card_filter_le _ _
    have hne : (X.filter fun i ↦ f i = b).Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.1 h1
      obtain ⟨he, hin⟩ := Finset.mem_filter.1 he
      obtain ⟨he, hm⟩ := Finset.mem_filter.1 he
      have hd := (hf e he hin).1 hm
      by_cases h : f e.2 = b
      · exact ⟨e.2, Finset.mem_filter.2 ⟨hin.1, h⟩⟩
      · refine ⟨T.S11nxt e.1 e.2, Finset.mem_filter.2 ⟨hin.2, ?_⟩⟩
        revert hd h
        generalize f e.2 = p
        generalize f (T.S11nxt e.1 e.2) = q
        cases b <;> cases p <;> cases q <;> decide
    refine ⟨hne, hG.S1a _ hsub hne fun h ↦ ?_, fun h2 ↦ hG.S1b _ hsub h2 (by omega)⟩
    rw [h, Strip.card_labels] at hcard
    omega
  have hcards : (X.filter fun i ↦ f i = false).card + (X.filter fun i ↦ f i = true).card
      = X.card := by
    have := Finset.card_filter_add_card_filter_not (s := X) fun i ↦ f i = false
    simpa using this
  obtain ⟨n0, a0, b0⟩ := hpart false
  obtain ⟨n1, a1, b1⟩ := hpart true
  have p0 := Finset.card_pos.2 n0
  have p1 := Finset.card_pos.2 n1
  refine ⟨by omega, fun ht ↦ ?_⟩
  by_cases h : (X.filter fun i ↦ f i = false).card = 1
  · exact single_part hN hG hX h3 ht hf h
  · exact single_part hN hG hX h3 ht hf (b := true) (by omega)

end S11Par
end SignedPermutationSnarks
end GraphPuzzles
