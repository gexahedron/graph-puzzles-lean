module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: Lemma 11.2 and conclusion (2) in the proof of Lemma 11.5

* `s11TwiceStatement`: the shores of the two tests at `r` do not both have the neighbours `p`, `r`
  at a label `v` with `R_v = 0` that is `B`-adjacent to `r`.
* `s11PartsThreeStatement`: a shore with three marked edges inside is a shore of a test at an edge
  of `C_A`, and this edge is one of its two `A`-runs.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Twi

variable {ι : Type} [DecidableEq ι]

theorem cycAdj_symm {l : List ι} {i j : ι} (h : Strip.CycAdj l i j) : Strip.CycAdj l j i :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- The next label in the reversed row is the previous label. -/
theorem cycNext_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l.reverse i = cycPrev l i := by
  have hlt : l.idxOf i < l.length := List.idxOf_lt_length_iff.2 hi
  unfold cycNext cycPrev
  rw [idxOf_reverse hl hi, List.length_reverse, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_reverse (Nat.mod_lt _ (by omega))]
  congr 2
  rcases Nat.eq_zero_or_pos (l.idxOf i) with h0 | h0
  · rw [h0, show l.length - 1 - 0 + 1 = l.length by omega, Nat.mod_self,
      show 0 + l.length - 1 = l.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show l.length - 1 - l.idxOf i + 1 < l.length by omega),
      show l.idxOf i + l.length - 1 = l.idxOf i - 1 + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- If the neighbours of `v` in `X` are `p` along `C_A` and `r` along `C_B`, then `p` is the only
neighbour along `C_A` and `r` the only one along `C_B`. -/
theorem nbrsOn_of_nbrs {T : Strip ι} (hs : T.NoCommonAdj) {X : Finset ι} {v p r : ι}
    (hp : T.AAdj v p) (hr : T.BAdj v r) (h : T.S11nbrs X v = {p, r}) :
    T.S11nbrsOn false X v = {p} ∧ T.S11nbrsOn true X v = {r} := by
  classical
  have key : ∀ j, (j ∈ X ∧ (T.AAdj v j ∨ T.BAdj v j)) ↔ (j = p ∨ j = r) := by
    intro j
    have hj : j ∈ T.S11nbrs X v ↔ j ∈ X ∧ (T.AAdj v j ∨ T.BAdj v j) := by
      unfold Strip.S11nbrs
      exact Finset.mem_filter
    rw [← hj, h, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · ext j
    have hj : j ∈ T.S11nbrsOn false X v ↔ j ∈ X ∧ T.AAdj v j := by
      unfold Strip.S11nbrsOn
      exact Finset.mem_filter
    rw [hj, Finset.mem_singleton]
    constructor
    · rintro ⟨hX, hA⟩
      rcases (key j).1 ⟨hX, Or.inl hA⟩ with e | e
      · exact e
      · exact absurd ⟨hA, e ▸ hr⟩ (hs v j)
    · rintro rfl
      exact ⟨((key j).2 (Or.inl rfl)).1, hp⟩
  · ext j
    have hj : j ∈ T.S11nbrsOn true X v ↔ j ∈ X ∧ T.BAdj v j := by
      unfold Strip.S11nbrsOn
      exact Finset.mem_filter
    rw [hj, Finset.mem_singleton]
    constructor
    · rintro ⟨hX, hB⟩
      rcases (key j).1 ⟨hX, Or.inr hB⟩ with e | e
      · exact absurd ⟨e ▸ hp, hB⟩ (hs v j)
      · exact e
    · rintro rfl
      exact ⟨((key j).2 (Or.inr rfl)).1, hr⟩

/-- **Lemma 11.2.** -/
theorem s11TwiceStatement (hN : S11NeighbourStatement) : S11TwiceStatement := by
  intro ι _ T r X₁ X₂ hn hs h₁ h₂
  rintro ⟨v, p, hrv, hv, hvp, e₁, e₂⟩
  have hvr : T.BAdj v r := cycAdj_symm hrv
  have hvα : v ∈ T.α := hvp.1
  obtain ⟨d', hd'⟩ : ∃ d' : Bool, p = cycNext (dirRow d' T.α) v := by
    rcases (((hN ι T hn hs v hvα).1 false).2.2.2.2.2.2.2 p).1 hvp with e | e
    · exact ⟨true, e⟩
    · exact ⟨false, e.trans (cycNext_reverse T.nodup hvα).symm⟩
  obtain ⟨a₁, b₁⟩ := nbrsOn_of_nbrs hs hvp hvr e₁
  obtain ⟨a₂, b₂⟩ := nbrsOn_of_nbrs hs hvp hvr e₂
  have i₁ := h₁.iii v p hrv hv a₁ (by rw [b₁, Finset.card_singleton]) d' hd'
  have i₂ := h₂.iii v p hrv hv a₂ (by rw [b₂, Finset.card_singleton]) d' hd'
  have := i₁.symm.trans i₂
  cases d' <;> simp at this

/-- If all three marked edges of a state lie inside `X`, then the switching puts all negative
edges inside `X`. -/
theorem putsInside {T : Strip ι} {γ : ι → Bool} {X : Finset ι} (h : T.S11IsState γ)
    (ht : T.S11tIn γ X = 3) : T.S11PutsInside X := by
  classical
  refine ⟨γ, fun e he hneg ↦ ?_⟩
  unfold Strip.S11IsState at h
  unfold Strip.S11tIn at ht
  exact Finset.card_filter_eq_iff.1 (ht.trans h.symm) e (Finset.mem_filter.2 ⟨he, hneg⟩)

/-- **Lemma 11.5 (b), conclusion (2).** -/
theorem s11PartsThreeStatement : S11PartsThreeStatement := by
  intro ι _ T γ X h ht
  have hP := putsInside h ht
  exact ⟨fun d r hX ↦ hX.ii hP, fun x hX ↦ hX.ii hP⟩

end S11Twi
end SignedPermutationSnarks
end GraphPuzzles
