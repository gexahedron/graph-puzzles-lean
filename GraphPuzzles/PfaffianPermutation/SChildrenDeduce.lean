module

public import GraphPuzzles.PfaffianPermutation.SChildrenMain
public import GraphPuzzles.PfaffianPermutation.SearchMain

@[expose] public section

/-!
# The deduction of Proposition 4.1 with the invariant `GroupsBelow`

The deduction of `SearchMain.lean`, with the invariant `GroupsBelow` added to the property of the
states that the search keeps. `smallStatement'` takes `BridgeStatement` in place of
`SingleStatement` and `DoubleStatement`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation Search

variable {n : ℕ}

theorem groupsBelow_initA : ∀ s ∈ initA, GroupsBelow s := by
  unfold GroupsBelow
  decide

theorem groupsBelow_initB : ∀ s ∈ initB, GroupsBelow s := by
  unfold GroupsBelow
  decide

/-- The search step does not lose an arrangement: `StepStatement` with the invariant
`GroupsBelow`. -/
def StepStatement' : Prop :=
  ∀ (n : ℕ) (tri : Bool) (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State),
    Setting tri π p → start tri ≤ s.k → Rep π p γ s → GroupsBelow s →
    ∃ l, step tri s = some l ∧
      (complete s = false → ∃ t ∈ l, Extends π p s t ∧ GroupsBelow t)

/-- The search step does not lose an arrangement. -/
theorem stepStatement' (hG : GroupStatement) (hC : CandStatement) (hE : RepresentedStatement)
    (hS : SweepStatement) (h1 : SingleStatement')
    (h2 : DoubleStatement') : StepStatement' := by
  intro n tri π p γ s h hk hR hG'
  obtain ⟨ys, hy, hF⟩ := survivors_some hG hC hE hS h hR
  cases hc : complete s with
  | true => exact ⟨[], by simp only [step, hy, hc, ↓reduceIte], fun e ↦ by simp at e⟩
  | false =>
    refine ⟨children s ys, by simp [step, hy, hc], fun _ ↦ ?_⟩
    by_cases hl : singles s ys = []
    · exact h2 n π p γ s (start tri) h.odd
        (three_le h.odd (le_trans (start_two tri) hk) hR) hk h.only hR hG' ys hF hl hc
    · exact h1 n π p γ s hR hG' ys hF hl

/-- From an initial state that represents the arrangement the search reaches a complete state that
represents it. -/
theorem reach' (hStep : StepStatement') (tri : Bool) (leaf : State → Bool) (π : Equiv.Perm (Fin n))
    (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (m : ℕ) (h : Setting tri π p)
    (hk : start tri ≤ s.k) (hR : Rep π p γ s) (hG : GroupsBelow s)
    (he : explore (step tri) leaf m s = true) :
    ∃ (t : State) (p' : ℕ → Fin n) (γ' : Fin n → ℕ), Rep π p' γ' t ∧ complete t = true ∧
      leaf t = true := by
  let R : State → Prop := fun t ↦ ∃ (p' : ℕ → Fin n) (γ' : Fin n → ℕ), Setting tri π p' ∧
    start tri ≤ t.k ∧ Rep π p' γ' t ∧ GroupsBelow t
  have key : ∀ t, R t → ∃ l, step tri t = some l ∧ (complete t = false → ∃ u ∈ l, R u) := by
    rintro t ⟨p, γ, h, hk, hR, hG⟩
    obtain ⟨l, hl, hc⟩ := hStep n tri π p γ t h hk hR hG
    refine ⟨l, hl, fun hf ↦ ?_⟩
    obtain ⟨u, hu, ⟨hku, p', γ', hp, hR'⟩, hG'⟩ := hc hf
    refine ⟨u, hu, p', γ', ⟨h.odd, h.sign, fun S hS hm ↦ h.only S hS fun i hi ↦ ?_,
      h.noTriangle, h.allCovered⟩, by omega, hR', hG'⟩
    rw [← hp i (lt_of_lt_of_le hi hk)]
    exact hm i hi
  obtain ⟨t, ⟨p', γ', -, -, hR', -⟩, hf, hl⟩ :=
    explore_sound (step tri) leaf complete R key m s he ⟨p, γ, h, hk, hR, hG⟩
  exact ⟨t, p', γ', hR', hf, hl⟩

/-- **Statement (a) of Section 4.** -/
theorem rootedStatement' (hA : checkA = true) (hStep : StepStatement') (hI : InitAStatement)
    (hC : CompleteStatement) (hV : VectorStatement) : Search.RootedStatement := by
  intro n π hn hs x y hxy hS
  obtain ⟨s, hs0, p, hk, rfl, rfl, hR⟩ := hI n π hn x y hxy
  have h : Setting false π p := ⟨hn, hs, fun S h1 h2 ↦ hS S h1 (h2 0 (by decide)) (h2 1 (by decide)),
    fun e ↦ by simp at e, fun e ↦ by simp at e⟩
  obtain ⟨t, p', γ', hR', hf, hl⟩ := reach' hStep false leafA π p _ s 20 h (by simp [start, hk]) hR
    (groupsBelow_initA s hs0) (List.all_eq_true.1 hA s hs0)
  obtain ⟨hlen, hvec⟩ := hC n π p' γ' t hR' hf
  obtain ⟨v5, v9a, v9b, v13⟩ := hV n π (p' 0) (stateVec t) hlen hvec
  simp only [leafA, hf, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact Or.inl (v5 hl)
  · exact Or.inr (Or.inl (v9a hl))
  · exact Or.inr (Or.inr (Or.inl (v9b hl)))
  · exact Or.inr (Or.inr (Or.inr (v13 hl)))

/-- **Statement (b) of Section 4.** -/
theorem uncoveredStatement' (hB : checkB = true) (hStep : StepStatement') (hI : InitBStatement) :
    UncoveredStatement := by
  intro n π hn hs ht hN
  by_contra hcon
  have hc : AllCovered π := fun x y hxy ↦ by_contra fun h ↦ hcon ⟨x, y, hxy, h⟩
  obtain ⟨s, hs0, p, hk, h01, h12, h02, hR⟩ := hI n π hn hs ht
  have h : Setting true π p := ⟨hn, hs, fun S h1 h2 ↦ by_contra fun hne ↦ hN S h1 hne
    ⟨p 0, h2 0 (by decide), p 1, h2 1 (by decide), p 2, h2 2 (by decide), h01, h12, h02⟩,
    fun _ ↦ hN, fun _ ↦ hc⟩
  obtain ⟨t, -, -, -, hf, hl⟩ := reach' hStep true (fun s ↦ !complete s) π p _ s 20 h
    (by simp [start, hk]) hR (groupsBelow_initB s hs0) (List.all_eq_true.1 hB s hs0)
  simp [hf] at hl

/-- **Proposition 4.1** from the two searches and the leaves of the chain. -/
theorem smallStatement' (hA : checkA = true) (hB : checkB = true) (hG : GroupStatement)
    (hC : CandStatement) (hE : RepresentedStatement) (hS : SweepStatement)
    (hBr : Search.BridgeStatement) (hIA : InitAStatement) (hIB : InitBStatement)
    (hF : CompleteStatement) (hV : VectorStatement) (hT : EquivTriangleStatement) :
    SmallStatement :=
  have hStep := stepStatement' hG hC hE hS singleStatement' (doubleStatement' hBr)
  small_of (rootedStatement' hA hStep hIA hF hV) (uncoveredStatement' hB hStep hIB) hT

end SChildren
end PfaffianPermutation
end GraphPuzzles
