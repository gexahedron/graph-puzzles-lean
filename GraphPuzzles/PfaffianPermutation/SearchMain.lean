module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# The two searches of Section 4: the deduction of Proposition 4.1

`smallStatement`: Proposition 4.1 of *Graph Puzzles IV.8* from `checkA = true`, `checkB = true`
and the statements of `SearchStatements.lean`. The generic lemma on the exploration is
`explore_sound`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Search

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-! ### Exploration -/

/-- If the exploration succeeds and the property `R` of states is never lost (a state with `R` is
not rejected, and unless it is final some child has `R`), then a state with `R` leads to a final
state with `R` at which `leaf` holds. -/
theorem explore_sound {σ : Type} (step : σ → Option (List σ)) (leaf fin : σ → Bool)
    (R : σ → Prop)
    (h : ∀ s, R s → ∃ l, step s = some l ∧ (fin s = false → ∃ t ∈ l, R t)) :
    ∀ (m : ℕ) (s : σ), explore step leaf m s = true → R s →
      ∃ t, R t ∧ fin t = true ∧ leaf t = true := by
  intro m
  induction m with
  | zero =>
    intro s hs
    simp [explore] at hs
  | succ m ih =>
    intro s hs hR
    obtain ⟨l, hl, hc⟩ := h s hR
    simp only [explore, hl, Bool.and_eq_true, List.all_eq_true] at hs
    cases hf : fin s with
    | true => exact ⟨s, hR, hf, hs.1⟩
    | false =>
      obtain ⟨t, ht, hRt⟩ := hc hf
      exact ih t (hs.2 t ht) hRt

/-! ### The tests together -/

section Tests

variable {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}

theorem lab_goodCands (tri : Bool) (s : State) (ps : List Pt) :
    ∀ y ∈ goodCands tri s ps, y.lab = s.k := by
  intro y hy
  simp only [goodCands, List.mem_filter, List.mem_map] at hy
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
  simp only [cands, List.mem_flatMap] at hz
  obtain ⟨u, -, v, -, hz⟩ := hz
  split at hz
  · simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨q, -, r, -, rfl⟩ := hz
    rfl
  · simp at hz

theorem sweep_some (hS : SweepStatement) (hE : RepresentedStatement) (hn : n % 2 = 1)
    (hs : SignRule π) (hc : AllCovered π) (hR : Rep π p γ s) :
    ∀ (l : List (Pt × Bool)), (∀ u ∈ l, u.1 ∈ placed s) → ∀ ys, Full π p γ s ys →
      ∃ zs, sweep s (placed s) l ys = some zs ∧ Full π p γ s zs := by
  intro l
  induction l with
  | nil => exact fun _ ys hy ↦ ⟨ys, rfl, hy⟩
  | cons u l ih =>
    intro hl ys hy
    obtain ⟨zs, hz, hF⟩ := hS n π p γ s hn hs hc hR ys hy u.1 (hl u (by simp)) u.2
    obtain ⟨ws, hw, hG⟩ := ih (fun v hv ↦ hl v (by simp [hv])) zs hF
    exact ⟨ws, by simp only [sweep, hz, hE n π p γ s hR zs hF, ↓reduceIte, hw], hG⟩

theorem prune_some (hS : SweepStatement) (hE : RepresentedStatement) (hn : n % 2 = 1)
    (hs : SignRule π) (hc : AllCovered π) (hR : Rep π p γ s) (l : List (Pt × Bool))
    (hl : ∀ u ∈ l, u.1 ∈ placed s) :
    ∀ (m : ℕ) (ys : List Pt), Full π p γ s ys →
      ∃ zs, prune s (placed s) l m ys = some zs ∧ Full π p γ s zs := by
  intro m
  induction m with
  | zero => exact fun ys hy ↦ ⟨ys, rfl, hy⟩
  | succ m ih =>
    intro ys hy
    obtain ⟨zs, hz, hF⟩ := sweep_some hS hE hn hs hc hR l hl ys hy
    simp only [prune, hz]
    split
    · exact ⟨zs, rfl, hF⟩
    · exact ih zs hF

/-- A state that represents the arrangement passes the tests, and every unplaced label is
described by a surviving candidate. -/
theorem survivors_some (hG : GroupStatement) (hC : CandStatement) (hE : RepresentedStatement)
    (hS : SweepStatement) {tri : Bool} (h : Setting tri π p) (hR : Rep π p γ s) :
    ∃ ys, survivors tri s = some ys ∧ Full π p γ s ys := by
  have hF : Full π p γ s (goodCands tri s (placed s)) :=
    ⟨lab_goodCands tri s _, hC n tri π p γ s h.odd h.sign h.noTriangle hR⟩
  simp only [survivors, (hG n π p γ s hR).1, hE n π p γ s hR _ hF, ↓reduceIte]
  cases tri with
  | false => exact ⟨_, rfl, hF⟩
  | true =>
    simp only [↓reduceIte]
    refine prune_some hS hE h.odd h.sign (h.allCovered rfl) hR _ ?_ _ _ hF
    intro u hu
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨t, ht, rfl | rfl⟩ := hu <;> exact ht

end Tests

/-! ### The step -/

theorem start_two (tri : Bool) : 2 ≤ start tri := by cases tri <;> decide

theorem three_le {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}
    (hn : n % 2 = 1) (h2 : 2 ≤ s.k) (hR : Rep π p γ s) : 3 ≤ n := by
  have h : p 0 ≠ p 1 := fun e ↦ absurd (hR.inj 0 (by omega) 1 (by omega) e) (by decide)
  have h' : (p 0).val ≠ (p 1).val := fun e ↦ h (Fin.ext e)
  have := (p 0).isLt
  have := (p 1).isLt
  omega

/-- The search step does not lose an arrangement. -/
theorem stepStatement (hG : GroupStatement) (hC : CandStatement) (hE : RepresentedStatement)
    (hS : SweepStatement) (h1 : SingleStatement) (h2 : DoubleStatement) : StepStatement := by
  intro n tri π p γ s h hk hR
  obtain ⟨ys, hy, hF⟩ := survivors_some hG hC hE hS h hR
  cases hc : complete s with
  | true => exact ⟨[], by simp only [step, hy, hc, ↓reduceIte], fun e ↦ by simp at e⟩
  | false =>
    refine ⟨children s ys, by simp [step, hy, hc], fun _ ↦ ?_⟩
    by_cases hl : singles s ys = []
    · exact h2 n π p γ s (start tri) h.odd
        (three_le h.odd (le_trans (start_two tri) hk) hR) hk h.only hR ys hF hl hc
    · exact h1 n π p γ s hR ys hF hl

/-- From an initial state that represents the arrangement the search reaches a complete state that
represents it. -/
theorem reach (hStep : StepStatement) (tri : Bool) (leaf : State → Bool) (π : Equiv.Perm (Fin n))
    (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (m : ℕ) (h : Setting tri π p)
    (hk : start tri ≤ s.k) (hR : Rep π p γ s) (he : explore (step tri) leaf m s = true) :
    ∃ (t : State) (p' : ℕ → Fin n) (γ' : Fin n → ℕ), Rep π p' γ' t ∧ complete t = true ∧
      leaf t = true := by
  let R : State → Prop := fun t ↦ ∃ (p' : ℕ → Fin n) (γ' : Fin n → ℕ), Setting tri π p' ∧
    start tri ≤ t.k ∧ Rep π p' γ' t
  have key : ∀ t, R t → ∃ l, step tri t = some l ∧ (complete t = false → ∃ u ∈ l, R u) := by
    rintro t ⟨p, γ, h, hk, hR⟩
    obtain ⟨l, hl, hc⟩ := hStep n tri π p γ t h hk hR
    refine ⟨l, hl, fun hf ↦ ?_⟩
    obtain ⟨u, hu, hku, p', γ', hp, hR'⟩ := hc hf
    refine ⟨u, hu, p', γ', ⟨h.odd, h.sign, fun S hS hm ↦ h.only S hS fun i hi ↦ ?_,
      h.noTriangle, h.allCovered⟩, by omega, hR'⟩
    rw [← hp i (lt_of_lt_of_le hi hk)]
    exact hm i hi
  obtain ⟨t, ⟨p', γ', -, -, hR'⟩, hf, hl⟩ :=
    explore_sound (step tri) leaf complete R key m s he ⟨p, γ, h, hk, hR⟩
  exact ⟨t, p', γ', hR', hf, hl⟩

/-! ### The statements (a) and (b) -/

/-- **Statement (a) of Section 4.** -/
theorem rootedStatement (hA : checkA = true) (hStep : StepStatement) (hI : InitAStatement)
    (hC : CompleteStatement) (hV : VectorStatement) : RootedStatement := by
  intro n π hn hs x y hxy hS
  obtain ⟨s, hs0, p, hk, rfl, rfl, hR⟩ := hI n π hn x y hxy
  have h : Setting false π p := ⟨hn, hs, fun S h1 h2 ↦ hS S h1 (h2 0 (by decide)) (h2 1 (by decide)),
    fun e ↦ by simp at e, fun e ↦ by simp at e⟩
  obtain ⟨t, p', γ', hR', hf, hl⟩ := reach hStep false leafA π p _ s 20 h (by simp [start, hk]) hR
    (List.all_eq_true.1 hA s hs0)
  obtain ⟨hlen, hvec⟩ := hC n π p' γ' t hR' hf
  obtain ⟨v5, v9a, v9b, v13⟩ := hV n π (p' 0) (stateVec t) hlen hvec
  simp only [leafA, hf, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact Or.inl (v5 hl)
  · exact Or.inr (Or.inl (v9a hl))
  · exact Or.inr (Or.inr (Or.inl (v9b hl)))
  · exact Or.inr (Or.inr (Or.inr (v13 hl)))

/-- **Statement (b) of Section 4.** -/
theorem uncoveredStatement (hB : checkB = true) (hStep : StepStatement) (hI : InitBStatement) :
    UncoveredStatement := by
  intro n π hn hs ht hN
  by_contra hcon
  have hc : AllCovered π := fun x y hxy ↦ by_contra fun h ↦ hcon ⟨x, y, hxy, h⟩
  obtain ⟨s, hs0, p, hk, h01, h12, h02, hR⟩ := hI n π hn hs ht
  have h : Setting true π p := ⟨hn, hs, fun S h1 h2 ↦ by_contra fun hne ↦ hN S h1 hne
    ⟨p 0, h2 0 (by decide), p 1, h2 1 (by decide), p 2, h2 2 (by decide), h01, h12, h02⟩,
    fun _ ↦ hN, fun _ ↦ hc⟩
  obtain ⟨t, -, -, -, hf, hl⟩ := reach hStep true (fun s ↦ !complete s) π p _ s 20 h
    (by simp [start, hk]) hR (List.all_eq_true.1 hB s hs0)
  simp [hf] at hl

/-! ### Proposition 4.1 -/

/-- Proposition 4.1 from the statements (a) and (b). -/
theorem small_of (ha : RootedStatement) (hb : UncoveredStatement) (hT : EquivTriangleStatement) :
    SmallStatement := by
  intro n π hn hs ht hN
  obtain ⟨x, y, hxy, hcov⟩ := hb n π hn hs ht hN
  obtain ⟨S, ⟨hS, hxS, hyS⟩, hmin⟩ := Assemble.exists_min
    (fun S ↦ IsSupport π S ∧ x ∈ S ∧ y ∈ S) Finset.univ
    ⟨Assemble.isSupport_univ hn π, Finset.mem_univ _, Finset.mem_univ _⟩
  obtain ⟨m, ρ, e, hm, he, heS, hsup, hinv, hag, har, heq⟩ := restrict n π hn S hS
  have hcard : S.card = m := by
    rw [← heS, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hxe := hxS
  have hye := hyS
  rw [← heS, Finset.mem_image] at hxe hye
  obtain ⟨x', -, hx'⟩ := hxe
  obtain ⟨y', -, hy'⟩ := hye
  have h := ha m ρ hm ?_ x' y' ((har x' y').2 (by rw [hx', hy']; exact hxy)) ?_
  · rcases h with h | h
    · exact absurd ⟨S, hS, by omega, hxS, hyS⟩ hcov
    · obtain ⟨a, -, b, -, c, -, hab, hbc, hac⟩ := hT m ρ hm h
      have mem : ∀ z, e z ∈ S := fun z ↦ by
        rw [← heS]
        exact Finset.mem_image_of_mem e (Finset.mem_univ z)
      have hU : S = Finset.univ := by_contra fun hne ↦ hN S hS hne
        ⟨e a, mem a, e b, mem b, e c, mem c, (hag a b).1 hab, (hag b c).1 hbc, (hag a c).1 hac⟩
      rw [← hU]
      exact h.imp (heq _ _) (Or.imp (heq _ _) (heq _ _))
  · intro T hT
    rw [hinv, hs _ ((hsup T).1 hT), Finset.card_image_of_injective _ he.injective]
  · intro T hT hxT hyT
    have h1 : T.image e ⊆ S := by
      rw [← heS]
      exact Finset.image_subset_image (Finset.subset_univ T)
    have h2 : T.image e = S := by
      by_contra hne
      exact hmin _ (Finset.ssubset_iff_subset_ne.2 ⟨h1, hne⟩) ⟨(hsup T).1 hT,
        by rw [← hx']; exact Finset.mem_image_of_mem e hxT,
        by rw [← hy']; exact Finset.mem_image_of_mem e hyT⟩
    apply Finset.image_injective he.injective
    rw [h2, heS]

/-- **Proposition 4.1** from the two searches and the leaves of the chain. -/
theorem smallStatement (hA : checkA = true) (hB : checkB = true) (hG : GroupStatement)
    (hC : CandStatement) (hE : RepresentedStatement) (hS : SweepStatement)
    (h1 : SingleStatement) (h2 : DoubleStatement) (hIA : InitAStatement) (hIB : InitBStatement)
    (hF : CompleteStatement) (hV : VectorStatement) (hT : EquivTriangleStatement) :
    SmallStatement :=
  have hStep := stepStatement hG hC hE hS h1 h2
  small_of (rootedStatement hA hStep hIA hF hV) (uncoveredStatement hB hStep hIB) hT

end Search
end PfaffianPermutation
end GraphPuzzles
