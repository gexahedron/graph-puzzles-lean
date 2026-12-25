module

public import GraphPuzzles.FlowPolynomial.Multipole
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-!
# Lemma d3

For two multipoles `P = (G, att)`, `Q = (G', att')` with the same three dangling edges, let
`join P Q = glue G att (rJoin G' att')` be the multigraph obtained by joining corresponding dangling
edges (so `B(P) = join P P`).  Then
`(q - 1)(q - 2) F_{join P Q} = F_{A(P)} F_{A(Q)}` (`flowPoly_join_three`), the case `|S| = 3` of
Jackson's cut formula (eq:cut), and hence `(q-1)(q-2) F_{B(P)} = F_{A(P)}²` (eq:d3-poly).

The proof is by deletion–contraction on the internal edges of `P`, which act in the same way on
both sides (`Glue.lean`).  For `P` without internal edges: if the three dangling edges are attached
at one vertex, `join P Q ≅ A(Q)` and `A(P)` is the theta graph with flow polynomial
`(q-1)(q-2)`; otherwise some dangling edge is attached at a vertex carrying no other edge-end, and
both sides vanish.

The same induction gives the case `|S| = 2` of (eq:cut), `(q - 1) F_{join P Q} = F_{A(P)} F_{A(Q)}`
for `2`-poles (`flowPoly_join_two`, `flowPoly_graphB_two`), used in Lemma sign-and-cut and in the
descent step of the equality case.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE uD uV' uE'

set_option linter.unusedSectionVars false

variable {V : Type uV} {D : Type uD} {V' : Type uV'} {E' : Type uE'}
variable [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
variable [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']

/-- A relabelling with prescribed reversals, whose vertex map has a left inverse on the ends. -/
def Relabel.ofLeftInverseFlip {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂]
    [Fintype E₂] [DecidableEq V₂] {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂}
    (τ : E₁ ≃ E₂) (σ : V₁ → V₂) (ψ : V₂ → V₁) (fl : E₁ → Bool)
    (hψ : ∀ e i, ψ (σ (G₁.endAt e i)) = G₁.endAt e i)
    (h : ∀ e i, G₂.endAt (τ e) i = σ (G₁.endAt e (if fl e then Fin.rev i else i))) :
    Relabel G₁ G₂ where
  edge := τ
  vert := σ
  flip := fl
  endAt_edge := h
  inj e i e' i' hσ := by rw [← hψ e i, ← hψ e' i', hσ]

/-- The theta graph. -/
def lTheta3 : List (ℕ × ℕ) := [(0, 1), (0, 1), (0, 1)]

theorem flowPoly_lTheta3 : flowPoly (listGraph 2 lTheta3 (by decide)) = (X - 1) * (X - 2) :=
  flowPoly_listGraph_eq _ _ _ (fun x ↦ (x - 1) * (x - 2)) (fun x ↦ by simp)
    (by compute_degree!) (by decide +kernel)

theorem lTheta3_endAt (k : Fin lTheta3.length) (i : Fin 2) :
    ((listGraph 2 lTheta3 (by decide)).endAt k i : ℕ) = if i = 0 then 0 else 1 := by
  rw [listGraph_endAt_val]
  fin_cases k <;> fin_cases i <;> rfl

section Base

variable {E : Type uE} [Fintype E] [DecidableEq E] [IsEmpty E]

/-- An edgeless `P` with all three dangling edges at one vertex: `A(P)` is the theta graph. -/
theorem flowPoly_graphA_theta (G : LoopMultigraph V E) (att : D → V) (x : V)
    (hx : ∀ d, att d = x) (hD : Fintype.card D = 3) :
    flowPoly (graphA G att) = (X - 1) * (X - 2) := by
  rw [← flowPoly_lTheta3]
  refine flowPoly_eq_of_relabel (Relabel.ofLeftInverse
    ((Equiv.emptySum E D).trans ((Fintype.equivFinOfCardEq hD).trans (finCongr rfl)))
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun k ↦ if k = 0 then Sum.inl x else Sum.inr ())
    (fun e i ↦ ?_) (fun e i ↦ ?_))
  · rcases e with e | d
    · exact isEmptyElim e
    · fin_cases i <;> simp [hx]
  · rcases e with e | d
    · exact isEmptyElim e
    · apply Fin.ext
      rw [lTheta3_endAt]
      fin_cases i <;> simp

/-- An edgeless `P` with all three dangling edges at one vertex: `join P Q ≅ A(Q)`. -/
theorem flowPoly_join_theta (G : LoopMultigraph V E) (att : D → V) (G' : LoopMultigraph V' E')
    (att' : D → V') (x : V) (hx : ∀ d, att d = x) :
    flowPoly (glue G att (rJoin G' att')) = flowPoly (graphA G' att') :=
  flowPoly_eq_of_relabel (Relabel.ofLeftInverseFlip (Equiv.emptySum E (E' ⊕ D))
    (Sum.elim (fun _ ↦ Sum.inr ()) Sum.inl) (Sum.elim Sum.inr (fun _ ↦ Sum.inl x))
    (Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)))
    (fun e i ↦ by
      rcases e with e | e | d
      · exact isEmptyElim e
      · simp
      · fin_cases i <;> simp [hx])
    (fun e i ↦ by
      rcases e with e | e | d
      · exact isEmptyElim e
      · simp [Equiv.emptySum]
      · fin_cases i <;> simp [Equiv.emptySum]))

/-- An edgeless `P` with a dangling edge alone at its vertex: both sides vanish. -/
theorem flowPoly_graphA_isolated (G : LoopMultigraph V E) (att : D → V) (d₀ : D)
    (hd₀ : ∀ d, d ≠ d₀ → att d ≠ att d₀) : flowPoly (graphA G att) = 0 := by
  refine flowPoly_eq_zero_of_not_bridgeless
    (not_bridgeless_of_unique_end _ (Sum.inl (att d₀)) (Sum.inr d₀) 0 rfl (by simp) ?_)
  rintro (e | d) i h
  · exact isEmptyElim e
  · fin_cases i
    · by_contra hne
      exact hd₀ d (fun h' ↦ hne (by rw [h'])) (by simpa using h)
    · simp at h

theorem flowPoly_join_isolated (G : LoopMultigraph V E) (att : D → V) (G' : LoopMultigraph V' E')
    (att' : D → V') (d₀ : D) (hd₀ : ∀ d, d ≠ d₀ → att d ≠ att d₀) :
    flowPoly (glue G att (rJoin G' att')) = 0 := by
  refine flowPoly_eq_zero_of_not_bridgeless
    (not_bridgeless_of_unique_end _ (Sum.inl (att d₀)) (Sum.inr (Sum.inr d₀)) 0 rfl (by simp) ?_)
  rintro (e | e | d) i h
  · exact isEmptyElim e
  · simp at h
  · fin_cases i
    · by_contra hne
      exact hd₀ d (fun h' ↦ hne (by rw [h'])) (by simpa using h)
    · simp at h

/-- Three values are all equal, or one of them differs from the other two. -/
theorem all_eq_or_isolated (att : D → V) (hD : Fintype.card D = 3) :
    (∃ x, ∀ d, att d = x) ∨ ∃ d₀, ∀ d, d ≠ d₀ → att d ≠ att d₀ := by
  obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp
    (show (Finset.univ : Finset D).card = 3 by simpa using hD)
  have hmem : ∀ d, d = a ∨ d = b ∨ d = c := fun d ↦ by
    have : d ∈ ({a, b, c} : Finset D) := by rw [← huniv]; exact Finset.mem_univ d
    simpa using this
  by_cases h1 : att a = att b
  · by_cases h2 : att a = att c
    · left
      refine ⟨att a, fun d ↦ ?_⟩
      rcases hmem d with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h2.symm
    · right
      refine ⟨c, fun d hd ↦ ?_⟩
      rcases hmem d with rfl | rfl | rfl
      · exact h2
      · rw [← h1]; exact h2
      · exact absurd rfl hd
  · right
    by_cases h2 : att a = att c
    · refine ⟨b, fun d hd ↦ ?_⟩
      rcases hmem d with rfl | rfl | rfl
      · exact h1
      · exact absurd rfl hd
      · rw [← h2]; exact h1
    · refine ⟨a, fun d hd ↦ ?_⟩
      rcases hmem d with rfl | rfl | rfl
      · exact absurd rfl hd
      · exact fun h ↦ h1 h.symm
      · exact fun h ↦ h2 h.symm

end Base

/-- **Lemma d3**, general form: `(q-1)(q-2) F_{join P Q} = F_{A(P)} F_{A(Q)}` for 3-poles. -/
theorem flowPoly_join_three (G' : LoopMultigraph V' E') (att' : D → V')
    (hD : Fintype.card D = 3) : ∀ (n : ℕ) {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (att : D → V), Fintype.card E = n →
    (X - 1) * (X - 2) * flowPoly (glue G att (rJoin G' att')) =
      flowPoly (graphA G att) * flowPoly (graphA G' att') := by
  intro n
  induction n with
  | zero =>
    intro E _ _ G att hn
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    rcases all_eq_or_isolated att hD with ⟨x, hx⟩ | ⟨d₀, hd₀⟩
    · rw [flowPoly_join_theta G att G' att' x hx, flowPoly_graphA_theta G att x hx hD]
    · rw [flowPoly_join_isolated G att G' att' d₀ hd₀, flowPoly_graphA_isolated G att d₀ hd₀]
      ring
  | succ n ih =>
    intro E _ _ G att hn
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : G.endAt e 0 = G.endAt e 1
    · rw [flowPoly_glue_loop G att _ e hl, flowPoly_glue_loop G att _ e hl]
      have := ih (deleteEdge G e) att hcard
      simp only [graphA] at this
      linear_combination (X - 1 : Polynomial ℤ) * this
    · rw [flowPoly_glue_delete_contract G att _ e hl, flowPoly_glue_delete_contract G att _ e hl]
      have h1 := ih (contractEdge G e) (fun d ↦ contractVertex G e (att d)) hcard
      have h2 := ih (deleteEdge G e) att hcard
      simp only [graphA] at h1 h2
      linear_combination h1 - h2

/-- **Lemma d3** (eq:d3-poly): `(q - 1)(q - 2) F_{B(P)} = F_{A(P)}²` for every 3-pole. -/
theorem flowPoly_graphB_three {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 3) :
    (X - 1) * (X - 2) * flowPoly (graphB G att) = flowPoly (graphA G att) ^ 2 := by
  rw [sq]
  exact flowPoly_join_three G att hD _ G att rfl

/-- At `a = 2 - φ`: `F_{B(P)}(a) = F_{A(P)}(a)²` for every 3-pole. -/
theorem evR_graphB_three {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 3) :
    evR (flowPoly (graphB G att)) aG = evR (flowPoly (graphA G att)) aG ^ 2 := by
  have h := congrArg (fun P ↦ evR P aG) (flowPoly_graphB_three G att hD)
  simp only [evR_mul, evR_X_sub_one, evR_X_sub_two] at h
  rw [aG_sub_one_mul, one_mul] at h
  rw [h]; simp [evR, sq]

/-! ### Two dangling edges: the case `|S| = 2` of (eq:cut) -/

theorem lDigon_endAt (k : Fin lDigon.length) (i : Fin 2) :
    ((listGraph 2 lDigon (by decide)).endAt k i : ℕ) = if i = 0 then 0 else 1 := by
  rw [listGraph_endAt_val]
  fin_cases k <;> fin_cases i <;> rfl

section BaseTwo

variable {E : Type uE} [Fintype E] [DecidableEq E] [IsEmpty E]

/-- An edgeless `P` with both dangling edges at one vertex: `A(P)` is a digon. -/
theorem flowPoly_graphA_digon (G : LoopMultigraph V E) (att : D → V) (x : V)
    (hx : ∀ d, att d = x) (hD : Fintype.card D = 2) :
    flowPoly (graphA G att) = X - 1 := by
  rw [← flowPoly_lDigon]
  refine flowPoly_eq_of_relabel (Relabel.ofLeftInverse
    ((Equiv.emptySum E D).trans ((Fintype.equivFinOfCardEq hD).trans (finCongr rfl)))
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun k ↦ if k = 0 then Sum.inl x else Sum.inr ())
    (fun e i ↦ ?_) (fun e i ↦ ?_))
  · rcases e with e | d
    · exact isEmptyElim e
    · fin_cases i <;> simp [hx]
  · rcases e with e | d
    · exact isEmptyElim e
    · apply Fin.ext
      rw [lDigon_endAt]
      fin_cases i <;> simp

/-- Two values are equal, or the first differs from the second. -/
theorem two_eq_or_isolated (att : D → V) (hD : Fintype.card D = 2) :
    (∃ x, ∀ d, att d = x) ∨ ∃ d₀, ∀ d, d ≠ d₀ → att d ≠ att d₀ := by
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset D).card = 2 by simpa using hD)
  have hmem : ∀ d, d = a ∨ d = b := fun d ↦ by
    have : d ∈ ({a, b} : Finset D) := by rw [← huniv]; exact Finset.mem_univ d
    simpa using this
  by_cases h : att a = att b
  · left
    refine ⟨att a, fun d ↦ ?_⟩
    rcases hmem d with rfl | rfl
    · rfl
    · exact h.symm
  · right
    refine ⟨a, fun d hd ↦ ?_⟩
    rcases hmem d with rfl | rfl
    · exact absurd rfl hd
    · exact fun h' ↦ h h'.symm

end BaseTwo

/-- The case `|S| = 2` of (eq:cut): `(q-1) F_{join P Q} = F_{A(P)} F_{A(Q)}` for `2`-poles. -/
theorem flowPoly_join_two (G' : LoopMultigraph V' E') (att' : D → V')
    (hD : Fintype.card D = 2) : ∀ (n : ℕ) {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (att : D → V), Fintype.card E = n →
    (X - 1) * flowPoly (glue G att (rJoin G' att')) =
      flowPoly (graphA G att) * flowPoly (graphA G' att') := by
  intro n
  induction n with
  | zero =>
    intro E _ _ G att hn
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    rcases two_eq_or_isolated att hD with ⟨x, hx⟩ | ⟨d₀, hd₀⟩
    · rw [flowPoly_join_theta G att G' att' x hx, flowPoly_graphA_digon G att x hx hD]
    · rw [flowPoly_join_isolated G att G' att' d₀ hd₀, flowPoly_graphA_isolated G att d₀ hd₀]
      ring
  | succ n ih =>
    intro E _ _ G att hn
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : G.endAt e 0 = G.endAt e 1
    · rw [flowPoly_glue_loop G att _ e hl, flowPoly_glue_loop G att _ e hl]
      have := ih (deleteEdge G e) att hcard
      simp only [graphA] at this
      linear_combination (X - 1 : Polynomial ℤ) * this
    · rw [flowPoly_glue_delete_contract G att _ e hl, flowPoly_glue_delete_contract G att _ e hl]
      have h1 := ih (contractEdge G e) (fun d ↦ contractVertex G e (att d)) hcard
      have h2 := ih (deleteEdge G e) att hcard
      simp only [graphA] at h1 h2
      linear_combination h1 - h2

/-- `(q - 1) F_{B(P)} = F_{A(P)}²` for every `2`-pole. -/
theorem flowPoly_graphB_two {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E)
    (att : D → V) (hD : Fintype.card D = 2) :
    (X - 1) * flowPoly (graphB G att) = flowPoly (graphA G att) ^ 2 := by
  rw [sq]
  exact flowPoly_join_two G att hD _ G att rfl

end GraphPuzzles.FlowPolynomial
