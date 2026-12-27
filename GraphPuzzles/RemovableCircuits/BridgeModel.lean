module

public import GraphPuzzles.RemovableCircuits.BridgeIso

@[expose] public section

/-!
# Every display is a model display

Number the two rims cyclically; the spoke at the position `i` of the first rim ends at the position
`π i` of the second.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
theorem end_mem (C : G.OrdinaryCircuit) {e : E} (he : e ∈ C.edges) (i : Fin 2) :
    G.endAt e i ∈ G.edgeSupport C.edges :=
  G.mem_edgeSupport_iff.mpr ⟨e, he, i, rfl⟩

theorem eq_rev_of_ne : ∀ i j : Fin 2, i ≠ j → j = Fin.rev i := by decide

omit [DecidableEq V] [DecidableEq E] in
/-- If each of `x`, `y` is an end of `e` and they differ, then `e` joins them. -/
theorem joins_of_two_ends {e : E} {x y : V} (hx : ∃ i, G.endAt e i = x)
    (hy : ∃ i, G.endAt e i = y) (hne : x ≠ y) : Joins G e x y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [eq_rev_of_ne i j fun h ↦ hne (by rw [h])]
  exact joins_of_ends G e i

variable (D : Display G)

theorem exists_numberingA (hCubic : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ n, 2 ≤ n ∧ Nonempty (Numbering G D.A (fun e ↦ e ∉ D.rim) n) := by
  obtain ⟨n, hn, h⟩ := exists_numbering hCubic D.A (fun e ↦ e ∉ D.rim) D.inducedA
    (by
      intro e he
      simp only [Display.rim, Finset.mem_union, not_or] at he
      refine ⟨he.1, ?_⟩
      by_contra hno
      push Not at hno
      exact he.2 (D.inducedB e fun i ↦ (D.cover _).resolve_left (hno i)))
    (by
      intro e he i hi
      simp only [Display.rim, Finset.mem_union, not_or]
      exact ⟨he, fun hB ↦ D.disjoint _ hi (end_mem D.B hB i)⟩)
  exact ⟨n, hn hl, h⟩

/-- Exchange the two rims. -/
def swapDisplay : Display G where
  A := D.B
  B := D.A
  disjoint := fun v hB hA ↦ D.disjoint v hA hB
  cover := fun v ↦ (D.cover v).symm
  inducedA := D.inducedB
  inducedB := D.inducedA

theorem swapDisplay_rim : (swapDisplay D).rim = D.rim := Finset.union_comm _ _

theorem exists_numberingB (hCubic : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ n, 2 ≤ n ∧ Nonempty (Numbering G D.B (fun e ↦ e ∉ D.rim) n) := by
  have := exists_numberingA (swapDisplay D) hCubic hl
  rwa [swapDisplay_rim] at this

/-- The model display of two numbered rims. -/
theorem exists_iso_of_numberings {n : ℕ} (NA : Numbering G D.A (fun e ↦ e ∉ D.rim) n)
    (NB : Numbering G D.B (fun e ↦ e ∉ D.rim) n) :
    ∃ (π : Equiv.Perm (Fin n)) (f : EndpointIso G (permGraph π)),
      ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n := by
  let π : Equiv.Perm (Fin n) :=
    (Equiv.ofBijective NA.s NA.s_bij).trans (Equiv.ofBijective NB.s NB.s_bij).symm
  have hπ : ∀ i, NB.s (π i) = NA.s i := fun i ↦
    (Equiv.ofBijective NB.s NB.s_bij).apply_symm_apply (NA.s i)
  let g : Bool × Fin n → V := fun p ↦ if p.1 then NB.v p.2 else NA.v p.2
  let h : (Bool × Fin n) ⊕ Fin n → E := fun x ↦ match x with
    | .inl p => if p.1 then NB.e p.2 else NA.e p.2
    | .inr i => (NA.s i).1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨b, i⟩ ⟨b', j⟩ hij
      cases b <;> cases b' <;> simp only [g, Bool.false_eq_true, ite_true, ite_false] at hij
      · rw [NA.v_inj hij]
      · exact absurd (hij ▸ NB.v_mem j) (D.disjoint _ (NA.v_mem i))
      · exact absurd (hij ▸ NB.v_mem i) (D.disjoint _ (NA.v_mem j))
      · rw [NB.v_inj hij]
    · intro x
      rcases D.cover x with hx | hx
      · obtain ⟨i, hi⟩ := NA.v_surj x hx
        exact ⟨(false, i), by simpa [g] using hi⟩
      · obtain ⟨i, hi⟩ := NB.v_surj x hx
        exact ⟨(true, i), by simpa [g] using hi⟩
  have hrim : ∀ x, h x ∈ D.rim ↔ x.isLeft = true := by
    rintro (⟨b, i⟩ | i)
    · cases b
      · simpa [h, Display.rim] using Or.inl (NA.e_mem i)
      · simpa [h, Display.rim] using Or.inr (NB.e_mem i)
    · simpa [h] using (NA.s i).2
  have hAB : ∀ i j, NA.e i ≠ NB.e j := fun i j hij ↦
    D.disjoint _ (end_mem D.A (NA.e_mem i) 0) (hij ▸ end_mem D.B (NB.e_mem j) 0)
  have hh : Function.Bijective h := by
    constructor
    · intro x y hxy
      have hl : x.isLeft = y.isLeft := by
        rw [Bool.eq_iff_iff, ← hrim, ← hrim, hxy]
      rcases x with ⟨b, i⟩ | i <;> rcases y with ⟨b', j⟩ | j
      · cases b <;> cases b' <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hxy
        · rw [NA.e_inj hxy]
        · exact absurd hxy (hAB _ _)
        · exact absurd hxy.symm (hAB _ _)
        · rw [NB.e_inj hxy]
      · simp at hl
      · simp at hl
      · rw [NA.s_bij.1 (Subtype.ext hxy)]
    · intro e
      by_cases he : e ∈ D.rim
      · rcases Finset.mem_union.mp he with he | he
        · obtain ⟨i, hi⟩ := NA.e_surj e he
          exact ⟨.inl (false, i), by simpa [h] using hi⟩
        · obtain ⟨i, hi⟩ := NB.e_surj e he
          exact ⟨.inl (true, i), by simpa [h] using hi⟩
      · obtain ⟨i, hi⟩ := NA.s_bij.2 ⟨e, he⟩
        exact ⟨.inr i, congrArg Subtype.val hi⟩
  have hj : ∀ x, Joins G (h x) (g ((permGraph π).endAt x 0)) (g ((permGraph π).endAt x 1)) := by
    rintro (⟨b, i⟩ | i)
    · cases b
      · exact NA.joins i
      · exact NB.joins i
    · refine joins_of_two_ends (NA.s_end i) ?_ ?_
      · obtain ⟨k, hk⟩ := NB.s_end (π i)
        rw [hπ] at hk
        exact ⟨k, hk⟩
      · intro hc
        exact D.disjoint _ (NA.v_mem i) ((show NA.v i = NB.v (π i) from hc) ▸ NB.v_mem (π i))
  refine ⟨π, (isoOfJoins g hg h hh hj).symm, fun e ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hh.2 e
  have hx : (isoOfJoins g hg h hh hj).symm.edgeEquiv (h x) = x :=
    (Equiv.ofBijective h hh).symm_apply_apply x
  rw [hx, hrim]
  simp [permRim]

end

/-- Every display of a loopless cubic graph is a model display. -/
theorem bridgeStatement : BridgeStatement.{u, v} := by
  intro V E _ _ _ _ G D hCubic hl
  obtain ⟨n, hn, ⟨NA⟩⟩ := exists_numberingA D hCubic hl
  obtain ⟨m, -, ⟨NB⟩⟩ := exists_numberingB D hCubic hl
  have hnm : n = m := by
    have h1 := Fintype.card_of_bijective NA.s_bij
    have h2 := Fintype.card_of_bijective NB.s_bij
    rw [Fintype.card_fin] at h1 h2
    exact h1.trans h2.symm
  subst hnm
  obtain ⟨π, f, hf⟩ := exists_iso_of_numberings D NA NB
  exact ⟨n, π, f, hn, hf⟩

end Bridge
end RemovableCircuits
end GraphPuzzles
