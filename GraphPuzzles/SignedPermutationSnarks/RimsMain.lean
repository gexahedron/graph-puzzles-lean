module

public import GraphPuzzles.RemovableCircuits.BridgeModel
public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction

@[expose] public section

/-!
# Every display is the model display, rim by rim

The first rim goes to the side `false` and the second rim to the side `true`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Rims

open LoopMultigraph SignedFlowSix RemovableCircuits RemovableCircuits.Bridge

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (D : Display G)

/-- The model display of two numbered rims, with the rims told apart. This is the construction of
`Bridge.exists_iso_of_numberings`, whose statement only keeps the union of the two rims. -/
theorem exists_iso_rims {n : ℕ} (NA : Numbering G D.A (fun e ↦ e ∉ D.rim) n)
    (NB : Numbering G D.B (fun e ↦ e ∉ D.rim) n) :
    ∃ (π : Equiv.Perm (Fin n)) (f : EndpointIso G (permGraph π)),
      (∀ e, e ∈ D.A.edges ↔ ∃ i, f.edgeEquiv e = Sum.inl (false, i)) ∧
      (∀ e, e ∈ D.B.edges ↔ ∃ i, f.edgeEquiv e = Sum.inl (true, i)) := by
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
  have hx : ∀ x, (isoOfJoins g hg h hh hj).symm.edgeEquiv (h x) = x := fun x ↦
    (Equiv.ofBijective h hh).symm_apply_apply x
  refine ⟨π, (isoOfJoins g hg h hh hj).symm, fun e ↦ ?_, fun e ↦ ?_⟩
  · constructor
    · intro he
      obtain ⟨i, rfl⟩ := NA.e_surj e he
      exact ⟨i, hx (.inl (false, i))⟩
    · rintro ⟨i, hi⟩
      obtain ⟨x, rfl⟩ := hh.2 e
      rw [hx] at hi
      subst hi
      exact NA.e_mem i
  · constructor
    · intro he
      obtain ⟨i, rfl⟩ := NB.e_surj e he
      exact ⟨i, hx (.inl (true, i))⟩
    · rintro ⟨i, hi⟩
      obtain ⟨x, rfl⟩ := hh.2 e
      rw [hx] at hi
      subst hi
      exact NB.e_mem i

end

/-- Every display of a loopless cubic graph is the model display, with `D.A` on the side `false`
and `D.B` on the side `true`. -/
theorem rimsStatement : RimsStatement := by
  intro S D hCubic hl
  obtain ⟨n, hn, ⟨NA⟩⟩ := exists_numberingA D hCubic hl
  obtain ⟨m, -, ⟨NB⟩⟩ := exists_numberingB D hCubic hl
  have hnm : n = m := by
    have h1 := Fintype.card_of_bijective NA.s_bij
    have h2 := Fintype.card_of_bijective NB.s_bij
    rw [Fintype.card_fin] at h1 h2
    exact h1.trans h2.symm
  subst hnm
  obtain ⟨π, f, hA, hB⟩ := exists_iso_rims D NA NB
  exact ⟨n, π, f, hn, hA, hB⟩

end Rims
end SignedPermutationSnarks
end GraphPuzzles
