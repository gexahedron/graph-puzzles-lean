module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Signed permutation snarks: existence of a state (Lemma 11.4, Step 7 and conclusion)
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Exi

variable {ι : Type} [DecidableEq ι]

/-- In Case 2 every `A`-edge `ij` lies in a maximal set `{i, j, c}` such that `ic` and `jc` are
`B`-edges (Steps 2 and 6). -/
theorem exists_triple (h2 : S11StepTwoStatement) (h4 : S11StepFourStatement)
    (h5 : S11StepFiveStatement) (h6 : S11StepSixStatement) (hN : S11NeighbourStatement)
    (T : Strip ι) (hB : T.S11Base) (hC : T.S11Case2) {i j : ι} (hij : T.AAdj i j) :
    ∃ c, T.S11Max {i, j, c} ∧ T.BAdj i c ∧ T.BAdj j c := by
  have key : ∀ x ∈ T.α, ∃ c, T.S11Max {x, T.S11nxt false x, c} ∧ T.BAdj x c ∧
      T.BAdj (T.S11nxt false x) c := by
    intro x hx
    have hxy : T.AAdj x (T.S11nxt false x) :=
      (((hN ι T hB.five hB.simple x hx).1 false).2.2.2.2.2.2.2 _).2 (Or.inl rfl)
    obtain ⟨M, hM, hxM, hyM, hM3, -⟩ := h2 ι T x hB hC hx
    obtain ⟨v₁, v₂, h, hMe, hA, hB₁, hB₂⟩ := h6 ι T x M hB.toS11Geo hM.1 hM.2.1 hM3 hxM hyM
      (fun v hv p hp w hw hvp hvw ↦ by
        obtain ⟨r, hr, hrn⟩ := h4 ι T v p w M hB hC hM hv hvp hp hvw hw
        exact ⟨r, hr, hrn, h5 ι T v p w r M hB hC hM hv hvp hp hvw hw hr hrn⟩)
    generalize T.S11nxt false x = y at hxy hyM ⊢
    subst hMe
    have s := hB.simple
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxM hyM
    have hne := hxy.ne
    rcases hxM with rfl | rfl | rfl <;> rcases hyM with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨h, hM, hB₁, hB₂⟩
    · exact absurd ⟨hxy, hB₁⟩ (s _ _)
    · exact ⟨h, by rwa [Finset.insert_comm], hB₂, hB₁⟩
    · exact absurd rfl hne
    · exact absurd ⟨hxy, hB₂⟩ (s _ _)
    · exact absurd ⟨hxy.symm, hB₁⟩ (s _ _)
    · exact absurd ⟨hxy.symm, hB₂⟩ (s _ _)
    · exact absurd rfl hne
  have hi := (hN ι T hB.five hB.simple i hij.1).1 false
  rcases (hi.2.2.2.2.2.2.2 j).1 hij with rfl | rfl
  · exact key i hij.1
  · obtain ⟨c, hc, h₁, h₂⟩ := key _ hi.2.1
    rw [hi.2.2.1] at hc h₂
    exact ⟨c, by rwa [Finset.insert_comm], h₂, h₁⟩

/-- **Lemma 11.4, Step 7**: Case 2 is impossible. -/
theorem s11StepSevenStatement (h1 : S11StepOneStatement) (h2 : S11StepTwoStatement)
    (h4 : S11StepFourStatement) (h5 : S11StepFiveStatement) (h6 : S11StepSixStatement)
    (hN : S11NeighbourStatement) : S11StepSevenStatement := by
  intro ι _ T hB hC
  have tri {i j : ι} (hij : T.AAdj i j) := exists_triple h2 h4 h5 h6 hN T hB hC hij
  have nxtAdj : ∀ x ∈ T.α, T.AAdj x (T.S11nxt false x) := fun x hx ↦
    (((hN ι T hB.five hB.simple x hx).1 false).2.2.2.2.2.2.2 _).2 (Or.inl rfl)
  obtain ⟨u, hu⟩ : ∃ u, u ∈ T.α :=
    List.exists_mem_of_length_pos (lt_of_lt_of_le (by decide) hB.five)
  have huv := nxtAdj u hu
  generalize T.S11nxt false u = v at huv
  obtain ⟨h, hM, huh, hvh⟩ := tri huv
  have hh : h ∈ T.α := T.perm.mem_iff.2 huh.2.1
  -- the `A`-neighbour `x` of `h` and the maximal set `{h, x, c}`
  have hhx := nxtAdj h hh
  generalize T.S11nxt false h = x at hhx
  obtain ⟨c, hM₁, hhc, -⟩ := tri hhx
  -- `u`, `v` are the two `B`-neighbours of `h`, so `c` is one of them
  have hb := ((hN ι T hB.five hB.simple h hh).1 true).2.2.2.2.2.2.2
  have hc : c = u ∨ c = v := by
    have e₁ := (hb u).1 huh.symm
    have e₂ := (hb v).1 hvh.symm
    have e₃ := (hb c).1 hhc
    have := huv.ne
    grind
  have hx : x ∉ ({u, v, h} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hB.simple _ _ ⟨hhx, huh.symm⟩
    · exact hB.simple _ _ ⟨hhx, hvh.symm⟩
    · exact hhx.ne rfl
  have hne : ({u, v, h} : Finset ι) ≠ {h, x, c} := fun e ↦ hx (by rw [e]; simp)
  have hle := h1 ι T _ _ hB.toS11Geo hC hM hM₁ hne
  exact hhc.ne (Finset.card_le_one.1 hle h (by simp) c (by
    rcases hc with rfl | rfl <;> simp))

/-- **Lemma 11.4**: there is a state. -/
theorem s11StateStatement (h0 : S11CaseOneStatement) (h1 : S11StepOneStatement)
    (h2 : S11StepTwoStatement) (h4 : S11StepFourStatement) (h5 : S11StepFiveStatement)
    (h6 : S11StepSixStatement) (hN : S11NeighbourStatement) : S11StateStatement := by
  intro ι _ T hB
  by_contra hno
  refine s11StepSevenStatement h1 h2 h4 h5 h6 hN ι T hB fun M N hM hN' _ ↦ ?_
  by_contra hlt
  exact hno (h0 ι T M N hB.toS11Geo hM.1 hM.2.1 hN'.1 hN'.2.1 (by omega))

end S11Exi
end SignedPermutationSnarks
end GraphPuzzles
