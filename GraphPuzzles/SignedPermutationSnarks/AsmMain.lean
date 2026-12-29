module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedFlowSix.Main

@[expose] public section

/-!
# Signed permutation snarks: the proofs of Theorems 1.2 and 1.4 and of Corollary 1.3

The theorems are deduced from the statements proved in the other files: the transfer to the
model display, the three propositions of Section 2 and the lifting lemma.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Asm

open LoopMultigraph SignedFlowSix RemovableCircuits

/-- Every signed graph with a display is switching isomorphic to a model display in cut form,
and the closing edges carry the signs of the rims. -/
theorem exists_model (hRims : RimsStatement) (hCutF : CutFormStatement) (S : SG)
    (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S) :
    ∃ (n : ℕ) (π : Equiv.Perm (Fin n)) (neg neg' : (Bool × Fin n) ⊕ Fin n → Bool),
      2 ≤ n ∧ D.A.edges.card = n ∧ SignIso S (model π neg) ∧
      SwitchIso (model π neg) (model π neg') ∧ InCutForm neg' ∧
      ∀ b, closingSign neg' b = -1 ↔ RimNeg neg b := by
  obtain ⟨n, π, f, hn, hA, -⟩ := hRims S D hc hl
  let neg : (Bool × Fin n) ⊕ Fin n → Bool := fun e ↦ S.neg (f.edgeEquiv.symm e)
  obtain ⟨X, hX, hs⟩ := hCutF n π neg (by omega)
  refine ⟨n, π, neg, ((model π neg).switch X).neg, hn, ?_, ⟨f, fun e ↦ ?_⟩, ?_, hX, hs⟩
  · have h : D.A.edges = (Finset.univ : Finset (Fin n)).map
        ⟨fun i ↦ f.edgeEquiv.symm (.inl (false, i)), fun i j hij ↦ by simpa using hij⟩ := by
      ext e
      rw [hA]
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact exists_congr fun i ↦ ((Equiv.symm_apply_eq _).trans eq_comm).symm
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · change S.neg (f.edgeEquiv.symm (f.edgeEquiv e)) = S.neg e
    rw [Equiv.symm_apply_apply]
  · exact ⟨X, ⟨Equiv.refl _, Equiv.refl _, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- The three cases of rim signs, for a model display of odd length at least `5` in cut form. -/
theorem model_flow (hAdm : ModelAdmissibleStatement) (hIso : IsoFlowStatement)
    (hInt : IntFlowStatement) (hCur : CurrentsStatement) (hPet : ModelPetersenStatement)
    (hPP : PPStatement) (hPN : PNStatement) (hNN : NNStatement) (hLift : LiftStatement)
    (hClosedSym : ClosedSymStatement) (hBreaksSym : BreaksSymStatement)
    {n : ℕ} (π : Equiv.Perm (Fin n)) (neg neg' : (Bool × Fin n) ⊕ Fin n → Bool)
    (hodd : Odd n) (hn : 5 ≤ n) (hsw : SwitchIso (model π neg) (model π neg'))
    (hcut : InCutForm neg') (hs : ∀ b, closingSign neg' b = -1 ↔ RimNeg neg b)
    (hadm : (model π neg').FlowAdmissible)
    (hT : ¬ (modelStrip π neg').Colourable ∨ ¬ ∃ J, (modelStrip π neg').IsNontrivialCI J) :
    (model π neg').HasNZFlow 5 ∨ IsPSigma (model π neg') := by
  have hlen : (modelStrip π neg').len = n := List.length_finRange
  have hlen' : (modelStrip π neg').swap.len = n := by rw [Strip.len_swap, hlen]
  obtain ⟨h1, h2, h3⟩ := hAdm n π neg' (by omega) hcut hadm
  -- a closed current system gives a nowhere-zero `5`-flow
  have hflow : (modelStrip π neg').Closed (closingSign neg' false) (closingSign neg' true) →
      (model π neg').HasNZFlow 5 := by
    intro h
    obtain ⟨φ, hφ, h0⟩ := (hCur n π neg' (by omega) hcut).2 h
    obtain ⟨ψ, hψ, hb⟩ := hLift n π neg' (by omega) φ hφ h0
    exact hInt _ 5 (by omega) ⟨ψ, hψ, fun e ↦ ⟨(hb e 0).2.1, by
      have := (hb e 0).2.2
      push_cast
      omega⟩⟩
  -- an odd number of breaks different from `1` is at least `3`
  have h3le : ∀ {k : ℕ}, Odd k → k ≠ 1 → 3 ≤ k := by
    rintro k ⟨a, rfl⟩ h
    omega
  rcases Int.units_eq_one_or (closingSign neg' false) with ha | ha <;>
    rcases Int.units_eq_one_or (closingSign neg' true) with hb | hb
  · left
    apply hflow
    rw [ha, hb]
    exact hPP _ _ (by rwa [hlen]) (by rwa [hlen]) (fun τ ho ↦ h3le ho (h1 ha hb τ)) hT
  · have hbr := h3le (hBreaksSym _ (modelStrip π neg') (by omega)).2.2.2.2.2 (h2 ha hb)
    rcases hPN _ _ (by rwa [hlen]) (by omega) hbr with h | ⟨h5, hD, hNo⟩
    · left
      apply hflow
      rwa [ha, hb]
    · right
      obtain rfl : n = 5 := hlen.symm.trans h5
      exact hPet π neg' hcut hNo (.inl ⟨ha, hb, hD⟩)
  · have hbr := h3le (hBreaksSym _ (modelStrip π neg').swap (by omega)).2.2.2.2.2 (h3 ha hb)
    rcases hPN _ _ (by rwa [hlen']) (by omega) hbr with h | ⟨h5, hD, hNo⟩
    · left
      apply hflow
      rw [ha, hb]
      exact (hClosedSym _ (modelStrip π neg') (-1) 1).2.2.2.2.2.1 h
    · right
      obtain rfl : n = 5 := hlen'.symm.trans h5
      exact hPet π neg' hcut ((Strip.noCommonAdj_swap _).1 hNo) (.inr ⟨ha, hb, hD⟩)
  · left
    obtain ⟨ψ, hψ, h⟩ := hNN n π neg hodd (by omega) ((hs false).1 ha) ((hs true).1 hb)
    refine ((hIso _ _ hsw).2.1 5).1 (hInt _ 5 (by omega) ⟨ψ, hψ, fun e ↦ ⟨(h e).1, ?_⟩⟩)
    have := (h e).2
    push_cast
    omega

/-- **Theorem 1.2.** -/
theorem mainStatement (hRims : RimsStatement) (hCutF : CutFormStatement)
    (hAdm : ModelAdmissibleStatement) (hIso : IsoFlowStatement) (hInt : IntFlowStatement)
    (hInv : IsoInvStatement) (hCur : CurrentsStatement) (hCol : ModelColourStatement)
    (hStructB : StructBStatement) (hPet : ModelPetersenStatement) (hPP : PPStatement)
    (hPN : PNStatement) (hNN : NNStatement) (hLift : LiftStatement)
    (hClosedSym : ClosedSymStatement) (hBreaksSym : BreaksSymStatement) : MainStatement := by
  intro S D hc hl hu hadm
  obtain ⟨n, π, neg, neg', hn, -, hi, hsw, hcut, hs⟩ := exists_model hRims hCutF S D hc hl
  have hS : SwitchIso S (model π neg') := Ext.SwitchIso.trans (Ext.SignIso.switchIso hi) hsw
  have hlen : (modelStrip π neg').len = n := List.length_finRange
  have hu' : Uncolourable (model π neg') := (hInv _ _ hi).1.1 hu
  have hnc : ¬ (modelStrip π neg').Colourable := fun h ↦ hu' ((hCol n π neg' hn).2 h)
  obtain ⟨hodd, h5, -⟩ := hStructB _ _ (by rwa [hlen]) hnc
  rw [hlen] at hodd h5
  have hadm' : (model π neg').FlowAdmissible :=
    hadm.imp fun k hk ↦ ((hIso _ _ hS).2.1 k).1 hk
  exact (model_flow hAdm hIso hInt hCur hPet hPP hPN hNN hLift hClosedSym hBreaksSym π neg neg'
    hodd h5 hsw hcut hs hadm' (.inl hnc)).imp ((hIso _ _ hS).2.1 5).2 fun h ↦ Ext.SwitchIso.trans hS h

/-- **Theorem 1.4.** -/
theorem c5Statement (hRims : RimsStatement) (hCutF : CutFormStatement)
    (hAdm : ModelAdmissibleStatement) (hIso : IsoFlowStatement) (hInt : IntFlowStatement)
    (hInv : IsoInvStatement) (hCur : CurrentsStatement) (hCyc : ModelCyc5Statement)
    (hPet : ModelPetersenStatement) (hPP : PPStatement)
    (hPN : PNStatement) (hNN : NNStatement) (hLift : LiftStatement)
    (hClosedSym : ClosedSymStatement) (hBreaksSym : BreaksSymStatement) : C5Statement := by
  intro S D hc hl hu hodd hadm
  obtain ⟨n, π, neg, neg', hn, hcard, hi, hsw, hcut, hs⟩ := exists_model hRims hCutF S D hc hl
  have hS : SwitchIso S (model π neg') := Ext.SwitchIso.trans (Ext.SignIso.switchIso hi) hsw
  rw [hcard] at hodd
  have hu' : IsCyc5 (model π neg') := (hInv _ _ hi).2 hu
  have h3 : 3 ≤ n := by
    obtain ⟨a, rfl⟩ := hodd
    omega
  obtain ⟨h5, hno⟩ := hCyc n π neg' h3 hu'
  have hadm' : (model π neg').FlowAdmissible :=
    hadm.imp fun k hk ↦ ((hIso _ _ hS).2.1 k).1 hk
  exact (model_flow hAdm hIso hInt hCur hPet hPP hPN hNN hLift hClosedSym hBreaksSym π neg neg'
    hodd h5 hsw hcut hs hadm' (.inr hno)).imp ((hIso _ _ hS).2.1 5).2 fun h ↦ Ext.SwitchIso.trans hS h

/-- **Corollary 1.3.** -/
theorem gapStatement (hMain : MainStatement) (hIso : IsoFlowStatement) : GapStatement := by
  intro hKM S D hc hl hu hadm k r hk hr
  by_cases h4 : r < 4
  · obtain ⟨r', hr', hlt⟩ : ∃ r', S.HasCircularFlow r' ∧ r' < 4 := by
      by_contra hcon
      push Not at hcon
      exact absurd (hr.2 fun x hx ↦ hcon x hx) (not_le.2 h4)
    obtain ⟨e, -⟩ := D.A.nonempty
    obtain ⟨k3, r3⟩ := belowFourStatement S hc ⟨S.graph.endAt e 0⟩ r' hlt hr'
    have h1 : k = 3 := hk.unique k3
    have h2 : r = 3 := hr.unique r3
    subst h1 h2
    norm_num
  · rcases hMain S D hc hl hu hadm with h | h
    · have h5 : k ≤ 5 := hk.2 h
      have h5' : (k : ℝ) ≤ 5 := by exact_mod_cast h5
      linarith
    · obtain ⟨-, hz, hq⟩ := hIso _ _ h
      have e1 : {k | S.HasNZFlow k} = {k | pSigma.HasNZFlow k} := Set.ext hz
      have e2 : {r | S.HasCircularFlow r} = {r | pSigma.HasCircularFlow r} := Set.ext hq
      have hk' : IsLeast {k | pSigma.HasNZFlow k} k := e1 ▸ hk
      have hr' : IsGLB {r | pSigma.HasCircularFlow r} r := e2 ▸ hr
      have h1 : k = 6 := hk'.unique hKM.1
      have h2 : r = 6 := hr'.unique hKM.2
      subst h1 h2
      norm_num

end Asm
end SignedPermutationSnarks
end GraphPuzzles
