module

public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.FactMain
public import GraphPuzzles.FiveFlowOddness.CapMain
public import GraphPuzzles.FiveFlowOddness.SuppressMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain

@[expose] public section

/-!
# A minimum counterexample has no cyclic cut of two or three edges

One shore of the cut is replaced by one new vertex. The replaced graph has a flow, so each shore
has a flow; the number of shore flows does not depend on the values on the cut, so the two shores
have flows with the same values on the cut.
-/

namespace GraphPuzzles.FiveFlowOddness.D23

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {X : Finset V}

/-- A replaced graph that is admissible and has fewer vertices of degree three than `G` has
vertices gives a flow on the shore, conserved at the new vertices. -/
theorem realizes_of_cap (hG : MinCounter G) {k j : ℕ} (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) (hadm : Admissible₂ (capGraph G X att tree))
    (hlt : cubicCount (capGraph G X att tree) Finset.univ < Fintype.card V) :
    ∃ (x : E → ZMod 5) (g : Fin j → ZMod 5), Realizes G X x ∧ (∀ n, g n ≠ 0) ∧
      ∀ t : Fin k, (∑ e ∈ (ports G X).filter (fun e ↦ att e = t), outVal G X x e) =
        (∑ n, if tree n 0 = t then g n else 0) - ∑ n, if tree n 1 = t then g n else 0 :=
  Cap.capRealizeStatement V E G X k j att tree
    (Suppress.suppressStatement _ hG.smaller _ _ _ hlt hadm)

/-- The degree of the only new vertex. -/
theorem degree_new (t : Fin 1) :
    (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree (.inr t) = cutCard G X := by
  rw [(Cap.capDegreeStatement V E G X 1 0 att1 noTree).2 t]
  have h : ∀ e : E, att1 e = t := fun e ↦ Subsingleton.elim _ _
  simp [h, ports, cutCard]

/-- Every kept edge has an end of degree three. -/
theorem cap_apart (h3 : ∀ w, G.degree w = 3) (e : KeptEdge G X ⊕ Fin 0) :
    (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree
        ((capGraph G X (att1 (E := E)) (noTree (k := 1))).endAt e 0) = 3 ∨
      (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree
        ((capGraph G X (att1 (E := E)) (noTree (k := 1))).endAt e 1) = 3 := by
  have hd := (Cap.capDegreeStatement V E G X 1 0 att1 noTree).1
  rcases e with e | n
  · refine e.2.imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [Cap.end_of_mem G X att1 noTree e 0 h, hd _ h, h3]
    · rw [Cap.end_of_mem G X att1 noTree e 1 h, hd _ h, h3]
  · exact n.elim0

/-- The factor of the replaced graph has at most four odd components. -/
theorem cap_odd (h3 : ∀ w, G.degree w = 3) {F : Finset E} (h4 : (oddComponents G F).card ≤ 4)
    (hdeg : ∀ w, (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree w = 2 ∨
      (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree w = 3) :
    (oddComps₃ (capGraph G X (att1 (E := E)) (noTree (k := 1))) (capFactor G X F ∅)).card ≤ 4 := by
  have hcore := Fact.factorCoreStatement V E G X F 1 0 att1 noTree ∅ h3
  have heven := Fact.parityStatement _ _ _ (capFactor G X F ∅) hdeg
  have hfull : fullOdd G F X ≤ 4 := (Finset.card_filter_le _ _).trans h4
  have hone := (Finset.card_filter_le ((Finset.univ : Finset (Fin 1)).image fun t ↦
      comp (capGraph G X (att1 (E := E)) (noTree (k := 1))) (capFactor G X F ∅) (.inr t))
    fun K ↦ Odd (cubicCount (capGraph G X (att1 (E := E)) (noTree (k := 1))) K)).trans
      Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hone
  obtain ⟨r, hr⟩ := heven
  omega

theorem admissible_cap (hG : Admissible G) (hd : cutCard G X = 2 ∨ cutCard G X = 3) :
    Admissible₂ (capGraph G X (att1 (E := E)) (noTree (k := 1))) := by
  have hdeg : ∀ w, (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree w = 2 ∨
      (capGraph G X (att1 (E := E)) (noTree (k := 1))).degree w = 3 := by
    rintro (a | t)
    · exact Or.inr (((Cap.capDegreeStatement V E G X 1 0 att1 noTree).1 a.1 a.2).trans
        (hG.cubic _))
    · rwa [degree_new]
  obtain ⟨F, hF, h4⟩ := hG.factor
  refine ⟨Cap.capBridgelessOneStatement V E G X hG.bridgeless, hdeg, cap_apart hG.cubic,
    capFactor G X F ∅, ?_, cap_odd hG.cubic h4 hdeg⟩
  refine Fact.capFactorEvenStatement V E G X F 1 0 att1 noTree ∅ hF fun t ↦ ?_
  have h : ∀ e : E, att1 e = t := fun e ↦ Subsingleton.elim _ _
  simpa [h] using Forest.factorPortsEvenStatement V E G F X hF

/-- The shore `X` of a cut of two or three edges has a flow when `Xᶜ` contains a cycle. -/
theorem exists_realizes (hG : MinCounter G) (hd : cutCard G X = 2 ∨ cutCard G X = 3)
    (hc : HasCycle G Xᶜ) : ∃ x, Realizes G X x := by
  have h2 := Forest.cycleCardStatement V E G
    (Forest.looplessStatement V E G hG.adm.bridgeless hG.adm.cubic) Xᶜ hc
  have hle : cubicCount (capGraph G X (att1 (E := E)) (noTree (k := 1))) Finset.univ ≤
      X.card + 1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have hsum := Finset.card_add_card_compl X
  obtain ⟨x, -, hx, -⟩ := realizes_of_cap hG att1 noTree (admissible_cap hG.adm hd) (by omega)
  exact ⟨x, hx⟩

omit [DecidableEq E] in
theorem outVal_ne_zero {x : E → ZMod 5} (hx : IsPortTuple G X x) {e : E} (he : e ∈ ports G X) :
    outVal G X x e ≠ 0 := by
  unfold outVal
  split_ifs
  · exact hx.1 e he
  · exact neg_ne_zero.mpr (hx.1 e he)

/-- If being opposite does not depend on the port tuple, a shore with a flow realizes every port
tuple. -/
theorem realizes_all (hL : LinearFormStatement.{u, v}) (h5 : (ports G X).card ≤ 5)
    (hopp : ∀ x y, IsPortTuple G X x → IsPortTuple G X y → ∀ p ∈ (ports G X).offDiag,
      outVal G X x p.1 + outVal G X x p.2 = 0 → outVal G X y p.1 + outVal G X y p.2 = 0)
    {x y : E → ZMod 5} (hy : Realizes G X y) (hx : IsPortTuple G X x) : Realizes G X x := by
  obtain ⟨C, b, hb⟩ := hL V E G X h5
  have hyt := ShoreFlow.portTupleStatement V E G X y hy
  have hpos := (ShoreFlow.shoreBasicStatement V E G X).1
  have heq : (shoreCount G X x : ℤ) = shoreCount G X y := by
    rw [hb x hx, hb y hyt, Finset.filter_congr fun p hp ↦
      ⟨hopp x y hx hyt p hp, hopp y x hyt hx p hp⟩]
  have h := (hpos y).mpr hy
  exact (hpos x).mp (by omega)

/-- With two cut edges the two values are opposite. -/
theorem opp_two (h2 : (ports G X).card = 2) {x : E → ZMod 5} (hx : IsPortTuple G X x)
    {p : E × E} (hp : p ∈ (ports G X).offDiag) :
    outVal G X x p.1 + outVal G X x p.2 = 0 := by
  obtain ⟨h1, h1', hne⟩ := Finset.mem_offDiag.mp hp
  have hP : ({p.1, p.2} : Finset E) = ports G X :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h1, h1'])
      (by rw [Finset.card_pair hne, h2])
  have h := hx.2
  rwa [← hP, Finset.sum_pair hne] at h

/-- With three cut edges no two values are opposite. -/
theorem opp_three (h3 : (ports G X).card = 3) {x : E → ZMod 5} (hx : IsPortTuple G X x)
    {p : E × E} (hp : p ∈ (ports G X).offDiag) :
    outVal G X x p.1 + outVal G X x p.2 ≠ 0 := by
  obtain ⟨h1, h1', hne⟩ := Finset.mem_offDiag.mp hp
  have h2' : p.2 ∈ (ports G X).erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, h1'⟩
  have hc : (((ports G X).erase p.1).erase p.2).card = 1 := by
    rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem h1, h3]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
  have hqP : q ∈ ports G X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (hq ▸ Finset.mem_singleton_self q))
  have h := hx.2
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2', hq,
    Finset.sum_singleton, ← add_assoc] at h
  intro h0
  rw [h0, zero_add] at h
  exact outVal_ne_zero hx hqP h

omit [DecidableEq E] in
/-- A port tuple of a shore is a port tuple of the other shore. -/
theorem portTuple_compl {x : E → ZMod 5} (hx : IsPortTuple G X x) : IsPortTuple G Xᶜ x := by
  classical
  have hb := (ShoreFlow.shoreBasicStatement V E G X).2.2.2.1
  unfold IsPortTuple
  rw [ShoreFlow.ports_compl]
  refine ⟨hx.1, ?_⟩
  rw [Finset.sum_congr rfl fun e he ↦ hb x e he, Finset.sum_neg_distrib, hx.2, neg_zero]

/-- A minimum counterexample has no cyclic cut of two or three edges. -/
theorem no_cut (hL : LinearFormStatement.{u, v}) (hG : MinCounter G) (hX : IsCyclicCut G X)
    (hd : cutCard G X = 2 ∨ cutCard G X = 3) : False := by
  have hd' : cutCard G Xᶜ = 2 ∨ cutCard G Xᶜ = 3 := by rwa [Shore.cutCard_compl]
  obtain ⟨x, hx⟩ := exists_realizes hG hd hX.2
  obtain ⟨y, hy⟩ := exists_realizes (X := Xᶜ) hG hd' (by rw [compl_compl]; exact hX.1)
  have hxt := portTuple_compl (ShoreFlow.portTupleStatement V E G X x hx)
  have hP : (ports G Xᶜ).card = 2 ∨ (ports G Xᶜ).card = 3 := hd'
  refine hG.noFlow (ShoreFlow.glueStatement V E G X x hx (realizes_all hL (by omega) ?_ hy hxt))
  intro z w hz hw p hp h
  rcases hP with hP | hP
  · exact opp_two hP hw hp
  · exact absurd h (opp_three hP hz hp)

theorem cut2Statement (hL : LinearFormStatement.{u, v}) : CutStatement.{u, v} 2 := by
  intro V E _ _ _ _ G hG hbelow X hX
  exact (hbelow X hX).lt_of_ne fun h ↦ no_cut hL hG hX (Or.inl h.symm)

theorem cut3Statement (hL : LinearFormStatement.{u, v}) : CutStatement.{u, v} 3 := by
  intro V E _ _ _ _ G hG hbelow X hX
  exact (hbelow X hX).lt_of_ne fun h ↦ no_cut hL hG hX (Or.inr h.symm)

end GraphPuzzles.FiveFlowOddness.D23
