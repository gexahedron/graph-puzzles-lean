module

public import GraphPuzzles.FrankPermutation.Claims

/-!
# Graph Puzzles IV.9 — Proofs for the six comparison statements

Each theorem specializes the corresponding checked result for the given
graph or the explicitly labelled Petersen graph.
-/

@[expose] public section

namespace GraphPuzzles.FrankPermutation.GP49

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem theorem_1_2 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) : FrankNumberEq G 2 :=
  Claims.theorem_1_2 G D h3 hs hP

theorem theorem_1_4 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool), IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧
      IsBipartition G M c ∧ Disjoint M L ∧ G.IsPerfectMatching L :=
  Claims.theorem_1_4 G D h3 hs hP

theorem theorem_1_4_petersen (M : Finset (Fin 15)) (hM : IsMatching petersen M)
    (h4 : M.card = 4) : ¬ ∃ c : Fin 10 → Bool, IsBipartition petersen M c :=
  Claims.theorem_1_4_petersen M hM h4

theorem corollary_1_5 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    (∃ L : Finset E, G.IsPerfectMatching L ∧ (oddComponents G Lᶜ).card = 2) ∧
    (∀ L : Finset E, G.IsPerfectMatching L → 2 ≤ (oddComponents G Lᶜ).card) ∧
    ∀ (M L : Finset E) (c : V → Bool), IsMatching G M → 2 * M.card + 2 = Fintype.card V →
      IsBipartition G M c → Disjoint M L → G.IsPerfectMatching L →
      (missed G M).card = 2 ∧ (oddComponents G Lᶜ).card = 2 ∧
        ∀ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card = 1 :=
  Claims.corollary_1_5 G D h3 hs hc hP

theorem theorem_1_7 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen)) :
    ∃ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U ∧
      CutCondition G (fun e ↦ F e + 2 * U e) ∧ CutCondition G (fun e ↦ 2 * F e - U e) :=
  Claims.theorem_1_7 G D h3 hs hc hP

theorem corollary_1_8 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hs : G.IsSimple) (hc : ¬ IsColourable G) (hP : ¬ Nonempty (EndpointIso G petersen))
    (M L : Finset E) (c : V → Bool) (F U : E → ℤ) (hFU : IsSignedPair G M L c F U)
    (h₁ : CutCondition G (fun e ↦ F e + 2 * U e)) (h₂ : CutCondition G (fun e ↦ 2 * F e - U e)) :
    IsFrankPair G (orientationOf fun e ↦ F e + 2 * U e) (orientationOf fun e ↦ 2 * F e - U e) ∧
      (∀ v, outDegree G (orientationOf fun e ↦ 2 * F e - U e) v = if c v then 1 else 2) ∧
      IsTwoBisection G c :=
  Claims.corollary_1_8 G D h3 hs hc hP M L c F U hFU h₁ h₂

end GraphPuzzles.FrankPermutation.GP49
