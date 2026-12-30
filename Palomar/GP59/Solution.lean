module

public import GraphPuzzles.NineHalves.Claims

@[expose] public section

namespace GraphPuzzles.NineHalves.GP59

open LoopMultigraph RemovableCircuits Frank

universe u v

/-- Theorem 1.1. No restriction on cyclic edge connectivity. -/
theorem theorem_1_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) (hp : ¬ Nonempty (EndpointIso G petersen)) :
    HasCircularFlow G (9/2) :=
  NineHalves.theorem_1_1 G D h3 hs hp

/-- Existence of the least parameter, the Petersen exception, and the bounds
for permutation snarks. -/
theorem flow_number {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ∃ r : ℝ, IsLeast {x : ℝ | HasCircularFlow G x} r ∧ 2 ≤ r ∧
      (r = 5 ↔ Nonempty (EndpointIso G petersen)) ∧
      (¬ Nonempty (EndpointIso G petersen) → r ≤ 9/2) ∧ (¬ IsColourable G → 4 < r) :=
  NineHalves.flow_number G D h3 hs

/-- Sharpness. The Blanuša snark on eighteen vertices defined above attains the bound. -/
theorem sharpness :
    ∃ G : LoopMultigraph (Bool × Fin 9) ((Bool × Fin 9) ⊕ Fin 9),
      Nonempty (Display G) ∧ (∀ v, G.degree v = 3) ∧ G.IsSimple ∧
      ¬ Nonempty (EndpointIso G petersen) ∧ ¬ IsColourable G ∧ IsBlanusa G ∧
      HasCircularFlow G (9/2) ∧ ∀ r : ℝ, r < 9/2 → ¬ HasCircularFlow G r :=
  NineHalves.sharpness

/-- In particular, no permutation snark has circular flow number 14/3. -/
theorem no_fourteen_thirds {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ¬ IsGLB {r : ℝ | HasCircularFlow G r} (14 / 3) :=
  NineHalves.no_fourteen_thirds G D h3 hs

end GraphPuzzles.NineHalves.GP59
