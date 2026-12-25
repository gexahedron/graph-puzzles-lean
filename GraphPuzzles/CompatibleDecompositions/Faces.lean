module

public import GraphPuzzles.CompatibleDecompositions.TriTrans

@[expose] public section

/-!
# Allowed faces and basis faces (Definition 2.2 of the paper)

All notions are intrinsic to the conflict graph `Γ`:

* the component of a position is its reachability class in `Γ`;
* a component is a *cycle* if all its positions have two neighbours (in a graph of maximum
  degree two the other finite components are paths);
* the runs of a set `I` of selected positions are the classes of the reachability relation
  inside `I`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

open Classical in
/-- The component of a position in `Γ`. -/
noncomputable def comp (e : E) : Finset E :=
  Finset.univ.filter fun f ↦ Relation.ReflTransGen T.conflict.Adj e f

/-- The component of `e` is a cycle: all its positions have two neighbours. -/
def IsCycleComp (e : E) : Prop := ∀ f ∈ T.comp e, (T.nbrs f).card = 2

/-- Reachability inside a set `I` of selected positions. -/
def RunRel (I : Finset E) : E → E → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ I ∧ y ∈ I ∧ T.conflict.Adj x y

open Classical in
/-- The run of `I` containing `i`. -/
noncomputable def run (I : Finset E) (i : E) : Finset E :=
  Finset.univ.filter fun j ↦ j ∈ I ∧ T.RunRel I i j

/-- The excluded cyclic pattern `110110⋯` on a component `C`: dimers and single unselected
positions alternate around `C`. -/
def Pattern110 (I C : Finset E) : Prop :=
  (∀ i ∈ I ∩ C, (T.run I i).card = 2) ∧ ∀ g ∈ C, g ∉ I → ∀ h, T.conflict.Adj g h → h ∈ I

/-- **Definition 2.2.** An allowed face: selected positions `I` with palettes `p i`. -/
structure IsFace (I : Finset E) (p : E → Palette) : Prop where
  /-- (i) adjacent selected positions carry complementary palettes. -/
  compl : ∀ i ∈ I, ∀ j ∈ I, T.conflict.Adj i j → p j = (p i).compl
  /-- (ii) at most one selected position on a triangle component. -/
  triangle : ∀ e, T.IsTriangleComponent (T.comp e) → (I ∩ T.comp e).card ≤ 1
  /-- (iii) on paths and even cycles runs have length one or two. -/
  pathOrEven : ∀ e, (¬ T.IsCycleComp e ∨ Even (T.comp e).card) →
    ∀ i ∈ I ∩ T.comp e, (T.run I i).card ≤ 2
  /-- (iii) the pattern `110110⋯` is excluded on even cycles. -/
  noPattern : ∀ e, T.IsCycleComp e → Even (T.comp e).card → ¬ T.Pattern110 I (T.comp e)
  /-- (iv) on an odd cycle of length `n = 2m+1 ≥ 5`: at most `m + 1` selected positions,
  runs of length at most three, at most one triple. -/
  odd : ∀ e, T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
    2 * (I ∩ T.comp e).card ≤ (T.comp e).card + 1 ∧
      (∀ i ∈ I ∩ T.comp e, (T.run I i).card ≤ 3) ∧
      ∀ i ∈ I ∩ T.comp e, ∀ j ∈ I ∩ T.comp e, (T.run I i).card = 3 → (T.run I j).card = 3 →
        T.run I i = T.run I j

/-- The family of classes `b_i ⊗ p_i + L`, `i ∈ I`. -/
def faceFamily (I : Finset E) (p : E → Palette) : I → Q G T := fun i ↦ cls G T i (p i)

/-- A basis face: an allowed face whose switch-column classes form a basis of `Q`. -/
def IsBasisFace (I : Finset E) (p : E → Palette) : Prop :=
  T.IsFace I p ∧ LinearIndependent F₂ (T.faceFamily I p) ∧
    Submodule.span F₂ (Set.range (T.faceFamily I p)) = ⊤

/-- A one-position gap of `I` between `i` and `j`: an unselected position adjacent to the two
distinct selected positions `i` and `j`. -/
def IsGap (I : Finset E) (g i j : E) : Prop :=
  g ∉ I ∧ i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ T.conflict.Adj g i ∧ T.conflict.Adj g j

/-- The conclusion of Lemma 2.3: the palettes at the two neighbours of a one-position gap are
not complementary. -/
def GapCondition (I : Finset E) (p : E → Palette) : Prop :=
  ∀ g i j, T.IsGap I g i j → p j ≠ (p i).compl

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
