module

public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: two examples

Two unconditional consequences of Lemma 2.1 that test the definitions: the Petersen graph is not
Pfaffian, and the prism is.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Examples

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

/-- The arrangement of the Petersen graph: the label `i` has the slot `2 i` on the row `B`. -/
def petersen : Equiv.Perm (Fin 5) :=
  ⟨![0, 2, 4, 1, 3], ![0, 3, 1, 4, 2], by decide, by decide⟩

/-- With five labels, an odd number of inversions on the set of all labels violates the sign
rule. -/
theorem not_signRule {π : Equiv.Perm (Fin 5)} (hi : inv π Finset.univ % 2 = 1) :
    ¬ SignRule π := by
  intro h
  have h1 := h Finset.univ (Assemble.isSupport_univ (by decide) π)
  rw [hi] at h1
  revert h1
  decide

/-- The Petersen graph is not Pfaffian. -/
theorem petersen_not_pfaffian : ¬ IsPfaffian (permGraph petersen) := by
  intro hP
  rcases sign 5 petersen (by decide) (by decide) hP with h | h | h | h
  · exact not_signRule (by decide) h
  · exact not_signRule (by decide) h
  · exact not_signRule (by decide) h
  · exact not_signRule (by decide) h

/-- The arrangement of the Petersen graph has no common link. -/
theorem petersen_noCommon : NoCommonAdjacency petersen := by
  unfold NoCommonAdjacency
  decide

/-- The sign rule for the prism, the two rims being directed oppositely. -/
theorem prism_signRule : SignRule (Fin.revPerm : Equiv.Perm (Fin 3)) := by
  unfold SignRule IsSupport AltRow inv
  decide

/-- The prism is Pfaffian. -/
theorem prism_pfaffian : IsPfaffian (permGraph (Fin.revPerm : Equiv.Perm (Fin 3))) :=
  ⟨_, signConverse 3 _ (by decide) (by decide) prism_signRule⟩

end Examples
end PfaffianPermutation
end GraphPuzzles
