module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Even primitive strips with one label of ratio `1`

Lemma 6.8 of *Graph Puzzles V.8* (`S6SingletonStatement`) from its cases: the hypotheses are kept
by the reversal of a row and by the exchange of the rows, so by Lemma 6.4 it suffices to extend
the four quadruples whose rows are of type N or C.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Sgl

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {s : ι}

/-- The hypotheses of Lemma 6.8 are kept when the first row is reversed. -/
theorem primCtx_revA (h : T.S6PrimCtx s) : T.revA.S6PrimCtx s where
  isOne := ⟨T.mem_revA_α.mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i (T.mem_revA_α.mp hi)⟩
  even := by rw [Strip.revA_len]; exact h.even
  four := by rw [Strip.revA_len]; exact h.four
  prim := T.isPrimitive_revA_iff.mpr h.prim

/-- The hypotheses of Lemma 6.8 are kept when the second row is reversed. -/
theorem primCtx_revB (h : T.S6PrimCtx s) : T.revB.S6PrimCtx s where
  isOne := ⟨h.isOne.mem, h.isOne.one, h.isOne.neg⟩
  even := by rw [Strip.revB_len]; exact h.even
  four := by rw [Strip.revB_len]; exact h.four
  prim := T.isPrimitive_revB_iff.mpr h.prim

/-- The hypotheses of Lemma 6.8 are kept when the rows are exchanged. -/
theorem primCtx_swap (h : T.S6PrimCtx s) : T.swap.S6PrimCtx s where
  isOne := ⟨T.mem_swap_α.mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i (T.mem_swap_α.mp hi)⟩
  even := by rw [Strip.len_swap]; exact h.even
  four := by rw [Strip.len_swap]; exact h.four
  prim := T.isPrimitive_swap_iff.mpr h.prim

/-- The types of the rows are exchanged with the rows. -/
theorem ext_of_swap (hSym : SymmetryStatement) {nA nB : Bool} (h : T.swap.S6Ext nB nA) :
    T.S6Ext nA nB := by
  have h' := (hSym ι T.swap _ _ _ _ h).2.2.2.2
  rwa [Strip.swap_swap] at h'

/-- Two rows of type N. -/
theorem ext_NN (hNNa : S6NNaStatement) (hNNb : S6NNbStatement) (hSym : SymmetryStatement)
    (h : T.S6PrimCtx s) : T.S6Ext true true := by
  have h4 := h.four
  have hA : 0 < T.α.length := by unfold Strip.len at h4; omega
  have hB : 0 < T.β.length := by rw [← T.perm.length_eq]; exact hA
  have ha : T.α[0]? = some T.α[0] := List.getElem?_eq_getElem hA
  have hb : T.β[0]? = some T.β[0] := List.getElem?_eq_getElem hB
  by_cases hbs : T.β[0] = s
  · exact hNNb ι T s h (hb.trans (congrArg some hbs))
  by_cases has : T.α[0] = s
  · exact ext_of_swap hSym (hNNb ι T.swap s (primCtx_swap h) (ha.trans (congrArg some has)))
  exact hNNa ι T s _ _ h ha hb has hbs

/-- All quadruples whose rows are of type N or C extend. -/
theorem ext_all (hNNa : S6NNaStatement) (hNNb : S6NNbStatement) (hCC : S6CCStatement)
    (hNC : S6NCStatement) (hSym : SymmetryStatement) (h : T.S6PrimCtx s) (nA nB : Bool) :
    T.S6Ext nA nB := by
  cases nA <;> cases nB
  · exact hCC ι T s h
  · exact ext_of_swap hSym (hNC ι T.swap s (primCtx_swap h))
  · exact hNC ι T s h
  · exact ext_NN hNNa hNNb hSym h

/-- **Lemma 6.8.** -/
theorem s6SingletonStatement (hNormal : S6NormalStatement) (hNNa : S6NNaStatement)
    (hNNb : S6NNbStatement) (hCC : S6CCStatement) (hNC : S6NCStatement)
    (hSym : SymmetryStatement) : S6SingletonStatement := by
  intro ι _ T s h
  have key := fun (U : Strip ι) (hU : U.S6PrimCtx s) ↦ ext_all hNNa hNNb hCC hNC hSym hU
  exact hNormal ι T fun nA nB ↦ ⟨key _ h nA nB, key _ (primCtx_revA h) nA nB,
    key _ (primCtx_revB h) nA nB, key _ (primCtx_revB (primCtx_revA h)) nA nB⟩

end S6Sgl
end SignedPermutationSnarks
end GraphPuzzles
