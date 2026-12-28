module

public import GraphPuzzles.BergeFulkersonPermutation.QuadChain

@[expose] public section

/-!
# Lane Quad: the four-label comparisons

`fourCmpAStatement`, `fourCmpBStatement`, `fourChainStatement`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ} {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

/-- Under the standing hypothesis the four-label trial fails. -/
theorem fails (h : Hyp F) (C : Conf F p q r s up1 up2 f1 f2) :
    ¬ Succeeds F.π (lm F p q r s) := by
  obtain ⟨i, s₁, s₂, l₁, l₂, hv, e⟩ := exists_global C
  rw [← e]
  exact h.2.2.2 i s₁ s₂ l₁ l₂ C.five hv

theorem num_ne (hF : FrameApi F) {j k : Fin n} (h : F.fd j ≠ F.fd k) : F.num j ≠ F.num k :=
  fun e ↦ h (by rw [← hF.lab_num j, e, hF.lab_num])

theorem inj_four {E : Fin 4 → ℕ} (h01 : E 0 ≠ E 1) (h02 : E 0 ≠ E 2) (h03 : E 0 ≠ E 3)
    (h12 : E 1 ≠ E 2) (h13 : E 1 ≠ E 3) (h23 : E 2 ≠ E 3) : Function.Injective E := by
  intro x y h
  fin_cases x <;> fin_cases y <;>
    first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

/-- The four-label comparison, order `0, 1, 2, 3`. -/
theorem fourCmpAStatement (hG : GenRealStatement) (hF : FrameStatement) : FourCmpAStatement := by
  intro n F hyp h5 h12 h23 ho1 hl1 ho3 ho2 hl2
  have hA := hF n F hyp.1 hyp.2.1
  have hodd := hyp.1
  have hlt : F.fdn 3 < n := hA.fd_lt _
  have h0 := hA.fdn_zero
  have C : Conf F 0 (F.fdn 1) (F.fdn 2) (F.fdn 3) false false 1 3 :=
    { api := hA, odd := hyp.1, five := h5, pq := by omega, qr := h12, rs := h23, sn := hlt.le
      sp := by omega, oddq := by omega, odds := ho2, fd2 := rfl, fd1 := rfl, fd3 := rfl
      ends := rfl, labs := Or.inl ⟨rfl, rfl⟩ }
  obtain ⟨a0, b0, c0⟩ := join_p C (k := 0) (Or.inl ⟨h0, by omega⟩)
  obtain ⟨a2, b2, c2⟩ := join_p C (k := 2) (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨a1, b1, c1⟩ := join_m C (k := 1) (Or.inl rfl) (Or.inl ⟨rfl, by omega⟩)
  obtain ⟨a3, b3, c3⟩ := join_m C (k := 3) (Or.inl rfl) (Or.inr ⟨rfl, by omega⟩)
  have h03 : F.p 0 ≠ F.m 3 := num_ne hA (by omega)
  refine ⟨b3, ?_⟩
  by_contra hcon
  refine fails hyp C (pair_succeeds hG C (by omega) (by
    simp only [len2, Bool.false_eq_true, ↓reduceIte]; omega) ![F.p 0, F.m 1, F.p 2, F.m 3]
    ?_ ?_ ?_ ?_)
  · intro l
    fin_cases l
    · exact ⟨b0, hA.p_lt 0⟩
    · exact ⟨b1, hA.m_lt 1⟩
    · exact ⟨b2, hA.p_lt 2⟩
    · exact ⟨b3, hA.m_lt 3⟩
  · exact inj_four (E := ![F.p 0, F.m 1, F.p 2, F.m 3]) (num_ne hA (by omega))
      (num_ne hA (by omega)) h03 (num_ne hA (by omega)) (num_ne hA (by omega))
      (num_ne hA (by omega))
  · intro l
    fin_cases l
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · change F.p 0 < F.m 3
    omega

/-- The four-label comparison, order `0, 3, 1, 2`. -/
theorem fourCmpBStatement (hG : GenRealStatement) (hF : FrameStatement) : FourCmpBStatement := by
  intro n F hyp h5 h31 h12 he3 ho1 hl1 ho2 hl2
  have hA := hF n F hyp.1 hyp.2.1
  have hodd := hyp.1
  have hlt : F.fdn 2 < n := hA.fd_lt _
  have h0 := hA.fdn_zero
  have hpos : F.fdn 3 ≠ 0 := by
    intro e
    have := (hA.lab_inj 3 0).1 (hA.fd_inj _ _ (e.trans h0.symm))
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have C : Conf F (F.fdn 3) (F.fdn 1) (F.fdn 2) n false true 1 3 :=
    { api := hA, odd := hyp.1, five := h5, pq := h31, qr := h12, rs := hlt, sn := le_rfl
      sp := by omega, oddq := ho1, odds := ho2, fd2 := rfl, fd1 := rfl, fd3 := rfl
      ends := rfl, labs := Or.inl ⟨rfl, rfl⟩ }
  obtain ⟨a3, b3, c3⟩ := join_p C (k := 3) (Or.inl ⟨rfl, by omega⟩)
  obtain ⟨a2, b2, c2⟩ := join_p C (k := 2) (Or.inr ⟨rfl, by omega⟩)
  obtain ⟨a1, b1, c1⟩ := join_m C (k := 1) (Or.inl rfl) (Or.inl ⟨rfl, by omega⟩)
  obtain ⟨a0, b0, c0⟩ := join_m C (k := 0) (Or.inr ⟨h0, rfl⟩) (Or.inr ⟨rfl, by omega⟩)
  have h03 : F.m 0 ≠ F.p 3 := num_ne hA (by omega)
  refine ⟨b3, ?_⟩
  by_contra hcon
  refine fails hyp C (pair_succeeds hG C (by omega) (by
    simp only [len2, ↓reduceIte]; omega) ![F.m 0, F.m 1, F.p 2, F.p 3] ?_ ?_ ?_ ?_)
  · intro l
    fin_cases l
    · exact ⟨b0, hA.m_lt 0⟩
    · exact ⟨b1, hA.m_lt 1⟩
    · exact ⟨b2, hA.p_lt 2⟩
    · exact ⟨b3, hA.p_lt 3⟩
  · exact inj_four (E := ![F.m 0, F.m 1, F.p 2, F.p 3]) (num_ne hA (by omega))
      (num_ne hA (by omega)) h03 (num_ne hA (by omega)) (num_ne hA (by omega))
      (num_ne hA (by omega))
  · intro l
    fin_cases l
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · change F.m 0 < F.p 3
    omega

/-- The four-label trial with one circuit, order `0, 2, 3, 1` with `3⁺ = 1`. -/
theorem fourChainStatement (hG : GenRealStatement) (hF : FrameStatement) :
    FourChainStatement := by
  intro n F hyp h5 h23 h31 ho hl
  have hA := hF n F hyp.1 hyp.2.1
  have hodd := hyp.1
  have hlt : F.fdn 1 < n := hA.fd_lt _
  have h0 := hA.fdn_zero
  have C : Conf F 0 (F.fdn 2) (F.fdn 3) (F.fdn 1) true false 3 1 :=
    { api := hA, odd := hyp.1, five := h5, pq := by omega, qr := h23, rs := by omega, sn := hlt.le
      sp := by omega, oddq := by omega, odds := by omega, fd2 := rfl, fd1 := rfl, fd3 := rfl
      ends := rfl, labs := Or.inr ⟨rfl, rfl⟩ }
  obtain ⟨a0, b0, c0⟩ := join_p C (k := 0) (Or.inl ⟨h0, by omega⟩)
  obtain ⟨a2, b2, c2⟩ := join_m C (k := 2) (Or.inl rfl) (Or.inl ⟨rfl, by omega⟩)
  have h02 : F.p 0 ≠ F.m 2 := num_ne hA (by omega)
  refine ⟨b2, ?_⟩
  by_contra hcon
  refine fails hyp C (chain_succeeds hG C ?_ ![F.p 0, F.m 2] ?_ c0 c2 ?_ ?_)
  · simp only [L1, L2, len2, Bool.false_eq_true, ↓reduceIte]; omega
  · intro l
    fin_cases l
    · exact ⟨b0, hA.p_lt 0⟩
    · exact ⟨b2, hA.m_lt 2⟩
  · rw [h31]
    refine dAdj_Eg true (by omega) ?_
    simp only [rval, vval]
    split_ifs <;> omega
  · change F.p 0 < F.m 2
    omega

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
