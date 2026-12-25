module

public import GraphPuzzles.CompatibleDecompositions.TriTrans

@[expose] public section

/-!
# Lemma 2.4 in the paper's form: one triangle component, one translation

For a triangle component `Δ` (positions `S`) put `L_Δ = span {b_e ⊗ u : e ∈ S} ⊆ L`.  For
every proper colouring `c` of `Γ` and every `w ∈ L_Δ` there is a single `t ∈ F₂²` such that
translating the colours on `Δ` by `t` gives a proper colouring `c'` with `M(c') = M(c) + w`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

theorem cadd_zero (a : Fin 4) : cadd a 0 = a := by revert a; decide

theorem cadd_assoc (a s t : Fin 4) : cadd (cadd a s) t = cadd a (cadd s t) := by
  revert a s t; decide

theorem transl_zero (c : E → Fin 4) (S : Finset E) : transl c S 0 = c := by
  funext e; simp only [transl]; split_ifs <;> simp [cadd_zero]

theorem transl_transl (c : E → Fin 4) (S : Finset E) (s t : Fin 4) :
    transl (transl c S s) S t = transl c S (cadd s t) := by
  funext e; simp only [transl]; split_ifs <;> simp [cadd_assoc]

/-- `L_Δ = span {b_e ⊗ u : e ∈ V(Δ)}`. -/
def LDelta (S : Finset E) : Submodule F₂ (Mat V) :=
  Submodule.span F₂ {M | ∃ e ∈ S, M = swCol G e Palette.u}

theorem LDelta_le_Lsp {S : Finset E} (hS : T.IsTriangleComponent S) :
    LDelta (G := G) S ≤ Lsp G T := by
  apply Submodule.span_mono
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, ⟨S, hS, he⟩, rfl⟩

/-- **Lemma 2.4** (`lem:tri-trans`), in the paper's form.  Let `c` be a proper colouring of
`Γ` and `Δ` a triangle component.  For every `w ∈ L_Δ` there is `t ∈ F₂²` such that the
translation of the colours on `Δ` by `t` is proper and changes `M(c)` by `w`. -/
theorem tri_trans {S : Finset E} (hS : T.IsTriangleComponent S) {w : Mat V}
    (hw : w ∈ LDelta (G := G) S) :
    ∀ c : E → Fin 4, ProperColouring T c →
      ∃ t : Fin 4, ProperColouring T (transl c S t) ∧
        parityMat G (transl c S t) = parityMat G c + w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨e, heS, rfl⟩ := hw
    intro c hc
    obtain ⟨m, rfl⟩ : ∃ m, hS.triangle.e m = e := by
      rw [← hS.triangle.image_eq] at heS
      simpa using heS
    exact ⟨_, T.tri_trans_core hS hc m⟩
  | zero =>
    intro c hc
    exact ⟨0, by rw [transl_zero]; exact hc, by rw [transl_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    intro c hc
    obtain ⟨s, hs, h₁⟩ := hx c hc
    obtain ⟨t, ht, h₂⟩ := hy _ hs
    rw [transl_transl] at ht h₂
    exact ⟨cadd s t, ht, by rw [h₂, h₁, add_assoc]⟩
  | smul a x _ hx =>
    intro c hc
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨0, by rw [transl_zero]; exact hc, by rw [transl_zero, zero_smul, add_zero]⟩
    · simpa using hx c hc

end CompatibleDecompositions
end GraphPuzzles
