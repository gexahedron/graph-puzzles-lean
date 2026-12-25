module

public import GraphPuzzles.CompatibleDecompositions.Parity

@[expose] public section

/-!
# The space `Q = (W ⊗ D) / L` (Section 2 of the paper)

`L` is spanned by the columns `b_e ⊗ u` of the triangular positions.  The classes of the switch
columns `b_e ⊗ p` with `e` in one spanning tree and `p` a palette span `Q`; we prove this for
every edge set connecting all vertices.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (T : TransitionSystem G)

/-- A position is triangular if it lies in a triangle component of `Γ`. -/
def Triangular (e : E) : Prop := ∃ S, T.IsTriangleComponent S ∧ e ∈ S

/-- The subspace `L ⊆ W ⊗ D` spanned by `b_e ⊗ u`, `e` triangular. -/
def Lsp : Submodule F₂ (Mat V) :=
  Submodule.span F₂ {M | ∃ e, Triangular G T e ∧ M = swCol G e Palette.u}

theorem sum_u : ∑ γ : Fin 4, Palette.u γ = 0 := by decide

theorem Lsp_le_N : Lsp G T ≤ N V := by
  rw [Lsp, Submodule.span_le]
  rintro M ⟨e, -, rfl⟩
  exact swCol_mem_N G e sum_u

/-- `L` as a subspace of `N = W ⊗ D`. -/
def LN : Submodule F₂ (N V) := (Lsp G T).comap (N V).subtype

/-- The quotient space `Q = (W ⊗ D) / L`. -/
abbrev Q := N V ⧸ LN G T

/-- A switch column `b_e ⊗ p`, as an element of `W ⊗ D`. -/
def swN (e : E) (p : Palette) : N V := ⟨swCol G e (Palette.vec p), swCol_mem_N G e (Palette.sum_vec p)⟩

/-- The class `b_e ⊗ p + L ∈ Q`. -/
def cls (e : E) (p : Palette) : Q G T := (LN G T).mkQ (swN G e p)

/-- Paths in `S` give the vectors `𝐞_v + 𝐞_w` as sums of incidence vectors. -/
theorem single_add_single_mem_span {S : Finset E} {v₀ v : V} (h : JoinedBy G S v₀ v) :
    (Pi.single v 1 + Pi.single v₀ 1 : V → F₂) ∈
      Submodule.span F₂ (incVec G '' (S : Set E)) := by
  induction h with
  | refl =>
    have : (Pi.single v₀ 1 + Pi.single v₀ 1 : V → F₂) = 0 := by
      funext z; simp only [Pi.add_apply, F₂_add_self, Pi.zero_apply]
    rw [this]; exact Submodule.zero_mem _
  | tail _ hstep ih =>
    rename_i x y _
    obtain ⟨e, heS, hends⟩ := hstep
    have hinc : incVec G e = Pi.single x 1 + Pi.single y 1 := by
      rw [incVec_eq]
      rcases hends with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, h1]
      · rw [h0, h1, add_comm]
    have hmem : incVec G e ∈ Submodule.span F₂ (incVec G '' (S : Set E)) :=
      Submodule.subset_span ⟨e, heS, rfl⟩
    have : (Pi.single y 1 + Pi.single v₀ 1 : V → F₂) =
        (Pi.single x 1 + Pi.single v₀ 1) + incVec G e := by
      rw [hinc]
      funext z
      simp only [Pi.add_apply]
      have : ∀ a b c : F₂, b + c = (a + c) + (a + b) := by decide
      exact this _ _ _
    rw [this]
    exact Submodule.add_mem _ ih hmem

/-- An element of `N` that vanishes outside one row and one column is zero. -/
theorem eq_zero_of_mem_N_of_vanish {R : Mat V} (hR : R ∈ N V) (v₀ : V)
    (hvan : ∀ x δ, x ≠ v₀ → δ ≠ 3 → R x δ = 0) : R = 0 := by
  obtain ⟨hrow, hcol⟩ := hR
  have h1 : ∀ x, x ≠ v₀ → R x 3 = 0 := by
    intro x hx
    have := hrow x
    rwa [Finset.sum_eq_single 3 (fun δ _ hδ ↦ hvan x δ hx hδ) (by simp)] at this
  have h2 : ∀ δ, δ ≠ 3 → R v₀ δ = 0 := by
    intro δ hδ
    have := hcol δ
    rwa [Finset.sum_eq_single v₀ (fun x _ hx ↦ hvan x δ hx hδ) (by simp)] at this
  have h3 : R v₀ 3 = 0 := by
    have := hcol 3
    rwa [Finset.sum_eq_single v₀ (fun x _ hx ↦ h1 x hx) (by simp)] at this
  funext x δ
  by_cases hx : x = v₀
  · subst hx
    by_cases hδ : δ = 3
    · subst hδ; exact h3
    · exact h2 δ hδ
  · by_cases hδ : δ = 3
    · subst hδ; exact h1 x hx
    · exact hvan x δ hx hδ

/-- The switch columns of an edge set connecting all vertices span `W ⊗ D`. -/
theorem N_le_span_swCol {S : Finset E} (hS : ∀ u w, JoinedBy G S u w) :
    N V ≤ Submodule.span F₂ {M | ∃ e ∈ S, ∃ p : Palette, M = swCol G e (Palette.vec p)} := by
  intro M hM
  set A := Submodule.span F₂ {M | ∃ e ∈ S, ∃ p : Palette, M = swCol G e (Palette.vec p)}
  by_cases hV : IsEmpty V
  · have : M = 0 := funext fun v ↦ (hV.false v).elim
    rw [this]; exact A.zero_mem
  obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
  let g : V → Fin 4 → Mat V := fun v γ ↦
    tens (Pi.single v 1 + Pi.single v₀ 1) (Pi.single γ 1 + Pi.single 3 1)
  have hgA : ∀ v γ, γ ≠ 3 → g v γ ∈ A := by
    intro v γ hγ
    have hw := single_add_single_mem_span G (hS v₀ v)
    have hmap : (tensₗ.flip (Palette.vec (Palette.withLast γ hγ)))
        (Pi.single v 1 + Pi.single v₀ 1) = g v γ := by
      simp only [LinearMap.flip_apply, tensₗ_apply, Palette.vec_withLast, g]
    rw [← hmap]
    have := Submodule.mem_map_of_mem
      (f := tensₗ.flip (Palette.vec (Palette.withLast γ hγ))) hw
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, Palette.withLast γ hγ, rfl⟩
  have hgN : ∀ v γ, g v γ ∈ N V := by
    intro v γ
    apply tens_mem_N
    · simp [Finset.sum_add_distrib]
    · simp [Finset.sum_add_distrib]
  let sg : Mat V := ∑ v, ∑ γ ∈ Finset.univ.erase 3, M v γ • g v γ
  have hsgA : sg ∈ A := by
    apply Submodule.sum_mem; intro v _
    apply Submodule.sum_mem; intro γ hγ
    exact Submodule.smul_mem _ _ (hgA v γ (Finset.ne_of_mem_erase hγ))
  have hsgN : sg ∈ N V := by
    apply Submodule.sum_mem; intro v _
    apply Submodule.sum_mem; intro γ _
    exact Submodule.smul_mem _ _ (hgN v γ)
  have hR : M + sg = 0 := by
    apply eq_zero_of_mem_N_of_vanish (Submodule.add_mem _ hM hsgN) v₀
    intro x δ hx hδ
    have hsg : sg x δ = M x δ := by
      simp only [sg, Finset.sum_apply, Pi.smul_apply, g, tens, smul_eq_mul, Pi.add_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single δ]
        · simp [hx, hδ]
        · intro γ _ hγ
          simp [hx, hδ, Ne.symm hγ]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hδ, Finset.mem_univ _⟩)).elim
      · intro v _ hv
        apply Finset.sum_eq_zero
        intro γ _
        simp [Pi.single_apply, hx, Ne.symm hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Pi.add_apply, hsg, F₂_add_self]
  have : M = sg := by
    have h := congrArg (· + sg) hR
    simp only [zero_add, add_assoc] at h
    rw [← h]
    funext x δ
    simp
  rw [this]
  exact hsgA

/-- **The classes of the switch columns at an edge set connecting all vertices span `Q`.**
(In the paper: for each spanning tree `T_t`, the classes `b_e ⊗ p + L`, `e ∈ E(T_t)`, span
`Q`.) -/
theorem span_cls_eq_top {S : Finset E} (hS : ∀ u w, JoinedBy G S u w) :
    Submodule.span F₂ {q | ∃ e ∈ S, ∃ p : Palette, q = cls G T e p} = ⊤ := by
  have hN : Submodule.span F₂ {x : N V | ∃ e ∈ S, ∃ p : Palette, x = swN G e p} = ⊤ := by
    apply Submodule.map_injective_of_injective (N V).injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, ⟨e, he, p, rfl⟩, rfl⟩
      exact (swN G e p).2
    · refine (N_le_span_swCol G hS).trans (Submodule.span_mono ?_)
      rintro _ ⟨e, he, p, rfl⟩
      exact ⟨swN G e p, ⟨e, he, p, rfl⟩, rfl⟩
  have := congrArg (Submodule.map (LN G T).mkQ) hN
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_mkQ] at this
  rw [← this]
  congr 1
  ext q
  constructor
  · rintro ⟨e, he, p, rfl⟩
    exact ⟨swN G e p, ⟨e, he, p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he, p, rfl⟩, rfl⟩
    exact ⟨e, he, p, rfl⟩

end CompatibleDecompositions
end GraphPuzzles
