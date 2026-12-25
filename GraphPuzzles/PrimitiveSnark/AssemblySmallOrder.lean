module

public import GraphPuzzles.PrimitiveSnark.AssemblyBasics

@[expose] public section

/-!
# Primitive snarks: bicritical snarks have at least six vertices

Used for Lemma 2.3(i) (girth at least five, which the project's
`IsBicritical.girth5` proves for graphs with at least six vertices). A bicritical snark with more
than two vertices has no loops, and every pair of its vertices is joined by at most one edge when
it has four vertices (Lemma 2.3(iii)); a cubic graph on four vertices with these properties is
`K₄`, which is colourable: identify the vertices with the four elements of `F₂ × F₂` and give the
edge `uv` the colour `u + v`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

variable {G : FinGraph}

/-- A bicritical snark with at least three vertices has no loops. -/
theorem IsBicritical.loopless (hcl : G.IsClosed) (hb : G.IsBicritical) (h3 : 3 ≤ G.Vs.card) :
    Loopless G := by
  intro e he hloop
  have hv : G.ends e 0 ∈ G.Vs := hcl e he 0
  have h2 : 1 < (G.Vs.erase (G.ends e 0)).card := by
    rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_erase] at hx hy
  have hcol := hb x hx.2 y hy.2 hxy
  refine not_colourable_of_loop (X := G.Vs \ {x, y}) he ?_ hloop hcol
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hv, fun h ↦ h.elim (fun h ↦ hx.1 h.symm) (fun h ↦ hy.1 h.symm)⟩

theorem color_add_eq_zero {a b : Color} (h : a + b = 0) : a = b := by
  revert a b; decide

theorem fin2_eq_or_rev : ∀ l k : Fin 2, l = k ∨ l = Fin.rev k := by decide

theorem fin2_eq_rev_of_ne : ∀ i j : Fin 2, i ≠ j → j = Fin.rev i := by decide

/-- A loopless cubic graph on four vertices in which no two vertices are joined by two edges is
colourable. -/
theorem colourable_of_card_four (hcl : G.IsClosed) (h4 : G.Vs.card = 4) (hloop : Loopless G)
    (hpair : ∀ x ∈ G.Vs, ∀ y ∈ G.Vs, x ≠ y → (G.edgesIn {x, y}).card ≤ 1) : G.Colourable := by
  classical
  have hcard : Fintype.card G.Vs = Fintype.card Color := by
    rw [Fintype.card_coe, h4]; rfl
  let E : G.Vs ≃ Color := Fintype.equivOfCardEq hcard
  let φ : ℕ → Color := fun v ↦ if h : v ∈ G.Vs then E ⟨v, h⟩ else 0
  have hφ : ∀ u ∈ G.Vs, ∀ w ∈ G.Vs, φ u = φ w → u = w := by
    intro u hu w hw h
    simp only [φ, dite_eq_left hu, dite_eq_left hw] at h
    exact congrArg Subtype.val (E.injective h)
  have hends : ∀ e ∈ G.Es, ∀ i : Fin 2,
      φ (G.ends e 0) + φ (G.ends e 1) = φ (G.ends e i) + φ (G.ends e (Fin.rev i)) := by
    intro e _ i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact add_comm _ _
  refine ⟨fun e ↦ φ (G.ends e 0) + φ (G.ends e 1), fun e he h0 ↦ ?_, ?_⟩
  · exact hloop e he (hφ _ (hcl e he 0) _ (hcl e he 1) (color_add_eq_zero h0))
  · rintro v hv ⟨e, i⟩ h₁ ⟨f, j⟩ h₂ heq
    rw [mem_halfEdgesIn] at h₁ h₂
    obtain ⟨he, hei⟩ := h₁
    obtain ⟨hf, hfj⟩ := h₂
    simp only at hei hfj heq he hf
    rw [hends e he i, hends f hf j, hei, hfj] at heq
    have hu := hφ _ (hcl e he _) _ (hcl f hf _) (add_left_cancel heq)
    -- both `e` and `f` join `v` and `u`
    have hne : ∀ g ∈ G.Es, ∀ k : Fin 2, G.ends g k ≠ G.ends g (Fin.rev k) := by
      intro g hg k hk
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact hloop g hg hk
      · exact hloop g hg hk.symm
    have hvu : v ≠ G.ends e (Fin.rev i) := fun h ↦ hne e he i (hei.trans h)
    have hmem : ∀ g ∈ G.Es, ∀ k : Fin 2, G.ends g k = v →
        G.ends g (Fin.rev k) = G.ends e (Fin.rev i) → g ∈ G.edgesIn {v, G.ends e (Fin.rev i)} := by
      intro g hg k hk hk'
      rw [mem_edgesIn]
      refine ⟨hg, fun l ↦ ?_⟩
      rcases fin2_eq_or_rev l k with rfl | rfl
      · rw [hk]; exact Finset.mem_insert_self _ _
      · rw [hk']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hef : e = f := by
      by_contra hef
      have h1 := hmem e he i hei rfl
      have h2 := hmem f hf j hfj hu.symm
      have := hpair v hv _ (hcl e he _) hvu
      have h2le := Finset.card_le_card (s := {e, f})
        (t := G.edgesIn {v, G.ends e (Fin.rev i)}) (by
          intro g hg
          rw [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl <;> assumption)
      rw [Finset.card_pair hef] at h2le
      omega
    subst hef
    have hij : i = j := by
      by_contra hij
      have : j = Fin.rev i := fin2_eq_rev_of_ne i j hij
      exact hne e he i (hei.trans (this ▸ hfj).symm)
    rw [hij]

/-- **A bicritical snark with more than two vertices has at least six vertices.** -/
theorem IsBicritical.six_le_card (hcl : G.IsClosed) (hcub : G.IsCubic) (hnc : ¬ G.Colourable)
    (hb : G.IsBicritical) (h3 : 3 ≤ G.Vs.card) : 6 ≤ G.Vs.card := by
  have heven := card_Vs_even (G := G) ⟨hcl, hcub⟩
  by_contra hlt
  have h4 : G.Vs.card = 4 := by omega
  refine hnc (colourable_of_card_four hcl h4 (IsBicritical.loopless hcl hb h3) fun x hx y hy hxy ↦ ?_)
  have hS : ({x, y} : Finset ℕ) ⊆ G.Vs := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hc2 : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
  have hY : (G.Vs \ {x, y}).card = 2 := by rw [Finset.card_sdiff_of_subset hS]; omega
  have h4bd := IsBicritical.four_le_card_bd hcl hcub hnc hb hS (by omega) (by omega)
  have h3c := three_mul_card_eq hcub hS
  omega

end PrimitiveSnark
end GraphPuzzles
