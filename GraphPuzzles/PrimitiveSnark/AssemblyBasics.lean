module

public import GraphPuzzles.PrimitiveSnark.Defs
public import GraphPuzzles.FinGraph.FinGraphBetween
public import GraphPuzzles.FinGraph.FinGraphSmallCycles

@[expose] public section

/-!
# Primitive snarks: elementary facts used in the assembly

* a `2`-connected graph without free ends is bridgeless;
* girth at least five implies simplicity;
* Lemma 2.3(iii): in a bicritical snark every edge cut with at least two vertices on each side
  has at least four edges (the proof of the paper: both poles are colourable by Lemma 2.3(ii),
  and a cut of at most three edges with colourable poles gives a colouring of the graph).
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

variable {G : FinGraph}

theorem TwoConnected.connected (h : TwoConnected G) : Connected G := h.1

theorem TwoConnected.two_lt_card (h : TwoConnected G) : 2 < G.Vs.card := h.2.1

/-- A side with at least two vertices of a `2`-connected graph is not cut off by a single
edge. -/
theorem TwoConnected.card_bd_ne_one_of_two_le (h : TwoConnected G)
    {X : Finset ℕ} (hX : X ⊆ G.Vs) (h2X : 2 ≤ X.card) (hY : (G.Vs \ X).Nonempty) :
    (G.bd X).card ≠ 1 := by
  intro h1
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
  have heb : e ∈ G.bd X := he ▸ Finset.mem_singleton_self e
  obtain ⟨i, hiX, hiX'⟩ := bd_side heb
  have heE : e ∈ G.Es := bd_subset X heb
  set u := G.ends e i with hu
  obtain ⟨v, hv⟩ := hY
  rw [Finset.mem_sdiff] at hv
  have hvu : v ≠ u := fun hvu ↦ hv.2 (hvu ▸ hiX)
  -- the subset `X.erase u` of `G.Vs.erase u`
  have hsub : X.erase u ⊆ G.Vs.erase u := Finset.erase_subset_erase u hX
  have hne : (X.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hiX]; omega
  have hneq : X.erase u ≠ G.Vs.erase u := by
    intro hEq
    have hv' : v ∈ G.Vs.erase u := Finset.mem_erase.mpr ⟨hvu, hv.1⟩
    rw [← hEq] at hv'
    exact hv.2 (Finset.mem_of_mem_erase hv')
  obtain ⟨f, hf, hcross⟩ := (h.2.2 u (hX hiX)).2 (X.erase u) hsub hne hneq
  rw [mem_edgesIn] at hf
  -- `f` crosses `X`, so it is the bridge `e`, which has the end `u`
  have hfb : f ∈ G.bd X := by
    rw [mem_bd]
    refine ⟨hf.1, fun hiff ↦ hcross ?_⟩
    have h0 := Finset.mem_erase.mp (hf.2 0)
    have h1 := Finset.mem_erase.mp (hf.2 1)
    simp only [Finset.mem_erase, h0.1, h1.1, ne_eq, not_false_eq_true, true_and]
    exact hiff
  rw [he, Finset.mem_singleton] at hfb
  subst hfb
  exact (Finset.mem_erase.mp (hf.2 i)).1 rfl

/-- **A `2`-connected graph without free ends is bridgeless.** -/
theorem TwoConnected.bridgeless (hcl : G.IsClosed) (h : TwoConnected G) : Bridgeless G := by
  intro X hX h1
  have hn := h.two_lt_card
  by_cases h2 : 2 ≤ X.card
  · have hY : (G.Vs \ X).Nonempty := by
      by_contra hY
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hY
      have : X = G.Vs := Finset.Subset.antisymm hX hY
      rw [this] at h1
      have : G.bd G.Vs = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
        rw [mem_bd] at he
        exact he.2 (iff_of_true (hcl e he.1 0) (hcl e he.1 1))
      rw [this] at h1; simp at h1
    exact h.card_bd_ne_one_of_two_le hX h2 hY h1
  · have hXc : X.card ≤ 1 := by omega
    have h2' : 2 ≤ (G.Vs \ X).card := by
      rw [Finset.card_sdiff_of_subset hX]; omega
    have hY : (G.Vs \ (G.Vs \ X)).Nonempty := by
      rw [Finset.sdiff_sdiff_eq_self hX]
      rw [← Finset.card_pos]
      rcases Nat.lt_or_ge 0 X.card with hpos | hzero
      · exact hpos
      · have : X = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this
        simp [FinGraph.bd] at h1
    exact h.card_bd_ne_one_of_two_le Finset.sdiff_subset h2' hY (by rwa [bd_compl hcl])

/-- **Girth at least five implies simplicity.** -/
theorem isSimple_of_girth5 (hcl : G.IsClosed) (hg : G.Girth5) : IsSimple G := by
  refine ⟨fun e he ↦ hg.no_loop he (hcl e he 0), fun e he f hf hef hpar ↦ ?_⟩
  have hab : G.ends e 0 ≠ G.ends e 1 := hg.no_loop he (hcl e he 0)
  rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact hg.no_two_cycle he hf hef hab (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨h0.symm, h1.symm⟩)
  · exact hg.no_two_cycle he hf hef hab (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h1.symm, h0.symm⟩)

/-- **Lemma 2.3(iii).** In a bicritical snark, every edge cut with at least two vertices on each
side has at least four edges. -/
theorem IsBicritical.four_le_card_bd (hcl : G.IsClosed) (hcub : G.IsCubic) (hnc : ¬ G.Colourable)
    (hb : G.IsBicritical) {S : Finset ℕ} (hS : S ⊆ G.Vs) (h2S : 2 ≤ S.card)
    (h2Y : 2 ≤ (G.Vs \ S).card) : 4 ≤ (G.bd S).card := by
  by_contra hlt
  push Not at hlt
  have hcS : (G.pole S).Colourable := hb.pole_colourable hS h2Y
  have hcY : (G.pole (G.Vs \ S)).Colourable := by
    apply hb.pole_colourable Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hS]; exact h2S
  exact hnc (colourable_of_small_cut hcl hcub hS (by omega) hcS hcY)

/-- A graph without free ends has empty boundary. -/
theorem bd_Vs_eq_empty (hcl : G.IsClosed) : G.bd G.Vs = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  rw [mem_bd] at he
  exact he.2 (iff_of_true (hcl e he.1 0) (hcl e he.1 1))

/-- A cubic graph has an even number of vertices. -/
theorem card_Vs_even (hG : IsCubicGraph G) : G.Vs.card % 2 = 0 := by
  have := card_bd_mod_two hG.2 (Finset.Subset.refl G.Vs)
  rw [bd_Vs_eq_empty hG.1] at this
  simpa using this.symm

/-- A graph isomorphic to a loopless graph is loopless. -/
theorem Iso.loopless {G' : FinGraph} (f : Iso G G') (hcl : G.IsClosed) (h : Loopless G') :
    Loopless G := by
  intro e he hloop
  have h0 := f.map_ends e he 0 (hcl e he 0)
  have h1 := f.map_ends e he 1 (hcl e he 1)
  rw [hloop] at h0
  apply h (f.fe e) (f.fe_mem e he)
  cases hb : f.flip e <;> simp only [hb, sw] at h0 h1 <;>
    first | exact h0.symm.trans h1 | exact (h0.symm.trans h1).symm

end PrimitiveSnark
end GraphPuzzles
