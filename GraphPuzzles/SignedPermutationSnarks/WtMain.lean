module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# Lemma 3.1: perfect matchings from weights

For a vertex set `S`, every odd component `K` of `H - S` has boundary weight at least `d`, its
boundary edges end in `S`, and the total weight at `S` is `d * |S|`. So `H - S` has at most
`|S|` odd components, and Tutte's theorem gives a perfect matching.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Wt

open Finset

variable {V : Type} [Fintype V] {H : SimpleGraph V}

/-- The graph `H - S`. -/
abbrev del (H : SimpleGraph V) (S : Set V) :
    SimpleGraph ((⊤ : H.Subgraph).deleteVerts S).verts :=
  ((⊤ : H.Subgraph).deleteVerts S).coe

/-- The vertex set of a component of `H - S`, as a set of vertices of `H`. -/
noncomputable def compSet {S : Set V} (c : (del H S).ConnectedComponent) : Finset V :=
  (Set.toFinite (Subtype.val '' c.supp)).toFinset

lemma mem_compSet {S : Set V} {c : (del H S).ConnectedComponent} {v : V} :
    v ∈ compSet c ↔ ∃ h : v ∈ ((⊤ : H.Subgraph).deleteVerts S).verts,
      (del H S).connectedComponentMk ⟨v, h⟩ = c := by
  simp only [compSet, Set.Finite.mem_toFinset, Set.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right, SimpleGraph.ConnectedComponent.mem_supp_iff]

lemma card_compSet {S : Set V} (c : (del H S).ConnectedComponent) :
    (compSet c).card = c.supp.ncard := by
  rw [compSet, ← Set.ncard_eq_toFinset_card, Set.ncard_image_of_injective _
    Subtype.val_injective]

/-- An edge that leaves a component of `H - S` ends in `S`. -/
lemma mem_of_adj {S : Set V} {c : (del H S).ConnectedComponent} {a b : V}
    (ha : a ∈ compSet c) (hb : b ∉ compSet c) (hab : H.Adj a b) : b ∈ S := by
  by_contra hbS
  obtain ⟨ha', hc⟩ := mem_compSet.mp ha
  have hb' : b ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := by simp [hbS]
  refine hb (mem_compSet.mpr ⟨hb', ?_⟩)
  rw [← hc]
  refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
  have haS : a ∉ S := by simpa using ha'
  simp [haS, hbS, hab.symm]

lemma compSet_disjoint {S : Set V} {c c' : (del H S).ConnectedComponent} (h : c ≠ c') :
    Disjoint (compSet c) (compSet c') := by
  refine Finset.disjoint_left.mpr fun v hv hv' ↦ h ?_
  obtain ⟨_, h1⟩ := mem_compSet.mp hv
  obtain ⟨_, h2⟩ := mem_compSet.mp hv'
  exact h1.symm.trans h2

/-- **Lemma 3.1.** -/
theorem weightedStatement : WeightedStatement := by
  classical
  intro V _ _ H w d _ hd hsymm hpos hdeg hcut
  refine SimpleGraph.tutte.mpr fun S hS ↦ ?_
  unfold SimpleGraph.IsTutteViolator at hS
  let O := (Set.toFinite (del H S).oddComponents).toFinset
  let F := (Set.toFinite S).toFinset
  have hO : (del H S).oddComponents.ncard = O.card := Set.ncard_eq_toFinset_card _
  have hF : S.ncard = F.card := Set.ncard_eq_toFinset_card _
  have h1 : ∀ c ∈ O, d ≤ ∑ a ∈ compSet c, ∑ b ∈ F, w a b := by
    intro c hc
    have hodd : Odd (compSet c).card := by
      rw [card_compSet]
      simpa [O] using hc
    refine (hcut _ hodd).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    refine Finset.sum_le_sum_of_ne_zero fun b hb hne ↦ ?_
    have := mem_of_adj ha (Finset.mem_compl.mp hb) ((hpos a b).mp (Nat.pos_of_ne_zero hne))
    simpa [F] using this
  have h2 : O.card * d ≤ F.card * d := calc
    O.card * d ≤ ∑ c ∈ O, ∑ a ∈ compSet c, ∑ b ∈ F, w a b := by
      simpa using Finset.card_nsmul_le_sum O _ d h1
    _ = ∑ a ∈ O.biUnion compSet, ∑ b ∈ F, w a b :=
      (Finset.sum_biUnion fun _ _ _ _ h ↦ compSet_disjoint h).symm
    _ ≤ ∑ a, ∑ b ∈ F, w a b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ b ∈ F, ∑ a, w b a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ hsymm a b
    _ = F.card * d := by simp [hdeg]
  have h3 := Nat.le_of_mul_le_mul_right h2 hd
  have h4 : S.ncard < (del H S).oddComponents.ncard := hS
  omega

end Wt
end SignedPermutationSnarks
end GraphPuzzles
