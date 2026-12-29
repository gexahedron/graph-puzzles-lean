module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The components of `Θ - S` form a partition
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Cnt

open TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

theorem adj_symm {x y : TV ι} (h : Θ.Adj x y) : Θ.Adj y x := Or.symm h

theorem mem_comps {S K : Finset (TV ι)} : K ∈ Θ.comps S ↔ Θ.IsComp S K := by
  classical
  simp only [comps, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.2.1

theorem comp_eq_of_mem {S K K' : Finset (TV ι)} (h : Θ.IsComp S K) (h' : Θ.IsComp S K')
    {x : TV ι} (hx : x ∈ K) (hx' : x ∈ K') : K = K' := by
  have h1 : K ∩ K' = K := h.2.2.2 _ Finset.inter_subset_left ⟨x, by simp [hx, hx']⟩
    fun a ha b hb hab ↦ Finset.mem_inter.2
      ⟨hb, h'.2.2.1 a (Finset.mem_inter.1 ha).2 b (h.2.1 hb) hab⟩
  have h2 : K ∩ K' = K' := h'.2.2.2 _ Finset.inter_subset_right ⟨x, by simp [hx, hx']⟩
    fun a ha b hb hab ↦ Finset.mem_inter.2
      ⟨h.2.2.1 a (Finset.mem_inter.1 ha).1 b (h'.2.1 hb) hab, hb⟩
  exact h1.symm.trans h2

theorem exists_comp {S : Finset (TV ι)} {x : TV ι} (hx : x ∈ Θ.verts \ S) :
    ∃ K, Θ.IsComp S K ∧ x ∈ K := by
  classical
  let P : Finset (TV ι) → Prop := fun L ↦ x ∈ L ∧ L ⊆ Θ.verts \ S ∧
    ∀ a ∈ L, ∀ b ∈ Θ.verts \ S, Θ.Adj a b → b ∈ L
  have hP : ∃ L, P L := ⟨Θ.verts \ S, hx, subset_rfl, fun _ _ b hb _ ↦ hb⟩
  obtain ⟨K, hK, hmin⟩ : ∃ K, P K ∧ ∀ L, P L → K.card ≤ L.card := by
    have he : ∃ n, ∃ L, P L ∧ L.card = n := hP.elim fun L h ↦ ⟨_, L, h, rfl⟩
    obtain ⟨K, hK, hc⟩ := Nat.find_spec he
    exact ⟨K, hK, fun L hL ↦ hc ▸ Nat.find_min' he ⟨L, hL, rfl⟩⟩
  refine ⟨K, ⟨⟨x, hK.1⟩, hK.2.1, hK.2.2, fun L hL hne hcl ↦ ?_⟩, hK.1⟩
  by_cases hxL : x ∈ L
  · exact Finset.eq_of_subset_of_card_le hL (hmin L ⟨hxL, hL.trans hK.2.1,
      fun a ha b hb hab ↦ hcl a ha b (hK.2.2 a (hL ha) b hb hab) hab⟩)
  · exfalso
    have h := hmin (K \ L) ⟨Finset.mem_sdiff.2 ⟨hK.1, hxL⟩, Finset.sdiff_subset.trans hK.2.1,
      fun a ha b hb hab ↦ by
        have ha' := Finset.mem_sdiff.1 ha
        exact Finset.mem_sdiff.2 ⟨hK.2.2 a ha'.1 b hb hab, fun hbL ↦
          ha'.2 (hcl b hbL a ha'.1 (adj_symm Θ hab))⟩⟩
    have h2 := Finset.card_lt_card (Finset.sdiff_ssubset hL hne)
    omega

/-- A sum over all components is a sum over `Θ - S`. -/
theorem sum_comps (S : Finset (TV ι)) (h : TV ι → ℕ) :
    ∑ K ∈ Θ.comps S, ∑ x ∈ K, h x = ∑ x ∈ Θ.verts \ S, h x := by
  classical
  rw [← Finset.sum_biUnion (s := Θ.comps S) (t := fun K ↦ K)]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_biUnion, mem_comps]
    constructor
    · rintro ⟨K, hK, hx⟩
      exact hK.2.1 hx
    · exact fun hx ↦ exists_comp Θ hx
  · intro K hK K' hK' hne
    refine Finset.disjoint_left.2 fun x hx hx' ↦ hne ?_
    exact comp_eq_of_mem Θ ((mem_comps Θ).1 hK) ((mem_comps Θ).1 hK') hx hx'

end S9Cnt
end SignedPermutationSnarks
end GraphPuzzles
