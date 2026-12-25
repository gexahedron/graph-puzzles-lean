module

public import GraphPuzzles.EvenCycles.BridgePath4

@[expose] public section

/-!
# Lemma 5.1 (`lem:bridge-path`), part 5: the two attachment edges used in §6

If the bridge-block tree of `O = G - V(C)` is a path, two attachment edges `e_a = v_a u_a` and
`e_b = v_b u_b` with `u_a, u_b` in the two end blocks of the path (any two, if `O` is
bridgeless) have the property used in §6: every bridge of `O` separates `u_a` from `u_b`.
Attachment edges are given by their darts `d_a, d_b` at `v_a, v_b ∈ V(C)`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

theorem attach_pair (hcub : F.Cubic) (h3 : F.ThreeEC) {Z : Finset V} (hZv : Z ⊆ F.vs)
    (hZc : F.ICyc Z) (hOc : F.RConn (F.vs \ Z))
    (hno : ∀ X₁ X₂ X₃, F.IsSide (F.vs \ Z) X₁ → F.IsSide (F.vs \ Z) X₂ →
      F.IsSide (F.vs \ Z) X₃ → Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False) :
    ∃ da db : Dart V, da.1 ∈ Z ∧ db.1 ∈ Z ∧ da.1 ≠ db.1 ∧ (F.mate da).1 ∉ Z ∧
      (F.mate db).1 ∉ Z ∧
      ∀ X, F.IsSide (F.vs \ Z) X → ((F.mate da).1 ∈ X ↔ (F.mate db).1 ∉ X) := by
  have hout : ∀ z ∈ Z, ∃ i, (F.mate (z, i)).1 ∉ Z := by
    intro z hz
    have := dg_compl hZv (hZv hz); have := hZc.2.2 z hz
    obtain ⟨i, hi⟩ := dg_pos.mp (show 0 < F.dg (F.vs \ Z) z by omega)
    exact ⟨i, (Finset.mem_sdiff.mp hi).2⟩
  by_cases hside : ∃ X, F.IsSide (F.vs \ Z) X
  · obtain ⟨X, hX⟩ := hside
    obtain ⟨ℓ₁, -, hℓ₁, hℓ₁m⟩ := exists_leaf hX
    obtain ⟨ℓ₂, hℓ₂X, hℓ₂, hℓ₂m⟩ := exists_leaf hℓ₁.compl
    have e12 : Disjoint ℓ₁ ℓ₂ := Finset.disjoint_of_subset_right hℓ₂X Finset.disjoint_sdiff
    obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by norm_num) (side_to_Z hcub h3 hZv hZc.1 hℓ₁))
    obtain ⟨d₂, hd₂⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by norm_num) (side_to_Z hcub h3 hZv hZc.1 hℓ₂))
    obtain ⟨h11, h12⟩ := mem_drt.mp hd₁
    obtain ⟨h21, h22⟩ := mem_drt.mp hd₂
    have hd₁Z : d₁.1 ∉ Z := (Finset.mem_sdiff.mp (hℓ₁.1 h11)).2
    have hd₂Z : d₂.1 ∉ Z := (Finset.mem_sdiff.mp (hℓ₂.1 h21)).2
    refine ⟨F.mate d₁, F.mate d₂, h12, h22, fun h ↦ ?_, by rw [F.mate_mate]; exact hd₁Z,
      by rw [F.mate_mate]; exact hd₂Z, fun Y hY ↦ ?_⟩
    · have := out_inj hZv hZc.2.2 hd₁Z hd₂Z h12 h
      subst this
      exact Finset.disjoint_left.mp e12 h11 h21
    · rw [F.mate_mate, F.mate_mate]
      have t1 := tec_side (leaf_tec hOc hℓ₁ hℓ₁m) hY hℓ₁.1
      have t2 := tec_side (leaf_tec hOc hℓ₂ hℓ₂m) hY hℓ₂.1
      rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
      · exact (hno ℓ₁ ℓ₂ _ hℓ₁ hℓ₂ hY.compl e12
          (Finset.disjoint_of_subset_left t1 Finset.disjoint_sdiff)
          (Finset.disjoint_of_subset_left t2 Finset.disjoint_sdiff)).elim
      · exact ⟨fun _ h ↦ Finset.disjoint_left.mp t2 h21 h, fun _ ↦ t1 h11⟩
      · exact ⟨fun h ↦ absurd h (Finset.disjoint_left.mp t1 h11), fun h ↦ absurd (t2 h21) h⟩
      · exact (hno ℓ₁ ℓ₂ Y hℓ₁ hℓ₂ hY e12 t1 t2).elim
  · obtain ⟨z, hz⟩ := hZc.1
    obtain ⟨i, j, hij, hi, hj, -⟩ := two_nbrs (hZc.2.2 z hz)
    have hzz' : z ≠ (F.mate (z, i)).1 := (F.loopless (z, i) (hZv hz) (hcub _ (hZv hz))).symm
    obtain ⟨a, ha⟩ := hout z hz
    obtain ⟨b, hb⟩ := hout _ hi
    exact ⟨(z, a), ((F.mate (z, i)).1, b), hz, hi, hzz', ha, hb,
      fun X hX ↦ absurd ⟨X, hX⟩ hside⟩

/-- **Lemma 5.1**, in the form used in §6: an induced cycle `C = Z` with `O = G - V(C)`
nonempty and connected, and two attachment edges (darts `d_a, d_b` at distinct vertices of `C`)
whose ends `u_a, u_b` in `O` are separated by every bridge of `O`. -/
theorem lemma_5_1_attach (hcub : F.Cubic) (h3 : F.ThreeEC) (hs : F.Simple)
    (hn : 2 ≤ F.vs.card) :
    ∃ Z ⊆ F.vs, F.ICyc Z ∧ (F.vs \ Z).Nonempty ∧ F.RConn (F.vs \ Z) ∧
      ∃ da db : Dart V, da.1 ∈ Z ∧ db.1 ∈ Z ∧ da.1 ≠ db.1 ∧ (F.mate da).1 ∉ Z ∧
        (F.mate db).1 ∉ Z ∧
        ∀ X, F.IsSide (F.vs \ Z) X → ((F.mate da).1 ∈ X ↔ (F.mate db).1 ∉ X) := by
  obtain ⟨Z, hZv, hZc, hOne, hOc, hno⟩ := lemma_5_1 hcub h3 hs hn
  exact ⟨Z, hZv, hZc, hOne, hOc, attach_pair hcub h3 hZv hZc hOc hno⟩

end Frame

end GraphPuzzles.EvenCycles
