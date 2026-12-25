module

public import GraphPuzzles.EvenCycles.BridgePath5

@[expose] public section

/-!
# Lemma 7.1, part 6: sides of bridges and the bridge-block tree

Facts about the sides of the bridges of a connected set `O` (`IsSide O X`), used to read the
bridge-block tree `Θ` of `O` off the family of all sides, without building the tree:

* `side_cross`: two sides are nested, disjoint, or cover `O` (sides of a tree are laminar up to
  complements);
* `side_rconn`: a side is connected;
* `leaf_disj`: distinct leaves (minimal sides) are disjoint;
* `NoTwo O P`: no two disjoint sides inside `P`. The union of the bridge-blocks of the pendant
  path `Π(ℓ)` of a leaf `ℓ` is the largest side containing `ℓ` with this property;
  `pend_disj`: such sides for three pairwise disjoint leaves are pairwise disjoint;
* `tec_compl_side`: deleting a side `P` of `O = G - V(C)` leaves a connected bridgeless graph
  `B' = G - P` (the enlargement `B'` of the proof of Lemma 5.1, for `P = V(Π(ℓ*))`);
* `six_le_card`: three pairwise disjoint sides force `|V(C)| ≥ 6`;
* `md2_eq_icyc`, `leaf_md2`, `icyc_of_sum`: counting facts for the cycles.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The four quadrants of two subsets `X, Y` of `O`. -/
theorem quad {O X Y : Finset V} (hXO : X ⊆ O) (hYO : Y ⊆ O) :
    X = X ∩ Y ∪ X \ Y ∧ Y = X ∩ Y ∪ Y \ X ∧ O \ X = Y \ X ∪ O \ (X ∪ Y) ∧
      O \ Y = X \ Y ∪ O \ (X ∪ Y) ∧
      O \ (X ∩ Y) = X \ Y ∪ (Y \ X ∪ O \ (X ∪ Y)) ∧
      O \ (X \ Y) = X ∩ Y ∪ (Y \ X ∪ O \ (X ∪ Y)) ∧
      O \ (Y \ X) = X ∩ Y ∪ (X \ Y ∪ O \ (X ∪ Y)) ∧
      O \ (O \ (X ∪ Y)) = X ∩ Y ∪ (X \ Y ∪ Y \ X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext z
    have h1 := @hXO z
    have h2 := @hYO z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : z ∈ X <;> by_cases hy : z ∈ Y <;> by_cases ho : z ∈ O <;> simp_all

/-- **Sides cross nowhere.** Two sides of bridges of a connected set are nested, disjoint, or
cover it. -/
theorem side_cross {O X Y : Finset V} (hO : F.RConn O) (hX : F.IsSide O X) (hY : F.IsSide O Y) :
    X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y ∨ X ∪ Y = O := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hXO := hX.1
  have hYO := hY.1
  have hA : (X ∩ Y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp h3
  have hB : (X \ Y).Nonempty := Finset.sdiff_nonempty.mpr h1
  have hC : (Y \ X).Nonempty := Finset.sdiff_nonempty.mpr h2
  have hD : (O \ (X ∪ Y)).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro h
    exact h4 (Finset.Subset.antisymm (Finset.union_subset hXO hYO) h)
  obtain ⟨eX, eY, eOX, eOY, eOA, eOB, eOC, eOD⟩ := quad hXO hYO
  set A := X ∩ Y
  set B := X \ Y
  set C := Y \ X
  set D := O \ (X ∪ Y)
  have mA : ∀ z, z ∈ A ↔ z ∈ X ∧ z ∈ Y := fun z => Finset.mem_inter
  have mB : ∀ z, z ∈ B ↔ z ∈ X ∧ z ∉ Y := fun z => Finset.mem_sdiff
  have mC : ∀ z, z ∈ C ↔ z ∈ Y ∧ z ∉ X := fun z => Finset.mem_sdiff
  have mD : ∀ z, z ∈ D ↔ z ∈ O ∧ ¬ (z ∈ X ∨ z ∈ Y) := fun z => by
    simp only [D, Finset.mem_sdiff, Finset.mem_union]
  have dis : ∀ P Q : Finset V, (∀ z, z ∈ P → z ∈ Q → False) → Disjoint P Q :=
    fun P Q h => Finset.disjoint_left.mpr fun z hp hq => h z hp hq
  have dAB : Disjoint A B := dis _ _ fun z h h' => by rw [mA] at h; rw [mB] at h'; tauto
  have dAC : Disjoint A C := dis _ _ fun z h h' => by rw [mA] at h; rw [mC] at h'; tauto
  have dAD : Disjoint A D := dis _ _ fun z h h' => by rw [mA] at h; rw [mD] at h'; tauto
  have dBC : Disjoint B C := dis _ _ fun z h h' => by rw [mB] at h; rw [mC] at h'; tauto
  have dBD : Disjoint B D := dis _ _ fun z h h' => by rw [mB] at h; rw [mD] at h'; tauto
  have dCD : Disjoint C D := dis _ _ fun z h h' => by rw [mC] at h; rw [mD] at h'; tauto
  have conn : ∀ P : Finset V, P ⊆ O → P.Nonempty → (∃ z ∈ O, z ∉ P) →
      1 ≤ (F.drt P (O \ P)).card := by
    intro P hP hne ⟨z, hz, hzP⟩
    exact Finset.card_pos.mpr (hO P hP hne fun h => hzP (h ▸ hz))
  have nA : ∃ z ∈ O, z ∉ A := by
    obtain ⟨z, hz⟩ := hB; exact ⟨z, hXO (Finset.mem_sdiff.mp hz).1, Finset.disjoint_right.mp dAB hz⟩
  have nB : ∃ z ∈ O, z ∉ B := by
    obtain ⟨z, hz⟩ := hA; exact ⟨z, hXO (Finset.mem_inter.mp hz).1, Finset.disjoint_left.mp dAB hz⟩
  have nC : ∃ z ∈ O, z ∉ C := by
    obtain ⟨z, hz⟩ := hA; exact ⟨z, hXO (Finset.mem_inter.mp hz).1, Finset.disjoint_left.mp dAC hz⟩
  have nD : ∃ z ∈ O, z ∉ D := by
    obtain ⟨z, hz⟩ := hA; exact ⟨z, hXO (Finset.mem_inter.mp hz).1, Finset.disjoint_left.mp dAD hz⟩
  have cA := conn A (Finset.inter_subset_left.trans hXO) hA nA
  have cB := conn B (Finset.sdiff_subset.trans hXO) hB nB
  have cC := conn C (Finset.sdiff_subset.trans hYO) hC nC
  have cD := conn D Finset.sdiff_subset hD nD
  have kX := hX.2.2
  have kY := hY.2.2
  rw [eOX, eX, drt_union_left dAB, drt_union_right _ dCD, drt_union_right _ dCD] at kX
  rw [eOY, eY, drt_union_left dAC, drt_union_right _ dBD, drt_union_right _ dBD] at kY
  rw [eOA, drt_union_right _ (Finset.disjoint_union_right.mpr ⟨dBC, dBD⟩),
    drt_union_right _ dCD] at cA
  rw [eOB, drt_union_right _ (Finset.disjoint_union_right.mpr ⟨dAC, dAD⟩),
    drt_union_right _ dCD] at cB
  rw [eOC, drt_union_right _ (Finset.disjoint_union_right.mpr ⟨dAB, dAD⟩),
    drt_union_right _ dBD] at cC
  rw [eOD, drt_union_right _ (Finset.disjoint_union_right.mpr ⟨dAB, dAC⟩),
    drt_union_right _ dBC] at cD
  have s1 := card_drt_comm (F := F) B A
  have s2 := card_drt_comm (F := F) C A
  have s3 := card_drt_comm (F := F) C B
  have s4 := card_drt_comm (F := F) D A
  have s5 := card_drt_comm (F := F) D B
  have s6 := card_drt_comm (F := F) D C
  omega

/-- A side of a bridge of a connected set is connected. -/
theorem side_rconn {O X : Finset V} (hO : F.RConn O) (hX : F.IsSide O X) : F.RConn X := by
  have := hO.sdiff_side Finset.sdiff_subset ((card_drt_compl hX.1).trans hX.2.2)
  rwa [Finset.sdiff_sdiff_eq_self hX.1] at this

variable (F) in
/-- A leaf of the bridge-block tree: a minimal side. -/
def IsLeaf (O ℓ : Finset V) : Prop := F.IsSide O ℓ ∧ ∀ Y ⊆ ℓ, F.IsSide O Y → Y = ℓ

/-- Distinct leaves are disjoint. -/
theorem leaf_disj {O ℓ ℓ' : Finset V} (hO : F.RConn O) (h : F.IsLeaf O ℓ) (h' : F.IsLeaf O ℓ')
    (hne : ℓ ≠ ℓ') : Disjoint ℓ ℓ' := by
  rcases side_cross hO h.1 h'.1 with h1 | h1 | h1 | h1
  · exact absurd (h'.2 ℓ h1 h.1) hne
  · exact absurd (h.2 ℓ' h1 h'.1).symm hne
  · exact h1
  · have hsub : O \ ℓ ⊆ ℓ' := fun z hz => by
      obtain ⟨hzO, hzl⟩ := Finset.mem_sdiff.mp hz
      rw [← h1] at hzO
      rcases Finset.mem_union.mp hzO with h2 | h2
      · exact absurd h2 hzl
      · exact h2
    have := h'.2 _ hsub h.1.compl
    rw [← this]; exact Finset.disjoint_sdiff

variable (F) in
/-- No two disjoint sides inside `P`. -/
def NoTwo (O P : Finset V) : Prop :=
  ∀ A B, F.IsSide O A → F.IsSide O B → A ⊆ P → B ⊆ P → ¬ Disjoint A B

/-- A leaf has no two disjoint sides inside it. -/
theorem IsLeaf.noTwo {O ℓ : Finset V} (h : F.IsLeaf O ℓ) : F.NoTwo O ℓ := by
  intro A B hA hB hAℓ hBℓ hd
  rw [h.2 A hAℓ hA, h.2 B hBℓ hB] at hd
  obtain ⟨z, hz⟩ := h.1.2.1
  exact Finset.disjoint_left.mp hd hz hz

/-- **Pendant paths are disjoint.** Sides without two disjoint sides inside them, around two of
three pairwise disjoint sides, are disjoint. -/
theorem pend_disj {O ℓ₁ ℓ₂ ℓ₃ P₁ P₂ : Finset V} (hO : F.RConn O)
    (h1 : F.IsSide O ℓ₁) (h2 : F.IsSide O ℓ₂) (h3 : F.IsSide O ℓ₃)
    (d12 : Disjoint ℓ₁ ℓ₂) (d13 : Disjoint ℓ₁ ℓ₃) (d23 : Disjoint ℓ₂ ℓ₃)
    (hP1 : F.IsSide O P₁) (hP2 : F.IsSide O P₂) (s1 : ℓ₁ ⊆ P₁) (s2 : ℓ₂ ⊆ P₂)
    (n1 : F.NoTwo O P₁) (n2 : F.NoTwo O P₂) : Disjoint P₁ P₂ := by
  rcases side_cross hO hP1 hP2 with h | h | h | h
  · exact absurd d12 (n2 ℓ₁ ℓ₂ h1 h2 (s1.trans h) s2)
  · exact absurd d12 (n1 ℓ₁ ℓ₂ h1 h2 s1 (s2.trans h))
  · exact h
  · exfalso
    rcases side_cross hO h3 hP1 with k | k | k | k
    · exact n1 ℓ₁ ℓ₃ h1 h3 s1 k d13
    · obtain ⟨z, hz⟩ := h1.2.1
      exact Finset.disjoint_left.mp d13 hz (k (s1 hz))
    · have : ℓ₃ ⊆ P₂ := fun z hz => by
        have hzO := h3.1 hz
        rw [← h] at hzO
        rcases Finset.mem_union.mp hzO with h' | h'
        · exact absurd h' (Finset.disjoint_left.mp k hz)
        · exact h'
      exact n2 ℓ₂ ℓ₃ h2 h3 s2 this d23
    · have : ℓ₂ ⊆ P₁ := fun z hz => by
        have hzO := h2.1 hz
        rw [← k] at hzO
        rcases Finset.mem_union.mp hzO with h' | h'
        · exact absurd h' (Finset.disjoint_left.mp d23 hz)
        · exact h'
      exact n1 ℓ₁ ℓ₂ h1 h2 s1 this d12

/-- **The enlargement `B'`.** Deleting a side `P` of a bridge of `O = G - V(C)` from `G` leaves
a connected bridgeless graph. (The proof of `Frame.lemma_5_1`, for an arbitrary side.) -/
theorem tec_compl_side (hcub : F.Cubic) (h3 : F.ThreeEC) {Z : Finset V} (hZv : Z ⊆ F.vs)
    (hZc : F.ICyc Z) {P : Finset V} (hP : F.IsSide (F.vs \ Z) P) : F.TEC (F.vs \ P) := by
  set O := F.vs \ Z with hO
  have hZO : Disjoint Z O := Finset.disjoint_sdiff
  have hZt := hZc.tec hcub hZv
  have hℓO := hP.1
  have hℓv : P ⊆ F.vs := hℓO.trans Finset.sdiff_subset
  have hℓZ : Disjoint P Z := Finset.disjoint_of_subset_left hℓO hZO.symm
  set B' := F.vs \ P with hB'
  have hZB : Z ⊆ B' := fun z hz ↦
    Finset.mem_sdiff.mpr ⟨hZv hz, fun h ↦ Finset.disjoint_left.mp hℓZ h hz⟩
  set O' := O \ P with hO'
  have hO'ℓ : (F.drt O' P).card = 1 := by
    rw [card_drt_comm]; exact hP.2.2
  have key : ∀ Y ⊆ O', Y.Nonempty → 2 ≤ (F.drt Y (B' \ Y)).card := by
    intro Y hY hYne
    have hYO : Y ⊆ O := hY.trans Finset.sdiff_subset
    have hYv : Y ⊆ F.vs := hYO.trans Finset.sdiff_subset
    have hYZ : Disjoint Y Z := Finset.disjoint_of_subset_left hYO hZO.symm
    have hYℓ : Disjoint Y P := Finset.disjoint_of_subset_left hY Finset.sdiff_disjoint
    have hYne' : Y ≠ F.vs := by
      obtain ⟨z, hz⟩ := hZc.1
      intro h; exact Finset.disjoint_right.mp hYZ hz (h ▸ hZv hz)
    have h3Y := three_le_drt hcub h3 hYv hYne hYne'
    have e : F.vs \ Y = (B' \ Y) ∪ P := by
      ext y
      simp only [hB', Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hy, hyY⟩
        by_cases hyℓ : y ∈ P
        · exact Or.inr hyℓ
        · exact Or.inl ⟨⟨hy, hyℓ⟩, hyY⟩
      · rintro (⟨⟨hy, _⟩, hyY⟩ | hyℓ)
        · exact ⟨hy, hyY⟩
        · exact ⟨hℓv hyℓ, fun h ↦ Finset.disjoint_left.mp hYℓ h hyℓ⟩
    have hdis : Disjoint (B' \ Y) P :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
    rw [e, drt_union_right _ hdis] at h3Y
    have : (F.drt Y P).card ≤ (F.drt O' P).card := drt_mono hY subset_rfl
    omega
  have hinO' : ∀ y ∈ B', y ∉ Z → y ∈ O' := fun y hy hyZ ↦ by
    obtain ⟨hyv, hyℓ⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyv, hyZ⟩, hyℓ⟩
  intro Y hY hYne hYB
  by_cases h1 : (Y ∩ Z).Nonempty ∧ Y ∩ Z ≠ Z
  · have := hZt (Y ∩ Z) Finset.inter_subset_right h1.1 h1.2
    refine this.trans (drt_mono Finset.inter_subset_left fun z hz ↦ ?_)
    obtain ⟨hzZ, hz'⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hZB hzZ, fun h ↦ hz' (Finset.mem_inter.mpr ⟨h, hzZ⟩)⟩
  · rcases not_and_or.mp h1 with h | h
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      refine key Y (fun y hy ↦ hinO' y (hY hy) fun hyZ ↦ ?_) hYne
      have : y ∈ Y ∩ Z := Finset.mem_inter.mpr ⟨hy, hyZ⟩
      rw [h] at this; simp at this
    · push Not at h
      have hZY : Z ⊆ Y := h ▸ Finset.inter_subset_left
      rw [← card_drt_compl hY]
      refine key (B' \ Y) (fun y hy ↦ hinO' y (Finset.mem_sdiff.mp hy).1
        fun hyZ ↦ (Finset.mem_sdiff.mp hy).2 (hZY hyZ)) ?_
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      exact hYB (Finset.Subset.antisymm hY hne)

/-- **`|V(C)| ≥ 6`** when `G - V(C)` has three pairwise disjoint sides of bridges. -/
theorem six_le_card (hcub : F.Cubic) (h3 : F.ThreeEC) {Z : Finset V} (hZv : Z ⊆ F.vs)
    (hZc : F.ICyc Z) {ℓ₁ ℓ₂ ℓ₃ : Finset V} (hℓ₁ : F.IsSide (F.vs \ Z) ℓ₁)
    (hℓ₂ : F.IsSide (F.vs \ Z) ℓ₂) (hℓ₃ : F.IsSide (F.vs \ Z) ℓ₃) (e12 : Disjoint ℓ₁ ℓ₂)
    (e13 : Disjoint ℓ₁ ℓ₃) (e23 : Disjoint ℓ₂ ℓ₃) : 6 ≤ Z.card := by
  have hZO : Disjoint Z (F.vs \ Z) := Finset.disjoint_sdiff
  have hc1 := side_to_Z hcub h3 hZv hZc.1 hℓ₁
  have hc2 := side_to_Z hcub h3 hZv hZc.1 hℓ₂
  have hc3 := side_to_Z hcub h3 hZv hZc.1 hℓ₃
  have hsum : (F.drt (ℓ₁ ∪ ℓ₂ ∪ ℓ₃) Z).card = (F.drt ℓ₁ Z).card + (F.drt ℓ₂ Z).card +
      (F.drt ℓ₃ Z).card := by
    rw [drt_union_left (Finset.disjoint_union_left.mpr ⟨e13, e23⟩), drt_union_left e12]
  have hinj : (F.drt (ℓ₁ ∪ ℓ₂ ∪ ℓ₃) Z).card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn (fun d ↦ (F.mate d).1) (fun d hd ↦ ?_)
      (fun d hd d' hd' h ↦ ?_)
    · exact (mem_drt.mp hd).2
    · have hU : ℓ₁ ∪ ℓ₂ ∪ ℓ₃ ⊆ F.vs \ Z :=
        Finset.union_subset (Finset.union_subset hℓ₁.1 hℓ₂.1) hℓ₃.1
      have hdZ : d.1 ∉ Z := Finset.disjoint_right.mp hZO (hU (mem_drt.mp hd).1)
      have hdZ' : d'.1 ∉ Z := Finset.disjoint_right.mp hZO (hU (mem_drt.mp hd').1)
      exact out_inj hZv hZc.2.2 hdZ hdZ' (mem_drt.mp hd).2 h
  omega

/-- A subset of minimum degree `2` of an induced cycle is the whole cycle. -/
theorem md2_eq_icyc {Z S : Finset V} (hZ : F.ICyc Z) (hS : S ⊆ Z) (hmd : F.MD2 S) : S = Z := by
  by_contra hne
  obtain ⟨d, hd⟩ := hZ.2.1 S hS hmd.1 hne
  obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
  have e := dg_union (F := F) (Finset.disjoint_sdiff (s := S) (t := Z)) d.1
  rw [Finset.union_sdiff_of_subset hS, hZ.2.2 d.1 (hS hd1)] at e
  have h1 : 0 < F.dg (Z \ S) d.1 := dg_pos.mpr ⟨d.2, hd2⟩
  have := hmd.2 d.1 hd1
  omega

/-- A proper subset of an induced cycle spans a forest. -/
theorem ein_sub_icyc (hcub : F.Cubic) {Z A : Finset V} (hZv : Z ⊆ F.vs) (hZ : F.ICyc Z)
    (hA : A ⊆ Z) (hne : A.Nonempty) (hAZ : A ≠ Z) : F.ein A + 2 ≤ 2 * A.card :=
  forest_bound hcub (hA.trans hZv) (fun _ hS hmd => hAZ (Finset.Subset.antisymm hA
    ((md2_eq_icyc hZ (hS.trans hA) hmd) ▸ hS))) hne

/-- A connected set of minimum degree `2` with at most as many edges as vertices is an induced
cycle. -/
theorem icyc_of_ein {S : Finset V} (hne : S.Nonempty) (hc : F.RConn S)
    (h2 : ∀ v ∈ S, 2 ≤ F.dg S v) (he : F.ein S ≤ 2 * S.card) : F.ICyc S := by
  refine ⟨hne, hc, fun v hv => ?_⟩
  have hle : ∑ v ∈ S, 2 ≤ ∑ v ∈ S, F.dg S v := Finset.sum_le_sum h2
  have heq : ∑ v ∈ S, 2 = ∑ v ∈ S, F.dg S v := by
    refine le_antisymm hle ?_
    rw [← ein_eq_sum, Finset.sum_const, smul_eq_mul]; omega
  exact ((Finset.sum_eq_sum_iff_of_le h2).mp heq v hv).symm

/-- A leaf with at least two vertices has minimum degree `2`. -/
theorem leaf_md2 {O ℓ : Finset V} (hO : F.RConn O) (hℓ : F.IsLeaf O ℓ) (hbig : 2 ≤ ℓ.card) :
    F.MD2 ℓ := by
  have hℓt := leaf_tec hO hℓ.1 hℓ.2
  refine ⟨hℓ.1.2.1, fun y hy ↦ ?_⟩
  have hne : ({y} : Finset V) ≠ ℓ := by
    intro h; rw [← h, Finset.card_singleton] at hbig; omega
  have := hℓt {y} (Finset.singleton_subset_iff.mpr hy) ⟨y, Finset.mem_singleton_self y⟩ hne
  rw [card_drt_singleton] at this
  exact this.trans (dg_mono Finset.sdiff_subset y)

end Frame

end GraphPuzzles.EvenCycles
