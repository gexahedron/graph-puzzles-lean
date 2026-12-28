module

public import GraphPuzzles.FrankNonStrong.CutsSix

@[expose] public section

/-!
# Lane `cuts`: large cuts that split a smallest shore (first half of Lemma 5.28)
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A smallest shore of a large cut, with the facts used in the proof of Lemma 5.28. -/
structure MinLarge (G : LoopMultigraph V E) (A : Finset V) : Prop extends Sparse G A where
  six : cutCard G A = 6
  cyc : HasCycle G A
  cycCompl : HasCycle G Aᶜ
  ten : ∀ X, IsLarge G X → 10 ≤ X.card
  tenA : 10 ≤ A.card
  big : 19 ≤ Aᶜ.card
  min : ∀ X, IsLarge G X → A.card ≤ X.card
  notBip : ∀ χ : V → Bool, (∀ e, Inside G A e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) →
    (A.filter fun x ↦ χ x = true).card = 6 → (A.filter fun x ↦ χ x = false).card = 6 → False

omit [DecidableEq E] in
theorem large_compl {C : Finset V} (h : IsLarge G C) : IsLarge G Cᶜ :=
  ⟨shore_compl h.1, h.2.2, by rw [compl_compl]; exact h.2.1⟩

omit [DecidableEq E] in
/-- A proper part of a smallest shore. -/
theorem MinLarge.part (h : Env G 6 6) {A X : Finset V} (hA : MinLarge G A) (hX : X ⊂ A)
    (hn : X.Nonempty) : (6 ≤ cutCard G X ∧ (cutCard G X = 6 → X.card = 6)) ∨
      X.card + 2 ≤ cutCard G X := by
  have hc : HasCycle G Xᶜ :=
    Shore.HasCycle.mono hA.cycCompl (Finset.compl_subset_compl.mpr hX.1)
  rcases h.dich hn hc with ⟨h1, -, h2⟩ | h1
  · refine .inl ⟨h2, fun h3 ↦ ?_⟩
    by_contra h4
    have h5 := Finset.card_le_card (Finset.compl_subset_compl.mpr hX.1)
    have h6 := hA.big
    have h7 := hA.min X ⟨⟨⟨h1, hc⟩, h3⟩, h4, by omega⟩
    have h8 := Finset.card_lt_card hX
    omega
  · exact .inr h1.2

/-- The numbers of edges between the four parts for a large cut that splits `A`. -/
structure Quarter (G : LoopMultigraph V E) (A C : Finset V) : Prop where
  ports₁ : ee G (A ∩ C) Aᶜ = 3
  ports₂ : ee G (A \ C) Aᶜ = 3
  cross : ee G (A ∩ C) (A \ C) = 3
  cut₁ : cutCard G (A ∩ C) = 6
  cut₂ : cutCard G (A \ C) = 6
  size₁ : (A ∩ C).card = 4 ∨ (A ∩ C).card = 6
  size₂ : (A \ C).card = 4 ∨ (A \ C).card = 6
  apart₁ : ee G (A ∩ C) (A ∪ C)ᶜ = 0
  apart₂ : ee G (A \ C) (C \ A) = 0
  outer : ee G (C \ A) (A ∪ C)ᶜ = 3
  back : ee G (C \ A) A = 3
  total : 10 ≤ C.card

omit [DecidableEq E] in
theorem MinLarge.cross (h : Env G 6 6) {A C : Finset V} (hA : MinLarge G A) (hC : IsLarge G C)
    (hs : Splits C A) (hc : ee G (A ∩ C) Aᶜ ≤ 3) :
    ee G (A ∩ C) Aᶜ = 3 ∧ ee G (A ∩ C) (A \ C) = 3 := by
  obtain ⟨hn, hss⟩ := parts_nonempty hs
  have p1 := hA.part h hss hn
  have p2 := Finset.card_pos.mpr hn
  have p3 : (A ∩ C).card ≤ ee G (A ∩ C) Aᶜ → cutCard G (A ∩ C) = 3 * (A ∩ C).card ∧
      ee G (A ∩ C) Aᶜ = (A ∩ C).card := fun p ↦ (hA.toSparse.full h hss.1 p).2
  have q1 := Finset.card_pos.mpr hs.2
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2, d3, d4⟩ :=
    quad G (A := A) (C := C) rfl rfl rfl rfl
  have m1 := hA.min C hC
  have m2 := hA.min _ (large_compl hC)
  have m3 := hA.ten C hC
  have hC6 := hC.1.2
  have hA6 := hA.six
  have hbig := hA.big
  have hR : ee G (C \ A) A ≤ 1 * (C \ A).card :=
    ec_le_mul fun x hx ↦ hA.outer x (Finset.mem_sdiff.mp hx).2
  have dR := h.dich (S := C \ A) (Finset.card_pos.mp (by omega))
    (Shore.HasCycle.mono hA.cyc fun x hx ↦ by simp [hx])
  have dS := h.dich (S := (A ∪ C)ᶜ) (Finset.card_pos.mp (by omega))
    (Shore.HasCycle.mono hA.cyc fun x hx ↦ by simp [hx])
  obtain ⟨m, hm⟩ := h.parity (C \ A)
  by_cases hlt : ee G (A ∩ C) (A \ C) ≤ ee G (A ∩ C) Aᶜ
  · by_cases hP : (A ∩ C).card ≤ ee G (A ∩ C) Aᶜ
    · have := p3 hP
      omega
    · rcases p1 with p1 | p1 <;> omega
  · exfalso
    have hRc : (C \ A).card + 2 ≤ cutCard G (C \ A) := by
      rcases dR with dR | dR <;> omega
    clear dR
    rcases p1 with p1 | p1 <;> rcases dS with dS | dS <;> omega

omit [DecidableEq E] in
theorem inter_compl' (A C : Finset V) : A ∩ Cᶜ = A \ C ∧ A \ Cᶜ = A ∩ C ∧ Cᶜ \ A = (A ∪ C)ᶜ ∧
    (A ∪ Cᶜ)ᶜ = C \ A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] <;> tauto

omit [DecidableEq E] in
/-- A part of `A` with three ports and a cut of size six has four or six vertices. -/
theorem MinLarge.size (h : Env G 6 6) {A X : Finset V} (hA : MinLarge G A) (hX : X ⊂ A)
    (hn : X.Nonempty) (h6 : cutCard G X = 6) (h3 : ee G X Aᶜ = 3) : X.card = 4 ∨ X.card = 6 := by
  have p1 := hA.part h hX hn
  obtain ⟨m, hm⟩ := h.parity X
  by_cases hP : X.card ≤ ee G X Aᶜ
  · have := (hA.toSparse.full h hX.1 hP).2
    omega
  · omega

omit [DecidableEq E] in
/-- A set of at least four vertices outside `A` has a cut of size at least six. -/
theorem MinLarge.outside (h : Env G 6 6) {A X : Finset V} (hA : MinLarge G A) (hX : A ⊆ Xᶜ)
    (h4 : 4 ≤ X.card) : 6 ≤ cutCard G X := by
  rcases h.dich (Finset.card_pos.mp (by omega : 0 < X.card))
    (Shore.HasCycle.mono hA.cyc hX) with d | d
  · exact d.2.2
  · omega

omit [DecidableEq E] in
theorem MinLarge.ports_cross (h : Env G 6 6) {A C : Finset V} (hA : MinLarge G A)
    (hC : IsLarge G C) (hs : Splits C A) :
    ee G (A ∩ C) Aᶜ = 3 ∧ ee G (A \ C) Aᶜ = 3 ∧ ee G (A ∩ C) (A \ C) = 3 := by
  obtain ⟨⟨a1, -⟩, -, ⟨c1, c2, -⟩, -⟩ := quad G (A := A) (C := C) rfl rfl rfl rfl
  have hsum : ee G (A ∩ C) Aᶜ + ee G (A \ C) Aᶜ = 6 := by
    have := hA.six
    omega
  by_cases hc : ee G (A ∩ C) Aᶜ ≤ 3
  · obtain ⟨k1, k2⟩ := hA.cross h hC hs hc
    exact ⟨k1, by omega, k2⟩
  · obtain ⟨i1, i2, -⟩ := inter_compl' A C
    have := hA.cross h (large_compl hC) (splits_compl hs) (by rw [i1]; omega)
    rw [i1, i2] at this
    obtain ⟨k1, k2⟩ := this
    exact ⟨by omega, k1, (ec_comm _ _).trans k2⟩

omit [DecidableEq E] in
theorem MinLarge.quarter (h : Env G 6 6) {A C : Finset V} (hA : MinLarge G A) (hC : IsLarge G C)
    (hs : Splits C A) : Quarter G A C := by
  obtain ⟨k1, k2, k3⟩ := hA.ports_cross h hC hs
  obtain ⟨⟨-, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, -⟩, -, d2, -, d4⟩ :=
    quad G (A := A) (C := C) rfl rfl rfl rfl
  obtain ⟨hn, hss⟩ := parts_nonempty hs
  obtain ⟨hn', hss'⟩ := parts_nonempty (splits_compl hs)
  rw [(inter_compl' A C).1] at hn' hss'
  have e1 : cutCard G (A ∩ C) = 6 := by omega
  have e2 : cutCard G (A \ C) = 6 := by omega
  have s1 := hA.size h hss hn e1 k1
  have s2 := hA.size h hss' hn' e2 k2
  have m3 := hA.ten C hC
  have m4 := hA.ten _ (large_compl hC)
  have r1 := hA.outside h (X := C \ A) (fun x hx ↦ by simp [hx]) (by omega)
  have r2 := hA.outside h (X := (A ∪ C)ᶜ) (fun x hx ↦ by simp [hx]) (by omega)
  rw [hC.1.2] at a2
  clear hC hs hn hn' hss hss' hA h m4 d4 d2
  exact ⟨k1, k2, k3, e1, e2, s1, s2, by omega, by omega, by omega, by omega, m3⟩

omit [DecidableEq E] in
/-- A hexagon in `A` with three ports of `A`: ports and other vertices alternate, and the ports have
no neighbour in the rest of `A`. -/
theorem hex_half (h : Env G 6 6) {A P Q : Finset V} (hA : Sparse G A) (hPQ : Disjoint P Q)
    (hU : A = P ∪ Q) (h6 : P.card = 6) (hc : cutCard G P = 6) (h3 : ee G P Aᶜ = 3) :
    ∃ P₁ P₂, P₁ ⊆ P ∧ P₂ ⊆ P ∧ (∀ x ∈ P, x ∉ P₁ ↔ x ∈ P₂) ∧ P₁.card = 3 ∧ P₂.card = 3 ∧
      ee G P₁ P₁ = 0 ∧ ee G P₂ P₂ = 0 ∧ ee G P₁ Q = 0 := by
  have hPA : P ⊆ A := hU ▸ Finset.subset_union_left
  obtain ⟨X, hX⟩ : ∃ X, X = P.filter fun x ↦ 0 < ee G {x} Aᶜ := ⟨_, rfl⟩
  obtain ⟨x1, x2⟩ := card_nbrs (G := G) (Y := P) (Z := Aᶜ) fun y hy ↦ hA.inner y (hPA hy)
  rw [← hX] at x1 x2
  have hXP : X ⊆ P := hX ▸ Finset.filter_subset _ _
  have x3 := (hA.full h (hXP.trans hPA) (by omega)).1
  have hex := h.hexagon h6 hc
  have hdeg : ∀ Y ⊆ P, ee G Y P = 2 * Y.card := fun Y hY ↦
    le_antisymm (ec_le_mul fun y hy ↦ (hex y (hY hy)).le) (ec_ge_mul fun y hy ↦ (hex y (hY hy)).ge)
  have y1 := hdeg X hXP
  have y2 := hdeg (P \ X) Finset.sdiff_subset
  have y3 := ec_sub (G := G) (F := Finset.univ) X hXP
  have y4 := ec_sub (G := G) (F := Finset.univ) (P \ X) hXP
  rw [ec_comm (P \ X) X] at y4
  have y5 := Finset.card_sdiff_of_subset hXP
  have y6 := h.add_compl X A
  have y7 := ec_union (G := G) (F := Finset.univ) X hPQ
  rw [← hU] at y7
  unfold ee at *
  refine ⟨X, P \ X, hXP, Finset.sdiff_subset, fun x hx ↦ by simp [hx], ?_, ?_, ?_, ?_, ?_⟩ <;>
    omega

omit [DecidableEq E] in
/-- The two parts of `A` are not both hexagons. -/
theorem MinLarge.not_two_hex (h : Env G 6 6) {A C : Finset V} (hA : MinLarge G A)
    (hq : Quarter G A C) (h1 : (A ∩ C).card = 6) (h2 : (A \ C).card = 6) : False := by
  have hd : Disjoint (A ∩ C) (A \ C) := (Finset.disjoint_sdiff_inter A C).symm
  have hU : A = A ∩ C ∪ A \ C := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  obtain ⟨P₁, P₂, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
    hex_half h hA.toSparse hd hU h1 hq.cut₁ hq.ports₁
  obtain ⟨Q₁, Q₂, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    hex_half h hA.toSparse hd.symm (hU.trans (Finset.union_comm _ _)) h2 hq.cut₂ hq.ports₂
  have e1 := ec_mono (G := G) (F := Finset.univ) P₁ b2
  have e2 := ec_mono (G := G) (F := Finset.univ) Q₁ a2
  have d1 : Disjoint P₁ Q₂ := Finset.disjoint_of_subset_left a1 (Finset.disjoint_of_subset_right b2 hd)
  have d2 : Disjoint Q₁ P₂ :=
    Finset.disjoint_of_subset_left b1 (Finset.disjoint_of_subset_right a2 hd.symm)
  have s1 := ee_sq (G := G) (F := Finset.univ) d1
  have s2 := ee_sq (G := G) (F := Finset.univ) d2
  obtain ⟨χ, c1, c2, c3⟩ := bip_of (G := G) (A := A) (T := P₁ ∪ Q₂) (U := Q₁ ∪ P₂)
    (by unfold ee at *; omega) (by unfold ee at *; omega)
    (Finset.union_subset (a1.trans Finset.inter_subset_left) (b2.trans Finset.sdiff_subset))
    (Finset.union_subset (b1.trans Finset.sdiff_subset) (a2.trans Finset.inter_subset_left)) (by
      intro x hx
      rw [Finset.mem_union, Finset.mem_union]
      by_cases hxC : x ∈ C
      · have k1 := a3 x (Finset.mem_inter.mpr ⟨hx, hxC⟩)
        have k2 : x ∉ Q₁ := fun q ↦ (Finset.mem_sdiff.mp (b1 q)).2 hxC
        have k3 : x ∉ Q₂ := fun q ↦ (Finset.mem_sdiff.mp (b2 q)).2 hxC
        tauto
      · have k1 := b3 x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
        have k2 : x ∉ P₁ := fun q ↦ hxC (Finset.mem_inter.mp (a1 q)).2
        have k3 : x ∉ P₂ := fun q ↦ hxC (Finset.mem_inter.mp (a2 q)).2
        tauto)
  exact hA.notBip χ c1 (by rw [c2, Finset.card_union_of_disjoint d1]; omega)
    (by rw [c3, Finset.card_union_of_disjoint d2]; omega)

end Cuts
end FrankNonStrong
end GraphPuzzles
