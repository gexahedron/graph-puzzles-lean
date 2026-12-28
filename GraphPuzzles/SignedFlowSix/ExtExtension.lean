module

public import GraphPuzzles.SignedFlowSix.ExtBasic

@[expose] public section

/-!
# Extensions of graphs without small balanced cuts (lane `ext`, Lemmas 5.2 and 5.3)
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Ext

open LoopMultigraph

section Edge

variable (G H : SG) (e : G.E) (e' : H.E) (tw s₁ s₂ : Bool)

/-- The vertices of `H` in the edge-extension. -/
def edgeSide : Finset (edgeExt G H e e' tw s₁ s₂).V :=
  (Finset.univ : Finset H.V).map ⟨Sum.inr, Sum.inr_injective⟩

theorem inl_notMem_edgeSide (x : G.V) :
    (Sum.inl x : G.V ⊕ H.V) ∉ edgeSide G H e e' tw s₁ s₂ := by
  intro h
  obtain ⟨y, -, hy⟩ := Finset.mem_map.1 h
  cases hy

theorem inr_mem_edgeSide (y : H.V) :
    (Sum.inr y : G.V ⊕ H.V) ∈ edgeSide G H e e' tw s₁ s₂ :=
  Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩

theorem edgeSide_balanced :
    (edgeExt G H e e' tw s₁ s₂).BalancedOn (edgeSide G H e e' tw s₁ s₂) := by
  refine ⟨fun _ ↦ false, ?_⟩
  rintro ((x | y) | j) h0 h1
  · exact absurd h0 (inl_notMem_edgeSide G H e e' tw s₁ s₂ _)
  · rfl
  · exact absurd h0 (inl_notMem_edgeSide G H e e' tw s₁ s₂ _)

theorem edgeSide_boundary :
    ((edgeExt G H e e' tw s₁ s₂).boundary (edgeSide G H e e' tw s₁ s₂)).card ≤ 2 := by
  have h : (edgeExt G H e e' tw s₁ s₂).boundary (edgeSide G H e e' tw s₁ s₂) ⊆
      (Finset.univ : Finset (Fin 2)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rintro ((x | y) | j) hx
    · exact absurd (iff_of_false (inl_notMem_edgeSide G H e e' tw s₁ s₂ _)
        (inl_notMem_edgeSide G H e e' tw s₁ s₂ _)) (Finset.mem_filter.1 hx).2
    · exact absurd (iff_of_true (inr_mem_edgeSide G H e e' tw s₁ s₂ _)
        (inr_mem_edgeSide G H e e' tw s₁ s₂ _)) (Finset.mem_filter.1 hx).2
    · exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card h).trans (by simp)

theorem edgeSide_card (hc : (edgeExt G H e e' tw s₁ s₂).IsCubic) :
    2 ≤ (edgeSide G H e e' tw s₁ s₂).card := by
  have h1 : (edgeSide G H e e' tw s₁ s₂).card = Fintype.card H.V := Finset.card_map _
  rw [h1]
  by_contra hlt
  have hs : Subsingleton H.V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  let w := H.graph.endAt e' 0
  have h := (degree_eq_sum (edgeExt G H e e' tw s₁ s₂) (Sum.inr w)).symm.trans (hc _)
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have a1 : ∀ y : H.V, ((Sum.inr y : G.V ⊕ H.V) = Sum.inr w) := fun y ↦
    congrArg _ (Subsingleton.elim _ _)
  simp only [edgeExt, a1, reduceCtorEq, ite_true, ite_false, one_ne_zero,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem not_noSmall_edgeExt (hc : (edgeExt G H e e' tw s₁ s₂).IsCubic) :
    ¬ NoSmallBalancedCut (edgeExt G H e e' tw s₁ s₂) := by
  intro h
  have h1 := h (edgeSide G H e e' tw s₁ s₂) (edgeSide_card G H e e' tw s₁ s₂ hc)
    (fun hu ↦ inl_notMem_edgeSide G H e e' tw s₁ s₂ (G.graph.endAt e 0)
      (hu ▸ Finset.mem_univ _)) (edgeSide_balanced G H e e' tw s₁ s₂)
  have h2 := edgeSide_boundary G H e e' tw s₁ s₂
  omega

end Edge

section Vertex

variable (G H : SG) (u : G.V) (v : H.V) (a : Fin 3 → G.E × Fin 2) (b : Fin 3 → H.E × Fin 2)
    (ha : G.IsStar u a) (hb : H.IsStar v b)

/-- The vertices of `H - v` in the vertex-extension. -/
def vertexSide : Finset (vertexExt G H u v a b ha hb).V :=
  (Finset.univ : Finset {y : H.V // y ≠ v}).map ⟨Sum.inr, Sum.inr_injective⟩

theorem inl_notMem_vertexSide (x : {x : G.V // x ≠ u}) :
    (Sum.inl x : {x : G.V // x ≠ u} ⊕ {y : H.V // y ≠ v}) ∉ vertexSide G H u v a b ha hb := by
  intro h
  obtain ⟨y, -, hy⟩ := Finset.mem_map.1 h
  cases hy

theorem inr_mem_vertexSide (y : {y : H.V // y ≠ v}) :
    (Sum.inr y : {x : G.V // x ≠ u} ⊕ {y : H.V // y ≠ v}) ∈ vertexSide G H u v a b ha hb :=
  Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩

theorem vertexSide_balanced :
    (vertexExt G H u v a b ha hb).BalancedOn (vertexSide G H u v a b ha hb) := by
  refine ⟨fun _ ↦ false, ?_⟩
  rintro ((x | y) | j) h0 h1
  · exact absurd h0 (inl_notMem_vertexSide G H u v a b ha hb _)
  · rfl
  · exact absurd h0 (inl_notMem_vertexSide G H u v a b ha hb _)

theorem vertexSide_boundary :
    ((vertexExt G H u v a b ha hb).boundary (vertexSide G H u v a b ha hb)).card ≤ 3 := by
  have h : (vertexExt G H u v a b ha hb).boundary (vertexSide G H u v a b ha hb) ⊆
      (Finset.univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rintro ((x | y) | j) hx
    · exact absurd (iff_of_false (inl_notMem_vertexSide G H u v a b ha hb _)
        (inl_notMem_vertexSide G H u v a b ha hb _)) (Finset.mem_filter.1 hx).2
    · exact absurd (iff_of_true (inr_mem_vertexSide G H u v a b ha hb _)
        (inr_mem_vertexSide G H u v a b ha hb _)) (Finset.mem_filter.1 hx).2
    · exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card h).trans (by simp)

theorem subsingleton_of_noSmall (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    Subsingleton {y : H.V // y ≠ v} := by
  have h1 : (vertexSide G H u v a b ha hb).card = Fintype.card {y : H.V // y ≠ v} :=
    Finset.card_map _
  refine Fintype.card_le_one_iff_subsingleton.1 ?_
  by_contra hlt
  have h2 := h (vertexSide G H u v a b ha hb) (by omega)
    (fun hu ↦ inl_notMem_vertexSide G H u v a b ha hb ⟨G.otherEnd (a 0), ha.noLoop 0⟩
      (hu ▸ Finset.mem_univ _)) (vertexSide_balanced G H u v a b ha hb)
  have h3 := vertexSide_boundary G H u v a b ha hb
  omega

theorem card_of_noSmall (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    Fintype.card H.V = 2 := by
  have hs := subsingleton_of_noSmall G H u v a b ha hb h
  have h1 : Fintype.card {y : H.V // y ≠ v} = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hs)
      (Fintype.card_pos_iff.2 ⟨⟨_, hb.noLoop 0⟩⟩)
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h1
  omega

theorem isEmpty_of_noSmall (hc : (vertexExt G H u v a b ha hb).IsCubic)
    (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    IsEmpty {e : H.E // ∀ i, H.graph.endAt e i ≠ v} := by
  have hs := subsingleton_of_noSmall G H u v a b ha hb h
  let w : {y : H.V // y ≠ v} := ⟨_, hb.noLoop 0⟩
  have h := (degree_eq_sum (vertexExt G H u v a b ha hb) (Sum.inr w)).symm.trans (hc _)
  erw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have a1 : ∀ y : {y : H.V // y ≠ v},
      ((Sum.inr y : {x : G.V // x ≠ u} ⊕ {y : H.V // y ≠ v}) = Sum.inr w) := fun y ↦
    congrArg _ (Subsingleton.elim _ _)
  simp only [vertexExt, a1, reduceCtorEq, ite_true, ite_false, one_ne_zero,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at h
  exact Fintype.card_eq_zero_iff.1 (by omega)

/-- The vertex map from the extension to `G`. -/
def backV : {x : G.V // x ≠ u} ⊕ {y : H.V // y ≠ v} → G.V
  | .inl x => x.1
  | .inr _ => u

/-- The edge map from the extension to `G`. -/
def backE : ({e : G.E // ∀ i, G.graph.endAt e i ≠ u} ⊕ {e : H.E // ∀ i, H.graph.endAt e i ≠ v})
    ⊕ Fin 3 → G.E
  | .inl (.inl e) => e.1
  | .inl (.inr _) => (a 0).1
  | .inr j => (a j).1

theorem backV_bijective (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    Function.Bijective (backV G H u v) := by
  have hs := subsingleton_of_noSmall G H u v a b ha hb h
  constructor
  · rintro (x | x) (y | y) hxy
    · exact congrArg _ (Subtype.ext hxy)
    · exact absurd hxy x.2
    · exact absurd hxy.symm y.2
    · exact congrArg _ (Subsingleton.elim _ _)
  · intro x
    by_cases hx : x = u
    · exact ⟨.inr ⟨_, hb.noLoop 0⟩, hx.symm⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩

include ha in
theorem star_edge_inj {i j : Fin 3} (h : (a i).1 = (a j).1) : i = j := by
  by_contra hij
  have h2 : (a i).2 ≠ (a j).2 := fun h2 ↦ hij (ha.inj (Prod.ext h h2))
  have h3 : Fin.rev (a i).2 = (a j).2 := by
    revert h2
    generalize (a i).2 = p
    generalize (a j).2 = q
    revert p q
    decide
  apply ha.noLoop i
  unfold SG.otherEnd
  rw [h3, h]
  exact ha.atVertex j

theorem backE_bijective (hc : (vertexExt G H u v a b ha hb).IsCubic)
    (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    Function.Bijective (backE G H u v a) := by
  have hs := isEmpty_of_noSmall G H u v a b ha hb hc h
  constructor
  · rintro ((x | x) | i) ((y | y) | j) hxy
    · exact congrArg _ (congrArg _ (Subtype.ext hxy))
    · exact hs.elim y
    · have hxy : x.1 = (a j).1 := hxy
      exact absurd (hxy ▸ ha.atVertex j) (x.2 (a j).2)
    · exact hs.elim x
    · exact hs.elim x
    · exact hs.elim x
    · have hxy : (a i).1 = y.1 := hxy
      exact absurd (hxy ▸ ha.atVertex i) (y.2 (a i).2)
    · exact hs.elim y
    · exact congrArg _ (star_edge_inj G u a ha hxy)
  · intro e
    by_cases he : ∀ i, G.graph.endAt e i ≠ u
    · exact ⟨.inl (.inl ⟨e, he⟩), rfl⟩
    · push Not at he
      obtain ⟨i, hi⟩ := he
      obtain ⟨j, hj⟩ := ha.all (e, i) hi
      exact ⟨.inr j, congrArg Prod.fst hj⟩

theorem signIso_of_noSmall (hc : (vertexExt G H u v a b ha hb).IsCubic)
    (h : NoSmallBalancedCut (vertexExt G H u v a b ha hb)) :
    SignIso (vertexExt G H u v a b ha hb) G := by
  have hs := isEmpty_of_noSmall G H u v a b ha hb hc h
  refine signIso_iff.2 ⟨Equiv.ofBijective _ (backV_bijective G H u v a b ha hb h),
    Equiv.ofBijective _ (backE_bijective G H u v a b ha hb hc h), ?_⟩
  rintro ((x | x) | j)
  · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    change G.neg x.1 = xor (G.neg x.1) false
    simp
  · exact hs.elim x
  · refine ⟨?_, ?_⟩
    · have h1 := ha.atVertex j
      change (G.graph.endAt (a j).1 0 = G.otherEnd (a j) ∧ G.graph.endAt (a j).1 1 = u) ∨
        (G.graph.endAt (a j).1 0 = u ∧ G.graph.endAt (a j).1 1 = G.otherEnd (a j))
      unfold SG.otherEnd
      revert h1
      generalize a j = p
      obtain ⟨e, i⟩ := p
      intro h1
      fin_cases i
      · exact Or.inr ⟨h1, rfl⟩
      · exact Or.inl ⟨rfl, h1⟩
    · change G.neg (a j).1 = xor (G.neg (a j).1) false
      simp

end Vertex

theorem not_isEdgeExt {T : SG} (hc : T.IsCubic) (hT : NoSmallBalancedCut T) (S H : SG) :
    ¬ IsEdgeExt S H T := by
  rintro ⟨-, -, e, e', tw, s₁, s₂, -, h⟩
  have h' := SignIso.switchIso (SignIso.symm h)
  exact not_noSmall_edgeExt S H e e' tw s₁ s₂ (cubic_of_switchIso h' hc)
    (noSmall_of_switchIso h' hT)

theorem of_isVertexExt {T : SG} (hc : T.IsCubic) (hT : NoSmallBalancedCut T) {S H : SG}
    (h : IsVertexExt S H T) : Fintype.card H.V = 2 ∧ SignIso S T := by
  obtain ⟨-, -, u, v, a, b, ha, hb, h⟩ := h
  have h' := SignIso.switchIso (SignIso.symm h)
  have h1 := cubic_of_switchIso h' hc
  have h2 := noSmall_of_switchIso h' hT
  exact ⟨card_of_noSmall S H u v a b ha hb h2,
    SignIso.trans (SignIso.symm (signIso_of_noSmall S H u v a b ha hb h1 h2)) h⟩

theorem extension_aux : ExtensionStatement := by
  intro T hc hT
  refine ⟨not_isEdgeExt hc hT, fun S H h ↦ of_isVertexExt hc hT h, ?_⟩
  intro T' S H h hE
  have h1 := cubic_of_switchIso h hc
  have h2 := noSmall_of_switchIso h hT
  rcases hE with hE | hE
  · have h3 := SignIso.switchIso (of_isVertexExt h1 h2 hE).2
    exact ((SwitchIso.card_eq h).trans (SwitchIso.card_eq h3).symm).le
  · exact absurd hE (not_isEdgeExt h1 h2 S H)

theorem generated_aux {B : SG → Prop} {M : SG} (h : Generated B M) :
    M.IsCubic → NoSmallBalancedCut M → ∃ S, B S ∧ SwitchIso S M := by
  induction h with
  | base hB h => exact fun _ _ ↦ ⟨_, hB, h⟩
  | vext _ hE ih =>
    intro hc hM
    have h1 := SignIso.switchIso (of_isVertexExt hc hM hE).2
    have h2 := SwitchIso.symm h1
    obtain ⟨S, hS, h3⟩ := ih (cubic_of_switchIso h2 hc) (noSmall_of_switchIso h2 hM)
    exact ⟨S, hS, SwitchIso.trans h3 h1⟩
  | eext _ hE _ => exact fun hc hM ↦ absurd hE (not_isEdgeExt hc hM _ _)

end Ext
end SignedFlowSix
end GraphPuzzles
