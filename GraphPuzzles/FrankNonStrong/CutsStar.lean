module

public import GraphPuzzles.FrankNonStrong.CutsLarge

@[expose] public section

/-!
# Lane `cuts`: the stars in the proof of Lemma 5.28
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The star at `s` with the leaves `L`, cut off from `A` by a large cut, and the part `K` of the
complement of `A` on its side. -/
structure IsStar (G : LoopMultigraph V E) (A : Finset V) (s : V) (L K : Finset V) : Prop where
  sub : insert s L ⊆ A
  notMem : s ∉ L
  three : L.card = 3
  adj : ∀ x ∈ L, 0 < ee G {s} {x}
  leaf : ∀ x ∈ L, 0 < ee G {x} Aᶜ
  inner : ee G {s} Aᶜ = 0
  restCard : (A \ insert s L).card = 6
  restCut : cutCard G (A \ insert s L) = 6
  subK : K ⊆ Aᶜ
  apart₁ : ee G (insert s L) (Aᶜ \ K) = 0
  apart₂ : ee G (A \ insert s L) K = 0
  outer : ee G K (Aᶜ \ K) = 3
  back : ee G K A = 3
  six : 6 ≤ K.card

omit [DecidableEq E] in
/-- The part with four vertices is a star. -/
theorem star_core (h : Env G 6 6) {A C : Finset V} (hA : Sparse G A) (hq : Quarter G A C)
    (h4 : (A ∩ C).card = 4) (h6 : (A \ C).card = 6) :
    ∃ s L, IsStar G A s L (C \ A) ∧ insert s L = A ∩ C := by
  obtain ⟨L, hL⟩ : ∃ L, L = (A ∩ C).filter fun x ↦ 0 < ee G {x} Aᶜ := ⟨_, rfl⟩
  have hPA : A ∩ C ⊆ A := Finset.inter_subset_left
  obtain ⟨x1, x2⟩ := card_nbrs (G := G) (Y := A ∩ C) (Z := Aᶜ) fun y hy ↦ hA.inner y (hPA hy)
  rw [← hL] at x1 x2
  rw [hq.ports₁] at x1 x2
  have hLP : L ⊆ A ∩ C := hL ▸ Finset.filter_subset _ _
  have x3 := (hA.full h (hLP.trans hPA) (by omega)).1
  have x4 : ((A ∩ C) \ L).card = 1 := by rw [Finset.card_sdiff_of_subset hLP]; omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp x4
  obtain ⟨sP, sL⟩ := Finset.mem_sdiff.mp (hs ▸ Finset.mem_singleton_self s)
  have hins : insert s L = A ∩ C := by
    rw [← Finset.sdiff_union_of_subset hLP, hs]; rfl
  have t1 := h.three (A ∩ C)
  rw [hq.cut₁] at t1
  have t2 := ee_insert h.simple sL
  rw [hins] at t2
  have adj : ∀ x ∈ L, 0 < ee G {x} {s} :=
    all_pos (fun x _ ↦ ec_le_one h.simple x s) (by rw [ee, ec_comm]; unfold ee at *; omega)
  have hrest : A \ insert s L = A \ C := by rw [hins, Finset.sdiff_inter_self_left]
  have hK : Aᶜ \ (C \ A) = (A ∪ C)ᶜ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    tauto
  have hc : C.card = (A ∩ C).card + (C \ A).card := by
    obtain ⟨-, -, -, -, d2, -⟩ := quad G (A := A) (C := C) rfl rfl rfl rfl
    exact d2
  have ht := hq.total
  refine ⟨s, L, ⟨by rw [hins]; exact hPA, sL, by omega, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_,
    by rw [hrest]; exact h6, by rw [hrest]; exact hq.cut₂, fun x hx ↦ ?_,
    by rw [hins, hK]; exact hq.apart₁, by rw [hrest]; exact hq.apart₂,
    by rw [hK]; exact hq.outer, hq.back, by omega⟩, hins⟩
  · rw [ee, ec_comm]; exact adj x hx
  · rw [hL] at hx; exact (Finset.mem_filter.mp hx).2
  · by_contra h0
    exact sL (hL ▸ Finset.mem_filter.mpr ⟨sP, Nat.pos_of_ne_zero h0⟩)
  · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2

omit [DecidableEq E] in
/-- Every large cut that splits `A` cuts off a star. -/
theorem MinLarge.star (h : Env G 6 6) {A C : Finset V} (hA : MinLarge G A) (hC : IsLarge G C)
    (hs : Splits C A) : ∃ s L K, IsStar G A s L K ∧ (insert s L = A ∩ C ∨ insert s L = A \ C) := by
  have hq := hA.quarter h hC hs
  have hq' := hA.quarter h (large_compl hC) (splits_compl hs)
  have h10 := hA.tenA
  have hn := hA.not_two_hex h hq
  obtain ⟨i1, i2, -⟩ := inter_compl' A C
  have d1 : A.card = (A ∩ C).card + (A \ C).card := (Finset.card_inter_add_card_sdiff A C).symm
  have z1 := hq.size₁
  have z2 := hq.size₂
  rcases z1 with z1 | z1
  · obtain ⟨s, L, a, b⟩ := star_core h hA.toSparse hq z1 (by omega)
    exact ⟨s, L, _, a, .inl b⟩
  · have z3 : (A \ C).card = 4 := by
      rcases z2 with z2 | z2
      · exact z2
      · exact (hn z1 z2).elim
    obtain ⟨s, L, a, b⟩ := star_core h hA.toSparse hq' (by rw [i1]; exact z3)
      (by rw [i2]; exact z1)
    exact ⟨s, L, _, a, .inr (b.trans i1)⟩

omit [DecidableEq E] in
theorem ec_zero_cover {F : Finset E} {X Y Y₁ Y₂ : Finset V} (h : Y ⊆ Y₁ ∪ Y₂)
    (h1 : ec G F X Y₁ = 0) (h2 : ec G F X Y₂ = 0) : ec G F X Y = 0 := by
  have a1 := ec_split (G := G) (F := F) X Y Y₁
  have a2 := ec_mono (G := G) (F := F) X (Finset.inter_subset_right (s₁ := Y) (s₂ := Y₁))
  have a3 := ec_mono (G := G) (F := F) X (Y := Y₂) (Z := Y \ Y₁) fun x hx ↦ by
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (h b1)).resolve_left b2
  omega

omit [DecidableEq E] in
theorem ec_zero_left {F : Finset E} {X X' Y : Finset V} (h : X' ⊆ X) (h1 : ec G F X Y = 0) :
    ec G F X' Y = 0 := by
  have := ec_mono (G := G) (F := F) Y h
  rw [ec_comm Y, ec_comm Y] at this
  omega

omit [DecidableEq E] in
/-- Two different stars have exactly one common vertex, a common leaf. -/
theorem star_meet (h : Env G 6 6) {A : Finset V} (hA : Sparse G A) {s t : V} {L M K J : Finset V}
    (hs : IsStar G A s L K) (ht : IsStar G A t M J) (hst : s ≠ t) :
    ee G (insert s L ∩ insert t M) Aᶜ = 1 := by
  have n1 : s ∉ M := fun h1 ↦ by have := ht.leaf s h1; have := hs.inner; omega
  have n2 : t ∉ L := fun h1 ↦ by have := hs.leaf t h1; have := ht.inner; omega
  have hI : insert s L ∩ insert t M = L ∩ M := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | a, rfl | b⟩
      · exact absurd rfl hst
      · exact absurd b n1
      · exact absurd a n2
      · exact ⟨a, b⟩
    · exact fun a ↦ ⟨.inr a.1, .inr a.2⟩
  rw [hI]
  have c1 : (L ∩ M).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    obtain ⟨xL, xM⟩ := Finset.mem_inter.mp hx
    obtain ⟨yL, yM⟩ := Finset.mem_inter.mp hy
    have e1 := ee_insert h.simple (a := s) (T := {t, x, y}) (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (r | r | r)
      · exact hst r
      · exact hs.notMem (r ▸ xL)
      · exact hs.notMem (r ▸ yL))
    have e2 := ee_insert h.simple (a := t) (T := {x, y}) (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (r | r)
      · exact ht.notMem (r ▸ xM)
      · exact ht.notMem (r ▸ yM))
    have hu : ({x, y} : Finset V) = {x} ∪ {y} := rfl
    have e3 := ec_union (G := G) (F := Finset.univ) {s} (Finset.disjoint_singleton.mpr hxy)
    have e4 := ec_union (G := G) (F := Finset.univ) {t} (Finset.disjoint_singleton.mpr hxy)
    rw [← hu] at e3 e4
    have e5 := ec_mono (G := G) (F := Finset.univ) {s} (Finset.subset_insert t {x, y})
    have e6 : ({s, t, x, y} : Finset V).card ≤ 4 := Finset.card_le_four
    have e7 := h.sparse (S := {s, t, x, y}) (by omega) (by simp)
    have f1 := hs.adj x xL
    have f2 := hs.adj y yL
    have f3 := ht.adj x xM
    have f4 := ht.adj y yM
    unfold ee at *
    omega
  have c2 : (L ∩ M).Nonempty := by
    by_contra h0
    have h0 := Finset.not_nonempty_iff_eq_empty.mp h0
    have hsub : M ⊆ A \ insert s L := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨ht.sub (Finset.mem_insert_of_mem hx), fun h1 ↦ ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact n1 hx
      · have : x ∈ L ∩ M := Finset.mem_inter.mpr ⟨h1, hx⟩
        rw [h0] at this
        simp at this
    have htm : t ∈ A \ insert s L := Finset.mem_sdiff.mpr
      ⟨ht.sub (Finset.mem_insert_self t M), fun h1 ↦ by
        rcases Finset.mem_insert.mp h1 with r | r
        · exact hst r.symm
        · exact n2 r⟩
    have g1 := h.hexagon hs.restCard hs.restCut t htm
    have g2 := ec_mono (G := G) (F := Finset.univ) {t} hsub
    have g3 := ec_ge_mul (G := G) (F := Finset.univ) (X := M) (Y := {t}) (k := 1) fun x hx ↦ by
      rw [ec_comm]; exact ht.adj x hx
    rw [ec_comm M, ht.three] at g3
    unfold ee at *
    omega
  have c3 := Finset.card_pos.mpr c2
  have hsubA : ∀ x ∈ L ∩ M, x ∈ A := fun x hx ↦
    hs.sub (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1)
  have g1 := ec_le_mul (G := G) (F := Finset.univ) (X := L ∩ M) (Y := Aᶜ) (k := 1)
    fun x hx ↦ hA.inner x (hsubA x hx)
  have g2 := ec_ge_mul (G := G) (F := Finset.univ) (X := L ∩ M) (Y := Aᶜ) (k := 1)
    fun x hx ↦ hs.leaf x (Finset.mem_inter.mp hx).1
  unfold ee at *
  omega

omit [DecidableEq E] in
theorem IsStar.cutK {A : Finset V} {s : V} {L K : Finset V} (hs : IsStar G A s L K) :
    cutCard G K = 6 := by
  have hA : A ⊆ Kᶜ := fun x hx ↦ Finset.mem_compl.mpr fun h1 ↦ Finset.mem_compl.mp (hs.subK h1) hx
  have e1 : cutCard G K = ee G K A + ee G K (Kᶜ \ A) := (ec_compl K).symm.trans (ec_sub K hA)
  have e2 : Kᶜ \ A = Aᶜ \ K := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
  rw [e2, hs.outer, hs.back] at e1
  exact e1

omit [DecidableEq E] in
/-- One edge joins `K ∩ J` to `A`. -/
theorem star_common {A : Finset V} {s t : V} {L M K J : Finset V} (hs : IsStar G A s L K)
    (ht : IsStar G A t M J) (hmeet : ee G (insert s L ∩ insert t M) Aᶜ = 1) :
    ee G (K ∩ J) A = 1 := by
  have e1 : ee G (K ∩ J) A = _ := ec_sub (K ∩ J)
    (Finset.inter_subset_left.trans hs.sub : insert s L ∩ insert t M ⊆ A)
  have e2 : ec G Finset.univ (K ∩ J) (A \ (insert s L ∩ insert t M)) = 0 := by
    refine ec_zero_cover (Y₁ := A \ insert s L) (Y₂ := A \ insert t M) ?_ ?_ ?_
    · intro x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      tauto
    · exact ec_zero_left Finset.inter_subset_left ((ec_comm _ _).trans hs.apart₂)
    · exact ec_zero_left Finset.inter_subset_right ((ec_comm _ _).trans ht.apart₂)
  have e3 : ee G (insert s L ∩ insert t M) Aᶜ = _ := ec_sub (insert s L ∩ insert t M)
    (Finset.inter_subset_left.trans hs.subK : K ∩ J ⊆ Aᶜ)
  have e4 : ec G Finset.univ (insert s L ∩ insert t M) (Aᶜ \ (K ∩ J)) = 0 := by
    refine ec_zero_cover (Y₁ := Aᶜ \ K) (Y₂ := Aᶜ \ J) ?_ ?_ ?_
    · intro x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      tauto
    · exact ec_zero_left Finset.inter_subset_left hs.apart₁
    · exact ec_zero_left Finset.inter_subset_right ht.apart₁
  rw [e4, add_zero, hmeet] at e3
  rw [e2, add_zero, ec_comm, ← e3] at e1
  exact e1

omit [Fintype V] in
/-- Four sets of which each vertex lies in exactly one. -/
theorem five_sets {A K J W : Finset V} (w1 : ∀ x ∈ A, x ∉ K ∧ x ∉ J)
    (w0 : ∀ x, x ∈ W ↔ x ∉ K ∧ x ∉ J ∧ x ∉ A) (x : V) :
    (x ∈ W ∧ x ∉ A ∧ x ∉ K ∧ x ∉ J \ K) ∨ (x ∉ W ∧ x ∈ A ∧ x ∉ K ∧ x ∉ J \ K) ∨
      (x ∉ W ∧ x ∉ A ∧ x ∈ K ∧ x ∉ J \ K) ∨ (x ∉ W ∧ x ∉ A ∧ x ∉ K ∧ x ∈ J \ K) := by
  have h0 := w0 x
  have h1 := w1 x
  clear w0 w1
  rw [Finset.mem_sdiff]
  by_cases a : x ∈ A <;> by_cases b : x ∈ K <;> by_cases c : x ∈ J <;> simp_all

omit [DecidableEq E] in
/-- The cuts of `W` and `A`. -/
theorem five_cuts {A K R W : Finset V}
    (hp : ∀ x, (x ∈ W ∧ x ∉ A ∧ x ∉ K ∧ x ∉ R) ∨ (x ∉ W ∧ x ∈ A ∧ x ∉ K ∧ x ∉ R) ∨
      (x ∉ W ∧ x ∉ A ∧ x ∈ K ∧ x ∉ R) ∨ (x ∉ W ∧ x ∉ A ∧ x ∉ K ∧ x ∈ R)) :
    cutCard G W = ee G W A + ee G K W + ee G R W ∧
      cutCard G A = ee G K A + ee G R A + ee G W A := by
  have cW := (cut_four (G := G) hp).1
  have hp' : ∀ x, (x ∈ A ∧ x ∉ K ∧ x ∉ R ∧ x ∉ W) ∨ (x ∉ A ∧ x ∈ K ∧ x ∉ R ∧ x ∉ W) ∨
      (x ∉ A ∧ x ∉ K ∧ x ∈ R ∧ x ∉ W) ∨ (x ∉ A ∧ x ∉ K ∧ x ∉ R ∧ x ∈ W) := fun x ↦ by
    rcases hp x with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact .inr (.inr (.inr ⟨b, c, d, a⟩))
    · exact .inl ⟨b, c, d, a⟩
    · exact .inr (.inl ⟨b, c, d, a⟩)
    · exact .inr (.inr (.inl ⟨b, c, d, a⟩))
  have cA := (cut_four (G := G) hp').1
  have s1 : ee G W K = ee G K W := ec_comm _ _
  have s2 : ee G W R = ee G R W := ec_comm _ _
  have s3 : ee G A K = ee G K A := ec_comm _ _
  have s4 : ee G A R = ee G R A := ec_comm _ _
  have s5 : ee G A W = ee G W A := ec_comm _ _
  clear hp hp'
  unfold ee at *
  constructor <;> omega

theorem five_card {A K R W : Finset V} (hd : Disjoint K R)
    (hp : ∀ x, (x ∈ W ∧ x ∉ A ∧ x ∉ K ∧ x ∉ R) ∨ (x ∉ W ∧ x ∈ A ∧ x ∉ K ∧ x ∉ R) ∨
      (x ∉ W ∧ x ∉ A ∧ x ∈ K ∧ x ∉ R) ∨ (x ∉ W ∧ x ∉ A ∧ x ∉ K ∧ x ∈ R)) :
    Aᶜ.card = K.card + R.card + W.card := by
  have hu : Aᶜ = (K ∪ R) ∪ W := by
    ext x
    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union]
    rcases hp x with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp [a, b, c, d]
  rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd]
  refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
  rw [Finset.mem_union] at hx
  rcases hp x with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact hx.elim c d
  · exact a hx'
  · exact a hx'
  · exact a hx'

omit [DecidableEq E] in
/-- The four parts of the complement of `A` given by `K` and `J`. -/
theorem five_parts {A K J W : Finset V} (hK : K ⊆ Aᶜ) (hJ : J ⊆ Aᶜ) (hW : W = (K ∪ J)ᶜ \ A) :
    (cutCard G K = ee G (K ∩ J) (J \ K) + (ee G (K ∩ J) A + ee G (K ∩ J) W) +
        ee G (K \ J) (J \ K) + (ee G (K \ J) A + ee G (K \ J) W) ∧
      cutCard G J = ee G (K ∩ J) (K \ J) + (ee G (K ∩ J) A + ee G (K ∩ J) W) +
        ee G (K \ J) (J \ K) + (ee G (J \ K) A + ee G (J \ K) W)) ∧
    (cutCard G (K ∩ J) = ee G (K ∩ J) (K \ J) + ee G (K ∩ J) (J \ K) +
        (ee G (K ∩ J) A + ee G (K ∩ J) W) ∧
      cutCard G (K \ J) = ee G (K ∩ J) (K \ J) + ee G (K \ J) (J \ K) +
        (ee G (K \ J) A + ee G (K \ J) W) ∧
      cutCard G (J \ K) = ee G (K ∩ J) (J \ K) + ee G (K \ J) (J \ K) +
        (ee G (J \ K) A + ee G (J \ K) W) ∧
      cutCard G W = ee G W A + (ee G (K ∩ J) W + ee G (K \ J) W) + ee G (J \ K) W) ∧
    (ee G K A = ee G (K ∩ J) A + ee G (K \ J) A ∧ ee G J A = ee G (K ∩ J) A + ee G (J \ K) A ∧
      cutCard G A = ee G K A + ee G (J \ K) A + ee G W A) ∧
    K.card = (K ∩ J).card + (K \ J).card ∧ J.card = (K ∩ J).card + (J \ K).card ∧
      Aᶜ.card = K.card + (J \ K).card + W.card := by
  have w1 : ∀ x ∈ A, x ∉ K ∧ x ∉ J := fun x hx ↦
    ⟨fun h1 ↦ Finset.mem_compl.mp (hK h1) hx, fun h1 ↦ Finset.mem_compl.mp (hJ h1) hx⟩
  have w0 : ∀ x, x ∈ W ↔ x ∉ K ∧ x ∉ J ∧ x ∉ A := fun x ↦ by
    rw [hW, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, not_or, and_assoc]
  have hp := five_sets w1 w0
  obtain ⟨cW, cA⟩ := five_cuts (G := G) hp
  have hc := five_card Finset.disjoint_sdiff hp
  have aS : A ⊆ (K ∪ J)ᶜ := fun x hx ↦ by
    rw [Finset.mem_compl, Finset.mem_union, not_or]; exact w1 x hx
  have f : ∀ X, ee G X (K ∪ J)ᶜ = ee G X A + ee G X W := fun X ↦ by
    rw [hW]; exact ec_sub X aS
  clear hp w0 w1
  have sK : ∀ X, ee G K X = ee G (K ∩ J) X + ee G (K \ J) X := fun X ↦
    (ec_comm K X).trans ((ec_split X K J).trans (congrArg₂ _ (ec_comm _ _) (ec_comm _ _)))
  have sJ : ∀ X, ee G J X = ee G (K ∩ J) X + ee G (J \ K) X := fun X ↦ by
    rw [Finset.inter_comm K J]
    exact (ec_comm J X).trans ((ec_split X J K).trans (congrArg₂ _ (ec_comm _ _) (ec_comm _ _)))
  obtain ⟨a, b, -, d1, d2, -⟩ := quad G (A := K) (C := J) rfl rfl rfl rfl
  rw [f, f, f] at a
  rw [f, f, f] at b
  rw [sK W] at cW
  exact ⟨a, ⟨b.1, b.2.1, b.2.2.1, cW⟩, ⟨sK A, sJ A, cA⟩, d1, d2, hc⟩

/-- The final count in the proof that only one star occurs. The four parts are `p, q, r, w`; the
number `xy` counts edges between two parts and `xA` those from a part to `A`. -/
theorem star_count {p q r w pA qA rA wA pq pr pw qr qw rw cp cq cr cw : ℕ}
    (hK : 6 = pr + (pA + pw) + qr + (qA + qw)) (hJ : 6 = pq + (pA + pw) + qr + (rA + rw))
    (e1 : cp = pq + pr + (pA + pw)) (e2 : cq = pq + qr + (qA + qw))
    (e3 : cr = pr + qr + (rA + rw)) (e4 : cw = wA + (pw + qw) + rw)
    (a1 : pA = 1) (a2 : qA = 2) (a3 : rA = 2) (a4 : wA = 1)
    (l1 : pA ≤ p) (l2 : qA ≤ q) (l3 : rA ≤ r) (l4 : wA ≤ w)
    (d1 : 6 ≤ cp ∨ p + 2 ≤ cp) (d2 : 6 ≤ cq ∨ q + 2 ≤ cq) (d3 : 6 ≤ cr ∨ r + 2 ≤ cr)
    (d4 : 6 ≤ cw ∨ w + 2 ≤ cw) (n1 : 6 ≤ p + q) (n2 : 6 ≤ p + r)
    (n3 : 19 ≤ p + q + r + w) : False := by
  subst a1 a2 a3 a4
  have p3 : p + 2 ≤ cp ∧ cp ≤ 5 := by omega
  have w3 : w + 2 ≤ cw ∧ cw ≤ 5 := by omega
  omega

omit [DecidableEq E] in
/-- Only one star occurs. -/
theorem MinLarge.unique (h : Env G 6 6) {A : Finset V} (hA : MinLarge G A) {s t : V}
    {L M K J : Finset V} (hs : IsStar G A s L K) (ht : IsStar G A t M J) : s = t := by
  by_contra hst
  have t1 := star_common hs ht (star_meet h hA.toSparse hs ht hst)
  obtain ⟨W, hW⟩ : ∃ W, W = (K ∪ J)ᶜ \ A := ⟨_, rfl⟩
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, d1, d2, d3⟩ :=
    five_parts (G := G) hs.subK ht.subK hW
  rw [hs.cutK] at a1
  rw [ht.cutK] at a2
  rw [hs.back] at c1 c3
  rw [ht.back] at c2
  rw [hA.six] at c3
  have hWA : W ⊆ Aᶜ := fun x hx ↦ by
    rw [hW] at hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hA3 : ∀ X ⊆ Aᶜ, ee G X A ≤ X.card := fun X hX ↦ by
    have : ee G X A ≤ 1 * X.card :=
      ec_le_mul fun x hx ↦ hA.outer x (Finset.mem_compl.mp (hX hx))
    omega
  have hdi : ∀ X ⊆ Aᶜ, 0 < X.card → 6 ≤ cutCard G X ∨ X.card + 2 ≤ cutCard G X := by
    intro X hX hX0
    rcases h.dich (Finset.card_pos.mp hX0) (Shore.HasCycle.mono hA.cyc fun x hx ↦
      Finset.mem_compl.mpr fun h1 ↦ Finset.mem_compl.mp (hX h1) hx) with d | d
    · exact .inl d.2.2
    · exact .inr d.2
  have hsA : K ∩ J ⊆ Aᶜ := Finset.inter_subset_left.trans hs.subK
  have hsB : K \ J ⊆ Aᶜ := Finset.sdiff_subset.trans hs.subK
  have hsC : J \ K ⊆ Aᶜ := Finset.sdiff_subset.trans ht.subK
  have v2 : ee G (K \ J) A = 2 := by omega
  have v3 : ee G (J \ K) A = 2 := by omega
  have v4 : ee G W A = 1 := by omega
  have l1 := hA3 _ hsA
  have l2 := hA3 _ hsB
  have l3 := hA3 _ hsC
  have l4 := hA3 _ hWA
  exact star_count a1 a2 b1 b2 b3 b4 t1 v2 v3 v4 l1 l2 l3 l4 (hdi _ hsA (by omega))
    (hdi _ hsB (by omega)) (hdi _ hsC (by omega)) (hdi _ hWA (by omega)) (d1 ▸ hs.six)
    (d2 ▸ ht.six) (by have := hA.big; omega)

end

end Cuts
end FrankNonStrong
end GraphPuzzles
