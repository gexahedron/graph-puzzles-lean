module

public import GraphPuzzles.FrankNonStrong.CutsGap
public import GraphPuzzles.FiveFlowOddness.IsoBasic

@[expose] public section

/-!
# Lane `cuts`: Lemmas 5.25, 5.26 and 5.27
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {k : ℕ}

omit [DecidableEq E] in
theorem ee_sq {F : Finset E} {P Q : Finset V} (h : Disjoint P Q) :
    ec G F (P ∪ Q) (P ∪ Q) = ec G F P P + 2 * ec G F P Q + ec G F Q Q := by
  rw [ec_union _ h, ec_comm (P ∪ Q) P, ec_comm (P ∪ Q) Q, ec_union _ h, ec_union _ h,
    ec_comm Q P]
  omega

omit [DecidableEq E] in
theorem ee_insert (hs : G.IsSimple) {T : Finset V} {a : V} (h : a ∉ T) :
    ee G (insert a T) (insert a T) = 2 * ee G {a} T + ee G T T := by
  have := ee_sq (G := G) (F := Finset.univ) (Finset.disjoint_singleton_left.mpr h)
  rw [ec_self hs, zero_add] at this
  exact this

omit [DecidableEq E] in
/-- Few vertices have few edges between them. -/
theorem Env.sparse (h : Env G 6 k) {S : Finset V} (h5 : S.card ≤ 5) (h1 : 0 < S.card) :
    ee G S S + 2 ≤ 2 * S.card := by
  have := h.small (S := S) (by omega) h1
  have := h.three S
  omega

omit [DecidableEq E] in
theorem ee_mem {T : Finset V} {a b : V} (hb : b ∈ T) : ee G {a} {b} ≤ ee G {a} T :=
  ec_mono _ (Finset.singleton_subset_iff.mpr hb)

omit [DecidableEq E] in
theorem Env.no_triangle (h : Env G 6 k) {x y z : V} (h1 : 0 < ee G {x} {y})
    (h2 : 0 < ee G {y} {z}) (h3 : 0 < ee G {x} {z}) : False := by
  have hne : ∀ {a b : V}, 0 < ee G {a} {b} → a ≠ b := by
    rintro a b hab rfl
    rw [ee, ec_self h.simple] at hab
    omega
  have hxy := hne h1
  have hyz := hne h2
  have hxz := hne h3
  have e1 := ee_insert h.simple (a := x) (T := {y, z}) (by simp [hxy, hxz])
  have e2 := ee_insert h.simple (a := y) (T := {z}) (by simp [hyz])
  have e3 := ec_union (G := G) (F := Finset.univ) {x} (Finset.disjoint_singleton.mpr hyz)
  have e4 := h.sparse (S := {x, y, z}) (Finset.card_le_three.trans (by omega)) (by simp)
  have e5 : ({x, y, z} : Finset V).card ≤ 3 := Finset.card_le_three
  have e6 : ({y, z} : Finset V) = {y} ∪ {z} := rfl
  rw [← e6] at e3
  unfold ee at *
  omega

omit [DecidableEq E] in
theorem Env.no_pentagon (h : Env G 6 k) {s x y y' x' : V} (d1 : s ≠ y) (d2 : s ≠ y')
    (d3 : x ≠ x') (h1 : 0 < ee G {s} {x}) (h2 : 0 < ee G {x} {y}) (h3 : 0 < ee G {y} {y'})
    (h4 : 0 < ee G {y'} {x'}) (h5 : 0 < ee G {s} {x'}) : False := by
  have hne : ∀ {a b : V}, 0 < ee G {a} {b} → a ≠ b := by
    rintro a b hab rfl
    rw [ee, ec_self h.simple] at hab
    omega
  have n1 := hne h1
  have n2 := hne h2
  have n3 := hne h3
  have n4 := hne h4
  have n5 := hne h5
  have n6 : x ≠ y' := by
    rintro rfl
    exact h.no_triangle h1 h4 h5
  have n7 : y ≠ x' := by
    rintro rfl
    exact h.no_triangle h1 h2 h5
  have e1 := ee_insert h.simple (a := s) (T := {x, y, y', x'}) (by simp [n1, d1, d2, n5])
  have e2 := ee_insert h.simple (a := x) (T := {y, y', x'}) (by simp [n2, n6, d3])
  have e3 := ee_insert h.simple (a := y) (T := {y', x'}) (by simp [n3, n7])
  have e4 := ee_insert h.simple (a := y') (T := {x'}) (by simp [n4])
  have f1 := ec_mono (G := G) (F := Finset.univ) {s} (Y := {x, y, y', x'}) (Z := {x} ∪ {x'})
    (by intro t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
  rw [ec_union _ (Finset.disjoint_singleton.mpr d3)] at f1
  have f2 := ee_mem (G := G) (a := x) (b := y) (T := {y, y', x'}) (by simp)
  have f3 := ee_mem (G := G) (a := y) (b := y') (T := {y', x'}) (by simp)
  have e5 : ({s, x, y, y', x'} : Finset V).card ≤ 5 := Finset.card_le_five
  have e6 := h.sparse e5 (by simp)
  unfold ee at *
  omega

omit [DecidableEq E] in
theorem bip_zero {F : Finset E} {H : Finset V} {χ : V → Bool}
    (hχ : ∀ e, Inside G H e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) (b : Bool) :
    ec G F (H.filter fun x ↦ χ x = b) (H.filter fun x ↦ χ x = b) = 0 := by
  by_contra h0
  obtain ⟨e, -, x, hx, y, hy, hj⟩ := ec_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨hx, cx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, cy⟩ := Finset.mem_filter.mp hy
  rcases hj with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact hχ e ⟨by rw [e0]; exact hx, by rw [e1]; exact hy⟩ (by rw [e0, e1, cx, cy])
  · exact hχ e ⟨by rw [e0]; exact hy, by rw [e1]; exact hx⟩ (by rw [e0, e1, cx, cy])

omit [Fintype V] in
theorem filter_union_not (H : Finset V) (χ : V → Bool) (b : Bool) :
    H = (H.filter fun x ↦ χ x = b) ∪ (H.filter fun x ↦ χ x = !b) ∧
      Disjoint (H.filter fun x ↦ χ x = b) (H.filter fun x ↦ χ x = !b) := by
  constructor
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases χ x <;> cases b <;> simp
  · refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx').2
    rw [h1] at h2
    cases b <;> simp at h2

/-- An inner vertex `w` of a bipartite shore of a 6-edge cut lies in the smaller part. -/
theorem inner_part (hR : ReadingStatement.{u, v}) (hE : EveryRimStatement.{u, v})
    (hRG : RimGapsStatement.{u, v}) (hG : IsCounterexample G) {H : Finset V}
    (h6 : cutCard G H = 6) {χ : V → Bool}
    (hχ : ∀ e, Inside G H e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) {w : V} (hw : w ∈ H)
    (hwp : w ∉ portEnds G H) {b : Bool} (hb : χ w = b) :
    (H.filter fun x ↦ χ x = !b).card = (H.filter fun x ↦ χ x = b).card + 2 := by
  obtain ⟨C, hC⟩ := hE V E G hG.snark hG.five hG.near hG.noPair w
  have h1 := rim_six hR hRG hG.snark hG.five hG.noPair hC hw (inner_nbr hw hwp).2 hχ
  have h2 : C.filter (Crosses G H) = Finset.univ.filter (Crosses G H) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ C))
      (by change cutCard G H ≤ _; omega)
  have h3 : ∀ X ⊆ H, ec G Cᶜ X Hᶜ = 0 := by
    intro X hX
    by_contra h0
    obtain ⟨e, he, x, hx, y, hy, hj⟩ := ec_pos.mp (Nat.pos_of_ne_zero h0)
    have hx := hX hx
    have hy := Finset.mem_compl.mp hy
    have : e ∈ C.filter (Crosses G H) := by
      rw [h2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      unfold Crosses
      rcases hj with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1] <;> tauto
    exact Finset.mem_compl.mp he (Finset.mem_filter.mp this).1
  have hdeg : ∀ x, ec G Cᶜ {x} Finset.univ = if x = w then 3 else 1 := by
    intro x
    have h4 := Iso.degreeIn_add_compl G C x
    rw [hG.snark.cubic] at h4
    rw [ec_single_univ]
    split_ifs with hx
    · subst hx
      have := hC.zero
      omega
    · have := hC.two x hx
      omega
  obtain ⟨e1, e2⟩ := filter_union_not H χ b
  have hdc : Disjoint H Hᶜ := Finset.disjoint_left.mpr fun x a c ↦ Finset.mem_compl.mp c a
  have hcount : ∀ X ⊆ H, ec G Cᶜ X Finset.univ = ec G Cᶜ X (H.filter fun x ↦ χ x = b) +
      ec G Cᶜ X (H.filter fun x ↦ χ x = !b) := by
    intro X hX
    rw [← Finset.union_compl H, ec_union _ hdc, h3 X hX, ← ec_union _ e2, ← e1, add_zero]
  have c1 := hcount _ (Finset.filter_subset (fun x ↦ χ x = b) H)
  have c2 := hcount _ (Finset.filter_subset (fun x ↦ χ x = !b) H)
  rw [bip_zero hχ b] at c1
  rw [bip_zero hχ (!b), ec_comm _ (H.filter fun x ↦ χ x = b)] at c2
  have hwb : w ∈ H.filter fun x ↦ χ x = b := Finset.mem_filter.mpr ⟨hw, hb⟩
  have hwn : w ∉ H.filter fun x ↦ χ x = !b := Finset.disjoint_left.mp e2 hwb
  have s1 : ec G Cᶜ (H.filter fun x ↦ χ x = b) Finset.univ =
      (H.filter fun x ↦ χ x = b).card + 2 := by
    rw [ec_sum_left, Finset.sum_congr rfl fun x _ ↦ hdeg x,
      ← Finset.sum_erase_add _ _ hwb, Finset.sum_congr rfl fun x hx ↦
        (by simp [Finset.ne_of_mem_erase hx] : (if x = w then 3 else 1) = 1)]
    have := Finset.card_erase_add_one hwb
    simp only [Finset.sum_const, smul_eq_mul, mul_one, ↓reduceIte]
    omega
  have s2 : ec G Cᶜ (H.filter fun x ↦ χ x = !b) Finset.univ =
      (H.filter fun x ↦ χ x = !b).card := by
    rw [ec_sum_left, Finset.sum_congr rfl fun x _ ↦ hdeg x, Finset.sum_congr rfl fun x hx ↦
        (by simp [show x ≠ w from fun h ↦ hwn (h ▸ hx)] : (if x = w then 3 else 1) = 1)]
    simp
  omega

omit [DecidableEq E] in
/-- The neighbours of `s` in `Y`. -/
theorem card_nbrs {Y Z : Finset V} (h : ∀ y ∈ Y, ee G {y} Z ≤ 1) :
    (Y.filter fun y ↦ 0 < ee G {y} Z).card = ee G Y Z ∧
      ee G (Y.filter fun y ↦ 0 < ee G {y} Z) Z = ee G Y Z := by
  have key : ∀ y ∈ Y, ee G {y} Z = if 0 < ee G {y} Z then 1 else 0 := by
    intro y hy
    have := h y hy
    split_ifs <;> omega
  have h1 : (Y.filter fun y ↦ 0 < ee G {y} Z).card = ee G Y Z := by
    rw [Finset.card_filter, ← Finset.sum_congr rfl key, ← ec_sum_left]
  refine ⟨h1, ?_⟩
  rw [ee, ec_sum_left, Finset.sum_filter_of_ne fun y _ h2 ↦ Nat.pos_of_ne_zero h2, ← ec_sum_left]

omit [DecidableEq E] in
/-- Two independent parts give a bipartition. -/
theorem bip_of {A T U : Finset V} (hT : ee G T T = 0) (hU : ee G U U = 0) (hTA : T ⊆ A)
    (hUA : U ⊆ A) (hTU : ∀ x ∈ A, x ∉ T ↔ x ∈ U) :
    ∃ χ : V → Bool, (∀ e, Inside G A e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) ∧
      (A.filter fun x ↦ χ x = true).card = T.card ∧
      (A.filter fun x ↦ χ x = false).card = U.card := by
  refine ⟨fun x ↦ decide (x ∈ T), ?_, ?_, ?_⟩
  · intro e he heq
    have heq := decide_eq_decide.mp heq
    by_cases h0 : G.endAt e 0 ∈ T
    · exact ec_zero hT (Finset.mem_univ e) h0 (heq.mp h0) (.inl ⟨rfl, rfl⟩)
    · exact ec_zero hU (Finset.mem_univ e) ((hTU _ he.1).mp h0)
        ((hTU _ he.2).mp fun h1 ↦ h0 (heq.mpr h1)) (.inl ⟨rfl, rfl⟩)
  · congr 1
    ext x
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨hTA h1, h1⟩⟩
  · congr 1
    ext x
    simp only [Finset.mem_filter, decide_eq_false_iff_not]
    exact ⟨fun h1 ↦ (hTU x h1.1).mp h1.2, fun h1 ↦ ⟨hUA h1, (hTU x (hUA h1)).mpr h1⟩⟩

/-- The neighbours `X` of an inner vertex `s` of a shore `H` with eight vertices, and the other four
vertices `Y`. -/
structure EightParts (G : LoopMultigraph V E) (H : Finset V) (s : V) (X Y : Finset V) : Prop where
  memS : s ∈ H
  subX : X ⊆ H
  subY : Y ⊆ H
  notMem : s ∉ X
  disj : Disjoint (insert s X) Y
  union : H = insert s X ∪ Y
  cardX : X.card = 3
  cardY : Y.card = 4
  adj : ∀ x ∈ X, 0 < ee G {s} {x}
  sX : ee G {s} X = 3
  XX : ee G X X = 0
  sY : ee G {s} Y = 0
  one : ∀ y ∈ Y, ee G {y} X ≤ 1

omit [DecidableEq E] in
theorem eight_parts (h : Env G 6 k) {H : Finset V} (h8 : H.card = 8) (h6 : cutCard G H = 6) :
    ∃ s X Y, EightParts G H s X Y := by
  obtain ⟨s, hs, hsp⟩ := exists_inner (G := G) (A := H) (X := H) (by omega)
  have hs3 : ee G {s} H = 3 := by
    have h1 := (inner_nbr hs hsp).1
    have h2 := h.add_compl {s} H
    rw [Finset.card_singleton] at h2
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = H.filter fun y ↦ 0 < ee G {y} {s} := ⟨_, rfl⟩
  obtain ⟨x1, x2⟩ := card_nbrs (G := G) (Y := H) (Z := {s}) fun y _ ↦ ec_le_one h.simple y s
  rw [← hX] at x1 x2
  have x1 : X.card = 3 := x1.trans ((ec_comm H {s}).trans hs3)
  have x2 : ee G {s} X = 3 := (ec_comm {s} X).trans (x2.trans ((ec_comm H {s}).trans hs3))
  have hXH : X ⊆ H := hX ▸ Finset.filter_subset _ _
  have hsX : s ∉ X := by
    rw [hX, Finset.mem_filter, ee, ec_self h.simple]
    omega
  have hadj : ∀ x ∈ X, 0 < ee G {s} {x} := fun x hx ↦ by
    rw [hX] at hx
    rw [ee, ec_comm]
    exact (Finset.mem_filter.mp hx).2
  have hS := ee_insert h.simple hsX
  have hSc := Finset.card_insert_of_notMem hsX
  have hXX : ee G X X = 0 := by
    have := h.sparse (S := insert s X) (by omega) (by omega)
    omega
  have hSH : insert s X ⊆ H := Finset.insert_subset hs hXH
  have hdj : Disjoint (insert s X) (H \ insert s X) := Finset.disjoint_sdiff
  have hH : H = insert s X ∪ (H \ insert s X) := (Finset.union_sdiff_of_subset hSH).symm
  refine ⟨s, X, H \ insert s X, hs, hXH, Finset.sdiff_subset, hsX, hdj, hH, x1, ?_, hadj, x2, hXX,
    ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hSH]; omega
  · have h1 := ec_sub (G := G) (F := Finset.univ) {s} hSH
    have h2 := ec_mono (G := G) (F := Finset.univ) {s} (Finset.subset_insert s X)
    unfold ee at *
    omega
  · intro y hy
    have hy := (Finset.mem_sdiff.mp hy).2
    have a1 := ee_insert h.simple hy
    have a2 := Finset.card_insert_of_notMem hy
    have a3 := h.sparse (S := insert y (insert s X)) (by omega) (by omega)
    have a4 : ee G {y} X ≤ ee G {y} (insert s X) := ec_mono _ (Finset.subset_insert s X)
    omega

namespace EightParts

variable {H : Finset V} {s : V} {X Y : Finset V}

omit [DecidableEq E] in
theorem ne (p : EightParts G H s X Y) {y : V} (hy : y ∈ Y) : y ≠ s ∧ y ∉ X := by
  have := Finset.disjoint_right.mp p.disj hy
  rw [Finset.mem_insert] at this
  tauto

omit [DecidableEq E] in
/-- Two vertices of `Y` with neighbours in `X` are not adjacent. -/
theorem apart (p : EightParts G H s X Y) (h : Env G 6 k) {y y' : V} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (q : 0 < ee G {y} X) (q' : 0 < ee G {y'} X) : ee G {y} {y'} = 0 := by
  by_contra h0
  have h0 := Nat.pos_of_ne_zero h0
  obtain ⟨x, hx, q⟩ := exists_nbr q
  obtain ⟨x', hx', q'⟩ := exists_nbr q'
  rw [ee, ec_comm] at q
  by_cases hxx : x = x'
  · subst hxx
    exact h.no_triangle h0 q' (by rw [ee, ec_comm]; exact q)
  · exact h.no_pentagon (p.ne hy).1.symm (p.ne hy').1.symm hxx (p.adj x hx) q h0 q' (p.adj x' hx')

omit [DecidableEq E] in
/-- Three edges between `X` and `Y`, or four and then four edge ends inside `Y`. -/
theorem count (p : EightParts G H s X Y) (h : Env G 6 k) (h8 : H.card = 8) (h6 : cutCard G H = 6)
    (hd : ∀ x ∈ H, ee G {x} Hᶜ ≤ 1) : ee G Y X = 3 ∨ (ee G Y X = 4 ∧ ee G Y Y = 4) := by
  have hdsX : Disjoint {s} X := Finset.disjoint_singleton_left.mpr p.notMem
  have t1 := h.three H
  have t2 := ee_sq (G := G) (F := Finset.univ) p.disj
  rw [← p.union, ec_comm (insert s X) Y] at t2
  have t3 : ec G Finset.univ Y (insert s X) = _ := ec_union (G := G) (F := Finset.univ) Y hdsX
  rw [ec_comm Y {s}] at t3
  have t4 := h.add_compl X H
  have t5 : ee G X Hᶜ ≤ 1 * X.card := ec_le_mul fun x hx ↦ hd x (p.subX hx)
  have t6 := ec_union (G := G) (F := Finset.univ) X p.disj
  have t7 : ec G Finset.univ X (insert s X) = _ := ec_union (G := G) (F := Finset.univ) X hdsX
  rw [← p.union, t7, ec_comm X {s}, ec_comm X Y] at t6
  have t8 := ec_le_mul p.one
  have t9 := ee_insert h.simple p.notMem
  obtain ⟨-, -, -, -, -, -, cX, cY, -, sX, XX, sY, -⟩ := p
  unfold ee at *
  omega

end EightParts

omit [DecidableEq E] in
/-- **Lemma 5.27**, first part, for a shore with distinct ports: with eight vertices the shore is
bipartite with two parts of size four. -/
theorem eight_bip (h : Env G 6 k) {H : Finset V} (h8 : H.card = 8) (h6 : cutCard G H = 6)
    (hd : ∀ x ∈ H, ee G {x} Hᶜ ≤ 1) :
    ∃ χ : V → Bool, (∀ e, Inside G H e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) ∧
      (H.filter fun x ↦ χ x = true).card = 4 ∧ (H.filter fun x ↦ χ x = false).card = 4 := by
  obtain ⟨s, X, Y, p⟩ := eight_parts h h8 h6
  have hc := p.count h h8 h6 hd
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y.filter fun y ↦ 0 < ee G {y} X := ⟨_, rfl⟩
  obtain ⟨z1, z2⟩ := card_nbrs p.one
  rw [← hZ] at z1 z2
  have hZY : Z ⊆ Y := hZ ▸ Finset.filter_subset _ _
  have hZp : ∀ y ∈ Z, 0 < ee G {y} X := fun y hy ↦ by
    rw [hZ] at hy; exact (Finset.mem_filter.mp hy).2
  have hZZ : ee G Z Z = 0 := by
    rw [ee, ec_sum_left, Finset.sum_eq_zero_iff]
    intro y hy
    rw [ec_sum, Finset.sum_eq_zero_iff]
    exact fun y' hy' ↦ p.apart h (hZY hy) (hZY hy') (hZp y hy) (hZp y' hy')
  have cY := p.cardY
  have hZ3 : Z.card = 3 ∧ ee G Y X = 3 := by
    rcases hc with hc | hc
    · exact ⟨z1.trans hc, hc⟩
    · exfalso
      have h4 : Z = Y := Finset.eq_of_subset_of_card_le hZY (by omega)
      rw [h4] at hZZ
      omega
  have hWc : (Y \ Z).card = 1 := by rw [Finset.card_sdiff_of_subset hZY]; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hWc
  obtain ⟨zY, zZ⟩ : z ∈ Y ∧ z ∉ Z := Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)
  have hzX : ee G {z} X = 0 := by
    by_contra h0
    exact zZ (hZ ▸ Finset.mem_filter.mpr ⟨zY, Nat.pos_of_ne_zero h0⟩)
  have hsZ : ee G {s} Z = 0 := by
    have h1 : ee G {s} Z ≤ ee G {s} Y := ec_mono _ hZY
    have := p.sY
    omega
  have hsZ' : s ∉ Z := fun h1 ↦ (p.ne (hZY h1)).1 rfl
  have hzX' : z ∉ X := (p.ne zY).2
  have hXX := p.XX
  obtain ⟨χ, c1, c2, c3⟩ := bip_of (G := G) (A := H) (T := insert s Z) (U := insert z X)
    (by rw [ee_insert h.simple hsZ']; omega) (by rw [ee_insert h.simple hzX']; omega)
    (Finset.insert_subset p.memS (hZY.trans p.subY)) (Finset.insert_subset (p.subY zY) p.subX) (by
      intro x hx
      rw [p.union, Finset.mem_union, Finset.mem_insert] at hx
      have k1 : x ∈ Y \ Z ↔ x = z := by rw [hz]; simp
      rw [Finset.mem_sdiff] at k1
      have k2 : x ∈ Y → ¬ (x = s ∨ x ∈ X) := fun hy ↦ by have := p.ne hy; tauto
      have k3 := @hZY x
      have k4 : x = s → x ∉ X := fun h1 ↦ h1 ▸ p.notMem
      simp only [Finset.mem_insert]
      tauto)
  have cX := p.cardX
  exact ⟨χ, c1, by rw [c2, Finset.card_insert_of_notMem hsZ']; omega,
    by rw [c3, Finset.card_insert_of_notMem hzX']; omega⟩

end

/-- The facts on cuts of a counterexample after Lemma 5.24. -/
theorem envSix (hB : SnarkBasicStatement.{u, v}) (h6 : GirthSixStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : LoopMultigraph V E} (hG : IsCounterexample G) :
    Env G 6 6 :=
  envOf hB hG.snark (h6 V E G hG) (h5 V E G hG).2

/-- **Lemma 5.25** (`nh:sixports`). -/
theorem sixPortsProof (hB : SnarkBasicStatement.{u, v}) (h6 : GirthSixStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) : SixPortsStatement.{u, v} := by
  intro V E _ _ _ _ G hG H hH
  have h := envSix hB h6 h5 hG
  have hc := hH.2
  have hg := h.girth H hH.1.1
  constructor
  · obtain ⟨m, hm⟩ := h.parity H
    rw [Nat.even_iff]
    omega
  · rw [distinctPorts_iff hG.snark.simple]
    intro x hx
    by_contra h2
    have a1 := h.erase hx
    have a2 := h.add_compl {x} H
    have a3 := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx)
    rw [Finset.card_singleton] at a2 a3
    have a4 := h.cyc (S := H \ {x}) (by unfold ee at *; omega) (by omega)
    have a5 := h.cut _ a4 (Shore.HasCycle.mono hH.1.2
      (Finset.compl_subset_compl.mpr Finset.sdiff_subset))
    unfold ee at *
    omega

/-- **Lemma 5.26** (`nh:bipshore`). -/
theorem bipShoreProof (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hE : EveryRimStatement.{u, v}) (hRG : RimGapsStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) :
    BipShoreStatement.{u, v} := by
  intro V E _ _ _ _ G hG H hH χ hχ a b ha hb hba
  have h := envSix hB h6 h5 hG
  have hc := hH.2
  have hg := h.girth H hH.1.1
  obtain ⟨e1, e2⟩ := filter_union_not H χ true
  change H = (H.filter fun x ↦ χ x = true) ∪ (H.filter fun x ↦ χ x = false) at e1
  change Disjoint (H.filter fun x ↦ χ x = true) (H.filter fun x ↦ χ x = false) at e2
  have c0 := Finset.card_union_of_disjoint e2
  rw [← e1] at c0
  have t1 := h.add_compl (H.filter fun x ↦ χ x = true) H
  have t2 := h.add_compl (H.filter fun x ↦ χ x = false) H
  have s1 := ec_union (G := G) (F := Finset.univ) (H.filter fun x ↦ χ x = true) e2
  have s2 := ec_union (G := G) (F := Finset.univ) (H.filter fun x ↦ χ x = false) e2
  have s3 := ec_union (G := G) (F := Finset.univ) Hᶜ e2
  rw [← e1] at s1 s2 s3
  rw [bip_zero hχ] at s1 s2
  rw [ec_comm (H.filter fun x ↦ χ x = false) (H.filter fun x ↦ χ x = true)] at s2
  rw [ec_comm Hᶜ, ec_compl, ec_comm Hᶜ, ec_comm Hᶜ] at s3
  have hdiff : a = b ∨ a = b + 2 := by unfold ee at *; omega
  rcases hdiff with hab | hab
  · refine .inl ⟨hab, ?_⟩
    by_contra h7
    obtain ⟨w, hw, hwp⟩ := exists_inner (G := G) (A := H) (X := H) (by omega)
    have := inner_part hR hE hRG hG hc hχ hw hwp rfl
    cases hb' : χ w <;> rw [hb'] at this <;> simp only [Bool.not_true, Bool.not_false] at this <;>
      omega
  · refine .inr ⟨hab, ?_⟩
    by_contra h7
    obtain ⟨w, hw, hwp⟩ := exists_inner (G := G) (A := H)
      (X := H.filter fun x ↦ χ x = true) (by omega)
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
    have := inner_part hR hE hRG hG hc hχ hw hwp hw'
    simp only [Bool.not_true] at this
    omega

/-- **Lemma 5.27** (`nh:eight`). -/
theorem eightProof (hB : SnarkBasicStatement.{u, v}) (hBS : BipShoreStatement.{u, v})
    (h6P : SixPortsStatement.{u, v}) (h6 : GirthSixStatement.{u, v})
    (h5 : NoFiveStatement.{u, v}) : EightStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  have h := envSix hB h6 h5 hG
  have h1 : ∀ H, IsShore G H 6 → H.card ≠ 8 := by
    intro H hH h8
    obtain ⟨χ, c1, c2, c3⟩ := eight_bip h h8 hH.2
      ((distinctPorts_iff hG.snark.simple).mp (h6P V E G hG H hH).2)
    have := hBS V E G hG H hH χ c1 4 4 c2 c3 le_rfl
    omega
  refine ⟨h1, fun H hH ↦ ?_⟩
  obtain ⟨hs, n1, n2⟩ := hH
  have hs' := shore_compl hs
  have a1 := h1 H hs
  have a2 := h1 _ hs'
  have a3 := h.girth _ hs.1.1
  have a4 := h.girth _ hs'.1.1
  obtain ⟨m, hm⟩ := (h6P V E G hG H hs).1
  obtain ⟨m', hm'⟩ := (h6P V E G hG _ hs').1
  omega

end Cuts
end FrankNonStrong
end GraphPuzzles
