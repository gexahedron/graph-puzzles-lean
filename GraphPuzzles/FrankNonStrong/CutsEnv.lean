module

public import GraphPuzzles.FrankNonStrong.CutsBasic

@[expose] public section

/-!
# Lane `cuts`: the facts on cuts of a snark used by the counting arguments
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The number of edges of `G` from `X` to `Y`. -/
abbrev ee (G : LoopMultigraph V E) (X Y : Finset V) : ℕ := ec G Finset.univ X Y

/-- What the counting arguments use of a snark: it is simple and cubic, a set that contains a
circuit has at least `g` vertices, a set without a circuit has at most `d(S) - 2`, and a cyclic cut
has at least `k` edges. -/
structure Env (G : LoopMultigraph V E) (g k : ℕ) : Prop where
  simple : G.IsSimple
  deg : ∀ x, ec G Finset.univ {x} Finset.univ = 3
  girth : ∀ S : Finset V, HasCycle G S → g ≤ S.card
  forest : ∀ S : Finset V, S.Nonempty → ¬ HasCycle G S → S.card + 2 ≤ cutCard G S
  cut : ∀ S : Finset V, HasCycle G S → HasCycle G Sᶜ → k ≤ cutCard G S

theorem envOf (hB : SnarkBasicStatement.{u, v}) {G : LoopMultigraph V E} (hG : IsSnark G)
    {g k : ℕ} (hg : GirthAtLeast G g) (hk : NoCyclicCutBelow G k) : Env G g k := by
  obtain ⟨-, -, -, -, h5, h6, -⟩ := (hB V E G).2 hG
  exact ⟨hG.simple, fun x ↦ by rw [ec_single_univ, Frame.degreeIn_univ, hG.cubic],
    h5 g hg, h6, fun S h1 h2 ↦ hk S ⟨h1, h2⟩⟩

variable {G : LoopMultigraph V E} {g k : ℕ}

namespace Env

omit [DecidableEq E] in
theorem total (h : Env G g k) (X : Finset V) : ee G X Finset.univ = 3 * X.card := by
  rw [ee, ec_sum_left, Finset.sum_congr rfl fun x _ ↦ h.deg x, Finset.sum_const, smul_eq_mul,
    mul_comm]

omit [DecidableEq E] in
theorem add_compl (h : Env G g k) (X Y : Finset V) :
    ee G X Y + ee G X Yᶜ = 3 * X.card := by
  rw [← h.total X, ee, ee, ← ec_union X (Finset.disjoint_left.mpr fun x a b ↦
    Finset.mem_compl.mp b a), Finset.union_compl]

omit [DecidableEq E] in
theorem three (h : Env G g k) (X : Finset V) : ee G X X + cutCard G X = 3 * X.card := by
  rw [← h.add_compl X X, ← ec_compl]

omit [DecidableEq E] in
theorem parity (h : Env G g k) (X : Finset V) : ∃ m, 2 * m + cutCard G X = 3 * X.card := by
  obtain ⟨m, hm⟩ := ec_even (G := G) (F := Finset.univ) X
  exact ⟨m, by rw [← h.three X, ee, hm]; omega⟩

omit [DecidableEq E] in
theorem single (h : Env G g k) (x : V) : cutCard G {x} = 3 := by
  have := h.three {x}
  rw [ee, ec_self h.simple] at this
  simpa using this

omit [DecidableEq E] in
/-- A set whose complement contains a circuit. -/
theorem dich (h : Env G g k) {S : Finset V} (hS : S.Nonempty) (hc : HasCycle G Sᶜ) :
    (HasCycle G S ∧ g ≤ S.card ∧ k ≤ cutCard G S) ∨
      (¬ HasCycle G S ∧ S.card + 2 ≤ cutCard G S) := by
  by_cases h1 : HasCycle G S
  · exact .inl ⟨h1, h.girth S h1, h.cut S h1 hc⟩
  · exact .inr ⟨h1, h.forest S hS h1⟩

omit [DecidableEq E] in
/-- A set that is too large to be a forest contains a circuit. -/
theorem cyc (h : Env G g k) {S : Finset V} (hS : cutCard G S < S.card + 2) (hn : 0 < S.card) :
    HasCycle G S := by
  by_contra h1
  have := h.forest S (Finset.card_pos.mp hn) h1
  omega

omit [DecidableEq E] in
/-- A set with fewer vertices than the girth is a forest. -/
theorem small (h : Env G g k) {S : Finset V} (hS : S.card < g) (hn : 0 < S.card) :
    S.card + 2 ≤ cutCard G S :=
  h.forest S (Finset.card_pos.mp hn) fun h1 ↦ by have := h.girth S h1; omega

omit [DecidableEq E] in
/-- Deleting one vertex. -/
theorem erase (h : Env G g k) {X : Finset V} {x : V} (hx : x ∈ X) :
    cutCard G X + 2 * ee G {x} X = 3 + cutCard G (X \ {x}) := by
  have hp : ∀ y, (y ∈ ({x} : Finset V) ∧ y ∉ X \ {x} ∧ y ∉ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ ({x} : Finset V) ∧ y ∈ X \ {x} ∧ y ∉ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ ({x} : Finset V) ∧ y ∉ X \ {x} ∧ y ∈ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ ({x} : Finset V) ∧ y ∉ X \ {x} ∧ y ∉ Xᶜ ∧ y ∈ (∅ : Finset V)) := by
    intro y
    by_cases hy : y = x
    · subst hy; simp [hx]
    · by_cases hy' : y ∈ X <;> simp [hy, hy']
  have hp' : ∀ y, (y ∈ X \ {x} ∧ y ∉ ({x} : Finset V) ∧ y ∉ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ X \ {x} ∧ y ∈ ({x} : Finset V) ∧ y ∉ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ X \ {x} ∧ y ∉ ({x} : Finset V) ∧ y ∈ Xᶜ ∧ y ∉ (∅ : Finset V)) ∨
      (y ∉ X \ {x} ∧ y ∉ ({x} : Finset V) ∧ y ∉ Xᶜ ∧ y ∈ (∅ : Finset V)) := fun y ↦ by
    have := hp y; tauto
  obtain ⟨a1, a2⟩ := cut_four (G := G) hp
  obtain ⟨b1, -⟩ := cut_four (G := G) hp'
  have e1 : ({x} : Finset V) ∪ X \ {x} = X := by
    ext y; by_cases hy : y = x <;> simp [hy, hx]
  rw [e1] at a2
  have e2 := ec_sub (G := G) (F := Finset.univ) {x} (Finset.singleton_subset_iff.mpr hx)
  rw [ec_self h.simple] at e2
  simp only [ec_empty] at a1 a2 b1
  rw [h.single] at a1
  rw [ec_comm (X \ {x}) {x}] at b1
  unfold ee
  omega

omit [DecidableEq E] in
/-- In a tree every vertex has a neighbour. -/
theorem tree (h : Env G g k) {X : Finset V} (hX : ¬ HasCycle G X) (hd : cutCard G X = X.card + 2)
    (h2 : 2 ≤ X.card) {x : V} (hx : x ∈ X) : 0 < ee G {x} X := by
  have h1 := h.erase hx
  have hc : (X \ {x}).card + 1 = X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]
    omega
  have := h.forest (X \ {x}) (Finset.card_pos.mp (by omega))
    fun h3 ↦ hX (Shore.HasCycle.mono h3 Finset.sdiff_subset)
  omega

omit [DecidableEq E] in
/-- In a shore with six vertices of a 6-edge cut every vertex has two neighbours in the shore. -/
theorem hexagon (h : Env G 6 k) {X : Finset V} (h6 : X.card = 6) (hd : cutCard G X = 6) :
    ∀ x ∈ X, ee G {x} X = 2 := by
  have hge : ∀ x ∈ X, 2 ≤ ee G {x} X := by
    intro x hx
    have h1 := h.erase hx
    have hc : (X \ {x}).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton]
      omega
    have := h.small (S := X \ {x}) (by omega) (by omega)
    omega
  have hs := h.three X
  rw [ee, ec_sum_left] at hs
  intro x hx
  have h1 : ∑ y ∈ X \ {x}, 2 ≤ ∑ y ∈ X \ {x}, ee G {y} X :=
    Finset.sum_le_sum fun y hy ↦ hge y (Finset.mem_sdiff.mp hy).1
  have h2 := Finset.sum_sdiff (f := fun y ↦ ee G {y} X) (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx),
    Finset.card_singleton] at h1
  simp only [Finset.sum_singleton, smul_eq_mul] at h1 h2
  have := hge x hx
  unfold ee at *
  omega

omit [DecidableEq E] in
/-- A set with six vertices that contains a circuit is the vertex set of one. -/
theorem circuitOn (h : Env G 6 k) {X : Finset V} (h6 : X.card = 6) (hX : HasCycle G X) :
    HasCircuitOn G X := by
  classical
  obtain ⟨J, hne, -, hev, hin⟩ := hX
  obtain ⟨C, hC⟩ := exists_circuit_of_even hev hne
  refine ⟨C, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨e, he, i, rfl⟩ := (Finset.mem_filter.mp hx).2
    have := hin e (hC he)
    fin_cases i
    · exact this.1
    · exact this.2
  · rw [h6]
    refine h.girth _ ⟨C.edges, C.nonempty, Finset.subset_univ _, ?_, ?_⟩
    · rw [Frame.even_iff]
      intro w
      by_cases hw : w ∈ G.edgeSupport C.edges
      · rw [C.twoRegular w hw]; exact even_two
      · have : G.degreeIn C.edges w = 0 := by
          unfold LoopMultigraph.degreeIn
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hp'
          exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, (Finset.mem_product.mp hp).1,
            p.2, hp'⟩)
        rw [this]; exact Even.zero
    · exact fun e he ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, 0, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, 1, rfl⟩⟩

omit [DecidableEq E] in
/-- Deleting two adjacent ports does not increase the cut. -/
theorem remove_two (h : Env G g k) {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hpx : 0 < ee G {x} Aᶜ) (hpy : 0 < ee G {y} Aᶜ) (hxy : 0 < ee G {x} {y}) :
    x ≠ y ∧ ((A \ {x}) \ {y}).card + 2 = A.card ∧ cutCard G ((A \ {x}) \ {y}) ≤ cutCard G A := by
  have hne : x ≠ y := by
    rintro rfl
    rw [ee, ec_self h.simple] at hxy
    omega
  have hy' : y ∈ A \ {x} := by simp [hy, hne.symm]
  have h1 := h.erase hx
  have h2 := h.erase hy'
  have h3 := h.add_compl {x} A
  have h4 := h.add_compl {y} A
  have h5 := ec_sub (G := G) (F := Finset.univ) {y} (Finset.singleton_subset_iff.mpr hx)
  rw [ec_comm {y} {x}] at h5
  rw [Finset.card_singleton] at h3 h4
  have c1 := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx)
  have c2 := Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy')
  have c3 := Finset.card_pos.mpr ⟨x, hx⟩
  have c4 := Finset.card_pos.mpr ⟨y, hy'⟩
  rw [Finset.card_singleton] at c1 c2
  unfold ee at *
  refine ⟨hne, by omega, by omega⟩

end Env

/-! ### A second cut -/

omit [DecidableEq E] in
theorem quad_cuts {A C P Q R S : Finset V} (eA : A = P ∪ Q) (eC : C = P ∪ R)
    (h : ∀ x, (x ∈ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∉ S) ∨ (x ∉ P ∧ x ∈ Q ∧ x ∉ R ∧ x ∉ S) ∨
      (x ∉ P ∧ x ∉ Q ∧ x ∈ R ∧ x ∉ S) ∨ (x ∉ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∈ S)) :
    (cutCard G A = ee G P R + ee G P S + ee G Q R + ee G Q S ∧
      cutCard G C = ee G P Q + ee G P S + ee G Q R + ee G R S) ∧
    (cutCard G P = ee G P Q + ee G P R + ee G P S ∧ cutCard G Q = ee G P Q + ee G Q R + ee G Q S ∧
      cutCard G R = ee G P R + ee G Q R + ee G R S ∧
      cutCard G S = ee G P S + ee G Q S + ee G R S) := by
  have h1 := cut_four (G := G) h
  have h2 := (cut_four (G := G) (P := Q) (Q := P) (R := R) (S := S) fun x ↦ by
    rcases h x with a | a | a | a <;> simp only [a, not_false_eq_true, and_self, true_or, or_true]).1
  have h3 := (cut_four (G := G) (P := P) (Q := R) (R := Q) (S := S) fun x ↦ by
    rcases h x with a | a | a | a <;> simp only [a, not_false_eq_true, and_self, true_or, or_true]).2
  have h4 := (cut_four (G := G) (P := R) (Q := P) (R := Q) (S := S) fun x ↦ by
    rcases h x with a | a | a | a <;> simp only [a, not_false_eq_true, and_self, true_or, or_true]).1
  have h5 := (cut_four (G := G) (P := S) (Q := P) (R := Q) (S := R) fun x ↦ by
    rcases h x with a | a | a | a <;> simp only [a, not_false_eq_true, and_self, true_or, or_true]).1
  rw [← eA] at h1
  rw [← eC, ec_comm R Q] at h3
  rw [ec_comm Q P] at h2
  rw [ec_comm R P, ec_comm R Q] at h4
  rw [ec_comm S P, ec_comm S Q, ec_comm S R] at h5
  exact ⟨⟨h1.2, by rw [h3]⟩, h1.1, h2, h4, h5⟩

omit [DecidableEq E] in
theorem quad_aux {A C P Q R S : Finset V} (eA : A = P ∪ Q) (eC : C = P ∪ R) (eA' : Aᶜ = R ∪ S)
    (eC' : Cᶜ = Q ∪ S)
    (h : ∀ x, (x ∈ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∉ S) ∨ (x ∉ P ∧ x ∈ Q ∧ x ∉ R ∧ x ∉ S) ∨
      (x ∉ P ∧ x ∉ Q ∧ x ∈ R ∧ x ∉ S) ∨ (x ∉ P ∧ x ∉ Q ∧ x ∉ R ∧ x ∈ S)) :
    (cutCard G A = ee G P R + ee G P S + ee G Q R + ee G Q S ∧
      cutCard G C = ee G P Q + ee G P S + ee G Q R + ee G R S) ∧
    (cutCard G P = ee G P Q + ee G P R + ee G P S ∧ cutCard G Q = ee G P Q + ee G Q R + ee G Q S ∧
      cutCard G R = ee G P R + ee G Q R + ee G R S ∧
      cutCard G S = ee G P S + ee G Q S + ee G R S) ∧
    (ee G P Aᶜ = ee G P R + ee G P S ∧ ee G Q Aᶜ = ee G Q R + ee G Q S ∧
      ee G R A = ee G P R + ee G Q R ∧ ee G S A = ee G P S + ee G Q S) ∧
    A.card = P.card + Q.card ∧ C.card = P.card + R.card ∧ Aᶜ.card = R.card + S.card ∧
      Cᶜ.card = Q.card + S.card := by
  have dPQ : Disjoint P Q := Finset.disjoint_left.mpr fun x a b ↦ by
    rcases h x with c | c | c | c <;> simp_all
  have dPR : Disjoint P R := Finset.disjoint_left.mpr fun x a b ↦ by
    rcases h x with c | c | c | c <;> simp_all
  have dRS : Disjoint R S := Finset.disjoint_left.mpr fun x a b ↦ by
    rcases h x with c | c | c | c <;> simp_all
  have dQS : Disjoint Q S := Finset.disjoint_left.mpr fun x a b ↦ by
    rcases h x with c | c | c | c <;> simp_all
  obtain ⟨h1, h2⟩ := quad_cuts (G := G) eA eC h
  refine ⟨h1, h2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [eA', ee, ec_union _ dRS]
  · rw [eA', ee, ec_union _ dRS]
  · rw [eA, ee, ec_union _ dPQ, ec_comm R P, ec_comm R Q]
  · rw [eA, ee, ec_union _ dPQ, ec_comm S P, ec_comm S Q]
  · rw [eA, Finset.card_union_of_disjoint dPQ]
  · rw [eC, Finset.card_union_of_disjoint dPR]
  · rw [eA', Finset.card_union_of_disjoint dRS]
  · rw [eC', Finset.card_union_of_disjoint dQS]

omit [DecidableEq E] in
/-- The four parts of the vertex set given by two cuts, with (3) (`nh:sum`) for all of them. -/
theorem quad (G : LoopMultigraph V E) {A C P Q R S : Finset V} (hP : P = A ∩ C) (hQ : Q = A \ C)
    (hR : R = C \ A) (hS : S = (A ∪ C)ᶜ) :
    (cutCard G A = ee G P R + ee G P S + ee G Q R + ee G Q S ∧
      cutCard G C = ee G P Q + ee G P S + ee G Q R + ee G R S) ∧
    (cutCard G P = ee G P Q + ee G P R + ee G P S ∧ cutCard G Q = ee G P Q + ee G Q R + ee G Q S ∧
      cutCard G R = ee G P R + ee G Q R + ee G R S ∧
      cutCard G S = ee G P S + ee G Q S + ee G R S) ∧
    (ee G P Aᶜ = ee G P R + ee G P S ∧ ee G Q Aᶜ = ee G Q R + ee G Q S ∧
      ee G R A = ee G P R + ee G Q R ∧ ee G S A = ee G P S + ee G Q S) ∧
    A.card = P.card + Q.card ∧ C.card = P.card + R.card ∧ Aᶜ.card = R.card + S.card ∧
      Cᶜ.card = Q.card + S.card := by
  subst hP hQ hR hS
  have t : ∀ x, (x ∈ A ∩ C ↔ x ∈ A ∧ x ∈ C) ∧ (x ∈ A \ C ↔ x ∈ A ∧ x ∉ C) ∧
      (x ∈ C \ A ↔ x ∈ C ∧ x ∉ A) ∧ (x ∈ (A ∪ C)ᶜ ↔ x ∉ A ∧ x ∉ C) := fun x ↦ by simp
  have eA : A = A ∩ C ∪ A \ C := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have eC : C = A ∩ C ∪ C \ A := by
    ext x; by_cases a : x ∈ A <;> by_cases c : x ∈ C <;> simp [a, c]
  have eA' : Aᶜ = C \ A ∪ (A ∪ C)ᶜ := by
    ext x; by_cases a : x ∈ A <;> by_cases c : x ∈ C <;> simp [a, c]
  have eC' : Cᶜ = A \ C ∪ (A ∪ C)ᶜ := by
    ext x; by_cases a : x ∈ A <;> by_cases c : x ∈ C <;> simp [a, c]
  exact quad_aux eA eC eA' eC' fun x ↦ by
    obtain ⟨t1, t2, t3, t4⟩ := t x
    rw [t1, t2, t3, t4]
    by_cases a : x ∈ A <;> by_cases c : x ∈ C <;> simp [a, c]

end Cuts
end FrankNonStrong
end GraphPuzzles
