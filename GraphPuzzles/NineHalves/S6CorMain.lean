module

public import GraphPuzzles.NineHalves.S6Statements
public import GraphPuzzles.NineHalves.S2GenMain
public import GraphPuzzles.NineHalves.S2DistMain

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: the corners of two cuts with five edges

The central part of the proof of v1 Lemma 6.3. The edges of a cyclic cut with five edges are pairwise
disjoint, so every vertex has a neighbour in its own corner (`exists_neighbour`). Hence a corner is
left by at least four edges, and by exactly four only if it has two vertices (`corner_bound`). The
submodular inequalities then give `locCornerStatement`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S6Cor

open LoopMultigraph SixFlow FiveFlowOddness FrankPermutation

set_option linter.unusedSectionVars false

universe u v

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a cyclically `5`-edge-connected cubic graph let `C` be a non-empty vertex set in which every
vertex is joined to another one, and whose complement has a cycle. Then `C` is left by at least four
edges, and by exactly four only if it has two vertices. -/
theorem corner_bound {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) {C : Finset V} (hne : C.Nonempty)
    (hnb : ∀ v ∈ C, ∃ w ∈ C, w ≠ v ∧ InConn G Finset.univ C v w) (hc : HasCycle G Cᶜ) :
    4 ≤ cutCard G C ∧ (cutCard G C = 4 → C.card = 2) := by
  by_cases hC : HasCycle G C
  · have := hcyc C ⟨hC, hc⟩
    omega
  have hf := S2Gen.preForestStatement V E G hdeg C hC
  obtain ⟨v, hv⟩ := hne
  have hr : 0 < (compsIn G C).card :=
    Finset.card_pos.2 ⟨_, FCuts.mem_compsIn.2 ⟨v, hv, rfl⟩⟩
  have hm : (compsIn G C).card * 2 ≤ C.card := by
    rw [FCuts.card_eq_sum (G := G) (X := C), ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun K hK ↦ ?_
    obtain ⟨x, hx, rfl⟩ := FCuts.mem_compsIn.1 hK
    obtain ⟨w, hw, hwx, hj⟩ := hnb x hx
    exact Finset.one_lt_card.2
      ⟨w, FCuts.mem_compAt.2 ⟨hw, hj⟩, x, FCuts.mem_compAt.2 ⟨hx, .refl⟩, hwx⟩
  omega

/-- The edge `e` joins the vertices `v` and `w`. -/
def Joins (G : LoopMultigraph V E) (e : E) (v w : V) : Prop :=
  (G.endAt e 0 = v ∧ G.endAt e 1 = w) ∨ (G.endAt e 0 = w ∧ G.endAt e 1 = v)

/-- Every vertex has a neighbour on its own side of both cuts, that is, in its own corner. -/
def HasCornerNeighbours (G : LoopMultigraph V E) (X Z : Finset V) : Prop :=
  ∀ v, ∃ w e, w ≠ v ∧ Joins G e v w ∧ (v ∈ X ↔ w ∈ X) ∧ (v ∈ Z ↔ w ∈ Z)

/-- In a corner every vertex is joined to another vertex of the corner. The corner is any set `C`
whose elements are determined by their sides of the two cuts. -/
theorem corner_neighbour {G : LoopMultigraph V E} {X Z C : Finset V}
    (h : HasCornerNeighbours G X Z)
    (hC : ∀ v w, (v ∈ X ↔ w ∈ X) → (v ∈ Z ↔ w ∈ Z) → v ∈ C → w ∈ C) :
    ∀ v ∈ C, ∃ w ∈ C, w ≠ v ∧ InConn G Finset.univ C v w := by
  intro v hv
  obtain ⟨w, e, hne, hj, h1, h2⟩ := h v
  have hw := hC v w h1 h2 hv
  refine ⟨w, hw, hne, .single ⟨e, Finset.mem_univ _, ?_, hj⟩⟩
  unfold Inside
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · exact ⟨hv, hw⟩
  · exact ⟨hw, hv⟩

theorem hasCycle_compl {G : LoopMultigraph V E} {X C : Finset V} (h : HasCycle G Xᶜ)
    (hC : C ⊆ X) : HasCycle G Cᶜ :=
  Shore.HasCycle.mono h (Finset.compl_subset_compl.2 hC)

/-- `corner_bound` for the corner `X ∩ Z`. -/
theorem inter_bound {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) {X Z : Finset V} (h : HasCornerNeighbours G X Z)
    (hX : HasCycle G Xᶜ) (hne : (X ∩ Z).Nonempty) :
    4 ≤ cutCard G (X ∩ Z) :=
  (corner_bound hdeg hcyc hne (corner_neighbour h fun v w h1 h2 ↦ by
    rw [Finset.mem_inter, Finset.mem_inter, h1, h2]; exact id)
    (hasCycle_compl hX Finset.inter_subset_left)).1

/-- `corner_bound` for the corner `X \ Z`. -/
theorem sdiff_bound {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) {X Z : Finset V} (h : HasCornerNeighbours G X Z)
    (hX : HasCycle G Xᶜ) (hne : (X \ Z).Nonempty) :
    4 ≤ cutCard G (X \ Z) ∧ (cutCard G (X \ Z) = 4 → (X \ Z).card = 2) :=
  corner_bound hdeg hcyc hne (corner_neighbour h fun v w h1 h2 ↦ by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, h1, h2]; exact id)
    (hasCycle_compl hX Finset.sdiff_subset)

/-- `corner_bound` for the corner `(X ∪ Z)ᶜ`. -/
theorem union_bound {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) {X Z : Finset V} (h : HasCornerNeighbours G X Z)
    (hX : HasCycle G X) (hne : (X ∪ Z)ᶜ.Nonempty) :
    4 ≤ cutCard G (X ∪ Z) := by
  rw [← Shore.cutCard_compl G (X ∪ Z)]
  have hc : HasCycle G (X ∪ Z)ᶜᶜ := by
    rw [compl_compl]
    exact Shore.HasCycle.mono hX Finset.subset_union_left
  exact (corner_bound hdeg hcyc hne (corner_neighbour h fun v w h1 h2 ↦ by
    rw [Finset.mem_compl, Finset.mem_compl, Finset.mem_union, Finset.mem_union, h1, h2]
    exact id) hc).1

/-- The arithmetic of the corner argument: `m₁`, `m₂`, `m₃` are the sizes of `X ∩ Z`, `X \ Z`,
`Z \ X`, `m₄` is the size of `X ∪ Z`, and `d₁`, …, `d₄` are the sizes of their cuts. -/
theorem corner_arith {x z m₁ m₂ m₃ m₄ d₁ d₂ d₃ d₄ : ℕ} (p₁ : m₁ % 2 = d₁ % 2)
    (p₂ : m₂ % 2 = d₂ % 2) (p₃ : m₃ % 2 = d₃ % 2) (p₄ : m₄ % 2 = d₄ % 2) (px : x % 2 = 5 % 2)
    (pz : z % 2 = 5 % 2) (c₁ : m₁ + m₂ = x) (c₂ : m₁ + m₃ = z) (c₃ : m₄ + m₁ = x + z)
    (hodd : m₁ % 2 = 1) (b₁ : 4 ≤ d₁) (b₂ : 4 ≤ d₂) (b₃ : 4 ≤ d₃) (b₄ : 4 ≤ d₄)
    (s₁ : d₁ + d₄ ≤ 5 + 5) (s₂ : d₂ + d₃ ≤ 5 + 5) : d₁ = 5 ∧ d₄ = 5 ∧ (d₂ = 4 ∨ d₃ = 4) := by
  have e₁ : d₁ % 2 = 1 := by omega
  have e₂ : d₂ % 2 = 0 := by omega
  have e₃ : d₃ % 2 = 0 := by omega
  have e₄ : d₄ % 2 = 1 := by omega
  clear p₁ p₂ p₃ p₄ px pz c₁ c₂ c₃ hodd
  omega

/-- The corner argument for two cyclic cuts with five edges of a cyclically `5`-edge-connected cubic
graph in which every vertex has a neighbour in its own corner. -/
theorem corners {G : LoopMultigraph V E} (hdeg : ∀ v, G.degree v = 3)
    (hcyc : NoCyclicCutBelow G 5) {X Z : Finset V} (h : HasCornerNeighbours G X Z)
    (hXc : IsCyclicCut G X) (hX5 : cutCard G X = 5) (hZc : IsCyclicCut G Z)
    (hZ5 : cutCard G Z = 5) (h1 : (X ∩ Z).Nonempty) (h2 : (X \ Z).Nonempty)
    (h3 : (Z \ X).Nonempty) (h4 : (X ∪ Z)ᶜ.Nonempty) (hodd : Odd (X ∩ Z).card) :
    cutCard G (X ∩ Z) = 5 ∧ cutCard G (X ∪ Z)ᶜ = 5 ∧ ((X \ Z).card = 2 ∨ (Z \ X).card = 2) := by
  have h' : HasCornerNeighbours G Z X := fun v ↦ by
    obtain ⟨w, e, hne, hj, hs, ht⟩ := h v
    exact ⟨w, e, hne, hj, ht, hs⟩
  have b2 := sdiff_bound hdeg hcyc h hXc.2 h2
  have b3 := sdiff_bound hdeg hcyc h' hZc.2 h3
  obtain ⟨s1, s2, -, -⟩ := S2Gen.preSubmodStatement V E G X Z
  rw [hX5, hZ5] at s1 s2
  have par : ∀ Y : Finset V, Y.card % 2 = cutCard G Y % 2 := fun Y ↦ by
    have := ((S2Gen.preParityStatement V E G hdeg).2 Y).1
    rw [Nat.even_iff, Nat.even_iff] at this
    omega
  have pX := par X
  have pZ := par Z
  rw [hX5] at pX
  rw [hZ5] at pZ
  have c2 := Finset.card_inter_add_card_sdiff Z X
  rw [Finset.inter_comm] at c2
  rw [Shore.cutCard_compl G (X ∪ Z)]
  obtain ⟨r1, r2, r3⟩ := corner_arith (par _) (par _) (par _) (par _) pX pZ
    (Finset.card_inter_add_card_sdiff X Z) c2 (Finset.card_union_add_card_inter X Z)
    (Nat.odd_iff.1 hodd) (inter_bound hdeg hcyc h hXc.2 h1) b2.1 b3.1
    (union_bound hdeg hcyc h hXc.1 h4) s1 s2
  exact ⟨r1, r2, r3.imp b2.2 b3.2⟩

end General

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- No two edges of the cut of `X` share a vertex. -/
def DisjointCut (X : Finset (Frame.Vertex n)) : Prop :=
  ∀ e e', Crosses F.graph X e → Crosses F.graph X e' → e ≠ e' →
    ∀ i j, F.graph.endAt e i ≠ F.graph.endAt e' j

variable {F}

/-- If the edges of the cut of `X` are disjoint, then at most one of two edges at `v` leaves the
side of `v`. -/
theorem same_side {X : Finset (Frame.Vertex n)} (hX : DisjointCut F X) {e e' : Frame.Edge n}
    {v w w' : Frame.Vertex n} (he : Joins F.graph e v w) (he' : Joins F.graph e' v w') (hne : e ≠ e') :
    (v ∈ X ↔ w ∈ X) ∨ (v ∈ X ↔ w' ∈ X) := by
  by_contra hcon
  rw [not_or] at hcon
  have key : ∀ {f : Frame.Edge n} {x : Frame.Vertex n}, Joins F.graph f v x → ¬ (v ∈ X ↔ x ∈ X) →
      Crosses F.graph X f ∧ ∃ i, F.graph.endAt f i = v := by
    rintro f x (⟨h0, h1⟩ | ⟨h0, h1⟩) h
    · refine ⟨?_, 0, h0⟩
      unfold Crosses
      rw [h0, h1]
      tauto
    · refine ⟨?_, 1, h1⟩
      unfold Crosses
      rw [h0, h1]
      tauto
  obtain ⟨hc, i, hi⟩ := key he hcon.1
  obtain ⟨hc', j, hj⟩ := key he' hcon.2
  exact hX e e' hc hc' hne i j (hi.trans hj.symm)

/-- Every vertex has a neighbour in its own corner of two cuts with disjoint edges. -/
theorem exists_neighbour (hn : 3 ≤ n) {X Z : Finset (Frame.Vertex n)} (hX : DisjointCut F X)
    (hZ : DisjointCut F Z) : HasCornerNeighbours F.graph X Z := by
  rintro ⟨c, u⟩
  have hd := S2Dist.preDistStatement n F c u u
  have hsp : F.succ c (F.pred c u) = u := hd.1
  obtain ⟨hs, hp, -⟩ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hn
  have j1 : Joins F.graph (.inl (c, u)) (c, u) (c, F.succ c u) := .inl ⟨rfl, rfl⟩
  have j2 : Joins F.graph (.inl (c, F.pred c u)) (c, u) (c, F.pred c u) :=
    .inr ⟨rfl, congrArg (Prod.mk c) hsp⟩
  have j3 : Joins F.graph (.inr u) (c, u) (!c, u) := by
    cases c
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  have n12 : (Sum.inl (c, u) : Frame.Edge n) ≠ .inl (c, F.pred c u) := by
    simpa using hp.symm
  have n13 : (Sum.inl (c, u) : Frame.Edge n) ≠ .inr u := by simp
  have n23 : (Sum.inl (c, F.pred c u) : Frame.Edge n) ≠ .inr u := by simp
  have w1 : ((c, F.succ c u) : Frame.Vertex n) ≠ (c, u) := by simpa using hs
  have w2 : ((c, F.pred c u) : Frame.Vertex n) ≠ (c, u) := by simpa using hp
  have w3 : ((!c, u) : Frame.Vertex n) ≠ (c, u) := by simp
  have x12 := same_side hX j1 j2 n12
  have x13 := same_side hX j1 j3 n13
  have x23 := same_side hX j2 j3 n23
  have z12 := same_side hZ j1 j2 n12
  have z13 := same_side hZ j1 j3 n13
  have z23 := same_side hZ j2 j3 n23
  by_cases h1 : ((c, u) ∈ X ↔ (c, F.succ c u) ∈ X) ∧ ((c, u) ∈ Z ↔ (c, F.succ c u) ∈ Z)
  · exact ⟨_, _, w1, j1, h1⟩
  by_cases h2 : ((c, u) ∈ X ↔ (c, F.pred c u) ∈ X) ∧ ((c, u) ∈ Z ↔ (c, F.pred c u) ∈ Z)
  · exact ⟨_, _, w2, j2, h2⟩
  refine ⟨_, _, w3, j3, ?_⟩
  clear j1 j2 j3 n12 n13 n23 w1 w2 w3 hd
  generalize ((c, u) ∈ X ↔ (c, F.succ c u) ∈ X) = a1 at *
  generalize ((c, u) ∈ X ↔ (c, F.pred c u) ∈ X) = a2 at *
  generalize ((c, u) ∈ X ↔ (!c, u) ∈ X) = a3 at *
  generalize ((c, u) ∈ Z ↔ (c, F.succ c u) ∈ Z) = b1 at *
  generalize ((c, u) ∈ Z ↔ (c, F.pred c u) ∈ Z) = b2 at *
  generalize ((c, u) ∈ Z ↔ (!c, u) ∈ Z) = b3 at *
  tauto

/-- The corner argument in the proof of **v1 Lemma 6.3** (`loc:nosplit`). -/
theorem locCornerStatement (hGraph : PreGraphStatement) (hFive : PreFivecutStatement) :
    LocCornerStatement := by
  intro n _ F hcyc hn X Z hXc hX5 hZc hZ5 h1 h2 h3 h4 hodd
  have hX : DisjointCut F X := (hFive n F hcyc hn X hXc hX5).1
  have hZ : DisjointCut F Z := (hFive n F hcyc hn Z hZc hZ5).1
  have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn
  exact corners (hGraph n F).1 hcyc (exists_neighbour hn3 hX hZ) hXc hX5 hZc hZ5 h1 h2 h3 h4 hodd

end S6Cor
end NineHalves
end GraphPuzzles
