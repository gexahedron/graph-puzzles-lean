module

public import GraphPuzzles.PrimitiveSnark.Defs
public import GraphPuzzles.FinGraph.FinGraphBetween
public import GraphPuzzles.FinGraph.FinGraphSmallCycles

@[expose] public section

/-!
# Section 4 of *Graph Puzzles IV.5*: basic facts

General facts about vertex sets of a cubic graph used in the proof of Proposition 4.1:

* `Cut.nb G v Z`, the number of edges between a vertex `v` and a set `Z`, and the identities
  that turn local degree computations into linear arithmetic (`degIn_eq_nb`, `nb_union`,
  `sum_nb`, `card_edgesIn_insert`);
* connectivity of induced subgraphs in the cut form of `InducedConnected` (`ic_iff`): unions,
  adding a vertex, removing a set joined to the rest by at most one edge (`ic_sdiff_pendant`),
  removing vertices from an even connected set (`ic_sdiff_even`) or a vertex of degree two of a
  `2`-edge-connected subset (`ic_erase_tec`);
* edge counts: a connected `G[X]` has at least `|X| - 1` edges (`card_le_card_edgesIn_add_one`),
  so a connected `G[X]` with at most `|X| - 1` edges has two leaves (`exists_two_leaves`), and
  one with at least `|X|` edges contains a cycle (`hasCycle_of_card_le`);
* `2`-edge-connected sets (`TEC`): a minimal vertex set containing a cycle is `2`-edge-connected
  (`exists_tec_of_hasCycle`), and a vertex set containing a cycle has at least five vertices
  when the girth is at least five (`five_le_card_of_hasCycle`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

/-- The standing hypotheses of Section 4: a simple cubic graph of girth at least five in which
every edge cut separating two sets of at least two vertices has at least four edges. -/
structure Setting (G : FinGraph) : Prop where
  closed : G.IsClosed
  cubic : G.IsCubic
  girth : G.Girth5
  simple : IsSimple G
  cut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card

variable {G : FinGraph}

/-- The number of edges between the vertex `v` and the set `Z`. -/
def nb (G : FinGraph) (v : ℕ) (Z : Finset ℕ) : ℕ := (G.between {v} Z).card

/-- `a` and `b` are joined by an edge. -/
def Adj (G : FinGraph) (a b : ℕ) : Prop := ∃ e ∈ G.Es, G.Joins e a b

/-! ### Edges between sets -/

theorem between_mono {A A' B B' : Finset ℕ} (hA : A ⊆ A') (hB : B ⊆ B') :
    G.between A B ⊆ G.between A' B' := by
  intro e he
  rw [mem_between] at he ⊢
  rcases he with ⟨he, h | h⟩
  · exact ⟨he, Or.inl ⟨hA h.1, hB h.2⟩⟩
  · exact ⟨he, Or.inr ⟨hB h.1, hA h.2⟩⟩

theorem card_between_mono {A A' B B' : Finset ℕ} (hA : A ⊆ A') (hB : B ⊆ B') :
    (G.between A B).card ≤ (G.between A' B').card :=
  card_le_card (between_mono hA hB)

theorem between_empty_left (B : Finset ℕ) : G.between ∅ B = ∅ := by
  ext e
  simp [mem_between]

theorem between_empty_right (A : Finset ℕ) : G.between A ∅ = ∅ := by
  ext e
  simp [mem_between]

theorem card_between_union_left {A A' B : Finset ℕ} (hAB : Disjoint A B) (hA'B : Disjoint A' B)
    (h : Disjoint A A') :
    (G.between (A ∪ A') B).card = (G.between A B).card + (G.between A' B).card := by
  rw [between_comm, card_between_union_right (Disjoint.symm hAB) (Disjoint.symm hA'B) h,
    between_comm B A, between_comm B A']

theorem between_union_right_eq {A B B' : Finset ℕ} (hAB : Disjoint A B) (hAB' : Disjoint A B')
    (h : Disjoint B B') : G.between A (B ∪ B') = G.between A B ∪ G.between A B' :=
  (between_union_right hAB hAB' h).1

/-- The edges between `A` and `B` are counted by the edges between the vertices of `A` and `B`. -/
theorem sum_nb {A B : Finset ℕ} (h : Disjoint A B) :
    ∑ v ∈ A, nb G v B = (G.between A B).card := by
  induction A using Finset.induction_on with
  | empty => simp [between_empty_left]
  | insert a A ha ih =>
    have hA : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) h
    have ha' : Disjoint {a} B :=
      Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) h
    rw [Finset.sum_insert ha, ih hA, Finset.insert_eq,
      card_between_union_left ha' hA (Finset.disjoint_singleton_left.mpr ha)]
    rfl

theorem nb_union {v : ℕ} {A B : Finset ℕ} (hA : v ∉ A) (hB : v ∉ B) (h : Disjoint A B) :
    nb G v (A ∪ B) = nb G v A + nb G v B :=
  card_between_union_right (Finset.disjoint_singleton_left.mpr hA)
    (Finset.disjoint_singleton_left.mpr hB) h

theorem nb_mono {v : ℕ} {A B : Finset ℕ} (h : A ⊆ B) : nb G v A ≤ nb G v B :=
  card_between_mono (subset_refl _) h

theorem nb_empty (v : ℕ) : nb G v ∅ = 0 := by
  simp [nb, between_empty_right]

theorem mem_between_singleton {a b e : ℕ} : e ∈ G.between {a} {b} ↔ e ∈ G.Es ∧ G.Joins e a b := by
  rw [mem_between]
  simp only [Finset.mem_singleton, Joins]

theorem joins_eq_or_eq {e a b c d : ℕ} (h₁ : G.Joins e a b) (h₂ : G.Joins e c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h₁ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h₂ with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact Or.inl ⟨h0.symm.trans h0', h1.symm.trans h1'⟩
  · exact Or.inr ⟨h0.symm.trans h0', h1.symm.trans h1'⟩
  · exact Or.inr ⟨h1.symm.trans h1', h0.symm.trans h0'⟩
  · exact Or.inl ⟨h1.symm.trans h1', h0.symm.trans h0'⟩

/-- The sides of an edge between two sets. -/
theorem sides_of_mem_between {A B : Finset ℕ} {e a b : ℕ} (he : e ∈ G.between A B)
    (hj : G.Joins e a b) : (a ∈ A ∧ b ∈ B) ∨ (a ∈ B ∧ b ∈ A) := by
  rw [mem_between] at he
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at he
  · exact he.2
  · exact he.2.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)

theorem adj_iff_nb_pos {a b : ℕ} : Adj G a b ↔ 0 < nb G a {b} := by
  unfold Adj nb
  rw [Finset.card_pos]
  constructor
  · rintro ⟨e, he, hj⟩
    exact ⟨e, mem_between_singleton.mpr ⟨he, hj⟩⟩
  · rintro ⟨e, he⟩
    exact ⟨e, (mem_between_singleton.mp he).1, (mem_between_singleton.mp he).2⟩

theorem Adj.symm {a b : ℕ} (h : Adj G a b) : Adj G b a := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, he, hj.symm⟩

theorem nb_comm (a b : ℕ) : nb G a {b} = nb G b {a} := by
  unfold nb
  rw [between_comm]

theorem Adj.mem_vs (hcl : G.IsClosed) {a b : ℕ} (h : Adj G a b) : a ∈ G.Vs ∧ b ∈ G.Vs := by
  obtain ⟨e, he, hj⟩ := h
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0 ▸ hcl e he 0, h1 ▸ hcl e he 1⟩
  · exact ⟨h1 ▸ hcl e he 1, h0 ▸ hcl e he 0⟩

theorem Adj.ne (hs : IsSimple G) {a b : ℕ} (h : Adj G a b) : a ≠ b := by
  obtain ⟨e, he, hj⟩ := h
  intro hab
  subst hab
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact hs.1 e he (h0.trans h1.symm)

theorem nb_singleton_le_one (hs : IsSimple G) (a b : ℕ) : nb G a {b} ≤ 1 := by
  unfold nb
  rw [Finset.card_le_one]
  intro e he f hf
  rw [mem_between_singleton] at he hf
  by_contra hef
  apply hs.2 e he.1 f hf.1 hef
  rcases he.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hf.2 with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact Or.inl ⟨h0.trans h0'.symm, h1.trans h1'.symm⟩
  · exact Or.inr ⟨h0.trans h1'.symm, h1.trans h0'.symm⟩
  · exact Or.inr ⟨h0.trans h1'.symm, h1.trans h0'.symm⟩
  · exact Or.inl ⟨h0.trans h0'.symm, h1.trans h1'.symm⟩

theorem nb_singleton_eq_one (hs : IsSimple G) {a b : ℕ} (h : Adj G a b) : nb G a {b} = 1 := by
  have h1 := nb_singleton_le_one hs a b
  have h2 := adj_iff_nb_pos.mp h
  omega

theorem nb_singleton_eq_zero {a b : ℕ} (h : ¬ Adj G a b) : nb G a {b} = 0 := by
  by_contra h'
  exact h (adj_iff_nb_pos.mpr (Nat.pos_of_ne_zero h'))

/-- The number of edges from `v` to `Z` is the sum over `Z` of the edges from `v` to its
vertices. -/
theorem nb_eq_sum {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z) : nb G v Z = ∑ a ∈ Z, nb G v {a} := by
  unfold nb
  rw [between_comm, ← sum_nb (Finset.disjoint_singleton_right.mpr hv)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold nb
  rw [between_comm]

open Classical in
/-- In a simple graph the number of edges from `v` to `Z` is the number of neighbours of `v`
in `Z`. -/
theorem card_nbrs (hs : IsSimple G) {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z) :
    (Z.filter fun a ↦ Adj G v a).card = nb G v Z := by
  rw [nb_eq_sum hv, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : Adj G v a
  · rw [ite_eq_left h, nb_singleton_eq_one hs h]
  · rw [ite_eq_right h, nb_singleton_eq_zero h]

/-! ### Degrees inside a set -/

/-- In a graph without loops the degree of `v ∈ X` inside `G[X]` is the number of edges from `v`
to the other vertices of `X`. -/
theorem degIn_eq_nb (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ X) :
    G.degIn (G.edgesIn X) v = nb G v (X.erase v) := by
  have h := degIn_edgesIn_insert H.girth H.closed (Finset.notMem_erase v X) (hX hv)
  rw [Finset.insert_erase hv] at h
  rw [h, nb, between_comm]

theorem edgesIn_eq_es (hcl : G.IsClosed) : G.edgesIn G.Vs = G.Es := by
  ext e
  rw [mem_edgesIn]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcl e h⟩⟩

theorem nb_vs_erase (H : Setting G) {v : ℕ} (hv : v ∈ G.Vs) : nb G v (G.Vs.erase v) = 3 := by
  rw [← degIn_eq_nb H (subset_refl _) hv, edgesIn_eq_es H.closed]
  exact H.cubic v hv

/-- The degree of `v ∈ X` inside `G[X]` and the number of edges from `v` to the other side add up
to three. -/
theorem degIn_add_nb_compl (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ X) :
    G.degIn (G.edgesIn X) v + nb G v (G.Vs \ X) = 3 := by
  rw [degIn_eq_nb H hX hv, ← nb_union (Finset.notMem_erase v X)
    (fun h ↦ (Finset.mem_sdiff.mp h).2 hv), ← nb_vs_erase H (hX hv)]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, hX h2⟩
      · exact ⟨fun h ↦ h2 (h ▸ hv), h1⟩
    · rintro ⟨h1, h2⟩
      by_cases h : w ∈ X
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h2, h⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)

/-- For `v ∈ B ⊆ Y`, the degree of `v` in `G[Y]` is its degree in `G[B]` plus the number of edges
from `v` to `Y \ B`. -/
theorem degIn_eq_add (H : Setting G) {B Y : Finset ℕ} (hY : Y ⊆ G.Vs) (hB : B ⊆ Y) {v : ℕ}
    (hv : v ∈ B) : G.degIn (G.edgesIn Y) v = G.degIn (G.edgesIn B) v + nb G v (Y \ B) := by
  rw [degIn_eq_nb H hY (hB hv), degIn_eq_nb H (hB.trans hY) hv, ← nb_union (Finset.notMem_erase v B)
    (fun h ↦ (Finset.mem_sdiff.mp h).2 hv)]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : w ∈ B
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h2, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, hB h2⟩
      · exact ⟨fun h ↦ h2 (h ▸ hv), h1⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)

theorem degIn_le_three (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ X) :
    G.degIn (G.edgesIn X) v ≤ 3 := by
  have := degIn_add_nb_compl H hX hv
  omega

theorem degIn_mono_set {X Y : Finset ℕ} (h : X ⊆ Y) (v : ℕ) :
    G.degIn (G.edgesIn X) v ≤ G.degIn (G.edgesIn Y) v :=
  degIn_mono (edgesIn_mono h) v

/-- The handshake identity inside a set. -/
theorem sum_degIn_edgesIn (X : Finset ℕ) :
    ∑ v ∈ X, G.degIn (G.edgesIn X) v = 2 * (G.edgesIn X).card := by
  rw [sum_degIn_eq, Finset.sum_congr rfl (fun e he ↦ endsIn_of_mem_edgesIn he)]
  simp [mul_comm]

/-- The handshake identity for a subset `Z` of `X`, counted with degrees in `G[X]`. -/
theorem sum_degIn_subset (H : Setting G) {Z X : Finset ℕ} (hX : X ⊆ G.Vs) (hZ : Z ⊆ X) :
    ∑ v ∈ Z, G.degIn (G.edgesIn X) v = 2 * (G.edgesIn Z).card + (G.between Z (X \ Z)).card := by
  rw [← sum_degIn_edgesIn, ← sum_nb Finset.disjoint_sdiff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v hv ↦ degIn_eq_add H hX hZ hv

/-- Edges of `G[Z ∪ {v}]`. -/
theorem card_edgesIn_insert (H : Setting G) {Z : Finset ℕ} {v : ℕ} (hv : v ∉ Z) :
    (G.edgesIn (insert v Z)).card = (G.edgesIn Z).card + nb G v Z := by
  have h0 : G.edgesIn {v} = ∅ := by
    ext e
    simp only [mem_edgesIn, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro he h
    exact H.simple.1 e he ((h 0).trans (h 1).symm)
  rw [Finset.insert_eq, card_edgesIn_union (Finset.disjoint_singleton_left.mpr hv), h0]
  simp [nb]

/-- Edges of `G[X]` after deleting a vertex. -/
theorem card_edgesIn_erase (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ X) :
    (G.edgesIn X).card = (G.edgesIn (X.erase v)).card + G.degIn (G.edgesIn X) v := by
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [card_edgesIn_insert H (Finset.notMem_erase v X), degIn_eq_nb H hX hv]

/-- The two sides of a partition span the same number of edges when they have the same size. -/
theorem card_edgesIn_compl (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (hc : X.card = (G.Vs \ X).card) : (G.edgesIn (G.Vs \ X)).card = (G.edgesIn X).card := by
  have h1 := three_mul_card_eq H.cubic hX
  have h2 := three_mul_card_eq H.cubic (Finset.sdiff_subset (s := G.Vs) (t := X))
  rw [bd_compl H.closed] at h2
  omega


/-! ### Connectivity in cut form -/

theorem mem_between_sdiff {W X : Finset ℕ} (hW : W ⊆ X) {e : ℕ} :
    e ∈ G.between W (X \ W) ↔ e ∈ G.edgesIn X ∧ ¬ (G.ends e 0 ∈ W ↔ G.ends e 1 ∈ W) := by
  rw [mem_between, mem_edgesIn, Fin.forall_fin_two]
  simp only [Finset.mem_sdiff]
  have h0 := @hW (G.ends e 0)
  have h1 := @hW (G.ends e 1)
  tauto

theorem ic_cross {X W : Finset ℕ} (hc : InducedConnected G X) (hW : W ⊆ X) (hne : W.Nonempty)
    (hWX : W ≠ X) : (G.between W (X \ W)).Nonempty := by
  obtain ⟨e, he, hn⟩ := hc.2 W hW hne hWX
  exact ⟨e, (mem_between_sdiff hW).mpr ⟨he, hn⟩⟩

theorem ic_mk {X : Finset ℕ} (hne : X.Nonempty)
    (h : ∀ W ⊆ X, W.Nonempty → W ≠ X → (G.between W (X \ W)).Nonempty) : InducedConnected G X := by
  refine ⟨hne, fun W hW h1 h2 ↦ ?_⟩
  obtain ⟨e, he⟩ := h W hW h1 h2
  exact ⟨e, ((mem_between_sdiff hW).mp he).1, ((mem_between_sdiff hW).mp he).2⟩

theorem ic_singleton (v : ℕ) : InducedConnected G {v} := by
  refine ic_mk (Finset.singleton_nonempty v) fun W hW hne hWX ↦ ?_
  exact absurd ((Finset.subset_singleton_iff.mp hW).resolve_left hne.ne_empty) hWX

/-- The union of two connected sets that meet or are joined by an edge is connected. -/
theorem ic_union {A B : Finset ℕ} (hA : InducedConnected G A) (hB : InducedConnected G B)
    (hAB : (A ∩ B).Nonempty ∨ (G.between A B).Nonempty) : InducedConnected G (A ∪ B) := by
  refine ic_mk (hA.1.mono Finset.subset_union_left) fun W hW hne hWX ↦ ?_
  by_cases hWA : (W ∩ A).Nonempty ∧ ¬ A ⊆ W
  · obtain ⟨e, he⟩ := ic_cross hA Finset.inter_subset_right hWA.1
      (fun h ↦ hWA.2 (Finset.inter_eq_right.mp h))
    refine ⟨e, between_mono Finset.inter_subset_left ?_ he⟩
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hx ⊢
    tauto
  by_cases hWB : (W ∩ B).Nonempty ∧ ¬ B ⊆ W
  · obtain ⟨e, he⟩ := ic_cross hB Finset.inter_subset_right hWB.1
      (fun h ↦ hWB.2 (Finset.inter_eq_right.mp h))
    refine ⟨e, between_mono Finset.inter_subset_left ?_ he⟩
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hx ⊢
    tauto
  rw [not_and_or, not_not, Finset.not_nonempty_iff_eq_empty] at hWA hWB
  have hdisj : ∀ {Z : Finset ℕ}, W ∩ Z = ∅ → ∀ x ∈ Z, x ∉ W := by
    intro Z hZ x hx hxW
    have : x ∈ W ∩ Z := Finset.mem_inter.mpr ⟨hxW, hx⟩
    rw [hZ] at this
    exact Finset.notMem_empty x this
  rcases hWA with hWA | hWA <;> rcases hWB with hWB | hWB
  · exfalso
    obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_union.mp (hW hx) with h | h
    · exact hdisj hWA x h hx
    · exact hdisj hWB x h hx
  · rcases hAB with ⟨x, hx⟩ | ⟨e, he⟩
    · exact absurd (hWB (Finset.mem_inter.mp hx).2) (hdisj hWA x (Finset.mem_inter.mp hx).1)
    · refine ⟨e, ?_⟩
      rw [between_comm] at he
      refine between_mono hWB ?_ he
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, hdisj hWA x hx⟩
  · rcases hAB with ⟨x, hx⟩ | ⟨e, he⟩
    · exact absurd (hWA (Finset.mem_inter.mp hx).1) (hdisj hWB x (Finset.mem_inter.mp hx).2)
    · refine ⟨e, between_mono hWA ?_ he⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, hdisj hWB x hx⟩
  · exact absurd (Finset.Subset.antisymm hW (Finset.union_subset hWA hWB)) hWX

theorem ic_insert {A : Finset ℕ} {v : ℕ} (hA : InducedConnected G A) (hv : 0 < nb G v A) :
    InducedConnected G (insert v A) := by
  rw [Finset.insert_eq]
  exact ic_union (ic_singleton v) hA (Or.inr (Finset.card_pos.mp hv))

theorem between_sdiff_eq {Y T Z : Finset ℕ} (hT : T ⊆ Y) (hZ : Z ⊆ Y \ T)
    (hZe : G.between Z ((Y \ T) \ Z) = ∅) : G.between Z (Y \ Z) = G.between Z T := by
  have hsplit : Y \ Z = ((Y \ T) \ Z) ∪ T := by
    ext x
    have h1 := @hT x
    have h2 := @hZ x
    simp only [Finset.mem_sdiff, Finset.mem_union] at h2 ⊢
    tauto
  have d1 : Disjoint Z ((Y \ T) \ Z) := Finset.disjoint_sdiff
  have d2 : Disjoint Z T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    exact (Finset.mem_sdiff.mp (hZ hx)).2 hxT
  have d3 : Disjoint ((Y \ T) \ Z) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hxT
  rw [hsplit, between_union_right_eq d1 d2 d3, hZe, Finset.empty_union]

/-- If `Y \ T` is not connected (and `Y` is), then `Y \ T` splits into two nonempty parts with no
edge between them, and both parts are joined to `T`. -/
theorem split_of_not_ic {Y T : Finset ℕ} (hY : InducedConnected G Y) (hT : T ⊆ Y)
    (hne : (Y \ T).Nonempty) (hn : ¬ InducedConnected G (Y \ T)) :
    ∃ W W', W ∪ W' = Y \ T ∧ Disjoint W W' ∧ (G.between W T).Nonempty ∧
      (G.between W' T).Nonempty ∧ G.between W W' = ∅ := by
  have : ∃ W ⊆ Y \ T, W.Nonempty ∧ W ≠ Y \ T ∧ G.between W ((Y \ T) \ W) = ∅ := by
    by_contra h
    push Not at h
    exact hn (ic_mk hne fun W hW h1 h2 ↦ h W hW h1 h2)
  obtain ⟨W, hW, hWne, hWX, hWe⟩ := this
  have hW'ne : ((Y \ T) \ W).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
    exact fun h ↦ hWX (Finset.Subset.antisymm hW h)
  have hW'e : G.between ((Y \ T) \ W) ((Y \ T) \ ((Y \ T) \ W)) = ∅ := by
    rw [Finset.sdiff_sdiff_eq_self hW, between_comm, hWe]
  have hWY : W ⊆ Y := hW.trans Finset.sdiff_subset
  have hW'Y : (Y \ T) \ W ⊆ Y := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hWneY : W ≠ Y := by
    intro h
    apply hWX
    exact Finset.Subset.antisymm hW (h ▸ Finset.sdiff_subset)
  have hW'neY : (Y \ T) \ W ≠ Y := by
    intro h
    obtain ⟨x, hx⟩ := hWne
    have : x ∈ (Y \ T) \ W := by rw [h]; exact hWY hx
    exact (Finset.mem_sdiff.mp this).2 hx
  refine ⟨W, (Y \ T) \ W, Finset.union_sdiff_of_subset hW, Finset.disjoint_sdiff, ?_, ?_, hWe⟩
  · rw [← between_sdiff_eq hT hW hWe]
    exact ic_cross hY hWY hWne hWneY
  · rw [← between_sdiff_eq hT Finset.sdiff_subset hW'e]
    exact ic_cross hY hW'Y hW'ne hW'neY

theorem card_between_split {W W' T : Finset ℕ} (hWW' : Disjoint W W') (hWT : Disjoint W T)
    (hW'T : Disjoint W' T) :
    (G.between (W ∪ W') T).card = (G.between W T).card + (G.between W' T).card :=
  card_between_union_left hWT hW'T hWW'

/-- **Removing a pendant set.**  If `T ⊆ Y` is joined to `Y \ T` by at most one edge and `G[Y]` is
connected, then `G[Y \ T]` is connected. -/
theorem ic_sdiff_pendant {Y T : Finset ℕ} (hY : InducedConnected G Y) (hT : T ⊆ Y)
    (hne : (Y \ T).Nonempty) (h1 : (G.between T (Y \ T)).card ≤ 1) :
    InducedConnected G (Y \ T) := by
  by_contra hn
  obtain ⟨W, W', hU, hd, hWT, hW'T, -⟩ := split_of_not_ic hY hT hne hn
  have dT : Disjoint (Y \ T) T := Finset.sdiff_disjoint
  have hWT' : Disjoint W T := Finset.disjoint_of_subset_left (hU ▸ Finset.subset_union_left) dT
  have hW'T' : Disjoint W' T := Finset.disjoint_of_subset_left (hU ▸ Finset.subset_union_right) dT
  have := card_between_split (G := G) hd hWT' hW'T'
  rw [hU, between_comm] at this
  have := Finset.card_pos.mpr hWT
  have := Finset.card_pos.mpr hW'T
  omega

/-- The number of edges leaving a set of vertices of even degree is even. -/
theorem even_card_between (H : Setting G) {Z X : Finset ℕ} (hX : X ⊆ G.Vs) (hZ : Z ⊆ X)
    (hev : ∀ v ∈ Z, Even (G.degIn (G.edgesIn X) v)) : Even (G.between Z (X \ Z)).card := by
  have h := sum_degIn_subset H hX hZ
  have he : Even (∑ v ∈ Z, G.degIn (G.edgesIn X) v) := Finset.even_sum _ hev
  rw [h] at he
  exact (Nat.even_add.mp he).mp (even_two_mul _)

/-- **Removing vertices from an even connected set.**  If every vertex of the connected graph
`G[X]` has even degree and at most three edges join `R` to `X \ R`, then `G[X \ R]` is
connected. -/
theorem ic_sdiff_even (H : Setting G) {X R : Finset ℕ} (hX : X ⊆ G.Vs)
    (hc : InducedConnected G X) (hev : ∀ v ∈ X, Even (G.degIn (G.edgesIn X) v)) (hR : R ⊆ X)
    (hne : (X \ R).Nonempty) (h3 : (G.between (X \ R) R).card ≤ 3) :
    InducedConnected G (X \ R) := by
  by_contra hn
  obtain ⟨W, W', hU, hd, hWT, hW'T, hWW'⟩ := split_of_not_ic hc hR hne hn
  have dT : Disjoint (X \ R) R := Finset.sdiff_disjoint
  have hWsub : W ⊆ X \ R := hU ▸ Finset.subset_union_left
  have hW'sub : W' ⊆ X \ R := hU ▸ Finset.subset_union_right
  have hWT' : Disjoint W R := Finset.disjoint_of_subset_left hWsub dT
  have hW'T' : Disjoint W' R := Finset.disjoint_of_subset_left hW'sub dT
  have key : ∀ Z ⊆ X \ R, G.between Z ((X \ R) \ Z) = ∅ → (G.between Z R).Nonempty →
      2 ≤ (G.between Z R).card := by
    intro Z hZ hZe hZne
    rw [← between_sdiff_eq hR hZ hZe] at hZne ⊢
    have hev' := even_card_between H hX (hZ.trans Finset.sdiff_subset)
      (fun v hv ↦ hev v (Finset.sdiff_subset (hZ hv)))
    have := Finset.card_pos.mpr hZne
    obtain ⟨k, hk⟩ := hev'
    omega
  have hWe : G.between W ((X \ R) \ W) = ∅ := by
    rw [← hU, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm, hWW']
  have hW'e : G.between W' ((X \ R) \ W') = ∅ := by
    rw [← hU, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd, between_comm, hWW']
  have h1 := key W hWsub hWe hWT
  have h2 := key W' hW'sub hW'e hW'T
  have := card_between_split (G := G) hd hWT' hW'T'
  rw [hU] at this
  omega

/-! ### `2`-edge-connected sets -/

/-- `K` is `2`-edge-connected: it has at least two vertices and every proper nonempty subset of
`K` is left by at least two edges of `G[K]`. -/
def TEC (G : FinGraph) (K : Finset ℕ) : Prop :=
  2 ≤ K.card ∧ ∀ W ⊆ K, W.Nonempty → W ≠ K → 2 ≤ (G.between W (K \ W)).card

theorem TEC.ic {K : Finset ℕ} (h : TEC G K) : InducedConnected G K :=
  ic_mk (Finset.card_pos.mp (by have := h.1; omega)) fun W hW h1 h2 ↦
    Finset.card_pos.mp (by have := h.2 W hW h1 h2; omega)

theorem TEC.two_le_degIn (H : Setting G) {K : Finset ℕ} (hK : K ⊆ G.Vs) (h : TEC G K) {v : ℕ}
    (hv : v ∈ K) : 2 ≤ G.degIn (G.edgesIn K) v := by
  rw [degIn_eq_nb H hK hv, ← Finset.sdiff_singleton_eq_erase]
  refine h.2 {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) ?_
  intro hK'
  have := h.1
  rw [← hK', Finset.card_singleton] at this
  omega

/-- **Removing a vertex of degree two of a `2`-edge-connected subset.**  If `K ⊆ Y` is
`2`-edge-connected, `G[Y]` is connected and `v ∈ K` has degree two in `G[Y]`, then
`G[Y - v]` is connected. -/
theorem ic_erase_tec (H : Setting G) {Y K : Finset ℕ} (hY : Y ⊆ G.Vs)
    (hc : InducedConnected G Y) (hK : K ⊆ Y) (hT : TEC G K) {v : ℕ} (hv : v ∈ K)
    (h2 : G.degIn (G.edgesIn Y) v = 2) : InducedConnected G (Y.erase v) := by
  rw [← Finset.sdiff_singleton_eq_erase]
  have hne : (Y \ {v}).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hT.1; omega : 1 < K.card)
    by_cases hav : a = v
    · exact ⟨b, Finset.mem_sdiff.mpr ⟨hK hb, fun h ↦ hab (hav.trans (Finset.mem_singleton.mp h).symm)⟩⟩
    · exact ⟨a, Finset.mem_sdiff.mpr ⟨hK ha, fun h ↦ hav (Finset.mem_singleton.mp h)⟩⟩
  by_contra hn
  obtain ⟨W, W', hU, hd, hWT, hW'T, hWW'⟩ :=
    split_of_not_ic hc (Finset.singleton_subset_iff.mpr (hK hv)) hne hn
  have hvW : v ∉ W := fun h ↦ by
    have : v ∈ Y \ {v} := hU ▸ Finset.mem_union_left _ h
    simp at this
  have hvW' : v ∉ W' := fun h ↦ by
    have : v ∈ Y \ {v} := hU ▸ Finset.mem_union_right _ h
    simp at this
  have hnbW : 0 < nb G v W := by
    unfold nb
    rw [between_comm]
    exact Finset.card_pos.mpr hWT
  have hnbW' : 0 < nb G v W' := by
    unfold nb
    rw [between_comm]
    exact Finset.card_pos.mpr hW'T
  have hsum : nb G v W + nb G v W' = 2 := by
    rw [← nb_union hvW hvW' hd, hU, Finset.sdiff_singleton_eq_erase, ← degIn_eq_nb H hY (hK hv),
      h2]
  have hK2 := hT.two_le_degIn H (hK.trans hY) hv
  rw [degIn_eq_nb H (hK.trans hY) hv] at hK2
  have hKsplit : K.erase v = (W ∩ K) ∪ (W' ∩ K) := by
    ext x
    have hx : x ∈ Y \ {v} ↔ x ∈ W ∨ x ∈ W' := by rw [← hU, Finset.mem_union]
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
    have := @hK x
    tauto
  have hdK : Disjoint (W ∩ K) (W' ∩ K) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
  rw [hKsplit, nb_union (fun h ↦ hvW (Finset.mem_inter.mp h).1)
    (fun h ↦ hvW' (Finset.mem_inter.mp h).1) hdK] at hK2
  have hle1 : nb G v (W ∩ K) ≤ nb G v W := nb_mono Finset.inter_subset_left
  have hle2 : nb G v (W' ∩ K) ≤ nb G v W' := nb_mono Finset.inter_subset_left
  have hA1 : nb G v (W ∩ K) = 1 := by omega
  have hAne : (W ∩ K).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, nb_empty] at hA1
    exact absurd hA1 (by decide)
  have hAK : W ∩ K ≠ K := fun h ↦ hvW (Finset.mem_inter.mp (h.symm ▸ hv : v ∈ W ∩ K)).1
  have h2' := hT.2 (W ∩ K) Finset.inter_subset_right hAne hAK
  have hsub : K \ (W ∩ K) ⊆ (W' ∩ K) ∪ {v} := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx
    by_cases hxv : x = v
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxv)
    · have : x ∈ K.erase v := Finset.mem_erase.mpr ⟨hxv, hx.1⟩
      rw [hKsplit, Finset.mem_union, Finset.mem_inter, Finset.mem_inter] at this
      rcases this with h | h
      · exact absurd ⟨h.1, hx.1⟩ hx.2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr h)
  have hle := card_between_mono (G := G) (subset_refl (W ∩ K)) hsub
  have hd1 : Disjoint (W ∩ K) (W' ∩ K) := hdK
  have hd2 : Disjoint (W ∩ K) {v} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ hvW (Finset.mem_inter.mp h).1
  have hd3 : Disjoint (W' ∩ K) {v} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ hvW' (Finset.mem_inter.mp h).1
  rw [card_between_union_right hd1 hd2 hd3] at hle
  have h0 : G.between (W ∩ K) (W' ∩ K) = ∅ := by
    rw [← Finset.subset_empty, ← hWW']
    exact between_mono Finset.inter_subset_left Finset.inter_subset_left
  have hv1 : (G.between (W ∩ K) {v}).card = nb G v (W ∩ K) := by
    unfold nb
    rw [between_comm]
  rw [h0, Finset.card_empty, hv1, hA1] at hle
  omega

/-! ### Edge counts -/

/-- `F` connects `X`: every proper nonempty subset of `X` is left by an edge of `F` with both
ends in `X`. -/
def ConnBy (G : FinGraph) (F X : Finset ℕ) : Prop :=
  X.Nonempty ∧ ∀ W ⊆ X, W.Nonempty → W ≠ X →
    ∃ e ∈ F, (∀ i, G.ends e i ∈ X) ∧ ¬ (G.ends e 0 ∈ W ↔ G.ends e 1 ∈ W)

theorem connBy_restrict {F X Y : Finset ℕ} {e : ℕ} (hc : ConnBy G F X) (hY : Y ⊆ X)
    (hne : Y.Nonempty) (hYX : Y ≠ X)
    (honly : ∀ f ∈ F, (∀ i, G.ends f i ∈ X) → ¬ (G.ends f 0 ∈ Y ↔ G.ends f 1 ∈ Y) → f = e) :
    ConnBy G (F.filter fun f ↦ ∀ i, G.ends f i ∈ Y) Y := by
  refine ⟨hne, fun Z hZ hZne hZY ↦ ?_⟩
  have hZX : Z ≠ X := fun h ↦ hYX (Finset.Subset.antisymm hY (h ▸ hZ))
  obtain ⟨f, hf, hfX, hfZ⟩ := hc.2 Z (hZ.trans hY) hZne hZX
  by_cases hfY : ∀ i, G.ends f i ∈ Y
  · exact ⟨f, Finset.mem_filter.mpr ⟨hf, hfY⟩, hfY, hfZ⟩
  rw [Fin.forall_fin_two] at hfY
  -- `f` has one end in `Z` and the other outside `Y`
  have hf01 : (G.ends f 0 ∈ Z ∨ G.ends f 0 ∉ Y) ∧ (G.ends f 1 ∈ Z ∨ G.ends f 1 ∉ Y) := by
    by_cases h0 : G.ends f 0 ∈ Z
    · exact ⟨Or.inl h0, Or.inr fun h1 ↦ hfY ⟨hZ h0, h1⟩⟩
    · have h1 : G.ends f 1 ∈ Z := by
        by_contra h1
        exact hfZ ⟨fun h ↦ (h0 h).elim, fun h ↦ (h1 h).elim⟩
      exact ⟨Or.inr fun h0' ↦ hfY ⟨h0', hZ h1⟩, Or.inl h1⟩
  have hfe : f = e := by
    apply honly f hf hfX
    intro hiff
    by_cases h0 : G.ends f 0 ∈ Z
    · exact hfY ⟨hZ h0, hiff.mp (hZ h0)⟩
    · have h1 : G.ends f 1 ∈ Z := by
        by_contra h1
        exact hfZ ⟨fun h ↦ (h0 h).elim, fun h ↦ (h1 h).elim⟩
      exact hfY ⟨hiff.mpr (hZ h1), hZ h1⟩
  obtain ⟨y, hyY, hyZ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hZ, hZY⟩)
  have hZ'X : Z ∪ (X \ Y) ⊆ X := Finset.union_subset (hZ.trans hY) Finset.sdiff_subset
  have hZ'ne : Z ∪ (X \ Y) ≠ X := by
    intro h
    have : y ∈ Z ∪ (X \ Y) := by rw [h]; exact hY hyY
    rw [Finset.mem_union, Finset.mem_sdiff] at this
    rcases this with h' | h'
    · exact hyZ h'
    · exact h'.2 hyY
  obtain ⟨g, hg, hgX, hgZ⟩ := hc.2 (Z ∪ (X \ Y)) hZ'X (hZne.mono Finset.subset_union_left) hZ'ne
  simp only [Finset.mem_union, Finset.mem_sdiff] at hgZ
  by_cases hgY : G.ends g 0 ∈ Y ∧ G.ends g 1 ∈ Y
  · refine ⟨g, Finset.mem_filter.mpr ⟨hg, Fin.forall_fin_two.mpr hgY⟩,
      Fin.forall_fin_two.mpr hgY, ?_⟩
    have e0 : (G.ends g 0 ∈ Z ∨ G.ends g 0 ∈ X ∧ G.ends g 0 ∉ Y) ↔ G.ends g 0 ∈ Z :=
      ⟨fun h ↦ h.resolve_right fun h' ↦ h'.2 hgY.1, Or.inl⟩
    have e1 : (G.ends g 1 ∈ Z ∨ G.ends g 1 ∈ X ∧ G.ends g 1 ∉ Y) ↔ G.ends g 1 ∈ Z :=
      ⟨fun h ↦ h.resolve_right fun h' ↦ h'.2 hgY.2, Or.inl⟩
    rwa [e0, e1] at hgZ
  have hge : g = e := by
    apply honly g hg hgX
    intro hiff
    have h0 : G.ends g 0 ∉ Y := fun h0 ↦ hgY ⟨h0, hiff.mp h0⟩
    have h1 : G.ends g 1 ∉ Y := fun h1 ↦ hgY ⟨hiff.mpr h1, h1⟩
    exact hgZ ⟨fun _ ↦ Or.inr ⟨hgX 1, h1⟩, fun _ ↦ Or.inr ⟨hgX 0, h0⟩⟩
  rw [hge, ← hfe] at hgZ
  have p0 : G.ends f 0 ∈ Z ∨ G.ends f 0 ∈ X ∧ G.ends f 0 ∉ Y :=
    hf01.1.imp id fun h ↦ ⟨hfX 0, h⟩
  have p1 : G.ends f 1 ∈ Z ∨ G.ends f 1 ∈ X ∧ G.ends f 1 ∉ Y :=
    hf01.2.imp id fun h ↦ ⟨hfX 1, h⟩
  exact absurd ⟨fun _ ↦ p1, fun _ ↦ p0⟩ hgZ

theorem card_le_of_connBy : ∀ (n : ℕ) (F X : Finset ℕ), F.card = n →
    (∀ e ∈ F, ∀ i, G.ends e i ∈ X) → ConnBy G F X → X.card ≤ F.card + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F X hn hFX hc
  by_cases hX1 : X.card ≤ 1
  · omega
  push Not at hX1
  obtain ⟨a, ha⟩ := hc.1
  have hane : ({a} : Finset ℕ) ≠ X := by
    intro h
    rw [← h, Finset.card_singleton] at hX1
    omega
  obtain ⟨e, he, -, -⟩ := hc.2 {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) hane
  have hFpos := Finset.card_pos.mpr ⟨e, he⟩
  by_cases hc' : ConnBy G (F.erase e) X
  · have := ih (F.erase e).card (by rw [Finset.card_erase_of_mem he]; omega) (F.erase e) X rfl
      (fun f hf ↦ hFX f (Finset.mem_of_mem_erase hf)) hc'
    rw [Finset.card_erase_of_mem he] at this
    omega
  have : ∃ W ⊆ X, W.Nonempty ∧ W ≠ X ∧ ∀ f ∈ F.erase e, (∀ i, G.ends f i ∈ X) →
      (G.ends f 0 ∈ W ↔ G.ends f 1 ∈ W) := by
    by_contra hno
    apply hc'
    refine ⟨hc.1, fun W hW h1 h2 ↦ ?_⟩
    by_contra hno'
    apply hno
    refine ⟨W, hW, h1, h2, fun f hf hfX ↦ ?_⟩
    by_contra hcr
    exact hno' ⟨f, hf, hfX, hcr⟩
  obtain ⟨W, hW, hWne, hWX, hW'⟩ := this
  have honly : ∀ f ∈ F, (∀ i, G.ends f i ∈ X) → ¬ (G.ends f 0 ∈ W ↔ G.ends f 1 ∈ W) → f = e := by
    intro f hf hfX hcr
    by_contra hfe
    exact hcr (hW' f (Finset.mem_erase.mpr ⟨hfe, hf⟩) hfX)
  have hcompl : ∀ f, (∀ i, G.ends f i ∈ X) →
      ((G.ends f 0 ∈ X \ W ↔ G.ends f 1 ∈ X \ W) ↔ (G.ends f 0 ∈ W ↔ G.ends f 1 ∈ W)) := by
    intro f hfX
    have h0 := hfX 0
    have h1 := hfX 1
    simp only [Finset.mem_sdiff]
    tauto
  have honly' : ∀ f ∈ F, (∀ i, G.ends f i ∈ X) →
      ¬ (G.ends f 0 ∈ X \ W ↔ G.ends f 1 ∈ X \ W) → f = e := by
    intro f hf hfX hcr
    exact honly f hf hfX (fun h ↦ hcr ((hcompl f hfX).mpr h))
  have hecr : ¬ (G.ends e 0 ∈ W ↔ G.ends e 1 ∈ W) := by
    obtain ⟨f, hf, hfX, hcr⟩ := hc.2 W hW hWne hWX
    have := honly f hf hfX hcr
    subst this
    exact hcr
  have hXWne : (X \ W).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
    exact fun h ↦ hWX (Finset.Subset.antisymm hW h)
  have hXWX : X \ W ≠ X := by
    intro h
    obtain ⟨x, hx⟩ := hWne
    have : x ∈ X \ W := by rw [h]; exact hW hx
    exact (Finset.mem_sdiff.mp this).2 hx
  set F₁ := F.filter fun f ↦ ∀ i, G.ends f i ∈ W with hF₁
  set F₂ := F.filter fun f ↦ ∀ i, G.ends f i ∈ X \ W with hF₂
  have hc₁ : ConnBy G F₁ W := connBy_restrict hc hW hWne hWX honly
  have hc₂ : ConnBy G F₂ (X \ W) := connBy_restrict hc Finset.sdiff_subset hXWne hXWX honly'
  have heF₁ : e ∉ F₁ := by
    intro h
    have := (Finset.mem_filter.mp h).2
    exact hecr ⟨fun _ ↦ this 1, fun _ ↦ this 0⟩
  have heF₂ : e ∉ F₂ := by
    intro h
    have := (Finset.mem_filter.mp h).2
    have h0 := this 0
    have h1 := this 1
    simp only [Finset.mem_sdiff] at h0 h1
    exact hecr ⟨fun h ↦ (h0.2 h).elim, fun h ↦ (h1.2 h).elim⟩
  have hsub₁ : F₁ ⊆ F.erase e := fun f hf ↦
    Finset.mem_erase.mpr ⟨fun h ↦ heF₁ (h ▸ hf), Finset.filter_subset _ _ hf⟩
  have hsub₂ : F₂ ⊆ F.erase e := fun f hf ↦
    Finset.mem_erase.mpr ⟨fun h ↦ heF₂ (h ▸ hf), Finset.filter_subset _ _ hf⟩
  have hd : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    have a := (Finset.mem_filter.mp h1).2 0
    have b := (Finset.mem_filter.mp h2).2 0
    exact (Finset.mem_sdiff.mp b).2 a
  have hcard : F₁.card + F₂.card ≤ F.card - 1 := by
    rw [← Finset.card_union_of_disjoint hd, ← Finset.card_erase_of_mem he]
    exact Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hlt₁ : F₁.card < n := by
    have := Finset.card_le_card hsub₁
    rw [Finset.card_erase_of_mem he] at this
    omega
  have hlt₂ : F₂.card < n := by
    have := Finset.card_le_card hsub₂
    rw [Finset.card_erase_of_mem he] at this
    omega
  have i₁ := ih F₁.card hlt₁ F₁ W rfl (fun f hf ↦ (Finset.mem_filter.mp hf).2) hc₁
  have i₂ := ih F₂.card hlt₂ F₂ (X \ W) rfl (fun f hf ↦ (Finset.mem_filter.mp hf).2) hc₂
  have hX := Finset.card_sdiff_add_card_eq_card hW
  have := Finset.card_pos.mpr ⟨e, he⟩
  omega

/-- A connected graph `G[X]` has at least `|X| - 1` edges. -/
theorem card_le_card_edgesIn_add_one {X : Finset ℕ} (hc : InducedConnected G X) :
    X.card ≤ (G.edgesIn X).card + 1 :=
  card_le_of_connBy _ _ _ rfl (fun e he ↦ (mem_edgesIn.mp he).2) ⟨hc.1, fun W hW h1 h2 ↦ by
    obtain ⟨e, he, hn⟩ := hc.2 W hW h1 h2
    exact ⟨e, he, (mem_edgesIn.mp he).2, hn⟩⟩

theorem one_le_degIn (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) (hc : InducedConnected G X)
    (h2 : 2 ≤ X.card) {v : ℕ} (hv : v ∈ X) : 1 ≤ G.degIn (G.edgesIn X) v := by
  rw [degIn_eq_nb H hX hv]
  have := ic_cross hc (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) (by
    intro h
    rw [← h, Finset.card_singleton] at h2
    omega)
  rw [Finset.sdiff_singleton_eq_erase] at this
  exact Finset.card_pos.mpr this

/-- A connected graph `G[X]` with at least two vertices and at most `|X| - 1` edges has two
leaves. -/
theorem exists_two_leaves (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (hc : InducedConnected G X) (h2 : 2 ≤ X.card) (hE : (G.edgesIn X).card + 1 ≤ X.card) :
    ∃ a b, a ≠ b ∧ IsLeafIn G X a ∧ IsLeafIn G X b := by
  classical
  set L := X.filter fun v ↦ G.degIn (G.edgesIn X) v = 1 with hL
  have hsum : 2 * X.card ≤ ∑ v ∈ X, G.degIn (G.edgesIn X) v + L.card := by
    rw [hL, Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∑ _v ∈ X, 2 = 2 * X.card := by simp [mul_comm]
    rw [← this]
    apply Finset.sum_le_sum
    intro v hv
    have := one_le_degIn H hX hc h2 hv
    split_ifs with h <;> omega
  rw [sum_degIn_edgesIn] at hsum
  have hL1 : 1 < L.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hL1
  exact ⟨a, b, hab, ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩,
    ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩⟩

/-- A vertex set spanning at least as many edges as vertices contains a cycle. -/
theorem hasCycle_of_card_le {X : Finset ℕ} (hne : X.Nonempty) (h : X.card ≤ (G.edgesIn X).card) :
    G.HasCycle X := by
  by_contra hno
  have := card_edgesIn_lt hne hno
  omega

/-- When the girth is at least five, a vertex set containing a cycle has at least five
vertices. -/
theorem five_le_card_of_hasCycle (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (h : G.HasCycle X) : 5 ≤ X.card := by
  obtain ⟨F, hF, hne, hev⟩ := h
  have hFE : F ⊆ G.Es := hF.trans (edgesIn_subset X)
  have h5 := H.girth F hFE hne hev
  have hsum : ∑ v ∈ X, G.degIn F v = 2 * F.card := by
    rw [sum_degIn_eq, Finset.sum_congr rfl (fun e he ↦ endsIn_of_mem_edgesIn (hF he))]
    simp [mul_comm]
  have hle : ∀ v ∈ X, G.degIn F v ≤ 2 := by
    intro v hv
    have h3 : G.degIn F v ≤ 3 := (degIn_le_deg F hFE v).trans (H.cubic v (hX hv)).le
    obtain ⟨k, hk⟩ := hev v (hX hv)
    omega
  have : ∑ v ∈ X, G.degIn F v ≤ 2 * X.card := by
    calc _ ≤ ∑ _v ∈ X, 2 := Finset.sum_le_sum hle
      _ = 2 * X.card := by simp [mul_comm]
  omega

theorem TEC.hasCycle (H : Setting G) {K : Finset ℕ} (hK : K ⊆ G.Vs) (h : TEC G K) :
    G.HasCycle K := by
  apply hasCycle_of_card_le (Finset.card_pos.mp (by have := h.1; omega))
  have : 2 * K.card ≤ 2 * (G.edgesIn K).card := by
    rw [← sum_degIn_edgesIn]
    calc 2 * K.card = ∑ _v ∈ K, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v hv ↦ h.two_le_degIn H hK hv
  omega

/-- A minimal vertex set containing a cycle is `2`-edge-connected. -/
theorem tec_of_min_cycle (H : Setting G) {K : Finset ℕ} (hK : K ⊆ G.Vs) (hcyc : G.HasCycle K)
    (hmin : ∀ K' ⊆ K, G.HasCycle K' → K.card ≤ K'.card) : TEC G K := by
  refine ⟨by have := five_le_card_of_hasCycle H hK hcyc; omega, fun W hW hne hWK ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hWc : ¬ G.HasCycle W := fun h ↦ by
    have := hmin W hW h
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW, hWK⟩)
    omega
  have hW'c : ¬ G.HasCycle (K \ W) := fun h ↦ by
    have := hmin (K \ W) Finset.sdiff_subset h
    have : (K \ W).card < K.card := Finset.card_lt_card (Finset.sdiff_ssubset hW hne)
    omega
  apply not_hasCycle_union (hW.trans hK) Finset.disjoint_sdiff hWc hW'c ?_
    (by rwa [Finset.union_sdiff_of_subset hW])
  rw [crossEdges_eq_between Finset.disjoint_sdiff]
  omega

/-- A vertex set containing a cycle contains a `2`-edge-connected set. -/
theorem exists_tec_of_hasCycle (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (h : G.HasCycle X) : ∃ K ⊆ X, TEC G K := by
  classical
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image (X.powerset.filter fun K ↦ G.HasCycle K)
    Finset.card ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hK
  exact ⟨K, hK.1, tec_of_min_cycle H (hK.1.trans hX) hK.2 fun K' hK' hc ↦
    hmin K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK'.trans hK.1), hc⟩)⟩


/-! ### Small cycles and counting -/

theorem ne_of_joins {e f a b c d : ℕ} (he : G.Joins e a b) (hf : G.Joins f c d)
    (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : e ≠ f := by
  rintro rfl
  exact h (joins_eq_or_eq he hf)

/-- No triangle, in terms of adjacency. -/
theorem no_triangle_adj (H : Setting G) {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : Adj G a b) (h₂ : Adj G b c) (h₃ : Adj G c a) : False := by
  obtain ⟨e₁, he₁, j₁⟩ := h₁
  obtain ⟨e₂, he₂, j₂⟩ := h₂
  obtain ⟨e₃, he₃, j₃⟩ := h₃
  exact H.girth.no_triangle he₁ he₂ he₃ (ne_of_joins j₁ j₂ (by omega)) (ne_of_joins j₁ j₃ (by omega))
    (ne_of_joins j₂ j₃ (by omega)) hab hbc hac j₁ j₂ j₃

/-- No quadrilateral, in terms of adjacency. -/
theorem no_quad_adj (H : Setting G) {a b c d : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (had : a ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (h₁ : Adj G a b) (h₂ : Adj G b c) (h₃ : Adj G c d) (h₄ : Adj G d a) : False := by
  obtain ⟨e₁, he₁, j₁⟩ := h₁
  obtain ⟨e₂, he₂, j₂⟩ := h₂
  obtain ⟨e₃, he₃, j₃⟩ := h₃
  obtain ⟨e₄, he₄, j₄⟩ := h₄
  exact H.girth.no_quad he₁ he₂ he₃ he₄ (ne_of_joins j₁ j₂ (by omega)) (ne_of_joins j₁ j₃ (by omega))
    (ne_of_joins j₁ j₄ (by omega)) (ne_of_joins j₂ j₃ (by omega)) (ne_of_joins j₂ j₄ (by omega))
    (ne_of_joins j₃ j₄ (by omega)) hab hbc hcd had hac hbd j₁ j₂ j₃ j₄

open Classical in
/-- A sum of terms at most one is at most the number of nonzero terms. -/
theorem sum_le_card_filter {Z : Finset ℕ} {f : ℕ → ℕ} (h : ∀ v ∈ Z, f v ≤ 1) :
    ∑ v ∈ Z, f v ≤ (Z.filter fun v ↦ 0 < f v).card := by
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun v ↦ 0 < f v)]
  have h0 : ∑ v ∈ Z.filter (fun v ↦ ¬ 0 < f v), f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; omega
  rw [h0, add_zero, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv ↦ h v (Finset.mem_filter.mp hv).1

/-- A sum of terms at most one is at most the number of terms. -/
theorem sum_le_card {Z : Finset ℕ} {f : ℕ → ℕ} (h : ∀ v ∈ Z, f v ≤ 1) : ∑ v ∈ Z, f v ≤ Z.card := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum h

theorem nb_erase {v x : ℕ} {X : Finset ℕ} (hv : v ∉ X) (hx : x ∈ X) :
    nb G v X = nb G v (X.erase x) + nb G v {x} := by
  conv_lhs => rw [← Finset.insert_erase hx, Finset.insert_eq, Finset.union_comm]
  exact nb_union (fun h ↦ hv (Finset.mem_of_mem_erase h))
    (fun h ↦ hv (Finset.mem_singleton.mp h ▸ hx)) (Finset.disjoint_singleton_right.mpr
      (Finset.notMem_erase x X))

theorem nb_pos_of_adj {v a : ℕ} {Z : Finset ℕ} (ha : a ∈ Z) (h : Adj G v a) : 0 < nb G v Z :=
  lt_of_lt_of_le (adj_iff_nb_pos.mp h) (nb_mono (Finset.singleton_subset_iff.mpr ha))

theorem exists_adj_of_nb_pos {v : ℕ} {Z : Finset ℕ} (h : 0 < nb G v Z) : ∃ a ∈ Z, Adj G v a := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  rw [mem_between] at he
  rcases he with ⟨he, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [Finset.mem_singleton] at h0
    exact ⟨G.ends e 1, h1, e, he, Or.inl ⟨h0, rfl⟩⟩
  · rw [Finset.mem_singleton] at h1
    exact ⟨G.ends e 0, h0, e, he, Or.inr ⟨rfl, h1⟩⟩

open Classical in
/-- The neighbours of `v` in `Z` when `v` has exactly `k` of them. -/
theorem card_nbrs_eq (hs : IsSimple G) {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z) {k : ℕ}
    (h : nb G v Z = k) : (Z.filter fun a ↦ Adj G v a).card = k := by
  rw [card_nbrs hs hv, h]

end Cut
end PrimitiveSnark
end GraphPuzzles
