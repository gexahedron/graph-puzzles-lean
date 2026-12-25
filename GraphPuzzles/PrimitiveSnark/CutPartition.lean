module

public import GraphPuzzles.PrimitiveSnark.CutBasics

@[expose] public section

/-!
# Section 4 of *Graph Puzzles IV.5*: balanced and suitable partitions

A partition `{X, Y}` of `V(G)` is described by the set `X`; the other side is `G.Vs \ X`.
It is *balanced* (for `|V(G)| = 2s`) if `|X| = s` and both sides induce connected graphs, and
*suitable* if it has the properties required in Proposition 4.1.  The *size* of a balanced
partition is `|E(G[X])|`, which equals `|E(G[Y])|` (`Balanced.card_edgesIn_compl`).  A vertex
is *movable* in `X` if it has exactly two neighbours in `X` and `G[X - v]` is connected.

The exchange of `x ∈ X` and `y ∈ Y` gives the partition with side `insert y (X.erase x)`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- A balanced partition `{X, V(G) \ X}` for `|V(G)| = 2s`. -/
def Balanced (G : FinGraph) (s : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ G.Vs ∧ X.card = s ∧ InducedConnected G X ∧ InducedConnected G (G.Vs \ X)

/-- A suitable partition `{X, V(G) \ X}`: the conclusion of Proposition 4.1. -/
def Suitable (G : FinGraph) (X : Finset ℕ) : Prop :=
  X ⊆ G.Vs ∧ 10 ≤ X.card ∧ 10 ≤ (G.Vs \ X).card ∧
    InducedConnected G X ∧ G.HasCycle X ∧ (∃ z, IsLeafIn G X z) ∧
    InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧ ∃ z, IsLeafIn G (G.Vs \ X) z

/-- `v` is movable in `X`: it has exactly two neighbours in `X` and `G[X - v]` is connected. -/
def Movable (G : FinGraph) (X : Finset ℕ) (v : ℕ) : Prop :=
  v ∈ X ∧ G.degIn (G.edgesIn X) v = 2 ∧ InducedConnected G (X.erase v)


open Classical in
/-- The neighbours of `v` in `Z`. -/
noncomputable def nbrs (G : FinGraph) (v : ℕ) (Z : Finset ℕ) : Finset ℕ :=
  Z.filter fun a ↦ Adj G v a

open Classical in
theorem mem_nbrs {v a : ℕ} {Z : Finset ℕ} : a ∈ nbrs G v Z ↔ a ∈ Z ∧ Adj G v a := by
  unfold nbrs
  rw [Finset.mem_filter]

theorem nbrs_subset (v : ℕ) (Z : Finset ℕ) : nbrs G v Z ⊆ Z := fun _ h ↦ (mem_nbrs.mp h).1

open Classical in
theorem card_nbrs_eq_nb (hs : IsSimple G) {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z) :
    (nbrs G v Z).card = nb G v Z := by
  unfold nbrs
  exact card_nbrs hs hv

/-- A vertex with exactly one neighbour in `Z`. -/
theorem exists_unique_nbr (hs : IsSimple G) {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z)
    (h : nb G v Z = 1) : ∃ a ∈ Z, Adj G v a ∧ ∀ b ∈ Z, Adj G v b → b = a := by
  have hc := card_nbrs_eq_nb hs hv
  rw [h, Finset.card_eq_one] at hc
  obtain ⟨a, ha⟩ := hc
  have haN : a ∈ nbrs G v Z := ha ▸ Finset.mem_singleton_self a
  refine ⟨a, (mem_nbrs.mp haN).1, (mem_nbrs.mp haN).2, fun b hb hvb ↦ ?_⟩
  have : b ∈ nbrs G v Z := mem_nbrs.mpr ⟨hb, hvb⟩
  rw [ha] at this
  exact Finset.mem_singleton.mp this

/-- A vertex with exactly two neighbours in `Z`. -/
theorem exists_two_nbrs (hs : IsSimple G) {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z)
    (h : nb G v Z = 2) : ∃ a b, a ≠ b ∧ a ∈ Z ∧ b ∈ Z ∧ Adj G v a ∧ Adj G v b ∧
      ∀ c ∈ Z, Adj G v c → c = a ∨ c = b := by
  have hc := card_nbrs_eq_nb hs hv
  rw [h, Finset.card_eq_two] at hc
  obtain ⟨a, b, hab, hN⟩ := hc
  have haN : a ∈ nbrs G v Z := hN ▸ Finset.mem_insert_self a {b}
  have hbN : b ∈ nbrs G v Z := hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  refine ⟨a, b, hab, (mem_nbrs.mp haN).1, (mem_nbrs.mp hbN).1, (mem_nbrs.mp haN).2,
    (mem_nbrs.mp hbN).2, fun c hc hvc ↦ ?_⟩
  have : c ∈ nbrs G v Z := mem_nbrs.mpr ⟨hc, hvc⟩
  rw [hN, Finset.mem_insert, Finset.mem_singleton] at this
  exact this

theorem nb_eq_zero_of {v : ℕ} {Z : Finset ℕ} (hv : v ∉ Z) (h : ∀ a ∈ Z, ¬ Adj G v a) :
    nb G v Z = 0 := by
  rw [nb_eq_sum hv]
  exact Finset.sum_eq_zero fun a ha ↦ nb_singleton_eq_zero (h a ha)

theorem mem_edgesIn_of_joins {Z : Finset ℕ} {a b : ℕ} (ha : a ∈ Z)
    (hb : b ∈ Z) (h : Adj G a b) : ∃ e ∈ G.edgesIn Z, G.Joins e a b := by
  obtain ⟨e, he, hj⟩ := h
  refine ⟨e, mem_edgesIn.mpr ⟨he, fun i ↦ ?_⟩, hj⟩
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i
  · simpa [h0] using ha
  · simpa [h1] using hb
  · simpa [h0] using hb
  · simpa [h1] using ha

theorem card_three {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

theorem compl_compl {X : Finset ℕ} (hX : X ⊆ G.Vs) : G.Vs \ (G.Vs \ X) = X :=
  Finset.sdiff_sdiff_eq_self hX

theorem Balanced.card_compl {s : ℕ} (hn : G.Vs.card = 2 * s) {X : Finset ℕ}
    (hX : Balanced G s X) : (G.Vs \ X).card = s := by
  have := Finset.card_sdiff_add_card_eq_card hX.1
  have := hX.2.1
  omega

theorem Balanced.compl {s : ℕ} (hn : G.Vs.card = 2 * s) {X : Finset ℕ} (hX : Balanced G s X) :
    Balanced G s (G.Vs \ X) :=
  ⟨Finset.sdiff_subset, hX.card_compl hn, hX.2.2.2, by rw [compl_compl hX.1]; exact hX.2.2.1⟩

theorem Balanced.card_edgesIn_compl (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s)
    {X : Finset ℕ} (hX : Balanced G s X) :
    (G.edgesIn (G.Vs \ X)).card = (G.edgesIn X).card :=
  Cut.card_edgesIn_compl H hX.1 (by rw [hX.card_compl hn, hX.2.1])

theorem Balanced.size_ge {s : ℕ} {X : Finset ℕ} (hX : Balanced G s X) :
    s ≤ (G.edgesIn X).card + 1 :=
  hX.2.1 ▸ card_le_card_edgesIn_add_one hX.2.2.1

/-- The other side after exchanging `x ∈ X` and `y ∉ X`. -/
theorem compl_exchange {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hX : X ⊆ G.Vs) (hy : y ∈ G.Vs \ X) :
    G.Vs \ insert y (X.erase x) = insert x ((G.Vs \ X).erase y) := by
  have hxV := hX hx
  have hy' := Finset.mem_sdiff.mp hy
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hw'⟩
    by_cases hwx : w = x
    · exact Or.inl hwx
    · exact Or.inr ⟨fun h ↦ hw' (Or.inl h), hw, fun h ↦ hw' (Or.inr ⟨hwx, h⟩)⟩
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · refine ⟨hxV, ?_⟩
      rintro (h | ⟨h, -⟩)
      · exact hy'.2 (h ▸ hx)
      · exact h rfl
    · refine ⟨h2, ?_⟩
      rintro (h | ⟨-, h⟩)
      · exact h1 h
      · exact h3 h

theorem card_exchange {X : Finset ℕ} {x y : ℕ} (hx : x ∈ X) (hy : y ∉ X) :
    (insert y (X.erase x)).card = X.card := by
  rw [Finset.card_insert_of_notMem (fun h ↦ hy (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hx]
  have := Finset.card_pos.mpr ⟨x, hx⟩
  omega

theorem exchange_subset {X : Finset ℕ} {x y : ℕ} (hX : X ⊆ G.Vs) (hy : y ∈ G.Vs) :
    insert y (X.erase x) ⊆ G.Vs :=
  Finset.insert_subset hy ((Finset.erase_subset x X).trans hX)

/-- **Half of an exchange.**  Adding to a connected set `A` with a cycle a vertex `y` with
exactly one neighbour in `A` gives a connected set with a cycle in which `y` is a leaf. -/
theorem half_exchange (H : Setting G) {A : Finset ℕ} {y : ℕ} (hA : A ⊆ G.Vs) (hy : y ∈ G.Vs)
    (hc : InducedConnected G A) (hcyc : G.HasCycle A) (hyA : y ∉ A) (h1 : nb G y A = 1) :
    InducedConnected G (insert y A) ∧ G.HasCycle (insert y A) ∧ IsLeafIn G (insert y A) y := by
  refine ⟨ic_insert hc (by omega), hcyc.mono (Finset.subset_insert y A), Finset.mem_insert_self y A,
    ?_⟩
  rw [degIn_eq_nb H (Finset.insert_subset hy hA) (Finset.mem_insert_self y A),
    Finset.erase_insert hyA, h1]

/-- The number of edges from a vertex of `V(G) \ X` to `X`. -/
theorem nb_of_compl (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ G.Vs \ X) :
    G.degIn (G.edgesIn (G.Vs \ X)) v + nb G v X = 3 := by
  have := degIn_add_nb_compl H (Finset.sdiff_subset (s := G.Vs) (t := X)) hv
  rwa [compl_compl hX] at this

/-- A leaf of `G[X]` is removable: `G[X - x]` is connected. -/
theorem ic_erase_leaf (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs) (hc : InducedConnected G X)
    (h2 : 2 ≤ X.card) {x : ℕ} (hx : IsLeafIn G X x) : InducedConnected G (X.erase x) := by
  rw [← Finset.sdiff_singleton_eq_erase]
  apply ic_sdiff_pendant hc (Finset.singleton_subset_iff.mpr hx.1)
  · rw [Finset.sdiff_singleton_eq_erase]
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hx.1]
    omega
  · rw [Finset.sdiff_singleton_eq_erase]
    have := hx.2
    rw [degIn_eq_nb H hX hx.1] at this
    exact this.le

/-- In a connected graph `G[X]` without leaves and with at most `|X|` edges every vertex has
degree two. -/
theorem all_two_of_no_leaf (H : Setting G) {X : Finset ℕ} (hX : X ⊆ G.Vs)
    (hc : InducedConnected G X) (h2 : 2 ≤ X.card) (hE : (G.edgesIn X).card ≤ X.card)
    (hnl : ∀ z, ¬ IsLeafIn G X z) : ∀ v ∈ X, G.degIn (G.edgesIn X) v = 2 := by
  have hge : ∀ v ∈ X, 2 ≤ G.degIn (G.edgesIn X) v := by
    intro v hv
    have h1 := one_le_degIn H hX hc h2 hv
    have h1' : G.degIn (G.edgesIn X) v ≠ 1 := fun h ↦ hnl v ⟨hv, h⟩
    omega
  have hsum := sum_degIn_edgesIn (G := G) X
  have hsum2 : ∑ _v ∈ X, 2 = 2 * X.card := by simp [mul_comm]
  have heq : ∑ v ∈ X, 2 = ∑ v ∈ X, G.degIn (G.edgesIn X) v := by
    apply le_antisymm (Finset.sum_le_sum hge)
    omega
  exact fun v hv ↦ ((Finset.sum_eq_sum_iff_of_le hge).mp heq v hv).symm

end Cut
end PrimitiveSnark
end GraphPuzzles
