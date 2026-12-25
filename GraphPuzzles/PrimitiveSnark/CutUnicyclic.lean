module

public import GraphPuzzles.PrimitiveSnark.CutPartition

@[expose] public section

/-!
# Lemma 4.4 of *Graph Puzzles IV.5*: balanced partitions of size `s`

In a balanced partition of size `s` both sides contain cycles, and a side without leaves is a
cycle (every vertex has degree two in it).  If one side has a leaf `x` and the other is a cycle,
exchanging `x` with a vertex `y` of the cycle far from the neighbours of `x` gives a suitable
partition.  If both sides are cycles, exchanging a path `x₁x₂x₃` of one cycle with a path
`y₁y₂y₃` of the other, with no edges between the two paths, gives a balanced partition of size
`s + 1`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Cut

open Finset FinGraph

variable {G : FinGraph}

/-- Attaching a path `a b c` to a connected set `W`, each vertex of the path having a neighbour
in `W`, gives a connected set with at least five more edges. -/
theorem attach_path (H : Setting G) {W : Finset ℕ} {a b c : ℕ} (hc : InducedConnected G W)
    (haW : a ∉ W) (hbW : b ∉ W) (hcW : c ∉ W) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : 0 < nb G a W) (hb : 0 < nb G b W) (hc' : 0 < nb G c W) (h1 : Adj G a b)
    (h2 : Adj G b c) :
    InducedConnected G (W ∪ {a, b, c}) ∧ (G.edgesIn W).card + 5 ≤ (G.edgesIn (W ∪ {a, b, c})).card := by
  have heq : W ∪ {a, b, c} = insert c (insert b (insert a W)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [heq]
  have hbW1 : b ∉ insert a W := by
    rw [Finset.mem_insert]
    exact fun h ↦ h.elim (fun h ↦ hab h.symm) hbW
  have hcW2 : c ∉ insert b (insert a W) := by
    simp only [Finset.mem_insert]
    exact fun h ↦ h.elim (fun h ↦ hbc h.symm) (fun h ↦ h.elim (fun h ↦ hac h.symm) hcW)
  have hnb : nb G b (insert a W) = nb G b {a} + nb G b W := by
    rw [Finset.insert_eq]
    exact nb_union (fun h ↦ hab (Finset.mem_singleton.mp h).symm) hbW
      (Finset.disjoint_singleton_left.mpr haW)
  have hba : 0 < nb G b {a} := adj_iff_nb_pos.mp h1.symm
  have hnc : nb G c {b} + nb G c W ≤ nb G c (insert b (insert a W)) := by
    rw [← nb_union (fun h ↦ hbc (Finset.mem_singleton.mp h).symm) hcW
      (Finset.disjoint_singleton_left.mpr hbW)]
    apply nb_mono
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
    tauto
  have hcb : 0 < nb G c {b} := adj_iff_nb_pos.mp h2.symm
  have i1 := ic_insert hc ha
  have i2 := ic_insert i1 (by omega : 0 < nb G b (insert a W))
  have i3 := ic_insert i2 (by omega : 0 < nb G c (insert b (insert a W)))
  refine ⟨i3, ?_⟩
  rw [card_edgesIn_insert H hcW2, card_edgesIn_insert H hbW1, card_edgesIn_insert H haW, hnb]
  omega

/-- Removing a path `p₁p₂p₃` from a connected set in which every vertex has degree two leaves a
connected set. -/
theorem remove_path (H : Setting G) {P : Finset ℕ} (hP : P ⊆ G.Vs) (hc : InducedConnected G P)
    (h2 : ∀ v ∈ P, G.degIn (G.edgesIn P) v = 2) {p₁ p₂ p₃ : ℕ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (hp₃ : p₃ ∈ P) (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) (h13 : p₁ ≠ p₃) (a12 : Adj G p₁ p₂)
    (a23 : Adj G p₂ p₃) (h4 : 4 ≤ P.card) : InducedConnected G (P \ {p₁, p₂, p₃}) := by
  have hR : ({p₁, p₂, p₃} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hR3 := card_three h12 h13 h23
  apply ic_sdiff_even H hP hc (fun v hv ↦ ⟨1, by rw [h2 v hv]⟩) hR
  · apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_eq_card hR
    omega
  · have hs := sum_degIn_subset H hP hR
    rw [Finset.sum_const_nat fun v hv ↦ h2 v (hR hv), hR3] at hs
    obtain ⟨e₁, he₁, j₁⟩ := mem_edgesIn_of_joins (Z := {p₁, p₂, p₃}) (by simp) (by simp) a12
    obtain ⟨e₂, he₂, j₂⟩ := mem_edgesIn_of_joins (Z := {p₁, p₂, p₃}) (by simp) (by simp) a23
    have hne : e₁ ≠ e₂ := ne_of_joins j₁ j₂ (by omega)
    have hE2 : 2 ≤ (G.edgesIn {p₁, p₂, p₃}).card := by
      rw [← Finset.card_pair hne]
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [between_comm]
    omega

/-- **Lemma 4.4, a leaf on one side and a cycle on the other.** -/
theorem leaf_cycle_case (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : (G.edgesIn X).card = s) {x : ℕ}
    (hx : IsLeafIn G X x) (hY2 : ∀ v ∈ G.Vs \ X, G.degIn (G.edgesIn (G.Vs \ X)) v = 2) :
    ∃ X', Suitable G X' := by
  have hY := hX.compl hn
  have hEY : (G.edgesIn (G.Vs \ X)).card = s := (hX.card_edgesIn_compl H hn).trans hE
  have hXc := hX.2.1
  have hYc := hY.2.1
  have hxY : x ∉ G.Vs \ X := fun h ↦ (Finset.mem_sdiff.mp h).2 hx.1
  have h2x : nb G x (G.Vs \ X) = 2 := by
    have := degIn_add_nb_compl H hX.1 hx.1
    rw [hx.2] at this
    omega
  obtain ⟨y₁, y₂, hy12, hy₁, hy₂, ax₁, ax₂, hxN⟩ := exists_two_nbrs H.simple hxY h2x
  have hdegY : ∀ v ∈ G.Vs \ X, (nbrs G v ((G.Vs \ X).erase v)).card = 2 := by
    intro v hv
    rw [card_nbrs_eq_nb H.simple (Finset.notMem_erase v _), ← degIn_eq_nb H hY.1 hv, hY2 v hv]
  set Bad := ({y₁, y₂} : Finset ℕ) ∪ nbrs G y₁ ((G.Vs \ X).erase y₁) ∪
    nbrs G y₂ ((G.Vs \ X).erase y₂) with hBad
  have hBadc : Bad.card ≤ 6 := by
    rw [hBad]
    have := Finset.card_union_le (({y₁, y₂} : Finset ℕ) ∪ nbrs G y₁ ((G.Vs \ X).erase y₁))
      (nbrs G y₂ ((G.Vs \ X).erase y₂))
    have := Finset.card_union_le ({y₁, y₂} : Finset ℕ) (nbrs G y₁ ((G.Vs \ X).erase y₁))
    have := Finset.card_le_two (a := y₁) (b := y₂)
    have := hdegY y₁ hy₁
    have := hdegY y₂ hy₂
    omega
  obtain ⟨y, hyY, hyBad⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Bad)
    (t := G.Vs \ X) (by omega)
  have hBad' : ∀ w, w ∈ Bad ↔ (w = y₁ ∨ w = y₂) ∨ w ∈ nbrs G y₁ ((G.Vs \ X).erase y₁) ∨
      w ∈ nbrs G y₂ ((G.Vs \ X).erase y₂) := by
    intro w
    rw [hBad, Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hy1 : y ≠ y₁ := fun h ↦ hyBad ((hBad' y).mpr (Or.inl (Or.inl h)))
  have hy2 : y ≠ y₂ := fun h ↦ hyBad ((hBad' y).mpr (Or.inl (Or.inr h)))
  have hny1 : ¬ Adj G y₁ y := fun h ↦ hyBad ((hBad' y).mpr (Or.inr (Or.inl
    (mem_nbrs.mpr ⟨Finset.mem_erase.mpr ⟨hy1, hyY⟩, h⟩))))
  have hny2 : ¬ Adj G y₂ y := fun h ↦ hyBad ((hBad' y).mpr (Or.inr (Or.inr
    (mem_nbrs.mpr ⟨Finset.mem_erase.mpr ⟨hy2, hyY⟩, h⟩))))
  have hxy : ¬ Adj G x y := fun h ↦ (hxN y hyY h).elim hy1 hy2
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hyY).2
  have hyV : y ∈ G.Vs := (Finset.mem_sdiff.mp hyY).1
  -- the new part containing `y`
  have hAc := ic_erase_leaf H hX.1 hX.2.2.1 (by omega) hx
  have hAE := card_edgesIn_erase H hX.1 hx.1
  rw [hx.2] at hAE
  have hAcard : (X.erase x).card = s - 1 := by rw [Finset.card_erase_of_mem hx.1, hXc]
  have hAcyc : G.HasCycle (X.erase x) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  have h1y : nb G y X = 1 := by
    have := nb_of_compl H hX.1 hyY
    rw [hY2 y hyY] at this
    omega
  have h1yA : nb G y (X.erase x) = 1 := by
    have := nb_erase (G := G) hyX hx.1
    rw [nb_singleton_eq_zero (fun h ↦ hxy h.symm)] at this
    omega
  obtain ⟨hX'c, hX'cyc, hX'leaf⟩ := half_exchange H ((Finset.erase_subset x X).trans hX.1) hyV
    hAc hAcyc (fun h ↦ hyX (Finset.mem_of_mem_erase h)) h1yA
  -- the new part containing `x`
  have hBc : InducedConnected G ((G.Vs \ X).erase y) := by
    rw [← Finset.sdiff_singleton_eq_erase]
    apply ic_sdiff_even H hY.1 hY.2.2.1 (fun v hv ↦ ⟨1, by rw [hY2 v hv]⟩)
      (Finset.singleton_subset_iff.mpr hyY)
    · rw [Finset.sdiff_singleton_eq_erase]
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hyY]
      omega
    · rw [Finset.sdiff_singleton_eq_erase]
      have := hY2 y hyY
      rw [degIn_eq_nb H hY.1 hyY] at this
      unfold nb at this
      rw [between_comm, this]
      omega
  have h2xB : nb G x ((G.Vs \ X).erase y) = 2 := by
    have := nb_erase (G := G) hxY hyY
    rw [nb_singleton_eq_zero hxy] at this
    omega
  have hBE := card_edgesIn_erase H hY.1 hyY
  rw [hY2 y hyY] at hBE
  have hxB : x ∉ (G.Vs \ X).erase y := fun h ↦ hxY (Finset.mem_of_mem_erase h)
  have hY'c : InducedConnected G (insert x ((G.Vs \ X).erase y)) := ic_insert hBc (by omega)
  have hY'E := card_edgesIn_insert H hxB
  rw [h2xB] at hY'E
  have hY'card : (insert x ((G.Vs \ X).erase y)).card = s := by
    rw [Finset.card_insert_of_notMem hxB, Finset.card_erase_of_mem hyY, hYc]
    omega
  have hY'cyc : G.HasCycle (insert x ((G.Vs \ X).erase y)) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  -- a leaf of the new part containing `x`: a neighbour of `y`
  have hny : nb G y ((G.Vs \ X).erase y) = 2 := by
    rw [← degIn_eq_nb H hY.1 hyY, hY2 y hyY]
  obtain ⟨a, -, -, ha, -, aya, -, -⟩ := exists_two_nbrs H.simple (Finset.notMem_erase y _) hny
  have haY := Finset.mem_of_mem_erase ha
  have hay : a ≠ y := Finset.ne_of_mem_erase ha
  have ha1 : a ≠ y₁ := by
    rintro rfl
    exact hny1 aya.symm
  have ha2 : a ≠ y₂ := by
    rintro rfl
    exact hny2 aya.symm
  have hxa : ¬ Adj G x a := fun h ↦ (hxN a haY h).elim ha1 ha2
  have hxa' : x ≠ a := fun h ↦ hxY (h ▸ haY)
  have hleaf : IsLeafIn G (insert x ((G.Vs \ X).erase y)) a := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hay, haY⟩), ?_⟩
    have hsub : insert x ((G.Vs \ X).erase y) ⊆ G.Vs :=
      Finset.insert_subset (hX.1 hx.1) ((Finset.erase_subset _ _).trans hY.1)
    rw [degIn_eq_nb H hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hay, haY⟩)),
      Finset.erase_insert_of_ne hxa', Finset.insert_eq,
      nb_union (fun h ↦ hxa' (Finset.mem_singleton.mp h).symm) (Finset.notMem_erase a _)
        (Finset.disjoint_singleton_left.mpr (fun h ↦ hxB (Finset.mem_of_mem_erase h))),
      nb_singleton_eq_zero (fun h ↦ hxa h.symm), Finset.erase_right_comm]
    have h2a : nb G a ((G.Vs \ X).erase a) = 2 := by
      rw [← degIn_eq_nb H hY.1 haY, hY2 a haY]
    have := nb_erase (G := G) (Finset.notMem_erase a (G.Vs \ X))
      (Finset.mem_erase.mpr ⟨hay.symm, hyY⟩)
    rw [nb_singleton_eq_one H.simple aya.symm, h2a] at this
    omega
  refine ⟨insert y (X.erase x), exchange_subset hX.1 hyV, ?_, ?_, hX'c, hX'cyc, ⟨y, hX'leaf⟩,
    ?_, ?_, ?_⟩
  · rw [card_exchange hx.1 hyX]
    omega
  · rw [compl_exchange hx.1 hX.1 hyY]
    omega
  · rw [compl_exchange hx.1 hX.1 hyY]
    exact hY'c
  · rw [compl_exchange hx.1 hX.1 hyY]
    exact hY'cyc
  · rw [compl_exchange hx.1 hX.1 hyY]
    exact ⟨a, hleaf⟩

/-- **Lemma 4.4, two cycles.** -/
theorem cycle_cycle_case (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hX2 : ∀ v ∈ X, G.degIn (G.edgesIn X) v = 2)
    (hY2 : ∀ v ∈ G.Vs \ X, G.degIn (G.edgesIn (G.Vs \ X)) v = 2) :
    ∃ X', Balanced G s X' ∧ s + 1 ≤ (G.edgesIn X').card := by
  have hY := hX.compl hn
  have hXc := hX.2.1
  have hYc := hY.2.1
  have hX1 : ∀ v ∈ X, nb G v (G.Vs \ X) = 1 := by
    intro v hv
    have := degIn_add_nb_compl H hX.1 hv
    rw [hX2 v hv] at this
    omega
  have hY1 : ∀ v ∈ G.Vs \ X, nb G v X = 1 := by
    intro v hv
    have := nb_of_compl H hX.1 hv
    rw [hY2 v hv] at this
    omega
  have hnotY : ∀ {v}, v ∈ X → v ∉ G.Vs \ X := fun hv h ↦ (Finset.mem_sdiff.mp h).2 hv
  have hnotX : ∀ {v}, v ∈ G.Vs \ X → v ∉ X := fun hv ↦ (Finset.mem_sdiff.mp hv).2
  -- a path `x₁x₂x₃` in `G[X]`
  obtain ⟨x₂, hx₂⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
  have h2x₂ : nb G x₂ (X.erase x₂) = 2 := by rw [← degIn_eq_nb H hX.1 hx₂, hX2 x₂ hx₂]
  obtain ⟨x₁, x₃, hx13, hx₁', hx₃', a21, a23, -⟩ :=
    exists_two_nbrs H.simple (Finset.notMem_erase x₂ X) h2x₂
  have hx₁ := Finset.mem_of_mem_erase hx₁'
  have hx₃ := Finset.mem_of_mem_erase hx₃'
  have hx12 : x₁ ≠ x₂ := Finset.ne_of_mem_erase hx₁'
  have hx32 : x₃ ≠ x₂ := Finset.ne_of_mem_erase hx₃'
  -- their neighbours on the other side
  obtain ⟨a₁, ha₁, -, hu₁⟩ := exists_unique_nbr H.simple (hnotY hx₁) (hX1 x₁ hx₁)
  obtain ⟨a₂, ha₂, -, hu₂⟩ := exists_unique_nbr H.simple (hnotY hx₂) (hX1 x₂ hx₂)
  obtain ⟨a₃, ha₃, -, hu₃⟩ := exists_unique_nbr H.simple (hnotY hx₃) (hX1 x₃ hx₃)
  have hdegY : ∀ v ∈ G.Vs \ X, (nbrs G v ((G.Vs \ X).erase v)).card = 2 := by
    intro v hv
    rw [card_nbrs_eq_nb H.simple (Finset.notMem_erase v _), ← degIn_eq_nb H hY.1 hv, hY2 v hv]
  set Bad := ({a₁, a₂, a₃} : Finset ℕ) ∪ nbrs G a₁ ((G.Vs \ X).erase a₁) ∪ nbrs G a₂ ((G.Vs \ X).erase a₂) ∪ nbrs G a₃ ((G.Vs \ X).erase a₃) with hBad
  have hBadc : Bad.card ≤ 9 := by
    rw [hBad]
    have c1 := Finset.card_union_le (({a₁, a₂, a₃} : Finset ℕ) ∪ nbrs G a₁ ((G.Vs \ X).erase a₁) ∪ nbrs G a₂ ((G.Vs \ X).erase a₂)) (nbrs G a₃ ((G.Vs \ X).erase a₃))
    have c2 := Finset.card_union_le (({a₁, a₂, a₃} : Finset ℕ) ∪ nbrs G a₁ ((G.Vs \ X).erase a₁)) (nbrs G a₂ ((G.Vs \ X).erase a₂))
    have c3 := Finset.card_union_le ({a₁, a₂, a₃} : Finset ℕ) (nbrs G a₁ ((G.Vs \ X).erase a₁))
    have c4 : ({a₁, a₂, a₃} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    have := hdegY a₁ ha₁
    have := hdegY a₂ ha₂
    have := hdegY a₃ ha₃
    omega
  obtain ⟨y₂, hy₂, hy₂Bad⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Bad)
    (t := G.Vs \ X) (by omega)
  have hBad' : ∀ w, w ∈ Bad ↔ (w = a₁ ∨ w = a₂ ∨ w = a₃) ∨ w ∈ nbrs G a₁ ((G.Vs \ X).erase a₁) ∨ w ∈ nbrs G a₂ ((G.Vs \ X).erase a₂) ∨ w ∈ nbrs G a₃ ((G.Vs \ X).erase a₃) := by
    intro w
    rw [hBad]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2y₂ : nb G y₂ ((G.Vs \ X).erase y₂) = 2 := by
    rw [← degIn_eq_nb H hY.1 hy₂, hY2 y₂ hy₂]
  obtain ⟨y₁, y₃, hy13, hy₁', hy₃', b21, b23, -⟩ :=
    exists_two_nbrs H.simple (Finset.notMem_erase y₂ _) h2y₂
  have hy₁ := Finset.mem_of_mem_erase hy₁'
  have hy₃ := Finset.mem_of_mem_erase hy₃'
  have hy12 : y₁ ≠ y₂ := Finset.ne_of_mem_erase hy₁'
  have hy32 : y₃ ≠ y₂ := Finset.ne_of_mem_erase hy₃'
  -- the vertices `a₁, a₂, a₃` avoid the path `y₁y₂y₃`
  have hfarA : ∀ w ∈ G.Vs \ X, (w = y₁ ∨ w = y₂ ∨ w = y₃) → ¬ (w = a₁ ∨ w = a₂ ∨ w = a₃) := by
    intro w hw hwy hwa
    rcases hwy with rfl | rfl | rfl
    · apply hy₂Bad
      rw [hBad']
      have hy₂N : y₂ ∈ nbrs G w ((G.Vs \ X).erase w) :=
        mem_nbrs.mpr ⟨Finset.mem_erase.mpr ⟨hy12.symm, hy₂⟩, b21.symm⟩
      rcases hwa with rfl | rfl | rfl
      · exact Or.inr (Or.inl hy₂N)
      · exact Or.inr (Or.inr (Or.inl hy₂N))
      · exact Or.inr (Or.inr (Or.inr hy₂N))
    · exact hy₂Bad ((hBad' w).mpr (Or.inl hwa))
    · apply hy₂Bad
      rw [hBad']
      have hy₂N : y₂ ∈ nbrs G w ((G.Vs \ X).erase w) :=
        mem_nbrs.mpr ⟨Finset.mem_erase.mpr ⟨hy32.symm, hy₂⟩, b23.symm⟩
      rcases hwa with rfl | rfl | rfl
      · exact Or.inr (Or.inl hy₂N)
      · exact Or.inr (Or.inr (Or.inl hy₂N))
      · exact Or.inr (Or.inr (Or.inr hy₂N))
  -- hence no edges between the two paths
  have hnoadj : ∀ x ∈ ({x₁, x₂, x₃} : Finset ℕ), ∀ y ∈ G.Vs \ X,
      (y = y₁ ∨ y = y₂ ∨ y = y₃) → ¬ Adj G x y := by
    intro x hx y hy hyy hxy
    apply hfarA y hy hyy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (hu₁ y hy hxy)
    · exact Or.inr (Or.inl (hu₂ y hy hxy))
    · exact Or.inr (Or.inr (hu₃ y hy hxy))
  have hR : ({x₁, x₂, x₃} : Finset ℕ) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hS : ({y₁, y₂, y₃} : Finset ℕ) ⊆ G.Vs \ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hR3 := card_three hx12 hx13 hx32.symm
  have hS3 := card_three hy12 hy13 hy32.symm
  -- the two remaining paths are connected
  have hWc := remove_path H hX.1 hX.2.2.1 hX2 hx₁ hx₂ hx₃ hx12 hx32.symm hx13 a21.symm a23
    (by omega)
  have hW'c := remove_path H hY.1 hY.2.2.1 hY2 hy₁ hy₂ hy₃ hy12 hy32.symm hy13 b21.symm b23
    (by omega)
  have hWcard : (X \ {x₁, x₂, x₃}).card = s - 3 := by
    have := Finset.card_sdiff_add_card_eq_card hR
    omega
  have hW'card : ((G.Vs \ X) \ {y₁, y₂, y₃}).card = s - 3 := by
    have := Finset.card_sdiff_add_card_eq_card hS
    omega
  -- edges from the moved vertices
  have hnbY : ∀ y ∈ G.Vs \ X, (y = y₁ ∨ y = y₂ ∨ y = y₃) → nb G y (X \ {x₁, x₂, x₃}) = 1 := by
    intro y hy hyy
    have h0 : nb G y {x₁, x₂, x₃} = 0 :=
      nb_eq_zero_of (fun h ↦ hnotX hy (hR h)) fun x hx h ↦ hnoadj x hx y hy hyy h.symm
    have := nb_union (G := G) (v := y) (fun h ↦ hnotX hy (Finset.mem_sdiff.mp h).1)
      (fun h ↦ hnotX hy (hR h)) Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hR, h0, hY1 y hy] at this
    omega
  have hnbX : ∀ x ∈ ({x₁, x₂, x₃} : Finset ℕ), nb G x ((G.Vs \ X) \ {y₁, y₂, y₃}) = 1 := by
    intro x hx
    have h0 : nb G x {y₁, y₂, y₃} = 0 := by
      refine nb_eq_zero_of (fun h ↦ hnotY (hR hx) (hS h)) fun y hy h ↦ ?_
      apply hnoadj x hx y (hS hy) _ h
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
    have := nb_union (G := G) (v := x) (fun h ↦ hnotY (hR hx) (Finset.mem_sdiff.mp h).1)
      (fun h ↦ hnotY (hR hx) (hS h)) Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hS, h0, hX1 x (hR hx)] at this
    omega
  have hnotW : ∀ {y}, y ∈ G.Vs \ X → y ∉ X \ {x₁, x₂, x₃} :=
    fun hy h ↦ hnotX hy (Finset.mem_sdiff.mp h).1
  have hnotW' : ∀ {x}, x ∈ X → x ∉ (G.Vs \ X) \ {y₁, y₂, y₃} :=
    fun hx h ↦ hnotY hx (Finset.mem_sdiff.mp h).1
  obtain ⟨hX'c, hX'E⟩ := attach_path H hWc (hnotW hy₁) (hnotW hy₂) (hnotW hy₃) hy12 hy32.symm hy13
    (by rw [hnbY y₁ hy₁ (Or.inl rfl)]; omega) (by rw [hnbY y₂ hy₂ (Or.inr (Or.inl rfl))]; omega)
    (by rw [hnbY y₃ hy₃ (Or.inr (Or.inr rfl))]; omega) b21.symm b23
  obtain ⟨hY'c, -⟩ := attach_path H hW'c (hnotW' hx₁) (hnotW' hx₂) (hnotW' hx₃) hx12 hx32.symm hx13
    (by rw [hnbX x₁ (by simp)]; omega) (by rw [hnbX x₂ (by simp)]; omega)
    (by rw [hnbX x₃ (by simp)]; omega) a21.symm a23
  have hWE := card_le_card_edgesIn_add_one hWc
  have hcompl : G.Vs \ ((X \ {x₁, x₂, x₃}) ∪ {y₁, y₂, y₃}) =
      ((G.Vs \ X) \ {y₁, y₂, y₃}) ∪ {x₁, x₂, x₃} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hwV, hw⟩
      by_cases hwR : w ∈ ({x₁, x₂, x₃} : Finset ℕ)
      · exact Or.inr hwR
      · exact Or.inl ⟨⟨hwV, fun hwX ↦ hw (Or.inl ⟨hwX, hwR⟩)⟩, fun hwS ↦ hw (Or.inr hwS)⟩
    · rintro (⟨⟨hwV, hwX⟩, hwS⟩ | hwR)
      · exact ⟨hwV, fun h ↦ h.elim (fun h ↦ hwX h.1) hwS⟩
      · exact ⟨hX.1 (hR hwR), fun h ↦ h.elim (fun h ↦ h.2 hwR)
          (fun h ↦ (Finset.mem_sdiff.mp (hS h)).2 (hR hwR))⟩
  refine ⟨(X \ {x₁, x₂, x₃}) ∪ {y₁, y₂, y₃}, ⟨Finset.union_subset
    (Finset.sdiff_subset.trans hX.1) (hS.trans Finset.sdiff_subset), ?_, hX'c, ?_⟩, by omega⟩
  · rw [Finset.card_union_of_disjoint, hWcard, hS3]
    · omega
    · rw [Finset.disjoint_left]
      intro w hw hw'
      exact hnotW (hS hw') hw
  · rw [hcompl]
    exact hY'c

/-- **Lemma 4.4.** A balanced partition of size `s` gives a suitable partition or a balanced
partition of size at least `s + 1`. -/
theorem lemma_4_4 (H : Setting G) {s : ℕ} (hn : G.Vs.card = 2 * s) (h10 : 10 ≤ s)
    {X : Finset ℕ} (hX : Balanced G s X) (hE : (G.edgesIn X).card = s) :
    (∃ X', Suitable G X') ∨ ∃ X', Balanced G s X' ∧ s + 1 ≤ (G.edgesIn X').card := by
  have hY := hX.compl hn
  have hEY : (G.edgesIn (G.Vs \ X)).card = s := (hX.card_edgesIn_compl H hn).trans hE
  have hXc := hX.2.1
  have hYc := hY.2.1
  have hcX : G.HasCycle X := hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  have hcY : G.HasCycle (G.Vs \ X) :=
    hasCycle_of_card_le (Finset.card_pos.mp (by omega)) (by omega)
  by_cases hlX : ∃ z, IsLeafIn G X z <;> by_cases hlY : ∃ z, IsLeafIn G (G.Vs \ X) z
  · exact Or.inl ⟨X, hX.1, by omega, by omega, hX.2.2.1, hcX, hlX, hY.2.2.1, hcY, hlY⟩
  · push Not at hlY
    obtain ⟨x, hx⟩ := hlX
    exact Or.inl (leaf_cycle_case H hn h10 hX hE hx
      (all_two_of_no_leaf H hY.1 hY.2.2.1 (by omega) (by omega) hlY))
  · push Not at hlX
    obtain ⟨y, hy⟩ := hlY
    refine Or.inl (leaf_cycle_case H hn h10 hY hEY hy ?_)
    rw [compl_compl hX.1]
    exact all_two_of_no_leaf H hX.1 hX.2.2.1 (by omega) (by omega) hlX
  · push Not at hlX hlY
    exact Or.inr (cycle_cycle_case H hn h10 hX
      (all_two_of_no_leaf H hX.1 hX.2.2.1 (by omega) (by omega) hlX)
      (all_two_of_no_leaf H hY.1 hY.2.2.1 (by omega) (by omega) hlY))

end Cut
end PrimitiveSnark
end GraphPuzzles
