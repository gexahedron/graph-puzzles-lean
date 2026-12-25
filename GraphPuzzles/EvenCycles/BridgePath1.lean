module

public import GraphPuzzles.EvenCycles.AllMarked1

@[expose] public section

/-!
# Lemma 5.1 (`lem:bridge-path`), part 1: edges between vertex sets

For the proof of Lemma 5.1 the cubic frame `F` is treated through vertex sets. `F.drt A B`
is the set of darts at vertices of `A` whose edge ends in `B` (so it counts the edges from
`A` to `B`, and twice the edges inside `A` when `A = B`), and `F.dg A v` is the number of
darts at `v` whose edge ends in `A`. With these:

* `RConn A`: the subgraph induced by `A` is connected (every proper nonempty part of `A` is
  left by an edge of `G[A]`);
* `TEC A`: `G[A]` is connected and bridgeless, a single vertex being permitted;
* `MD2 Z`: `G[Z]` is nonempty of minimum degree at least `2`, i.e. `G[Z]` contains a cycle
  (`forest_bound` gives the counting form of this used in the exchange arguments);
* `ICyc Z`: `G[Z]` is an induced cycle (connected and `2`-regular).

`Simple` says that the three neighbours of every vertex are distinct.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] (F : Frame V)

/-- The darts at vertices of `A` whose edge ends in `B`. -/
def drt (A B : Finset V) : Finset (Dart V) :=
  (A ×ˢ (Finset.univ : Finset (Fin 3))).filter fun d ↦ (F.mate d).1 ∈ B

/-- The number of darts at `v` whose edge ends in `A`. -/
def dg (A : Finset V) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter fun i ↦ (F.mate (v, i)).1 ∈ A).card

/-- Twice the number of edges of `G[A]`. -/
def ein (A : Finset V) : ℕ := (F.drt A A).card

/-- `G[A]` is connected. -/
def RConn (A : Finset V) : Prop :=
  ∀ X ⊆ A, X.Nonempty → X ≠ A → (F.drt X (A \ X)).Nonempty

/-- `G[A]` is connected and bridgeless. -/
def TEC (A : Finset V) : Prop :=
  ∀ X ⊆ A, X.Nonempty → X ≠ A → 2 ≤ (F.drt X (A \ X)).card

/-- `G[Z]` is nonempty with minimum degree at least `2`. -/
def MD2 (Z : Finset V) : Prop := Z.Nonempty ∧ ∀ v ∈ Z, 2 ≤ F.dg Z v

/-- `G[Z]` is an induced cycle. -/
def ICyc (Z : Finset V) : Prop := Z.Nonempty ∧ F.RConn Z ∧ ∀ v ∈ Z, F.dg Z v = 2

/-- The three neighbours of every active vertex are distinct. -/
def Simple : Prop :=
  ∀ v ∈ F.vs, ∀ i j : Fin 3, i ≠ j → (F.mate (v, i)).1 ≠ (F.mate (v, j)).1

variable {F}

theorem mem_drt {A B : Finset V} {d : Dart V} : d ∈ F.drt A B ↔ d.1 ∈ A ∧ (F.mate d).1 ∈ B := by
  simp [drt]

theorem mem_dg_filter {A : Finset V} {v : V} {i : Fin 3} :
    i ∈ ((Finset.univ : Finset (Fin 3)).filter fun i ↦ (F.mate (v, i)).1 ∈ A) ↔
      (F.mate (v, i)).1 ∈ A := by
  simp

theorem card_drt (A B : Finset V) : (F.drt A B).card = ∑ v ∈ A, F.dg B v := by
  simp only [drt, dg, Finset.card_filter]
  rw [Finset.sum_product]

theorem dg_pos {A : Finset V} {v : V} : 0 < F.dg A v ↔ ∃ i, (F.mate (v, i)).1 ∈ A := by
  simp [dg, Finset.card_pos, Finset.filter_nonempty_iff]

theorem dg_pos_of_mate {A : Finset V} {d : Dart V} (h : d.1 ∈ A) : 0 < F.dg A (F.mate d).1 :=
  dg_pos.mpr ⟨(F.mate d).2, by rw [Prod.mk.eta, F.mate_mate]; exact h⟩

theorem card_drt_comm (A B : Finset V) : (F.drt A B).card = (F.drt B A).card := by
  refine Finset.card_nbij' F.mate F.mate ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_coe, mem_drt] at hd ⊢
    exact ⟨hd.2, by rw [F.mate_mate]; exact hd.1⟩
  · intro d hd
    simp only [Finset.mem_coe, mem_drt] at hd ⊢
    exact ⟨hd.2, by rw [F.mate_mate]; exact hd.1⟩
  · intro d _; exact F.mate_mate d
  · intro d _; exact F.mate_mate d

theorem dg_union {A B : Finset V} (h : Disjoint A B) (v : V) :
    F.dg (A ∪ B) v = F.dg A v + F.dg B v := by
  simp only [dg, Finset.mem_union]
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ Finset.disjoint_left.mp h h1 h2

theorem dg_mono {A B : Finset V} (h : A ⊆ B) (v : V) : F.dg A v ≤ F.dg B v :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hi ↦ h hi)

theorem dg_le_three (A : Finset V) (v : V) : F.dg A v ≤ 3 :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem dg_vs {v : V} (hv : v ∈ F.vs) : F.dg F.vs v = 3 := by
  simp only [dg]
  rw [Finset.filter_true_of_mem fun i _ ↦ F.mate_vs (v, i) hv]
  simp

theorem dg_self (hcub : F.Cubic) {v : V} (hv : v ∈ F.vs) : F.dg {v} v = 0 := by
  simp only [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
  intro i _ h
  exact F.loopless (v, i) hv (hcub _ hv) h

theorem dg_singleton_le (hs : F.Simple) {u v : V} (hv : v ∈ F.vs) : F.dg {u} v ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_singleton] at hi hj
  by_contra hij
  exact hs v hv i j hij (hi.2.trans hj.2.symm)

theorem dg_compl {Z : Finset V} (hZ : Z ⊆ F.vs) {v : V} (hv : v ∈ F.vs) :
    F.dg Z v + F.dg (F.vs \ Z) v = 3 := by
  rw [← dg_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hZ, dg_vs hv]

/-- A vertex with exactly one dart leaving `Z` has a unique such dart. -/
theorem out_unique {Z : Finset V} {v : V} (hv : v ∈ F.vs) (h1 : F.dg (F.vs \ Z) v = 1)
    {i j : Fin 3} (hi : (F.mate (v, i)).1 ∉ Z) (hj : (F.mate (v, j)).1 ∉ Z) : i = j :=
  Finset.card_le_one.mp h1.le i (by simp [F.mate_vs (v, i) hv, hi]) j
    (by simp [F.mate_vs (v, j) hv, hj])

theorem card_drt_singleton (v : V) (B : Finset V) : (F.drt {v} B).card = F.dg B v := by
  rw [card_drt, Finset.sum_singleton]

theorem drt_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    (F.drt (A ∪ B) C).card = (F.drt A C).card + (F.drt B C).card := by
  rw [card_drt, card_drt, card_drt, Finset.sum_union h]

theorem drt_union_right (A : Finset V) {B C : Finset V} (h : Disjoint B C) :
    (F.drt A (B ∪ C)).card = (F.drt A B).card + (F.drt A C).card := by
  rw [card_drt, card_drt, card_drt, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ dg_union h v

theorem drt_mono {A A' B B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B') :
    (F.drt A B).card ≤ (F.drt A' B').card := by
  refine Finset.card_le_card fun d hd ↦ ?_
  rw [mem_drt] at hd ⊢
  exact ⟨hA hd.1, hB hd.2⟩

theorem drt_empty_left (B : Finset V) : F.drt ∅ B = ∅ := by
  ext d; simp [mem_drt]

theorem ein_eq_sum (A : Finset V) : F.ein A = ∑ v ∈ A, F.dg A v := card_drt A A

theorem ein_union {A B : Finset V} (h : Disjoint A B) :
    F.ein (A ∪ B) = F.ein A + F.ein B + 2 * (F.drt A B).card := by
  simp only [ein]
  rw [drt_union_left h, drt_union_right _ h, drt_union_right _ h, card_drt_comm B A]
  ring

theorem ein_singleton (hcub : F.Cubic) {v : V} (hv : v ∈ F.vs) : F.ein {v} = 0 := by
  rw [ein_eq_sum, Finset.sum_singleton, dg_self hcub hv]

theorem ein_insert (hcub : F.Cubic) {v : V} (hv : v ∈ F.vs) {A : Finset V} (hvA : v ∉ A) :
    F.ein (insert v A) = F.ein A + 2 * F.dg A v := by
  rw [Finset.insert_eq, Finset.union_comm, ein_union (Finset.disjoint_singleton_right.mpr hvA),
    ein_singleton hcub hv, card_drt_comm, card_drt_singleton]
  ring

/-- Handshake: `ein A` is even. -/
theorem ein_even (hcub : F.Cubic) {A : Finset V} (hA : A ⊆ F.vs) : Even (F.ein A) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := F.drt A A) (fun d ↦ F.IsPos d)
  have heq : ((F.drt A A).filter fun d ↦ F.IsPos d).card =
      ((F.drt A A).filter fun d ↦ ¬ F.IsPos d).card := by
    refine Finset.card_nbij' F.mate F.mate ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_drt] at hd ⊢
      refine ⟨⟨hd.1.2, by rw [F.mate_mate]; exact hd.1.1⟩, ?_⟩
      rw [F.isPos_mate_iff (hcub _ (hA hd.1.1))]
      exact not_not.mpr hd.2
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_drt] at hd ⊢
      refine ⟨⟨hd.1.2, by rw [F.mate_mate]; exact hd.1.1⟩, ?_⟩
      exact (F.isPos_mate_iff (hcub _ (hA hd.1.1))).mpr hd.2
    · intro d _; exact F.mate_mate d
    · intro d _; exact F.mate_mate d
  unfold ein
  rw [← hsplit, heq]
  exact ⟨_, rfl⟩

theorem cut_eq_drt (hcub : F.Cubic) {X : Finset V} (hX : X ⊆ F.vs) :
    F.cut X = F.drt X (F.vs \ X) := by
  ext d
  simp only [mem_cut, mem_drt, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, F.mate_vs d (hX h1), h3⟩
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, hcub d (hX h1), h3⟩

/-- `3`-edge-connectivity in the form used below. -/
theorem three_le_drt (hcub : F.Cubic) (h3 : F.ThreeEC) {X : Finset V} (hX : X ⊆ F.vs)
    (hne : X.Nonempty) (hXv : X ≠ F.vs) : 3 ≤ (F.drt X (F.vs \ X)).card := by
  rw [← cut_eq_drt hcub hX]; exact h3 X hX hne hXv

theorem card_drt_compl {A X : Finset V} (hX : X ⊆ A) :
    (F.drt (A \ X) (A \ (A \ X))).card = (F.drt X (A \ X)).card := by
  rw [Finset.sdiff_sdiff_eq_self hX, card_drt_comm]

/-! ### Connected sets -/

theorem rconn_singleton (v : V) : F.RConn {v} := fun _ hX hne hXA ↦
  absurd ((Finset.Nonempty.subset_singleton_iff hne).mp hX) hXA

theorem tec_singleton (v : V) : F.TEC {v} := fun _ hX hne hXA ↦
  absurd ((Finset.Nonempty.subset_singleton_iff hne).mp hX) hXA

theorem TEC.rconn {A : Finset V} (h : F.TEC A) : F.RConn A := fun X hX hne hXA ↦
  Finset.card_pos.mp (by have := h X hX hne hXA; omega)

/-- Adding vertices that each have a neighbour in a connected set keeps it connected. -/
theorem RConn.union {A B : Finset V} (hA : F.RConn A) (hB : ∀ b ∈ B, 0 < F.dg A b) :
    F.RConn (A ∪ B) := by
  intro X hX hne hXA
  by_cases h1 : (X ∩ A).Nonempty
  · by_cases h2 : X ∩ A = A
    · have hAX : A ⊆ X := by rw [← h2]; exact Finset.inter_subset_left
      obtain ⟨b, hb⟩ : ∃ b, b ∈ A ∪ B ∧ b ∉ X := by
        by_contra hc
        push Not at hc
        exact hXA (Finset.Subset.antisymm hX hc)
      have hbB : b ∈ B := by
        rcases Finset.mem_union.mp hb.1 with h | h
        · exact absurd (hAX h) hb.2
        · exact h
      obtain ⟨i, hi⟩ := dg_pos.mp (hB b hbB)
      refine ⟨F.mate (b, i), mem_drt.mpr ⟨hAX hi, ?_⟩⟩
      rw [F.mate_mate]; exact Finset.mem_sdiff.mpr hb
    · obtain ⟨d, hd⟩ := hA (X ∩ A) Finset.inter_subset_right h1 h2
      rw [mem_drt] at hd
      refine ⟨d, mem_drt.mpr ⟨(Finset.mem_inter.mp hd.1).1, ?_⟩⟩
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hd.2
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ h3, fun h ↦ h4 (Finset.mem_inter.mpr ⟨h, h3⟩)⟩
  · obtain ⟨b, hb⟩ := hne
    have hbB : b ∈ B := by
      rcases Finset.mem_union.mp (hX hb) with h | h
      · exact absurd ⟨b, Finset.mem_inter.mpr ⟨hb, h⟩⟩ h1
      · exact h
    obtain ⟨i, hi⟩ := dg_pos.mp (hB b hbB)
    exact ⟨(b, i), mem_drt.mpr ⟨hb, Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ hi, fun h ↦ h1 ⟨_, Finset.mem_inter.mpr ⟨h, hi⟩⟩⟩⟩⟩

theorem RConn.insert {A : Finset V} (hA : F.RConn A) {b : V} (hdb : 0 < F.dg A b) :
    F.RConn (insert b A) := by
  rw [Finset.insert_eq, Finset.union_comm]
  exact hA.union (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hdb)

/-- Deleting one side of a one-edge cut of a connected set leaves it connected. -/
theorem RConn.sdiff_side {O X : Finset V} (hO : F.RConn O) (hX : X ⊆ O)
    (h1 : (F.drt X (O \ X)).card = 1) : F.RConn (O \ X) := by
  intro Y hY hne hYO
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have hXne : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with h | h
    · subst h; rw [drt_empty_left] at h1; simp at h1
    · exact h
  obtain ⟨x, hx⟩ := hXne
  have hYO' : Y ⊆ O := hY.trans Finset.sdiff_subset
  set Y' := (O \ X) \ Y with hY'
  have hY'ne : Y'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hYO (Finset.Subset.antisymm hY h)
  have hY'O : Y' ⊆ O := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hYx : x ∉ Y := fun h ↦ (Finset.mem_sdiff.mp (hY h)).2 hx
  have hY'x : x ∉ Y' := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hx
  have hA : (F.drt Y X).Nonempty := by
    obtain ⟨d, hd⟩ := hO Y hYO' hne (fun h ↦ hYx (h ▸ hX hx))
    obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
    obtain ⟨hd3, hd4⟩ := Finset.mem_sdiff.mp hd2
    refine ⟨d, mem_drt.mpr ⟨hd1, ?_⟩⟩
    by_contra hnx
    have : d ∈ F.drt Y Y' := mem_drt.mpr ⟨hd1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hd3, hnx⟩, hd4⟩⟩
    rw [hc] at this; simp at this
  have hB : (F.drt Y' X).Nonempty := by
    obtain ⟨d, hd⟩ := hO Y' hY'O hY'ne (fun h ↦ hY'x (h ▸ hX hx))
    obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
    obtain ⟨hd3, hd4⟩ := Finset.mem_sdiff.mp hd2
    refine ⟨d, mem_drt.mpr ⟨hd1, ?_⟩⟩
    by_contra hnx
    have hmY : (F.mate d).1 ∈ Y := by
      by_contra hnY
      exact hd4 (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd3, hnx⟩, hnY⟩)
    have : F.mate d ∈ F.drt Y Y' := mem_drt.mpr ⟨hmY, by rw [F.mate_mate]; exact hd1⟩
    rw [hc] at this; simp at this
  have hsplit : O \ X = Y ∪ Y' := (Finset.union_sdiff_of_subset hY).symm
  have hdis : Disjoint Y Y' := Finset.disjoint_sdiff
  have := drt_union_left (F := F) hdis X
  rw [← hsplit, card_drt_comm, h1] at this
  have := hA.card_pos
  have := hB.card_pos
  omega

/-! ### Cycles -/

/-- An induced cycle is `2`-edge-connected (handshake parity). -/
theorem ICyc.tec (hcub : F.Cubic) {Z : Finset V} (hZ : Z ⊆ F.vs) (h : F.ICyc Z) : F.TEC Z := by
  intro X hX hne hXZ
  have hpos := Finset.card_pos.mpr (h.2.1 X hX hne hXZ)
  have hsum : ∑ x ∈ X, F.dg Z x = F.ein X + (F.drt X (Z \ X)).card := by
    rw [← card_drt, ein, ← drt_union_right X Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hX]
  have h2 : ∑ x ∈ X, F.dg Z x = 2 * X.card := by
    rw [Finset.sum_congr rfl fun x hx ↦ h.2.2 x (hX hx), Finset.sum_const, smul_eq_mul,
      mul_comm]
  obtain ⟨r, hr⟩ := ein_even hcub (hX.trans hZ)
  omega

/-- Deleting a vertex of an induced cycle leaves a connected set. -/
theorem ICyc.rconn_erase (hcub : F.Cubic) {Z : Finset V} (hZ : Z ⊆ F.vs) (h : F.ICyc Z)
    {p : V} (hp : p ∈ Z) : F.RConn (Z.erase p) := by
  have ht := h.tec hcub hZ
  intro X hX hne hXZ
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  set Y := Z.erase p \ X with hYdef
  have hYne : Y.Nonempty := by
    by_contra h'
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h'
    exact hXZ (Finset.Subset.antisymm hX h')
  have hpX : p ∉ X := fun h' ↦ Finset.notMem_erase p Z (hX h')
  have hXZ' : X ⊆ Z := hX.trans (Finset.erase_subset _ _)
  have hYZ : Y ⊆ Z := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  have hpY : p ∉ Y := fun h' ↦ Finset.notMem_erase p Z (Finset.mem_sdiff.mp h').1
  have e1 : Z \ X = Y ∪ {p} := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, hYdef,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyX⟩; by_cases hyp : y = p
      · exact Or.inr hyp
      · exact Or.inl ⟨⟨hyp, hy⟩, hyX⟩
    · rintro (⟨⟨_, hy⟩, hyX⟩ | rfl)
      · exact ⟨hy, hyX⟩
      · exact ⟨hp, hpX⟩
  have e2 : Z \ Y = X ∪ {p} := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, hYdef,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyY⟩; by_cases hyp : y = p
      · exact Or.inr hyp
      · left; by_contra hyX; exact hyY ⟨⟨hyp, hy⟩, hyX⟩
    · rintro (hyX | rfl)
      · exact ⟨hXZ' hyX, fun h' ↦ h'.2 hyX⟩
      · exact ⟨hp, fun h' ↦ h'.1.1 rfl⟩
  have hXp : 2 ≤ (F.drt X {p}).card := by
    have := ht X hXZ' hne (fun h' ↦ hpX (h' ▸ hp))
    rw [e1, drt_union_right X (Finset.disjoint_singleton_right.mpr hpY)] at this
    rw [hYdef, hc] at this; simpa using this
  have hYp : 2 ≤ (F.drt Y {p}).card := by
    have := ht Y hYZ hYne (fun h' ↦ hpY (h' ▸ hp))
    rw [e2, drt_union_right Y (Finset.disjoint_singleton_right.mpr hpX), card_drt_comm Y X,
      hYdef, hc] at this
    simpa using this
  rw [card_drt_comm, card_drt_singleton] at hXp hYp
  have hdis : Disjoint X Y := Finset.disjoint_sdiff
  have := dg_union (F := F) hdis p
  have := dg_mono (F := F) (Finset.union_subset hXZ' hYZ) p
  have := h.2.2 p hp
  omega

/-! ### Counting -/

/-- A set without a subset of minimum degree `2` spans a forest: `|E| ≤ |V| - 1`. -/
theorem forest_bound (hcub : F.Cubic) {Y : Finset V} (hY : Y ⊆ F.vs)
    (hno : ∀ Z ⊆ Y, ¬ F.MD2 Z) (hne : Y.Nonempty) : F.ein Y + 2 ≤ 2 * Y.card := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
    obtain ⟨v, hv, hdv⟩ : ∃ v ∈ Y, F.dg Y v ≤ 1 := by
      by_contra hc
      push Not at hc
      exact hno Y subset_rfl ⟨hne, fun v hv ↦ hc v hv⟩
    have hvs := hY hv
    rcases (Y.erase v).eq_empty_or_nonempty with he | he
    · have hYv : Y = {v} := by
        rw [← Finset.insert_erase hv, he]; rfl
      subst hYv
      rw [ein_singleton hcub hvs]; simp
    · have h1 := ih (Y.erase v) (Finset.erase_ssubset hv) ((Finset.erase_subset _ _).trans hY)
        (fun Z hZ ↦ hno Z (hZ.trans (Finset.erase_subset _ _))) he
      have h2 := ein_insert hcub hvs (Finset.notMem_erase v Y)
      rw [Finset.insert_erase hv] at h2
      have h3 : F.dg (Y.erase v) v ≤ F.dg Y v := dg_mono (Finset.erase_subset _ _) v
      have h4 := Finset.card_erase_of_mem hv
      have h5 : 1 ≤ Y.card := hne.card_pos
      omega

/-- A connected set spans at least `|V| - 1` edges. -/
theorem conn_bound (hcub : F.Cubic) {A : Finset V} (hA : A ⊆ F.vs) (hc : F.RConn A)
    (hne : A.Nonempty) : 2 * A.card ≤ F.ein A + 2 := by
  have key : ∀ k, ∀ S ⊆ A, S.Nonempty → (A \ S).card = k → 2 * S.card ≤ F.ein S + 2 →
      2 * A.card ≤ F.ein A + 2 := by
    intro k
    induction k with
    | zero =>
      intro S hS _ hk h
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      rwa [Finset.Subset.antisymm hk hS]
    | succ k ih =>
      intro S hS hSne hk h
      have hSA : S ≠ A := by rintro rfl; simp at hk
      obtain ⟨d, hd⟩ := hc S hS hSne hSA
      rw [mem_drt, Finset.mem_sdiff] at hd
      have hu : (F.mate d).1 ∉ S := hd.2.2
      have hdg : 1 ≤ F.dg S (F.mate d).1 := dg_pos_of_mate hd.1
      have he := ein_insert hcub (hA hd.2.1) hu
      refine ih (insert (F.mate d).1 S) (Finset.insert_subset hd.2.1 hS)
        (Finset.insert_nonempty _ _) ?_ ?_
      · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hd.2), hk]
        rfl
      · rw [he, Finset.card_insert_of_notMem hu]; omega
  obtain ⟨v, hv⟩ := hne
  exact key _ {v} (Finset.singleton_subset_iff.mpr hv) ⟨v, Finset.mem_singleton_self v⟩ rfl
    (by rw [ein_singleton hcub (hA hv)]; simp)

end Frame

end GraphPuzzles.EvenCycles
