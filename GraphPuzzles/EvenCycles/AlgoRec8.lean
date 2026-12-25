module

public import GraphPuzzles.EvenCycles.AlgoRec7

@[expose] public section

/-!
# Theorem 1.3 (b): circuits of a subdivision

For a multigraph `K` and lengths `ℓ ≥ 1`, the edge `x` of `K` becomes the path with edges
`⟨x, 0⟩, …, ⟨x, ℓ x - 1⟩` of `subdivide K ℓ`. The **expansion** of an edge set `T` of `K` is
the set of the edges of the paths of the edges of `T` (`expandC`).

* `circuit_expand`: the expansion of an ordinary circuit is an ordinary circuit;
* `decomposition_expand`: the expansions of the circuits of an ordinary circuit decomposition
  form an ordinary circuit decomposition of the subdivision;
* `card_expandC`: the expansion of `T` has `∑_{x ∈ T} ℓ x` edges.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph

open scoped BigOperators

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]
  (K : LoopMultigraph W X) (ℓ : X → ℕ)

/-- **The expansion** of an edge set of `K`: the edges of the paths of its edges. -/
theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

def expandC (T : Finset X) : Finset (Σ x : X, Fin (ℓ x)) := T.sigma fun _ => Finset.univ

omit [Fintype X] [DecidableEq X] in
theorem mem_expandC {T : Finset X} {e : Σ x : X, Fin (ℓ x)} : e ∈ expandC ℓ T ↔ e.1 ∈ T := by
  simp [expandC]

omit [Fintype X] [DecidableEq X] in
theorem card_expandC (T : Finset X) : (expandC ℓ T).card = ∑ x ∈ T, ℓ x := by
  simp [expandC, Finset.card_sigma]

omit [DecidableEq W] [DecidableEq X] in
theorem subdivide_endAt (e : Σ x : X, Fin (ℓ x)) (i : Fin 2) :
    (subdivide K ℓ).endAt e i = if i = 0 then subVert K ℓ e.1 e.2 else subVert K ℓ e.1 (e.2 + 1) :=
  rfl

omit [DecidableEq W] [DecidableEq X] in
theorem subVert_eq_inl {x : X} {k : ℕ} {w : W} (hk : k ≤ ℓ x) (h : subVert K ℓ x k = Sum.inl w) :
    (k = 0 ∧ K.endAt x 0 = w) ∨ (k = ℓ x ∧ k ≠ 0 ∧ K.endAt x 1 = w) := by
  unfold subVert at h
  split_ifs at h with h0 h1
  · exact Or.inl ⟨h0, Sum.inl.inj h⟩
  · exact Or.inr ⟨by omega, h0, Sum.inl.inj h⟩

omit [DecidableEq W] [DecidableEq X] in
theorem subVert_eq_inr {x y : X} {k : ℕ} {t : Fin (ℓ y - 1)}
    (h : subVert K ℓ x k = Sum.inr ⟨y, t⟩) : x = y ∧ k = t.val + 1 := by
  unfold subVert at h
  split_ifs at h with h0 h1
  obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
  have := congrArg Fin.val (eq_of_heq ht)
  simp only at this
  exact ⟨rfl, by omega⟩

variable (hℓ : ∀ x, 1 ≤ ℓ x)

/-- The edge of the path of `x` at its end number `i`. -/
def topE (x : X) (i : Fin 2) : Σ x : X, Fin (ℓ x) :=
  ⟨x, ⟨if i = 0 then 0 else ℓ x - 1, by have := hℓ x; split_ifs <;> omega⟩⟩

include hℓ in
theorem endAt_topE (x : X) (i : Fin 2) :
    (subdivide K ℓ).endAt (topE ℓ hℓ x i) i = Sum.inl (K.endAt x i) := by
  rw [subdivide_endAt]
  have hx := hℓ x
  rcases fin2_cases i with rfl | rfl
  · simp only [topE]
    exact subVert_zero K ℓ x
  · simp only [topE, ite_eq_right fin2_one_ne_zero]
    rw [show ℓ x - 1 + 1 = ℓ x by omega, subVert_top K ℓ x hx]

/-- The ends of the expansion at an old vertex are the ends of `T` at it. -/
theorem ends_inl (T : Finset X) (w : W) :
    ((expandC ℓ T ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h =>
        (subdivide K ℓ).endAt h.1 h.2 = Sum.inl w) =
      ((T ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h => K.endAt h.1 h.2 = w).image
        fun h => (topE ℓ hℓ h.1 h.2, h.2) := by
  ext ⟨⟨x, j⟩, i⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_expandC, Finset.mem_univ, and_true,
    Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, h⟩
    rw [subdivide_endAt] at h
    have hj := j.2
    rcases fin2_cases i with rfl | rfl
    · rw [ite_eq_left rfl] at h
      rcases subVert_eq_inl K ℓ (by omega) h with ⟨h0, hw⟩ | ⟨h0, _, _⟩
      · refine ⟨x, 0, ⟨hx, hw⟩, ?_, rfl⟩
        simp only [topE]
        congr 1
        exact Fin.ext h0.symm
      · simp only at h0; omega
    · rw [ite_eq_right fin2_one_ne_zero] at h
      rcases subVert_eq_inl K ℓ (by omega) h with ⟨h0, _⟩ | ⟨h0, _, hw⟩
      · omega
      · refine ⟨x, 1, ⟨hx, hw⟩, ?_, rfl⟩
        simp only [topE, ite_eq_right fin2_one_ne_zero]
        congr 1
        exact Fin.ext (by simp only at h0 ⊢; omega)
  · rintro ⟨y, i', ⟨hy, hw⟩, he, rfl⟩
    have hyx : y = x := congrArg Sigma.fst he
    subst hyx
    refine ⟨hy, ?_⟩
    rw [← he, endAt_topE K ℓ hℓ, hw]

/-- The ends of the expansion at a new vertex of the path of `x ∈ T`. -/
theorem ends_inr (T : Finset X) {x : X} (hx : x ∈ T) (t : Fin (ℓ x - 1)) :
    ((expandC ℓ T ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h =>
        (subdivide K ℓ).endAt h.1 h.2 = Sum.inr ⟨x, t⟩) =
      {(⟨x, ⟨t.val + 1, by have := t.2; omega⟩⟩, 0), (⟨x, ⟨t.val, by have := t.2; omega⟩⟩, 1)} := by
  ext ⟨⟨y, j⟩, i⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_expandC, Finset.mem_univ, and_true,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨-, h⟩
    rw [subdivide_endAt] at h
    rcases fin2_cases i with rfl | rfl
    · rw [ite_eq_left rfl] at h
      obtain ⟨rfl, hk⟩ := subVert_eq_inr K ℓ h
      left
      refine ⟨?_, rfl⟩
      congr 1; exact Fin.ext hk
    · rw [ite_eq_right fin2_one_ne_zero] at h
      obtain ⟨rfl, hk⟩ := subVert_eq_inr K ℓ h
      right
      refine ⟨?_, rfl⟩
      congr 1; exact Fin.ext (Nat.add_right_cancel hk)
  · rintro (⟨he, rfl⟩ | ⟨he, rfl⟩)
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp he
      have hj' : j.val = t.val + 1 := congrArg Fin.val (eq_of_heq hj)
      have ht := t.2
      refine ⟨hx, ?_⟩
      show subVert K ℓ y j.val = _
      rw [subVert_mid K ℓ y (by omega) (by omega)]
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Fin.ext (by simp only; omega)
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp he
      have hj' : j.val = t.val := congrArg Fin.val (eq_of_heq hj)
      have ht := t.2
      refine ⟨hx, ?_⟩
      show subVert K ℓ y (j.val + 1) = _
      rw [subVert_mid K ℓ y (by omega) (by omega)]
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Fin.ext (by simp only; omega)

omit [DecidableEq W] [DecidableEq X] in
theorem adj_succ {x : X} {j : ℕ} (hj : j + 1 < ℓ x) :
    (subdivide K ℓ).EdgeAdjacent ⟨x, ⟨j, by omega⟩⟩ ⟨x, ⟨j + 1, hj⟩⟩ :=
  ⟨1, 0, by rw [subdivide_endAt, subdivide_endAt]; rfl⟩

omit [DecidableEq W] [DecidableEq X] in
theorem edgeAdjacent_symm {a b : Σ x : X, Fin (ℓ x)}
    (h : (subdivide K ℓ).EdgeAdjacent a b) : (subdivide K ℓ).EdgeAdjacent b a := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

include hℓ in
/-- **The expansion of an ordinary circuit is an ordinary circuit.** -/
theorem circuit_expand (C : K.OrdinaryCircuit) :
    ∃ C' : (subdivide K ℓ).OrdinaryCircuit, C'.edges = expandC ℓ C.edges := by
  set T := C.edges
  set E' := expandC ℓ T
  let R := fun a b : (Σ x : X, Fin (ℓ x)) => a ∈ E' ∧ b ∈ E' ∧ (subdivide K ℓ).EdgeAdjacent a b
  have hRs : ∀ {a b}, R a b → R b a := fun ⟨ha, hb, h⟩ => ⟨hb, ha, edgeAdjacent_symm K ℓ h⟩
  have hrev : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hRs hbc)).trans ih
  -- along the path of an edge
  have hpath : ∀ x ∈ T, ∀ j (hj : j < ℓ x),
      Relation.ReflTransGen R ⟨x, ⟨0, by have := hℓ x; omega⟩⟩ ⟨x, ⟨j, hj⟩⟩ := by
    intro x hx j
    induction j with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).tail ⟨(mem_expandC ℓ).mpr hx, (mem_expandC ℓ).mpr hx, adj_succ K ℓ hj⟩
  have htop : ∀ x ∈ T, ∀ i, Relation.ReflTransGen R ⟨x, ⟨0, by have := hℓ x; omega⟩⟩
      (topE ℓ hℓ x i) := fun x hx i => hpath x hx _ _
  obtain ⟨root, hroot, hconn⟩ := C.connected
  have hreach : ∀ x ∈ T, Relation.ReflTransGen R ⟨root, ⟨0, by have := hℓ root; omega⟩⟩
      ⟨x, ⟨0, by have := hℓ x; omega⟩⟩ := by
    intro x hx
    induction hconn x hx with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hyz ih =>
      obtain ⟨hy, hz, i, j, hij⟩ := hyz
      refine (ih hy).trans ((htop _ hy i).trans (Relation.ReflTransGen.trans ?_
        (hrev (htop _ hz j))))
      refine Relation.ReflTransGen.single ⟨by simpa [E', mem_expandC, topE] using hy,
        by simpa [E', mem_expandC, topE] using hz, i, j, ?_⟩
      rw [endAt_topE K ℓ hℓ, endAt_topE K ℓ hℓ, hij]
  refine ⟨⟨E', ?_, ⟨⟨root, ⟨0, by have := hℓ root; omega⟩⟩, (mem_expandC ℓ).mpr hroot, ?_⟩, ?_⟩,
    rfl⟩
  · obtain ⟨x, hx⟩ := C.nonempty
    exact ⟨⟨x, ⟨0, by have := hℓ x; omega⟩⟩, (mem_expandC ℓ).mpr hx⟩
  · rintro ⟨x, j⟩ he
    have hx : x ∈ T := (mem_expandC ℓ).mp he
    exact (hreach x hx).trans (hpath x hx j.1 j.2)
  · intro u hu
    unfold degreeIn
    obtain ⟨e, he, i, hei⟩ := Finset.mem_filter.mp hu |>.2
    rcases u with w | ⟨x, t⟩
    · rw [ends_inl K ℓ hℓ, Finset.card_image_of_injective]
      · apply C.twoRegular
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨y, j⟩ := e
        have hy : y ∈ T := (mem_expandC ℓ).mp he
        rw [subdivide_endAt] at hei
        have hj := j.2
        split_ifs at hei
        · rcases subVert_eq_inl K ℓ (by omega) hei with ⟨-, h⟩ | ⟨-, -, h⟩
          · exact ⟨y, hy, 0, h⟩
          · exact ⟨y, hy, 1, h⟩
        · rcases subVert_eq_inl K ℓ (by omega) hei with ⟨-, h⟩ | ⟨-, -, h⟩
          · exact ⟨y, hy, 0, h⟩
          · exact ⟨y, hy, 1, h⟩
      · rintro ⟨x, i⟩ ⟨y, j⟩ h
        simp only [Prod.mk.injEq, topE] at h
        obtain ⟨h1, rfl⟩ := h
        have := (Sigma.mk.inj_iff.mp h1).1
        rw [this]
    · obtain ⟨y, j⟩ := e
      have hy : y ∈ T := (mem_expandC ℓ).mp he
      have hyx : y = x := by
        rw [subdivide_endAt] at hei
        split_ifs at hei
        · exact (subVert_eq_inr K ℓ hei).1
        · exact (subVert_eq_inr K ℓ hei).1
      subst hyx
      rw [ends_inr K ℓ T hy t, Finset.card_pair]
      simp

include hℓ in
theorem circuits_expand :
    ∀ L : List K.OrdinaryCircuit, ∃ L' : List (subdivide K ℓ).OrdinaryCircuit,
      L'.map (·.edges) = L.map fun C => expandC ℓ C.edges
  | [] => ⟨[], rfl⟩
  | C :: L => by
    obtain ⟨L', hL'⟩ := circuits_expand L
    obtain ⟨C', hC'⟩ := circuit_expand K ℓ hℓ C
    exact ⟨C' :: L', by rw [List.map_cons, List.map_cons, hC', hL']⟩

include hℓ in
/-- **The expansions of the circuits of a decomposition decompose the subdivision.** -/
theorem decomposition_expand (D : K.OrdinaryCircuitDecomposition) :
    ∃ D' : (subdivide K ℓ).OrdinaryCircuitDecomposition,
      D'.circuits.map (·.edges) = D.circuits.map fun C => expandC ℓ C.edges := by
  obtain ⟨L', hL'⟩ := circuits_expand K ℓ hℓ D.circuits
  refine ⟨⟨L', fun e => ?_⟩, hL'⟩
  have e1 : (L'.filter fun C => decide (e ∈ C.edges)).length =
      ((L'.map (·.edges)).filter fun T => decide (e ∈ T)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [e1, hL', List.filter_map, List.length_map, ← D.coveredOnce e.1]
  congr 1
  apply List.filter_congr
  intro C _
  simp [mem_expandC]

end GraphPuzzles.EvenCycles.Algo
