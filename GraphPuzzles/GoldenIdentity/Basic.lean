module

public import GraphPuzzles.FlowPolynomial.Poly
public import GraphPuzzles.Planarity.Rotation

@[expose] public section

/-!
# Basic facts for the golden identity

* a dart alone at its vertex is on a bridge, so the flow polynomial vanishes;
* vertex degrees after deleting or contracting an edge (flowpoly's `deleteEdge`,
  `contractEdge`, which keep the vertex type);
* the number `nTwo G` of vertices of degree two, and how it changes when the degrees change on a
  finite set of vertices;
* a vertex of degree three carries a rotation `d ↦ ρ d ↦ ρ² d ↦ d`.
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Planarity Equiv

set_option linter.unusedSectionVars false

universe uV uE

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### A dart alone at its vertex -/

/-- If `d` is the only dart at its vertex, the edge of `d` is a bridge and `F_G = 0`. -/
theorem flowPoly_eq_zero_of_lonely (G : LoopMultigraph V E) (d : HalfEdge E)
    (hd : ∀ h : HalfEdge E, G.vertex h = G.vertex d → h = d) : flowPoly G = 0 := by
  apply flowPoly_eq_zero_of_not_bridgeless
  intro hB
  have hoff : ∀ f, f ≠ d.1 → ∀ j, G.endAt f j ≠ G.vertex d := by
    intro f hf j hj
    exact hf (congrArg Prod.fst (hd (f, j) hj))
  have key := hB d.1 (fun y ↦ decide (y = G.vertex d)) (fun f hf ↦ by
    simp [hoff f hf 0, hoff f hf 1])
  have hj : ∀ j, G.endAt d.1 j = G.vertex d ↔ j = d.2 := by
    intro j
    constructor
    · intro h
      by_contra hne
      have := hd (d.1, j) h
      exact hne (congrArg Prod.snd this)
    · rintro rfl; rfl
  have hiff : G.endAt d.1 0 = G.vertex d ↔ G.endAt d.1 1 = G.vertex d := by
    simpa using key
  rw [hj, hj] at hiff
  have : ∀ i : Fin 2, ¬ ((0 = i) ↔ (1 = i)) := by decide
  exact this d.2 hiff

/-! ### Degrees -/

/-- The number of ends of `e` at `w`. -/
def endCount (G : LoopMultigraph V E) (e : E) (w : V) : ℕ :=
  Fintype.card {j : Fin 2 // G.endAt e j = w}

theorem degree_eq_sum (G : LoopMultigraph V E) (w : V) :
    G.degree w = ∑ e, endCount G e w := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt endCount
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun e j ↦ G.endAt e j = w)

theorem degree_deleteEdge (G : LoopMultigraph V E) (f : E) (w : V) :
    (deleteEdge G f).degree w + endCount G f w = G.degree w := by
  rw [degree_eq_sum, degree_eq_sum G, sum_split_ne _ f, add_comm]
  rfl

theorem endCount_of_ne (G : LoopMultigraph V E) {e : E} (he : G.endAt e 0 ≠ G.endAt e 1)
    (i : Fin 2) : endCount G e (G.endAt e i) = 1 := by
  unfold endCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨i, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext ?_⟩
  simp only
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem endCount_eq_zero (G : LoopMultigraph V E) {e : E} {w : V} (h0 : G.endAt e 0 ≠ w)
    (h1 : G.endAt e 1 ≠ w) : endCount G e w = 0 := by
  unfold endCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_⟩
  fin_cases j
  · exact h0 hj
  · exact h1 hj

theorem endCount_loop (G : LoopMultigraph V E) {e : E} (he : G.endAt e 0 = G.endAt e 1) :
    endCount G e (G.endAt e 0) = 2 := by
  unfold endCount
  have : ∀ j, G.endAt e j = G.endAt e 0 := by
    intro j; fin_cases j
    · rfl
    · exact he.symm
  simp [this]

section Contract

variable (G : LoopMultigraph V E) (f : E)

theorem contractVertex_eq_iff_of_ne {w : V} (hwa : w ≠ G.endAt f 0) (hwb : w ≠ G.endAt f 1)
    (y : V) : contractVertex G f y = w ↔ y = w := by
  unfold contractVertex
  split_ifs with h
  · subst h; exact ⟨fun h' ↦ (hwb h'.symm).elim, fun h' ↦ (hwa h'.symm).elim⟩
  · exact Iff.rfl

theorem degree_contractEdge_of_ne {w : V} (hwa : w ≠ G.endAt f 0) (hwb : w ≠ G.endAt f 1) :
    (contractEdge G f).degree w = G.degree w := by
  rw [degree_eq_sum, degree_eq_sum G, sum_split_ne _ f, endCount_eq_zero G (Ne.symm hwa)
    (Ne.symm hwb), zero_add]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold endCount
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
  exact contractVertex_eq_iff_of_ne G f hwa hwb _

theorem degree_contractEdge_tail (hf : G.endAt f 0 ≠ G.endAt f 1) :
    (contractEdge G f).degree (G.endAt f 0) = 0 := by
  rw [degree_eq_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  unfold endCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_⟩
  change contractVertex G f (G.endAt x.1 j) = G.endAt f 0 at hj
  unfold contractVertex at hj
  split_ifs at hj with h
  · exact hf hj.symm
  · exact h hj

theorem degree_contractEdge_head (hf : G.endAt f 0 ≠ G.endAt f 1) :
    (contractEdge G f).degree (G.endAt f 1) + 2 =
      G.degree (G.endAt f 0) + G.degree (G.endAt f 1) := by
  rw [degree_eq_sum, degree_eq_sum G, degree_eq_sum G, sum_split_ne _ f, sum_split_ne _ f,
    endCount_of_ne G hf 0, endCount_of_ne G hf 1]
  have : ∀ x : {x // x ≠ f}, endCount (contractEdge G f) x (G.endAt f 1) =
      endCount G x.1 (G.endAt f 0) + endCount G x.1 (G.endAt f 1) := by
    intro x
    unfold endCount
    rw [← Fintype.card_subtype_or_disjoint]
    · refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
      change contractVertex G f (G.endAt x.1 j) = G.endAt f 1 ↔ _
      unfold contractVertex
      split_ifs with h
      · simp [h]
      · simp [h]
    · intro P h1 h2 j hj
      exact hf ((h1 j hj).symm.trans (h2 j hj))
  rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib]
  ring

end Contract

/-! ### Vertices of degree two -/

/-- The number of vertices of degree two. -/
def nTwo (G : LoopMultigraph V E) : ℕ := (Finset.univ.filter fun w ↦ G.degree w = 2).card

/-- If two graphs on `V` have the same degrees outside `S`, their numbers of degree-two vertices
differ by the difference on `S`. -/
theorem nTwo_add_of_agree {E' : Type*} [Fintype E'] [DecidableEq E'] (G : LoopMultigraph V E)
    (G' : LoopMultigraph V E') (S : Finset V) (h : ∀ w ∉ S, G'.degree w = G.degree w) :
    nTwo G' + (S.filter fun w ↦ G.degree w = 2).card =
      nTwo G + (S.filter fun w ↦ G'.degree w = 2).card := by
  unfold nTwo
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_sum_compl S (fun w ↦ if G'.degree w = 2 then 1 else 0),
    ← Finset.sum_add_sum_compl S (fun w ↦ if G.degree w = 2 then 1 else 0)]
  have : ∑ w ∈ Sᶜ, (if G'.degree w = 2 then 1 else 0) =
      ∑ w ∈ Sᶜ, (if G.degree w = 2 then 1 else 0) :=
    Finset.sum_congr rfl fun w hw ↦ by rw [h w (Finset.mem_compl.mp hw)]
  rw [this]
  ring

/-! ### Darts and degrees -/

theorem card_le_degree (G : LoopMultigraph V E) (w : V) (T : Finset (HalfEdge E))
    (hT : ∀ h ∈ T, G.vertex h = w) : T.card ≤ G.degree w := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype]
  exact Finset.card_le_card fun h hh ↦ by simpa using hT h hh

theorem degree_le_card (G : LoopMultigraph V E) (w : V) (T : Finset (HalfEdge E))
    (hT : ∀ h, G.vertex h = w → h ∈ T) : G.degree w ≤ T.card := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype]
  exact Finset.card_le_card fun h hh ↦ hT h (by simpa using hh)

/-- At a vertex of degree three the rotation is a three-cycle through all darts there. -/
theorem rot_three {G : LoopMultigraph V E} (ρ : RotationSystem G) (d : HalfEdge E)
    (h3 : G.degree (G.vertex d) = 3) :
    ρ.rot (ρ.rot (ρ.rot d)) = d ∧ ρ.rot d ≠ d ∧ ρ.rot (ρ.rot d) ≠ d ∧
      ρ.rot (ρ.rot d) ≠ ρ.rot d ∧
      ∀ h, G.vertex h = G.vertex d → h = d ∨ h = ρ.rot d ∨ h = ρ.rot (ρ.rot d) := by
  set σ := ρ.rot with hσ
  have hv1 : G.vertex (σ d) = G.vertex d := ρ.vertex_rot d
  have hv2 : G.vertex (σ (σ d)) = G.vertex d := (ρ.vertex_rot _).trans hv1
  have hv3 : G.vertex (σ (σ (σ d))) = G.vertex d := (ρ.vertex_rot _).trans hv2
  have hpow : ∀ n : ℕ, (σ ^ n) d = d → ∀ h, G.vertex h = G.vertex d → 0 < n →
      ∃ j < n, (σ ^ j) d = h := by
    intro n hn h hh hpos
    exact sameCycle_exists_lt_of_pow_eq σ hpos hn (ρ.sameCycle d h hh.symm)
  have h1 : σ d ≠ d := by
    intro h
    have : G.degree (G.vertex d) ≤ ({d} : Finset _).card := by
      refine degree_le_card G _ _ fun h' hh ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hpow 1 (by simpa using h) h' hh one_pos
      interval_cases j; simp
    simp at this; omega
  have h2 : σ (σ d) ≠ d := by
    intro h
    have : G.degree (G.vertex d) ≤ ({d, σ d} : Finset _).card := by
      refine degree_le_card G _ _ fun h' hh ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hpow 2 (by simpa [pow_two] using h) h' hh two_pos
      interval_cases j <;> simp
    have := Finset.card_le_two (a := d) (b := σ d)
    omega
  have h21 : σ (σ d) ≠ σ d := fun h ↦ h1 (σ.injective h)
  have h3' : σ (σ (σ d)) = d := by
    by_contra h
    have hne1 : σ (σ (σ d)) ≠ σ d := fun h' ↦ h2 (σ.injective h')
    have hne2 : σ (σ (σ d)) ≠ σ (σ d) := fun h' ↦ h21 (σ.injective h')
    have : ({d, σ d, σ (σ d), σ (σ (σ d))} : Finset _).card ≤ G.degree (G.vertex d) := by
      refine card_le_degree G _ _ fun h' hh ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · rfl
      · exact hv1
      · exact hv2
      · exact hv3
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2, Ne.symm h]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h21, Ne.symm hne1]),
      Finset.card_pair (Ne.symm hne2)] at this
    omega
  refine ⟨h3', h1, h2, h21, fun h hh ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := hpow 3 (by simpa [pow_succ] using h3') h hh three_pos
  interval_cases j
  · simp
  · simp
  · simp [pow_two]

end GraphPuzzles.GoldenIdentity
