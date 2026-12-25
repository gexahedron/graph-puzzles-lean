module

public import GraphPuzzles.AK18.Diagram

@[expose] public section

/-!
# Degrees of configured graphs

The degree of a strand vertex does not depend on the configuration; the degree of a gadget
vertex `(c, j)` is the local degree of `κ c` at `j`.  Hence the configured graphs of planar
configurations (`P`, `Q`, `I` at every crossing) have maximum degree `≤ 3` when the diagram does,
and the exponent `m = |E| - n₂` of the golden identity grows by `3` from `P` to `I`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function

set_option linter.unusedSectionVars false

/-- The gadget vertex of a local half-edge (`inl k`: port `k`, `inr i`: end `i` of `e`). -/
def Cfg.localV (t : Cfg) : Fin 4 ⊕ Fin 2 → Fin 3
  | Sum.inl k => t.slot k
  | Sum.inr i => t.ecEnd i

/-- The local degree of the gadget vertex `j`. -/
def Cfg.localDeg (t : Cfg) (j : Fin 3) : ℕ :=
  (Finset.univ.filter fun s ↦ t.localV s = j).card

theorem degree_eq_card_of_cover {V' E' S : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [Fintype S] (G : LoopMultigraph V' E') (w : V') (f : S → HalfEdge E') (hf : Injective f)
    (hcov : ∀ h, G.vertex h = w → ∃ s, f s = h) :
    G.degree w = Fintype.card {s // G.vertex (f s) = w} := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  refine (Fintype.card_congr (Equiv.ofBijective (fun s : {s // G.vertex (f s) = w} ↦
    (⟨f s.1, s.2⟩ : {h // G.vertex h = w})) ⟨?_, ?_⟩)).symm
  · intro a b h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨h, hh⟩
    obtain ⟨s, rfl⟩ := hcov h hh
    exact ⟨⟨s, hh⟩, rfl⟩

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E]
  [DecidableEq C]

variable (K : LoopMultigraph V E) (port : C × Fin 4 → V) (κ : C → Cfg)

/-- The local half-edges of the crossing `c`. -/
def localDart (c : C) : Fin 4 ⊕ Fin 2 → HalfEdge (E ⊕ ((C × Fin 4) ⊕ C))
  | Sum.inl k => (pe E c k, 1)
  | Sum.inr i => (ec E c, i)

theorem degree_cfg_inr (c : C) (j : Fin 3) :
    (cfg K port κ).degree (Sum.inr (c, j)) = (κ c).localDeg j := by
  rw [degree_eq_card_of_cover _ _ (localDart c)]
  · unfold Cfg.localDeg
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
    rcases s with k | i <;> simp [localDart, LoopMultigraph.vertex, Cfg.localV]
  · rintro (k | i) (k' | i') h <;> simp_all [localDart]
  · rintro ⟨e | ⟨c', k⟩ | c', i⟩ hv
    · simp [LoopMultigraph.vertex] at hv
    · fin_cases i
      · simp [LoopMultigraph.vertex] at hv
      · simp only [LoopMultigraph.vertex, Fin.mk_one, cfg_pe1, Sum.inr.injEq,
          Prod.mk.injEq] at hv
        obtain ⟨rfl, -⟩ := hv
        exact ⟨Sum.inl k, rfl⟩
    · simp only [LoopMultigraph.vertex, cfg_ec, Sum.inr.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      exact ⟨Sum.inr i, rfl⟩

/-- The half-edges at strand vertices. -/
def strandDart : HalfEdge E ⊕ (C × Fin 4) → HalfEdge (E ⊕ ((C × Fin 4) ⊕ C))
  | Sum.inl h => (Sum.inl h.1, h.2)
  | Sum.inr ck => (Sum.inr (Sum.inl ck), 0)

theorem degree_cfg_inl (v : V) :
    (cfg K port κ).degree (Sum.inl v) = K.degree v + Fintype.card {ck // port ck = v} := by
  rw [degree_eq_card_of_cover _ _ (strandDart (E := E) (C := C))]
  · rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
    congr 1
    · unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun h ↦ ?_)
      simp [strandDart, LoopMultigraph.vertex]
    · refine Fintype.card_congr (Equiv.subtypeEquivRight fun ck ↦ ?_)
      obtain ⟨c, k⟩ := ck
      simp [strandDart, LoopMultigraph.vertex]
  · rintro (⟨e, i⟩ | ck) (⟨e', i'⟩ | ck') h <;> simp_all [strandDart]
  · rintro ⟨e | ⟨c', k⟩ | c', i⟩ hv
    · exact ⟨Sum.inl (e, i), rfl⟩
    · fin_cases i
      · exact ⟨Sum.inr (c', k), rfl⟩
      · simp [LoopMultigraph.vertex] at hv
    · simp [LoopMultigraph.vertex] at hv

theorem localDeg_le_three (t : Cfg) (ht : t = .P ∨ t = .Q ∨ t = .I) (j : Fin 3) :
    t.localDeg j ≤ 3 := by
  rcases ht with rfl | rfl | rfl <;> fin_cases j <;> decide

/-- Planar configurations of a subcubic diagram are subcubic. -/
theorem degree_cfg_le_three (hK : ∀ v, K.degree v + Fintype.card {ck // port ck = v} ≤ 3)
    (hκ : Good κ) (w : V ⊕ (C × Fin 3)) : (cfg K port κ).degree w ≤ 3 := by
  rcases w with v | ⟨c, j⟩
  · rw [degree_cfg_inl]; exact hK v
  · rw [degree_cfg_inr]; exact localDeg_le_three _ (hκ c) j

/-- The configured graphs at `κ` and `update κ c t` have equal degrees away from the gadget of
`c`. -/
theorem degree_update_of_ne (c : C) (t : Cfg) (w : V ⊕ (C × Fin 3))
    (hw : w ∉ ({Sum.inr (c, 0), Sum.inr (c, 1), Sum.inr (c, 2)} : Finset (V ⊕ (C × Fin 3)))) :
    (cfg K port (update κ c t)).degree w = (cfg K port κ).degree w := by
  rcases w with v | ⟨c', j⟩
  · rw [degree_cfg_inl, degree_cfg_inl]
  · have hc : c' ≠ c := by
      rintro rfl
      apply hw
      fin_cases j <;> simp
    rw [degree_cfg_inr, degree_cfg_inr, update_of_ne hc]

theorem nTwo_update (c : C) (s t : Cfg) :
    GoldenIdentity.nTwo (cfg K port (update κ c t)) +
        ((({Sum.inr (c, 0), Sum.inr (c, 1), Sum.inr (c, 2)} : Finset (V ⊕ (C × Fin 3))).filter
          fun w ↦ (cfg K port (update κ c s)).degree w = 2).card) =
      GoldenIdentity.nTwo (cfg K port (update κ c s)) +
        ((({Sum.inr (c, 0), Sum.inr (c, 1), Sum.inr (c, 2)} : Finset (V ⊕ (C × Fin 3))).filter
          fun w ↦ (cfg K port (update κ c t)).degree w = 2).card) := by
  refine GoldenIdentity.nTwo_add_of_agree _ _ _ fun w hw ↦ ?_
  rw [degree_update_of_ne K port κ c t w hw, degree_update_of_ne K port κ c s w hw]

theorem card_gadget_filter (c : C) (t : Cfg) :
    ((({Sum.inr (c, 0), Sum.inr (c, 1), Sum.inr (c, 2)} : Finset (V ⊕ (C × Fin 3))).filter
      fun w ↦ (cfg K port (update κ c t)).degree w = 2).card) =
      (Finset.univ.filter fun j : Fin 3 ↦ t.localDeg j = 2).card := by
  have : (({Sum.inr (c, 0), Sum.inr (c, 1), Sum.inr (c, 2)} : Finset (V ⊕ (C × Fin 3))).filter
      fun w ↦ (cfg K port (update κ c t)).degree w = 2) =
      (Finset.univ.filter fun j : Fin 3 ↦ t.localDeg j = 2).map
        ⟨fun j ↦ Sum.inr (c, j), fun a b h ↦ by simpa using h⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h | h | h, hd⟩ <;> subst h <;> rw [degree_cfg_inr, update_self] at hd <;>
        exact ⟨_, hd, rfl⟩
    · rintro ⟨j, hj, hw⟩
      change Sum.inr (c, j) = w at hw
      subst w
      refine ⟨by fin_cases j <;> simp, ?_⟩
      rw [degree_cfg_inr, update_self]
      exact hj
  rw [this, Finset.card_map]

/-- `n₂(P) = n₂(I) + 3`. -/
theorem nTwo_P (c : C) :
    GoldenIdentity.nTwo (cfg K port (update κ c .P)) =
      GoldenIdentity.nTwo (cfg K port (update κ c .I)) + 3 := by
  have h := nTwo_update K port κ c .I .P
  rw [card_gadget_filter, card_gadget_filter] at h
  have h1 : (Finset.univ.filter fun j : Fin 3 ↦ Cfg.I.localDeg j = 2).card = 0 := by decide
  have h2 : (Finset.univ.filter fun j : Fin 3 ↦ Cfg.P.localDeg j = 2).card = 3 := by decide
  omega

/-- `n₂(Q) = n₂(P)`. -/
theorem nTwo_Q (c : C) :
    GoldenIdentity.nTwo (cfg K port (update κ c .Q)) =
      GoldenIdentity.nTwo (cfg K port (update κ c .P)) := by
  have h := nTwo_update K port κ c .P .Q
  rw [card_gadget_filter, card_gadget_filter] at h
  have h1 : (Finset.univ.filter fun j : Fin 3 ↦ Cfg.Q.localDeg j = 2).card = 3 := by decide
  have h2 : (Finset.univ.filter fun j : Fin 3 ↦ Cfg.P.localDeg j = 2).card = 3 := by decide
  omega

theorem nTwo_le_card {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V' E') : GoldenIdentity.nTwo G ≤ Fintype.card E' := by
  have hs := GoldenIdentity.sum_degree G
  have : 2 * GoldenIdentity.nTwo G ≤ ∑ v, G.degree v := by
    unfold GoldenIdentity.nTwo
    calc 2 * (Finset.univ.filter fun w ↦ G.degree w = 2).card
        = ∑ v ∈ Finset.univ.filter (fun w ↦ G.degree w = 2), G.degree v := by
          rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ v, G.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- The exponent `|E| - n₂` of the golden identity of a configured graph. -/
noncomputable def expo (κ : C → Cfg) : ℕ :=
  Fintype.card (E ⊕ ((C × Fin 4) ⊕ C)) - GoldenIdentity.nTwo (cfg K port κ)

theorem expo_I (c : C) : expo K port (update κ c .I) = expo K port (update κ c .P) + 3 := by
  unfold expo
  have h1 := nTwo_P K port κ c
  have h2 := nTwo_le_card (cfg K port (update κ c .P))
  omega

theorem expo_Q (c : C) : expo K port (update κ c .Q) = expo K port (update κ c .P) := by
  unfold expo
  rw [nTwo_Q]

end GraphPuzzles.AK18
