module

public import GraphPuzzles.FlowPolynomial.RecurrenceA
public import GraphPuzzles.Planarity.Suppress
public import GraphPuzzles.Planarity.Minor
public import GraphPuzzles.Planarity.Faces

@[expose] public section

/-!
# Claims made in the prose of the paper

* **Suppression** (Section 6): suppressing a vertex `w` of degree `2` does not change the flow
  polynomial.  In the project's model the suppression of `w = endAt e (rev i)` is the contraction
  `Planarity.contract G e i he` of one of its edges `e`: `w` is deleted and the other edge `f` at
  `w` now joins the two other ends (a loop if `e, f` were parallel).  `flowPoly_suppress_two`.
* **(eq:digon)**: if a vertex `w` of degree `3` is joined to another vertex `z` by two parallel
  edges `e₁, e₂`, and `G'` is `G` with `w` deleted and `z` joined to the other end of the third
  edge at `w` (here `G' = Planarity.contract (G - e₂) e₁ i _`), then `F_G = (q - 2) F_{G'}`.
  `flowPoly_digon_rule`.
* **The sign lemma for connected `H₁`** (eq:ak), with the sign `(-1)^{|V(H₁)| - |E(H₁)|}`
  (`ak_sign_connected`), and the remark that connectedness is needed: for `K` edgeless on three
  vertices with terminals `0, 1, 1, 0` the graph `H₁` has an isolated vertex, `|V(H₁)| = |E(H₁)|`,
  and the combination is `-φ < 0` (`ak_connectedness_needed`).
* **The remark on bridges in the upper golden inequality**: a multigraph with a bridge satisfies
  `F_G(φ + 2) = φ^m F_G(φ + 1)²` (both sides vanish), and there are non-planar cubic graphs with a
  bridge: two copies of `K₃,₃` with one edge subdivided, the subdivision vertices joined by an edge
  (`bridgedK33`, `upper_conjecture_bridge_remark`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE uF

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Contraction in the planarity model -/

theorem merge_contractVertex (G : LoopMultigraph V E) (e : E) {u v : V} (huv : u ≠ v)
    (hab : G.endAt e 0 = u ∧ G.endAt e 1 = v ∨ G.endAt e 0 = v ∧ G.endAt e 1 = u) (y : V) :
    Planarity.mergeVertex huv (contractVertex G e y) = Planarity.mergeVertex huv y ∧
      contractVertex G e (Planarity.mergeVertex huv (contractVertex G e y)).1 =
        contractVertex G e y := by
  unfold contractVertex Planarity.mergeVertex
  rcases hab with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;>
    by_cases hyu : y = u <;> by_cases hyv : y = v <;> simp_all [Ne.symm huv]

/-- A graph whose ends are images under `contractVertex G e` relabels to a graph on
`{x // x ≠ v}` whose ends are their images under `mergeVertex`, if `e` joins `u` and `v`. -/
def relabelMerge (G : LoopMultigraph V E) (e : E) {u v : V} (huv : u ≠ v)
    (hab : G.endAt e 0 = u ∧ G.endAt e 1 = v ∨ G.endAt e 0 = v ∧ G.endAt e 1 = u)
    {F F' : Type uF} [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F']
    (K : LoopMultigraph V F) (hK : ∀ f j, ∃ y, K.endAt f j = contractVertex G e y)
    (L : LoopMultigraph {x // x ≠ v} F') (τ : F ≃ F')
    (hL : ∀ f j, L.endAt (τ f) j = Planarity.mergeVertex huv (K.endAt f j)) : Relabel K L :=
  Relabel.ofLeftInverse τ (Planarity.mergeVertex huv) (fun x ↦ contractVertex G e x.1)
    (fun f j ↦ by
      obtain ⟨y, hy⟩ := hK f j
      rw [hy]
      exact (merge_contractVertex G e huv hab y).2)
    hL

theorem ends_of_ne (G : LoopMultigraph V E) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) :
    G.endAt e 0 = G.endAt e i ∧ G.endAt e 1 = G.endAt e (Fin.rev i) ∨
      G.endAt e 0 = G.endAt e (Fin.rev i) ∧ G.endAt e 1 = G.endAt e i := by
  rcases fin2_cases i with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The contraction of the planarity lane has the flow polynomial of `contractEdge`. -/
theorem flowPoly_planarity_contract (G : LoopMultigraph V E) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) :
    flowPoly (Planarity.contract G e i he) = flowPoly (contractEdge G e) :=
  (flowPoly_eq_of_relabel (relabelMerge G e he (ends_of_ne G e i he) (contractEdge G e)
    (fun f j ↦ ⟨G.endAt f.1 j, rfl⟩) (Planarity.contract G e i he) (Equiv.refl _)
    (fun _ _ ↦ (merge_contractVertex G e he (ends_of_ne G e i he) _).1.symm))).symm

/-! ### Suppression -/

/-- **Suppression** of a vertex `w = endAt e (rev i)` of degree `2` (no loop at `w`, since `e`
is not a loop) does not change the flow polynomial. -/
theorem flowPoly_suppress_two (G : LoopMultigraph V E) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) (h2 : G.degree (G.endAt e (Fin.rev i)) = 2) :
    flowPoly (Planarity.contract G e i he) = flowPoly G := by
  have he0 : G.endAt e 0 ≠ G.endAt e 1 := by
    rcases fin2_cases i with rfl | rfl
    · exact he
    · exact fun h ↦ he h.symm
  set w := G.endAt e (Fin.rev i) with hw
  obtain ⟨⟨f, j⟩, hfa, hfw⟩ :=
    Planarity.exists_other_dart (G := G) (v := w) (by rw [h2]) (e, Fin.rev i) rfl
  have hfw' : G.endAt f j = w := hfw
  have hfe : f ≠ e := by
    rintro rfl
    have hj : j = i := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rfl
      · exact absurd rfl hfa
      · exact absurd rfl hfa
      · rfl
    exact he (by rw [← hj]; exact hfw')
  have honly : ∀ g k, G.endAt g k = w → (g, k) = (e, Fin.rev i) ∨ (g, k) = (f, j) := by
    intro g k hgk
    by_cases h : (g, k) = (e, Fin.rev i)
    · exact Or.inl h
    · exact Or.inr (Planarity.eq_of_degree_two h2 rfl hfw hgk (Ne.symm hfa) h)
  have hother : G.endAt f (Fin.rev j) ≠ w := by
    intro h
    rcases honly f (Fin.rev j) h with h' | h'
    · exact hfe (congrArg Prod.fst h')
    · have := congrArg Prod.snd h'
      simp only at this
      rcases fin2_cases j with rfl | rfl <;> exact absurd this (by decide)
  have hbr : ¬ (deleteEdge G e).IsBridgeless := by
    intro hb
    have := hb ⟨f, hfe⟩ (fun y ↦ decide (y = w)) (fun g hg ↦ by
      have hno : ∀ k, G.endAt g.1 k ≠ w := fun k hk ↦ by
        rcases honly g.1 k hk with h' | h'
        · exact g.2 (congrArg Prod.fst h')
        · exact hg (Subtype.ext (congrArg Prod.fst h'))
      show decide (G.endAt g.1 0 = w) = decide (G.endAt g.1 1 = w)
      simp [hno 0, hno 1])
    change decide (G.endAt f 0 = w) = decide (G.endAt f 1 = w) at this
    rcases fin2_cases j with rfl | rfl
    · have h1 : G.endAt f 1 ≠ w := hother
      simp [hfw', h1] at this
    · have h0 : G.endAt f 0 ≠ w := hother
      simp [hfw', h0] at this
  rw [flowPoly_delete_contract G e he0, flowPoly_eq_zero_of_not_bridgeless hbr, sub_zero]
  exact flowPoly_planarity_contract G e i he

/-! ### (eq:digon) -/

theorem degree_eq_add_degree_deleteEdge (G : LoopMultigraph V E) (e : E) (w : V) :
    G.degree w = (∑ k : Fin 2, if G.endAt e k = w then 1 else 0) + (deleteEdge G e).degree w := by
  rw [degree_eq_sum, degree_eq_sum, sum_split_ne _ e]
  rfl

/-- **(eq:digon)**.  Let `e₁ ≠ e₂` be parallel edges between `z = endAt e₁ i` and
`w = endAt e₁ (rev i) ≠ z`, where `w` has degree `3`.  Let `G'` be `G` with `w` deleted and `z`
joined to the other end of the third edge at `w` (in the model: contract `e₁` in `G - e₂`,
merging `w` into `z`).  Then `F_G = (q - 2) F_{G'}`. -/
theorem flowPoly_digon_rule (G : LoopMultigraph V E) {e₁ e₂ : E} (h12 : e₁ ≠ e₂) (i : Fin 2)
    (he : G.endAt e₁ i ≠ G.endAt e₁ (Fin.rev i))
    (h2 : G.endAt e₂ 0 = G.endAt e₁ i ∧ G.endAt e₂ 1 = G.endAt e₁ (Fin.rev i) ∨
      G.endAt e₂ 0 = G.endAt e₁ (Fin.rev i) ∧ G.endAt e₂ 1 = G.endAt e₁ i)
    (h3 : G.degree (G.endAt e₁ (Fin.rev i)) = 3) :
    flowPoly G = (X - 2) * flowPoly (Planarity.contract (deleteEdge G e₂) ⟨e₁, h12⟩ i he) := by
  have he20 : G.endAt e₂ 0 ≠ G.endAt e₂ 1 := by
    rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact he
    · rw [h0, h1]; exact Ne.symm he
  -- `w` has degree `2` in `G - e₂`
  have hdeg : (deleteEdge G e₂).degree ((deleteEdge G e₂).endAt ⟨e₁, h12⟩ (Fin.rev i)) = 2 := by
    have := degree_eq_add_degree_deleteEdge G e₂ (G.endAt e₁ (Fin.rev i))
    rw [h3, Fin.sum_univ_two] at this
    change 3 = _ + (deleteEdge G e₂).degree (G.endAt e₁ (Fin.rev i)) at this
    rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, ite_eq_right he, ite_eq_left rfl] at this
      change (deleteEdge G e₂).degree (G.endAt e₁ (Fin.rev i)) = 2
      omega
    · rw [h0, h1, ite_eq_left rfl, ite_eq_right he] at this
      change (deleteEdge G e₂).degree (G.endAt e₁ (Fin.rev i)) = 2
      omega
  have hsupp := flowPoly_suppress_two (deleteEdge G e₂) ⟨e₁, h12⟩ i he hdeg
  -- `e₁` is a loop of `G / e₂`
  have hab : G.endAt e₂ 0 = G.endAt e₁ i ∧ G.endAt e₂ 1 = G.endAt e₁ (Fin.rev i) ∨
      G.endAt e₂ 0 = G.endAt e₁ (Fin.rev i) ∧ G.endAt e₂ 1 = G.endAt e₁ i := h2
  have hloop : (contractEdge G e₂).endAt ⟨e₁, h12⟩ 0 = (contractEdge G e₂).endAt ⟨e₁, h12⟩ 1 := by
    change contractVertex G e₂ (G.endAt e₁ 0) = contractVertex G e₂ (G.endAt e₁ 1)
    unfold contractVertex
    rcases ends_of_ne G e₁ i he with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;>
      rcases h2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [k0, k1] <;> simp [h0, h1, he, Ne.symm he]
  have hrel : flowPoly (deleteEdge (contractEdge G e₂) ⟨e₁, h12⟩) =
      flowPoly (Planarity.contract (deleteEdge G e₂) ⟨e₁, h12⟩ i he) :=
    flowPoly_eq_of_relabel (relabelMerge G e₂ he hab _
      (fun f j ↦ ⟨G.endAt f.1.1 j, rfl⟩) _ (Equiv.refl _)
      (fun _ _ ↦ (merge_contractVertex G e₂ he hab _).1.symm))
  rw [flowPoly_delete_contract G e₂ he20, flowPoly_loop _ _ hloop, hrel, hsupp]
  ring

/-! ### The sign lemma for connected `H₁` -/

theorem neg_one_zpow_congr {m n : ℤ} (h : Even (m - n)) : (-1 : ℝ) ^ m = (-1) ^ n := by
  have : m = n + (m - n) := by ring
  rw [this, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h.neg_one_zpow, mul_one]

/-- **(eq:ak)**, the paper's form (AK16, Lemma 3.3(1)): for connected `H₁`,
`(-1)^{|V(H₁)| - |E(H₁)|} (F_{H₁}(a) + φ F_{H₂}(a) + φ² F_{H₃}(a)) ≥ 0`. -/
theorem ak_sign_connected (K : LoopMultigraph V E) (p : Fin 4 → V)
    (hconn : (akH1 K p).IsConnected) :
    0 ≤ (-1 : ℝ) ^ ((Fintype.card (V ⊕ Fin 2) : ℤ) - Fintype.card (E ⊕ Fin 5)) * akSum K p := by
  have h := b1_add_card_of_connected (akH1 K p) hconn
  have hs := ak_sign_lemma _ K p rfl
  rwa [neg_one_zpow_congr (n := ((b1 (akH1 K p) + 1 : ℕ) : ℤ)) ⟨-(b1 (akH1 K p) : ℤ), by
    push_cast; omega⟩, zpow_natCast]

/-- The edgeless graph on three vertices. -/
def akEx : LoopMultigraph (Fin 3) (Fin 0) := ⟨fun e ↦ e.elim0⟩

/-- **Connectedness is needed in (eq:ak).**  For `K` edgeless on three vertices and terminals
`x₁ = y₂ = 0`, `x₂ = y₁ = 1`, the graph `H₁` is disconnected (vertex `2` is isolated),
`|V(H₁)| = |E(H₁)| = 5`, and `(-1)^{|V(H₁)| - |E(H₁)|} (F_{H₁}(a) + φ F_{H₂}(a) + φ² F_{H₃}(a))`
is `-φ < 0`. -/
theorem ak_connectedness_needed :
    ¬ (akH1 akEx ![0, 1, 1, 0]).IsConnected ∧
      (-1 : ℝ) ^ ((Fintype.card (Fin 3 ⊕ Fin 2) : ℤ) - Fintype.card (Fin 0 ⊕ Fin 5)) *
        akSum akEx ![0, 1, 1, 0] < 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := h (fun v ↦ decide (v = Sum.inl 2)) (by
      rintro (e | e)
      · exact e.elim0
      · fin_cases e <;> decide) (Sum.inl 2) (Sum.inl 0)
    exact absurd this (by decide)
  · rw [(ak_cross akEx 0 1 (by decide)).1]
    simp only [Fintype.card_sum, Fintype.card_fin]
    norm_num
    exact phi_pos

/-! ### Bridges and the upper golden inequality -/

/-- A multigraph with a bridge satisfies `F_G(φ + 2) = φ^m F_G(φ + 1)²`: both sides vanish. -/
theorem conjugate_eq_of_not_bridgeless (G : LoopMultigraph V E) (hb : ¬ G.IsBridgeless) :
    evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 := by
  rw [flowPoly_eq_zero_of_not_bridgeless hb]
  simp [evR]

/-- Two copies of `K₃,₃` (vertices `0, 1, 2 | 3, 4, 5` and `7, 8, 9 | 10, 11, 12`), the edges
`0 3` and `7 10` subdivided by `6` and `13`, and the bridge `6 13`. -/
def bridgedK33 : LoopMultigraph (Fin 14) (Fin 21) :=
  ⟨![![0, 4], ![0, 5], ![1, 3], ![1, 4], ![1, 5], ![2, 3], ![2, 4], ![2, 5], ![0, 6], ![6, 3],
     ![7, 11], ![7, 12], ![8, 10], ![8, 11], ![8, 12], ![9, 10], ![9, 11], ![9, 12], ![7, 13],
     ![13, 10], ![6, 13]]⟩

theorem bridgedK33_simple : Planarity.IsSimple bridgedK33 := by
  refine ⟨by decide, ?_⟩
  unfold bridgedK33
  decide

theorem bridgedK33_cubic (v : Fin 14) : bridgedK33.degree v = 3 := by
  fin_cases v <;> decide

theorem bridgedK33_not_bridgeless : ¬ bridgedK33.IsBridgeless := by
  intro hb
  have := hb 20 (fun v ↦ decide (7 ≤ v.val)) (by decide)
  exact absurd this (by decide)

/-- The branch sets of a `K₃,₃` minor of `bridgedK33`: `{0, 6}`, `{1}`, `{2}`, `{3}`, `{4}`,
`{5}`. -/
def bridgedK33Branch (v : Fin 14) : Option (Bool × Fin 3) :=
  if v.val < 3 then some (false, ⟨v.val % 3, Nat.mod_lt _ (by norm_num)⟩)
  else if v.val < 6 then some (true, ⟨v.val % 3, Nat.mod_lt _ (by norm_num)⟩)
  else if v.val = 6 then some (false, 0) else none

theorem bridgedK33Branch_eq :
    ∀ a b : Fin 14, bridgedK33Branch a = bridgedK33Branch b → bridgedK33Branch a ≠ none →
      a = b ∨ (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0) := by
  decide

/-- A `K₃,₃` minor of `bridgedK33`. -/
def bridgedK33Minor : Planarity.MinorModel Planarity.K33 bridgedK33 where
  branch := bridgedK33Branch
  nonempty := by decide
  connected w a b ha hb := by
    rcases bridgedK33Branch_eq a b (ha.trans hb.symm) (by rw [ha]; simp) with rfl | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨ha, hb, 8, rfl, rfl⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hb, ha, 8, rfl, rfl⟩)
  edge p := ![![9, 0, 1], ![2, 3, 4], ![5, 6, 7]] p.1 p.2
  edge_injective := by decide
  endMap _ := Equiv.refl _
  edge_ends := by decide

theorem bridgedK33_not_planar : ¬ Planarity.IsPlanar bridgedK33 :=
  Planarity.not_isPlanar_of_minor_K33 bridgedK33Minor

/-- **The remark on bridges in the upper golden inequality**: every cubic multigraph with a bridge
satisfies `F_G(φ + 2) = φ^m F_G(φ + 1)²`, and some such graph is not planar (so the
characterisation of equality fails without bridgelessness). -/
theorem upper_conjecture_bridge_remark :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), ¬ G.IsBridgeless →
        evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2) ∧
      (∀ v, bridgedK33.degree v = 3) ∧ ¬ bridgedK33.IsBridgeless ∧
      ¬ Planarity.IsPlanar bridgedK33 :=
  ⟨fun G hb ↦ conjugate_eq_of_not_bridgeless G hb, bridgedK33_cubic,
    bridgedK33_not_bridgeless, bridgedK33_not_planar⟩

end GraphPuzzles.FlowPolynomial
