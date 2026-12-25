module

public import GraphPuzzles.FlowPolynomial.Removal
public import GraphPuzzles.FlowPolynomial.D3

@[expose] public section

/-!
# Proposition fragment-nonneg

Every connected cubic multipole `P` with at least one dangling edge satisfies `D(P) ≥ 0`
(`fragment_nonneg`).

The proof follows the paper: induction on the number of vertices; if `A(P)` has a bridge then
`D(P) = 0`; otherwise `P` has no loops and at least two dangling edges, a single vertex gives
the theta graph and `D(P) = 0`, and for two or more vertices one removes a vertex `v` carrying a
dangling edge such that `P - v` stays connected, and applies Lemma recurrence.

The vertex `v` is found as in the paper, with leaf blocks replaced by *minimal fragments*: a
fragment at `c` is a nonempty vertex set `U ∌ c` that no edge leaves except towards `c`.  For a
fragment `U` of minimum size, some `v ∈ U` carries a dangling edge (otherwise `c` would be a cut
vertex of degree `3` of the bridgeless multigraph `A(P)`, `no_cut_vertex`), and `P - v` is
connected (otherwise there is a fragment at `v` strictly inside `U`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false

/-! ### Counting half-edges -/

section Counting

variable {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']

theorem le_degree_of_injective (H : LoopMultigraph V' E') (z : V') {n : ℕ}
    (F : Fin n → E' × Fin 2) (hF : Function.Injective F) (hz : ∀ k, H.endAt (F k).1 (F k).2 = z) :
    n ≤ H.degree z := by
  have := Fintype.card_le_of_injective (fun k ↦ (⟨F k, hz k⟩ : H.halfEdgesAt z))
    (fun a b h ↦ hF (congrArg Subtype.val h))
  rw [Fintype.card_fin] at this
  exact this

theorem four_le_degree (H : LoopMultigraph V' E') (z : V') (a b c d : E' × Fin 2)
    (ha : H.endAt a.1 a.2 = z) (hb : H.endAt b.1 b.2 = z) (hc : H.endAt c.1 c.2 = z)
    (hd : H.endAt d.1 d.2 = z) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ H.degree z := by
  refine le_degree_of_injective H z ![a, b, c, d] ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro k; fin_cases k <;> assumption

/-- In a bridgeless connected multigraph a non-constant colouring differs on two edges. -/
theorem two_separated (H : LoopMultigraph V' E') (hb : H.IsBridgeless) (hc : H.IsConnected)
    (c : V' → Bool) (x y : V') (hxy : c x ≠ c y) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ c (H.endAt e₁ 0) ≠ c (H.endAt e₁ 1) ∧ c (H.endAt e₂ 0) ≠ c (H.endAt e₂ 1) := by
  by_contra hne
  push Not at hne
  by_cases h : ∃ e, c (H.endAt e 0) ≠ c (H.endAt e 1)
  · obtain ⟨e, he⟩ := h
    exact he (hb e c fun f hf ↦ hne e f (Ne.symm hf) he)
  · push Not at h
    exact hxy (hc c h x y)

/-- A colouring that is changed only at `z` differs only on edges with exactly one end at `z`. -/
theorem end_of_differ (H : LoopMultigraph V' E') (z : V') (c : V' → Bool)
    (hc : ∀ e, H.endAt e 0 ≠ z → H.endAt e 1 ≠ z → c (H.endAt e 0) = c (H.endAt e 1)) (b : Bool)
    (e : E') (he : (if H.endAt e 0 = z then b else c (H.endAt e 0)) ≠
      (if H.endAt e 1 = z then b else c (H.endAt e 1))) :
    ∃ i, H.endAt e i = z ∧ H.endAt e (Fin.rev i) ≠ z ∧ c (H.endAt e (Fin.rev i)) ≠ b := by
  by_cases h0 : H.endAt e 0 = z <;> by_cases h1 : H.endAt e 1 = z
  · simp [h0, h1] at he
  · refine ⟨0, h0, h1, ?_⟩
    simp only [h0, h1, ite_true, ite_false] at he
    exact fun h ↦ he h.symm
  · refine ⟨1, h1, h0, ?_⟩
    simp only [h0, h1, ite_true, ite_false] at he
    exact he
  · simp only [h0, h1, ite_false] at he
    exact absurd (hc e h0 h1) he

/-- A vertex of degree at most `3` is not a cut vertex of a connected bridgeless multigraph. -/
theorem no_cut_vertex (H : LoopMultigraph V' E') (hb : H.IsBridgeless) (hconn : H.IsConnected)
    (z : V') (hz : H.degree z ≤ 3) (c : V' → Bool)
    (hc : ∀ e, H.endAt e 0 ≠ z → H.endAt e 1 ≠ z → c (H.endAt e 0) = c (H.endAt e 1))
    (x y : V') (hx : x ≠ z) (hy : y ≠ z) (hxy : c x ≠ c y) : False := by
  obtain ⟨e1, e2, h12, he1, he2⟩ := two_separated H hb hconn
    (fun w ↦ if w = z then false else c w) x y (by simpa [hx, hy] using hxy)
  obtain ⟨e3, e4, h34, he3, he4⟩ := two_separated H hb hconn
    (fun w ↦ if w = z then true else c w) x y (by simpa [hx, hy] using hxy)
  obtain ⟨i1, z1, o1, c1⟩ := end_of_differ H z c hc false e1 he1
  obtain ⟨i2, z2, o2, c2⟩ := end_of_differ H z c hc false e2 he2
  obtain ⟨i3, z3, o3, c3⟩ := end_of_differ H z c hc true e3 he3
  obtain ⟨i4, z4, o4, c4⟩ := end_of_differ H z c hc true e4 he4
  have key : ∀ e i e' i', H.endAt e i = z → H.endAt e (Fin.rev i) ≠ z →
      c (H.endAt e (Fin.rev i)) ≠ false → H.endAt e' i' = z → H.endAt e' (Fin.rev i') ≠ z →
      c (H.endAt e' (Fin.rev i')) ≠ true → (e, i) ≠ (e', i') := by
    rintro e i e' i' hz ho hc' hz' ho' hc'' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases h : c (H.endAt e (Fin.rev i)) <;> simp_all
  have h4 := four_le_degree H z (e1, i1) (e2, i2) (e3, i3) (e4, i4) z1 z2 z3 z4
    (fun h ↦ h12 (congrArg Prod.fst h)) (key _ _ _ _ z1 o1 c1 z3 o3 c3)
    (key _ _ _ _ z1 o1 c1 z4 o4 c4) (key _ _ _ _ z2 o2 c2 z3 o3 c3)
    (key _ _ _ _ z2 o2 c2 z4 o4 c4) (fun h ↦ h34 (congrArg Prod.fst h))
  omega

theorem handshake (H : LoopMultigraph V' E') :
    ∑ v, H.degree v = 2 * Fintype.card E' := by
  simp only [degree_eq_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := V'), Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

end Counting

/-! ### Multipoles without bridges in `A(P)` -/

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

theorem connected_graphA (G : LoopMultigraph V E) (att : D → V) (hG : G.IsConnected) (d₀ : D) :
    (graphA G att).IsConnected := by
  intro c hc
  have h1 : ∀ u w, c (Sum.inl u) = c (Sum.inl w) :=
    hG (fun v ↦ c (Sum.inl v)) fun e ↦ by simpa using hc (Sum.inl e)
  have h2 : c (Sum.inl (att d₀)) = c (Sum.inr ()) := by simpa using hc (Sum.inr d₀)
  have key : ∀ x, c x = c (Sum.inr ()) := by
    rintro (u | _)
    · rw [← h2]; exact h1 u _
    · rfl
  intro x y; rw [key x, key y]

theorem mdeg_graphZ_inl (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (u : V) :
    mdeg (graphZ G att) (attZ att) (Sum.inl u) = mdeg G att u := by
  unfold mdeg
  rw [degree_glue_inl]
  simp only [Fin.sum_univ_two, rZ_zero, rZ_one, place_inl, Sum.inl.injEq, Fintype.sum_sum_type,
    attZ_apply, Finset.univ_unique, Finset.sum_singleton]
  ring

section Bridgeless

variable (G : LoopMultigraph V E) (att : D → V) (hcub : IsCubicMP G att) (hconn : G.IsConnected)
  (d₀ : D) (hb : (graphA G att).IsBridgeless)
include hcub hconn d₀ hb

/-- A cubic multipole `P` with `A(P)` bridgeless has no loops. -/
theorem no_loop (e : E) : G.endAt e 0 ≠ G.endAt e 1 := by
  intro he
  set x := G.endAt e 0
  obtain ⟨e1, e2, h12, he1, he2⟩ := two_separated _ hb (connected_graphA G att hconn d₀)
    (fun w ↦ decide (w = Sum.inl x)) (Sum.inl x) (Sum.inr ()) (by simp)
  have hat : ∀ f : E ⊕ D, decide ((graphA G att).endAt f 0 = Sum.inl x) ≠
      decide ((graphA G att).endAt f 1 = Sum.inl x) →
      ∃ i, (graphA G att).endAt f i = Sum.inl x ∧ f ≠ Sum.inl e := by
    intro f hf
    by_cases h0 : (graphA G att).endAt f 0 = Sum.inl x
    · refine ⟨0, h0, ?_⟩
      rintro rfl
      simp [x, ← he] at hf
    · have h1 : (graphA G att).endAt f 1 = Sum.inl x := by
        by_contra h1; simp [h0, h1] at hf
      refine ⟨1, h1, ?_⟩
      rintro rfl
      simp [x, ← he] at hf
  obtain ⟨i1, hi1, hn1⟩ := hat e1 he1
  obtain ⟨i2, hi2, hn2⟩ := hat e2 he2
  have h4 := four_le_degree (graphA G att) (Sum.inl x) (Sum.inl e, 0) (Sum.inl e, 1) (e1, i1)
    (e2, i2) rfl (by simp [x, he]) hi1 hi2 (by simp) (fun h ↦ hn1 (congrArg Prod.fst h).symm)
    (fun h ↦ hn2 (congrArg Prod.fst h).symm) (fun h ↦ hn1 (congrArg Prod.fst h).symm)
    (fun h ↦ hn2 (congrArg Prod.fst h).symm) (fun h ↦ h12 (congrArg Prod.fst h))
  rw [degree_graphA_inl, hcub] at h4
  omega

/-- A multipole `P` with `A(P)` bridgeless has at least two dangling edges. -/
theorem two_le_card_dangling : 2 ≤ Fintype.card D := by
  obtain ⟨e1, e2, h12, he1, he2⟩ := two_separated _ hb (connected_graphA G att hconn d₀)
    (fun w ↦ decide (w = Sum.inr ())) (Sum.inr ()) (Sum.inl (att d₀)) (by simp)
  have hd : ∀ f : E ⊕ D, decide ((graphA G att).endAt f 0 = Sum.inr ()) ≠
      decide ((graphA G att).endAt f 1 = Sum.inr ()) → ∃ d, f = Sum.inr d := by
    rintro (e | d) hf
    · simp at hf
    · exact ⟨d, rfl⟩
  obtain ⟨d1, rfl⟩ := hd e1 he1
  obtain ⟨d2, rfl⟩ := hd e2 he2
  have : d1 ≠ d2 := fun h ↦ h12 (by rw [h])
  exact Fintype.one_lt_card_iff.mpr ⟨d1, d2, this⟩

end Bridgeless

/-! ### Fragments and the choice of the vertex -/

/-- A fragment at `c`. -/
def IsFrag (G : LoopMultigraph V E) (c : V) (U : Finset V) : Prop :=
  U.Nonempty ∧ c ∉ U ∧ ∀ e i j, G.endAt e i ∈ U → G.endAt e j ∉ U → G.endAt e j = c

theorem exists_frag_of_not_connOff (G : LoopMultigraph V E) (v : V) (hv : ¬ ConnOff G v) (c : V) :
    ∃ U, IsFrag G v U ∧ c ∉ U := by
  unfold ConnOff at hv
  push Not at hv
  obtain ⟨col, hcol, x, y, hx, hy, hxy⟩ := hv
  have hcol' : ∀ e i j, G.endAt e i ≠ v → G.endAt e j ≠ v →
      col (G.endAt e i) = col (G.endAt e j) := by
    intro e i j hi hj
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rfl
    · exact hcol e hi hj
    · exact (hcol e hj hi).symm
    · rfl
  refine ⟨Finset.univ.filter (fun u ↦ u ≠ v ∧ col u ≠ col c), ⟨?_, ?_, ?_⟩, ?_⟩
  · by_cases h : col x = col c
    · exact ⟨y, by simp [hy, ← h, Ne.symm hxy]⟩
    · exact ⟨x, by simp [hx, h]⟩
  · simp
  · intro e i j hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    exact hj ⟨hne, by rw [← hcol' e i j hi.1 hne]; exact hi.2⟩
  · simp

theorem frag_subset (G : LoopMultigraph V E) (hconn : G.IsConnected) (c v : V) (U U' : Finset V)
    (hU : IsFrag G c U) (hv : v ∈ U) (hU' : IsFrag G v U') (hc : c ∉ U') : U' ⊆ U := by
  have step : ∀ e i j, G.endAt e i ∈ U' → G.endAt e i ∉ U →
      G.endAt e j ∈ U' ∧ G.endAt e j ∉ U := by
    intro e i j hi hi'
    have hj : G.endAt e j ∉ U := by
      intro hj
      have := hU.2.2 e j i hj hi'
      rw [this] at hi; exact hc hi
    refine ⟨?_, hj⟩
    by_contra hj'
    have := hU'.2.2 e i j hi hj'
    rw [this] at hj; exact hj hv
  let s : V → Bool := fun u ↦ decide (u ∈ U' ∧ u ∉ U)
  have hs : ∀ e, s (G.endAt e 0) = s (G.endAt e 1) := by
    intro e
    by_cases h0 : G.endAt e 0 ∈ U' ∧ G.endAt e 0 ∉ U
    · have := step e 0 1 h0.1 h0.2
      simp [s, h0, this]
    · by_cases h1 : G.endAt e 1 ∈ U' ∧ G.endAt e 1 ∉ U
      · exact absurd (step e 1 0 h1.1 h1.2) h0
      · simp only [s]; rw [decide_eq_false h0, decide_eq_false h1]
  intro u hu
  have := hconn s hs u c
  by_contra hu'
  simp [s, hu, hu', hc] at this

/-- The choice of the vertex in the proof of Prop fragment-nonneg. -/
theorem exists_good_vertex (G : LoopMultigraph V E) (att : D → V) (hcub : IsCubicMP G att)
    (hconn : G.IsConnected) (d₀ : D) (hb : (graphA G att).IsBridgeless)
    (hV : 2 ≤ Fintype.card V) : ∃ v, (∃ d, att d = v) ∧ ConnOff G v := by
  obtain ⟨c0, c1, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hex : ∃ m, ∃ c U, IsFrag G c U ∧ U.card = m :=
    ⟨_, c0, Finset.univ.erase c0,
      ⟨⟨c1, by simp [Ne.symm h01]⟩, by simp, fun e i j _ hj ↦ by simpa using hj⟩, rfl⟩
  classical
  obtain ⟨c, U, hU, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ c' U', IsFrag G c' U' → Nat.find hex ≤ U'.card :=
    fun c' U' h ↦ Nat.find_min' hex ⟨c', U', h, rfl⟩
  have ha : ∃ v ∈ U, ∃ d, att d = v := by
    by_contra hn
    push Not at hn
    obtain ⟨u0, hu0⟩ := hU.1
    refine no_cut_vertex (graphA G att) hb (connected_graphA G att hconn d₀) (Sum.inl c)
      (by rw [degree_graphA_inl, hcub]) (Sum.elim (fun u ↦ decide (u ∈ U)) (fun _ ↦ false))
      ?_ (Sum.inl u0) (Sum.inr ()) (fun h ↦ hU.2.1 (by simpa [← Sum.inl.inj h] using hu0))
      (by simp) (by simp [hu0])
    rintro (e | d) h0 h1
    · simp only [glue_inl, ne_eq, Sum.inl.injEq] at h0 h1
      simp only [glue_inl, Sum.elim_inl]
      by_cases hu0 : G.endAt e 0 ∈ U <;> by_cases hu1 : G.endAt e 1 ∈ U
      · simp [hu0, hu1]
      · exact absurd (hU.2.2 e 0 1 hu0 hu1) h1
      · exact absurd (hU.2.2 e 1 0 hu1 hu0) h0
      · simp [hu0, hu1]
    · simp only [graphA_inr_zero, graphA_inr_one, Sum.elim_inl, Sum.elim_inr,
        decide_eq_false_iff_not]
      exact fun h ↦ hn _ h d rfl
  obtain ⟨v, hvU, hvd⟩ := ha
  refine ⟨v, hvd, ?_⟩
  by_contra hn
  obtain ⟨U', hU', hcU'⟩ := exists_frag_of_not_connOff G v hn c
  have hsub := frag_subset G hconn c v U U' hU hvU hU' hcU'
  have hlt : U'.card < U.card :=
    Finset.card_lt_card ⟨hsub, fun h ↦ hU'.2.1 (h hvU)⟩
  have := hmin v U' hU'
  omega

/-! ### The local data at the chosen vertex -/

theorem endAt_rev_ne (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (e : E)
    (i : Fin 2) : G.endAt e (Fin.rev i) ≠ G.endAt e i := by
  rcases fin2_cases i with rfl | rfl
  · exact (hl e).symm
  · exact hl e

theorem halfEdges_card (G : LoopMultigraph V E) (v : V) :
    (Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v)).card = G.degree v := by
  unfold degree halfEdgesAt; rw [Fintype.card_subtype]; rfl

theorem dangling_card (att : D → V) (v : V) :
    (Finset.univ.filter (fun d ↦ att d = v)).card = ∑ d, if att d = v then 1 else 0 := by
  rw [Finset.card_filter]

/-- One dangling edge at `v`. -/
theorem vdata_one (G : LoopMultigraph V E) (att : D → V) (v : V)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h1 h2 : E × Fin 2) (h12 : h1 ≠ h2)
    (hH : Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v) = {h1, h2}) (g : D)
    (hD : Finset.univ.filter (fun d ↦ att d = v) = {g}) :
    VData G att v ![h1.1, h2.1] ![h1.2, h2.2] (fun _ : Unit ↦ g) := by
  have hmem : ∀ e i, G.endAt e i = v ↔ (e, i) = h1 ∨ (e, i) = h2 := fun e i ↦ by
    have := congrArg (fun s ↦ (e, i) ∈ s) hH
    simpa using this
  have hv1 : G.endAt h1.1 h1.2 = v := ((hmem h1.1 h1.2).mpr (Or.inl rfl))
  have hv2 : G.endAt h2.1 h2.2 = v := ((hmem h2.1 h2.2).mpr (Or.inr rfl))
  have hne : h1.1 ≠ h2.1 := by
    intro he
    have hi : h1.2 ≠ h2.2 := fun hi ↦ h12 (Prod.ext he hi)
    have : G.endAt h1.1 (Fin.rev h1.2) = v := by
      have : Fin.rev h1.2 = h2.2 := by
        rcases fin2_cases h1.2 with h | h <;> rcases fin2_cases h2.2 with h' | h' <;>
          simp_all
      rw [this, he]; exact hv2
    exact endAt_rev_ne G hl _ _ (this.trans hv1.symm)
  refine ⟨?_, fun _ _ _ ↦ rfl, ?_, ?_, ?_, fun _ ↦ ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro k; fin_cases k
    · exact hv1
    · exact hv2
  · intro k; fin_cases k
    · exact fun h ↦ endAt_rev_ne G hl _ _ (h.trans hv1.symm)
    · exact fun h ↦ endAt_rev_ne G hl _ _ (h.trans hv2.symm)
  · intro e i h
    rcases (hmem e i).mp h with h | h
    · exact ⟨0, by simp [← h]⟩
    · exact ⟨1, by simp [← h]⟩
  · have := congrArg (fun s ↦ g ∈ s) hD
    simpa using this
  · intro d hd
    have := congrArg (fun s ↦ d ∈ s) hD
    exact ⟨(), by simpa [hd] using this⟩

/-- Two dangling edges at `v`. -/
theorem vdata_two (G : LoopMultigraph V E) (att : D → V) (v : V)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h : E × Fin 2)
    (hH : Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v) = {h}) (g1 g2 : D)
    (hg : g1 ≠ g2) (hD : Finset.univ.filter (fun d ↦ att d = v) = {g1, g2}) :
    VData G att v (fun _ : Unit ↦ h.1) (fun _ ↦ h.2) ![g1, g2] := by
  have hmem : ∀ e i, G.endAt e i = v ↔ (e, i) = h := fun e i ↦ by
    have := congrArg (fun s ↦ (e, i) ∈ s) hH
    simpa using this
  have hdm : ∀ d, att d = v ↔ d = g1 ∨ d = g2 := fun d ↦ by
    have := congrArg (fun s ↦ d ∈ s) hD
    simpa using this
  have hv : G.endAt h.1 h.2 = v := (hmem h.1 h.2).mpr rfl
  refine ⟨fun _ _ _ ↦ rfl, ?_, fun _ ↦ hv, fun _ hh ↦ endAt_rev_ne G hl _ _ (hh.trans hv.symm),
    ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro e i he
    exact ⟨(), by rw [← (hmem e i).mp he]⟩
  · intro j; fin_cases j
    · exact (hdm g1).mpr (Or.inl rfl)
    · exact (hdm g2).mpr (Or.inr rfl)
  · intro d hd
    rcases (hdm d).mp hd with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-! ### The reattached multipoles are `Y(P₀)` and `P₀'` -/

/-- `Option α ≃ α ⊕ Unit`. -/
def optionEquivSumUnit (α : Type*) : Option α ≃ α ⊕ Unit where
  toFun o := match o with
    | some a => Sum.inl a
    | none => Sum.inr ()
  invFun s := match s with
    | Sum.inl a => some a
    | Sum.inr _ => none
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with a | _ <;> rfl

section Reattach

variable {G : LoopMultigraph V E} {att : D → V} {v : V}

/-- With one dangling edge at `v`, the reattached multipole is `Y(P - v)`. -/
def misoY {f : Fin 2 → E} {ι : Fin 2 → Fin 2} {g : Unit → D} (H : VData G att v f ι g) :
    MIso (graphY H.G0 H.att0) (attY H.att0) H.GR H.attR where
  σ := Equiv.refl _
  τ := Equiv.refl _
  δ := optionEquivSumUnit _
  fl := fun _ ↦ false
  hend _ _ := rfl
  hatt o := by cases o <;> rfl

end Reattach

/-! ### The proposition -/

/-- **Proposition fragment-nonneg**: every connected cubic multipole with at least one dangling
edge satisfies `D(P) ≥ 0`. -/
theorem fragment_nonneg : ∀ (n : ℕ) {V : Type uV} {E : Type uE} {D : Type uD} [Fintype V]
    [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]
    (G : LoopMultigraph V E) (att : D → V), Fintype.card V = n → IsCubicMP G att →
    G.IsConnected → Nonempty D → 0 ≤ Dval G att := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E D _ _ _ _ _ _ G att hn hcub hconn hD
  obtain ⟨d₀⟩ := hD
  by_cases hb : (graphA G att).IsBridgeless
  swap
  · rw [Dval_eq_zero_of_not_bridgeless G att hb]
  have hl := no_loop G att hcub hconn d₀ hb
  have hD2 := two_le_card_dangling G att hcub hconn d₀ hb
  have hn1 : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr ⟨att d₀⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
  · -- a single vertex: the theta graph
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp (hn.trans h1)
    have : IsEmpty E := ⟨fun e ↦ hl e (by rw [hx (G.endAt e 0), hx (G.endAt e 1)])⟩
    have hdeg : G.degree x = 0 := by rw [degree_eq_sum]; simp
    have hD3 : Fintype.card D = 3 := by
      have := hcub x
      simp only [mdeg, hdeg, zero_add] at this
      rw [← this]
      simp [hx (att _)]
    have hA := flowPoly_graphA_theta G att x (fun d ↦ hx _) hD3
    have hB := evR_graphB_three G att hD3
    have hE0 : Fintype.card E = 0 := Fintype.card_eq_zero
    have hV1 : Fintype.card V = 1 := hn.trans h1
    unfold Dval Lval Wval
    rw [hB, hA]
    simp only [evR_mul, evR_X_sub_one, evR_X_sub_two, hE0, hD3, hV1]
    have h := phi_cube_bG
    have h' := aG_sub_one_mul
    apply le_of_eq
    linear_combination h + ((aG - 1) * (aG - 2) + 1) * h'
  · obtain ⟨v, ⟨g, hg⟩, hv⟩ := exists_good_vertex G att hcub hconn d₀ hb (hn ▸ h2)
    have hcv := hcub v
    unfold mdeg at hcv
    rw [← halfEdges_card, ← dangling_card] at hcv
    have hHpos : 0 < (Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v)).card := by
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card V by omega) v
      by_contra h0
      have hempty : ∀ e i, G.endAt e i ≠ v := fun e i he ↦ h0 (Finset.card_pos.mpr
        ⟨(e, i), by simpa using he⟩)
      have := hconn (fun u ↦ decide (u = v)) (fun e ↦ by simp [hempty]) w v
      simp [hw] at this
    have hDpos : 0 < (Finset.univ.filter (fun d ↦ att d = v)).card :=
      Finset.card_pos.mpr ⟨g, by simpa using hg⟩
    have hcardV0 : Fintype.card {u : V // u ≠ v} < n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    rcases (show (Finset.univ.filter (fun d ↦ att d = v)).card = 1 ∨
        (Finset.univ.filter (fun d ↦ att d = v)).card = 2 by omega) with hk | hk
    · -- one dangling edge at `v`: Lemma recurrence (ii)
      obtain ⟨g', hg'⟩ := Finset.card_eq_one.mp hk
      obtain ⟨h1, h2, h12, hH⟩ := Finset.card_eq_two.mp (show
        (Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v)).card = 2 by omega)
      have H := vdata_one G att v hl h1 h2 h12 hH g' hg'
      have hcub0 := H.isCubic_G0 hcub
      have hconn0 := H.connected_G0 hv
      rw [H.miso.Dval_eq.symm, (misoY H).Dval_eq.symm, Dval_graphY]
      have hP0 := ih _ hcardV0 H.G0 H.att0 rfl hcub0 hconn0 ⟨Sum.inr 0⟩
      have hZ : 0 ≤ Dval (graphZ H.G0 H.att0) (attZ H.att0) := by
        obtain ⟨d1, hd1⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card D by omega) g'
        refine ih _ hcardV0 _ _ (by simp) ?_ (connected_graphZ _ _ hconn0) ⟨⟨d1, by simp [hd1]⟩⟩
        rintro (u | u)
        · rw [mdeg_graphZ_inl]; exact hcub0 u
        · exact u.elim
      have hT := Tval_nonneg H.G0 H.att0 hconn0
      have := phi_pos
      positivity
    · -- two dangling edges at `v`: Lemma recurrence (i)
      obtain ⟨g1, g2, hg12, hD'⟩ := Finset.card_eq_two.mp hk
      obtain ⟨h, hH⟩ := Finset.card_eq_one.mp (show
        (Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = v)).card = 1 by omega)
      have H := vdata_two G att v hl h hH g1 g2 hg12 hD'
      have hcub0 := H.isCubic_G0 hcub
      have hconn0 := H.connected_G0 hv
      rw [H.miso.Dval_eq.symm]
      change 0 ≤ Dval (graphPp H.G0 H.att0) (attPp H.att0)
      rw [Dval_graphPp]
      have hP0 := ih _ hcardV0 H.G0 H.att0 rfl hcub0 hconn0 ⟨Sum.inr ()⟩
      have := phi_pos
      positivity

end GraphPuzzles.FlowPolynomial
