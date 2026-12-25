module

public import GraphPuzzles.FlowPolynomial.TwoCut
public import GraphPuzzles.FlowPolynomial.Recurrence

@[expose] public section

/-!
# The descent inequality (eq:descent)

Let `G` be a simple `3`-edge-connected cubic multigraph and `e₀ = uv` an edge, `u = endAt e₀ 0`,
`v = endAt e₀ 1`.  `EdgeNbhd` records the other two edges `a k` at `u` and `b k` at `v`, with
other ends `xo k` and `yo k`.  Following the paper:

* `P` is the `4`-pole obtained from `G` by removing `u` and `v` (`GP`, `attP`, dangling edges
  `inl k` from `u` and `inr k` from `v`); it is cubic (`cubic_GP`) and connected, because each
  component of `G - {u, v}` sends at least three edges to `{u, v}` (`connected_GP`);
* the `3`-pole `Y(P)` is `G` with `u` removed: `A(Y(P)) ≅ G` (`isoAY`), so `D(Y) = Δ(G)` by
  Lemma d3;
* the `2`-pole `Z(P)` closed by an edge is `H` (`descH`), the graph obtained from `G - uv` by
  suppressing `u` and `v`; `D(Z) = φ Δ(H)`;
* Lemma recurrence (ii), Proposition fragment-nonneg and `T ≥ 0` give
  `Δ(G) ≥ φ³ Δ(H)` (`gap_descent`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

set_option linter.unusedSectionVars false

universe u v uD

section Fin2

theorem eq_or_eq_rev (i j : Fin 2) : j = i ∨ j = Fin.rev i := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

/-- Matching the two ends of an edge, given where the ends `j` and `rev j` go. -/
theorem fin2_match {α : Type*} (f g : Fin 2 → α) (j : Fin 2) (h0 : f (Fin.rev j) = g 0)
    (h1 : f j = g 1) (i : Fin 2) : f i = g (if decide (j = 0) = true then Fin.rev i else i) := by
  rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
  · exact h1
  · exact h0
  · exact h0
  · exact h1

theorem fin2_symm {α : Type*} (f : Fin 2 → α) (j : Fin 2) (h : f j = f (Fin.rev j)) :
    f 0 = f 1 := by
  rcases fin2_cases j with rfl | rfl
  · exact h
  · exact h.symm

theorem fin4_pigeon : ∀ p : Fin 4 → Bool, ∃ β : Bool, ∃ i j : Fin 4,
    ∀ k, p k = β → k = i ∨ k = j := by decide

end Fin2

theorem mdeg_graphY_inl {V : Type u} {E : Type v} {D : Type uD} [Fintype V] [Fintype E]
    [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]
    (G : LoopMultigraph V E) (att : D ⊕ Fin 2 → V) (x : V) :
    mdeg (graphY G att) (attY att) (Sum.inl x) = mdeg G att x := by
  unfold mdeg
  rw [degree_glue_inl]
  simp only [Fin.sum_univ_two, rY_zero, rY_one, place_inl, place_inr, Sum.inl.injEq,
    reduceCtorEq, ite_false, add_zero, Fintype.sum_sum_type, Fintype.sum_option, attY_some,
    attY_none, zero_add]
  ring

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The local picture at an edge -/

/-- The two half-edges at `w` other than `(e₀, i₀)`, in a loopless multigraph. -/
theorem exists_two_others (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {w : V} (hw : G.degree w = 3) {e₀ : E} {i₀ : Fin 2} (h₀ : G.endAt e₀ i₀ = w) :
    ∃ (a : Fin 2 → E) (ia : Fin 2 → Fin 2), (∀ k, G.endAt (a k) (ia k) = w) ∧
      (∀ k, a k ≠ e₀) ∧ a 0 ≠ a 1 ∧
      ∀ e i, G.endAt e i = w → (e = e₀ ∧ i = i₀) ∨ ∃ k, e = a k ∧ i = ia k := by
  classical
  set S := Finset.univ.filter (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w) with hS
  have hcard : S.card = 3 := by rw [hS, halfEdges_card, hw]
  have hmem0 : (e₀, i₀) ∈ S := by simp [hS, h₀]
  have hcard' : (S.erase (e₀, i₀)).card = 2 := by rw [Finset.card_erase_of_mem hmem0, hcard]
  obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hcard'
  have hp : p ∈ S.erase (e₀, i₀) := by rw [hpq']; simp
  have hq : q ∈ S.erase (e₀, i₀) := by rw [hpq']; simp
  rw [Finset.mem_erase] at hp hq
  have hpS : G.endAt p.1 p.2 = w := by simpa [hS] using hp.2
  have hqS : G.endAt q.1 q.2 = w := by simpa [hS] using hq.2
  have hsame : ∀ h h' : E × Fin 2, G.endAt h.1 h.2 = w → G.endAt h'.1 h'.2 = w →
      h.1 = h'.1 → h = h' := by
    rintro ⟨e, i⟩ ⟨e', i'⟩ h1 h2 (rfl : e = e')
    rcases eq_or_eq_rev i i' with rfl | rfl
    · rfl
    · exact absurd (h2.trans h1.symm) (endAt_rev_ne G hl e i)
  refine ⟨![p.1, q.1], ![p.2, q.2], fun k ↦ ?_, fun k ↦ ?_, ?_, fun e i he ↦ ?_⟩
  · rcases fin2_cases k with rfl | rfl
    · exact hpS
    · exact hqS
  · rcases fin2_cases k with rfl | rfl
    · exact fun h ↦ hp.1 (hsame p (e₀, i₀) hpS h₀ h)
    · exact fun h ↦ hq.1 (hsame q (e₀, i₀) hqS h₀ h)
  · exact fun h ↦ hpq (hsame p q hpS hqS h)
  · by_cases h : (e, i) = (e₀, i₀)
    · exact Or.inl (Prod.ext_iff.mp h)
    · have : (e, i) ∈ S.erase (e₀, i₀) := Finset.mem_erase.mpr ⟨h, by simp [hS, he]⟩
      rw [hpq'] at this
      rcases Finset.mem_insert.mp this with h' | h'
      · exact Or.inr ⟨0, by subst h'; simp⟩
      · rw [Finset.mem_singleton] at h'
        exact Or.inr ⟨1, by subst h'; simp⟩

/-- The local picture at an edge `e₀ = uv`: the other edges `a k` at `u` and `b k` at `v`. -/
structure EdgeNbhd (G : LoopMultigraph V E) (e₀ : E) where
  a : Fin 2 → E
  ia : Fin 2 → Fin 2
  b : Fin 2 → E
  ib : Fin 2 → Fin 2
  a_end : ∀ k, G.endAt (a k) (ia k) = G.endAt e₀ 0
  b_end : ∀ k, G.endAt (b k) (ib k) = G.endAt e₀ 1
  a_ne : ∀ k, a k ≠ e₀
  b_ne : ∀ k, b k ≠ e₀
  a_inj : a 0 ≠ a 1
  b_inj : b 0 ≠ b 1
  at_u : ∀ e i, G.endAt e i = G.endAt e₀ 0 → (e = e₀ ∧ i = 0) ∨ ∃ k, e = a k ∧ i = ia k
  at_v : ∀ e i, G.endAt e i = G.endAt e₀ 1 → (e = e₀ ∧ i = 1) ∨ ∃ k, e = b k ∧ i = ib k

theorem nonempty_edgeNbhd (G : LoopMultigraph V E) (hcub : ∀ x, G.degree x = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (e₀ : E) : Nonempty (EdgeNbhd G e₀) := by
  obtain ⟨a, ia, h1, h2, h3, h4⟩ := exists_two_others G hl (hcub _) (rfl : G.endAt e₀ 0 = _)
  obtain ⟨b, ib, h1', h2', h3', h4'⟩ := exists_two_others G hl (hcub _) (rfl : G.endAt e₀ 1 = _)
  exact ⟨⟨a, ia, b, ib, h1, h1', h2, h2', h3, h3', h4, h4'⟩⟩

namespace EdgeNbhd

variable {G : LoopMultigraph V E} {e₀ : E} (N : EdgeNbhd G e₀)

/-- The other end of `a k`. -/
def xo (k : Fin 2) : V := G.endAt (N.a k) (Fin.rev (N.ia k))
/-- The other end of `b k`. -/
def yo (k : Fin 2) : V := G.endAt (N.b k) (Fin.rev (N.ib k))

theorem fin_inj {f : Fin 2 → E} (h : f 0 ≠ f 1) {k l : Fin 2} (hkl : f k = f l) : k = l := by
  rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases l with rfl | rfl
  · rfl
  · exact absurd hkl h
  · exact absurd hkl.symm h
  · rfl

/-! ### The `4`-pole `P = G - u - v` -/

/-- The vertices of `P`. -/
abbrev VP := {x : V // x ≠ G.endAt e₀ 0 ∧ x ≠ G.endAt e₀ 1}
/-- The edges of `P`: the edges with no end at `u` or `v`. -/
abbrev EP := {e : E // ∀ i, G.endAt e i ≠ G.endAt e₀ 0 ∧ G.endAt e i ≠ G.endAt e₀ 1}

/-- The internal graph of `P`. -/
def GP : LoopMultigraph (VP (G := G) (e₀ := e₀)) (EP (G := G) (e₀ := e₀)) :=
  ⟨fun e i ↦ ⟨G.endAt e.1 i, e.2 i⟩⟩

section Simple

variable (hs : Planarity.IsSimple G)
include N hs

theorem u_ne_v : G.endAt e₀ 0 ≠ G.endAt e₀ 1 := hs.1 e₀

theorem xo_ne_u (k : Fin 2) : N.xo k ≠ G.endAt e₀ 0 := by
  rw [← N.a_end k]; exact endAt_rev_ne G hs.1 _ _

theorem xo_ne_v (k : Fin 2) : N.xo k ≠ G.endAt e₀ 1 := fun h ↦
  N.a_ne k (hs.2 (N.a k) e₀ (N.ia k) 0 (N.a_end k) h)

theorem yo_ne_v (k : Fin 2) : N.yo k ≠ G.endAt e₀ 1 := by
  rw [← N.b_end k]; exact endAt_rev_ne G hs.1 _ _

theorem yo_ne_u (k : Fin 2) : N.yo k ≠ G.endAt e₀ 0 := fun h ↦
  N.b_ne k (hs.2 (N.b k) e₀ (N.ib k) 1 (N.b_end k) h)

theorem a_ne_b (k l : Fin 2) : N.a k ≠ N.b l := by
  intro h
  have hb := N.b_end l
  rw [← h] at hb
  rcases eq_or_eq_rev (N.ia k) (N.ib l) with h' | h'
  · rw [h', N.a_end k] at hb; exact N.u_ne_v hs hb
  · rw [h'] at hb; exact N.xo_ne_v hs k hb

/-- Every edge avoids `u` and `v`, or is `e₀`, an `a k` or a `b k`. -/
theorem classify (g : E) : (∀ i, G.endAt g i ≠ G.endAt e₀ 0 ∧ G.endAt g i ≠ G.endAt e₀ 1) ∨
    g = e₀ ∨ (∃ k, g = N.a k) ∨ ∃ k, g = N.b k := by
  by_cases h : ∀ i, G.endAt g i ≠ G.endAt e₀ 0 ∧ G.endAt g i ≠ G.endAt e₀ 1
  · exact Or.inl h
  push Not at h
  obtain ⟨i, hi⟩ := h
  by_cases hu : G.endAt g i = G.endAt e₀ 0
  · rcases N.at_u g i hu with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  · rcases N.at_v g i (hi hu) with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))

/-- The dangling edges of `P`: `inl k` is `a k`, `inr k` is `b k`. -/
def attP : Fin 2 ⊕ Fin 2 → VP (G := G) (e₀ := e₀) :=
  Sum.elim (fun k ↦ ⟨N.xo k, N.xo_ne_u hs k, N.xo_ne_v hs k⟩)
    (fun k ↦ ⟨N.yo k, N.yo_ne_u hs k, N.yo_ne_v hs k⟩)

theorem ep_ne_a (e : EP (G := G) (e₀ := e₀)) (k : Fin 2) : e.1 ≠ N.a k := fun h ↦
  (e.2 (N.ia k)).1 (by rw [h]; exact N.a_end k)

theorem ep_ne_b (e : EP (G := G) (e₀ := e₀)) (k : Fin 2) : e.1 ≠ N.b k := fun h ↦
  (e.2 (N.ib k)).2 (by rw [h]; exact N.b_end k)

theorem ep_ne_e₀ (e : EP (G := G) (e₀ := e₀)) : e.1 ≠ e₀ := fun h ↦
  (e.2 0).1 (by rw [h])

/-- `A(Y(P))`. -/
abbrev AY := graphA (graphY GP (N.attP hs)) (attY (N.attP hs))

/-- The vertices of `A(Y(P))` are those of `G`: the hub is `u`, the new vertex of `Y` is `v`. -/
def vertAY : ((VP (G := G) (e₀ := e₀)) ⊕ Unit) ⊕ Unit ≃ V where
  toFun := Sum.elim (Sum.elim Subtype.val fun _ ↦ G.endAt e₀ 1) fun _ ↦ G.endAt e₀ 0
  invFun x := if h : x ≠ G.endAt e₀ 0 ∧ x ≠ G.endAt e₀ 1 then Sum.inl (Sum.inl ⟨x, h⟩)
    else if x = G.endAt e₀ 0 then Sum.inr () else Sum.inl (Sum.inr ())
  left_inv := by
    rintro ((x | _) | _)
    · simp [x.2.1, x.2.2]
    · simp [(N.u_ne_v hs).symm]
    · simp
  right_inv x := by
    by_cases h : x ≠ G.endAt e₀ 0 ∧ x ≠ G.endAt e₀ 1
    · simp [h]
    · by_cases hu : x = G.endAt e₀ 0
      · simp [hu]
      · have hv : x = G.endAt e₀ 1 := by tauto
        simp [hv, (N.u_ne_v hs).symm]

/-- The edges of `A(Y(P))` are those of `G`. -/
def edgeAY : ((EP (G := G) (e₀ := e₀)) ⊕ Fin 2) ⊕ Option (Fin 2) ≃ E where
  toFun := Sum.elim (Sum.elim Subtype.val N.b) fun d ↦ Option.elim d e₀ N.a
  invFun g := if h : ∀ i, G.endAt g i ≠ G.endAt e₀ 0 ∧ G.endAt g i ≠ G.endAt e₀ 1 then
      Sum.inl (Sum.inl ⟨g, h⟩)
    else if g = e₀ then Sum.inr none
    else if g = N.a 0 then Sum.inr (some 0)
    else if g = N.a 1 then Sum.inr (some 1)
    else if g = N.b 0 then Sum.inl (Sum.inr 0)
    else Sum.inl (Sum.inr 1)
  left_inv := by
    have hb : ∀ k, ¬ ∀ i, G.endAt (N.b k) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.b k) i ≠ G.endAt e₀ 1 :=
      fun k h ↦ (h (N.ib k)).2 (N.b_end k)
    have ha : ∀ k, ¬ ∀ i, G.endAt (N.a k) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.a k) i ≠ G.endAt e₀ 1 :=
      fun k h ↦ (h (N.ia k)).1 (N.a_end k)
    have h0 : ¬ ∀ i, G.endAt e₀ i ≠ G.endAt e₀ 0 ∧ G.endAt e₀ i ≠ G.endAt e₀ 1 :=
      fun h ↦ (h 0).1 rfl
    rintro ((e | k) | (_ | k))
    · simp [e.2]
    · rcases fin2_cases k with rfl | rfl
      · simp [hb, N.b_ne, (N.a_ne_b hs _ _).symm]
      · simp [hb, N.b_ne, (N.a_ne_b hs _ _).symm, Ne.symm N.b_inj]
    · simp [h0]
    · rcases fin2_cases k with rfl | rfl
      · simp [ha, N.a_ne]
      · simp [ha, N.a_ne, Ne.symm N.a_inj]
  right_inv g := by
    rcases N.classify hs g with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · simp [h]
    · rw [h]
      simp [show ¬ ∀ i, G.endAt e₀ i ≠ G.endAt e₀ 0 ∧ G.endAt e₀ i ≠ G.endAt e₀ 1 from
        fun h ↦ (h 0).1 rfl]
    · rw [h]
      have ha : ¬ ∀ i, G.endAt (N.a k) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.a k) i ≠ G.endAt e₀ 1 :=
        fun h ↦ (h (N.ia k)).1 (N.a_end k)
      rcases fin2_cases k with rfl | rfl
      · simp [ha, N.a_ne]
      · simp [ha, N.a_ne, Ne.symm N.a_inj]
    · rw [h]
      have hb : ¬ ∀ i, G.endAt (N.b k) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.b k) i ≠ G.endAt e₀ 1 :=
        fun h ↦ (h (N.ib k)).2 (N.b_end k)
      rcases fin2_cases k with rfl | rfl
      · simp [hb, N.b_ne, (N.a_ne_b hs _ _).symm]
      · simp [hb, N.b_ne, (N.a_ne_b hs _ _).symm, Ne.symm N.b_inj]

/-- **`A(Y(P)) ≅ G`.** -/
def isoAY : EndpointIso (N.AY hs) G :=
  EndpointIso.ofEnds (N.vertAY hs) (N.edgeAY hs)
    (Sum.elim (Sum.elim (fun _ ↦ false) fun k ↦ decide (N.ib k = 0))
      fun d ↦ Option.elim d true fun k ↦ decide (N.ia k = 0)) fun x i ↦ by
    rcases x with (e | k) | (_ | k)
    · rfl
    · exact fin2_match (fun i ↦ G.endAt (N.b k) i)
        (fun i ↦ N.vertAY hs ((N.AY hs).endAt (Sum.inl (Sum.inr k)) i)) (N.ib k) rfl
        (N.b_end k) i
    · exact fin2_match (fun i ↦ G.endAt e₀ i)
        (fun i ↦ N.vertAY hs ((N.AY hs).endAt (Sum.inr none) i)) 0 rfl rfl i
    · exact fin2_match (fun i ↦ G.endAt (N.a k) i)
        (fun i ↦ N.vertAY hs ((N.AY hs).endAt (Sum.inr (some k)) i)) (N.ia k) rfl
        (N.a_end k) i

theorem card_VP : Fintype.card (VP (G := G) (e₀ := e₀)) + 2 = Fintype.card V := by
  have := Fintype.card_congr (N.vertAY hs)
  simp only [Fintype.card_sum, Fintype.card_unit] at this
  omega

/-- `P` is a cubic multipole. -/
theorem cubic_GP (hcub : ∀ x, G.degree x = 3) : IsCubicMP GP (N.attP hs) := fun x ↦ by
  rw [← mdeg_graphY_inl, ← degree_graphA_inl, ← EndpointIso.degree_eq (N.isoAY hs)]
  exact hcub _

/-- **`P` is connected**: each side of a split of `G - {u, v}` would send at least three of the
four edges `a k`, `b k` to `{u, v}`. -/
theorem connected_GP (h3 : Planarity.IsThreeEdgeConnected G) : (GP (G := G) (e₀ := e₀)).IsConnected := by
  intro col hcol x y
  by_contra hxy
  let w4 : Fin 4 → VP (G := G) (e₀ := e₀) :=
    ![N.attP hs (Sum.inl 0), N.attP hs (Sum.inl 1), N.attP hs (Sum.inr 0), N.attP hs (Sum.inr 1)]
  let g4 : Fin 4 → E := ![N.a 0, N.a 1, N.b 0, N.b 1]
  obtain ⟨β, i, j, hij⟩ := fin4_pigeon (col ∘ w4)
  let c' : V → Bool := fun z ↦
    if h : z ≠ G.endAt e₀ 0 ∧ z ≠ G.endAt e₀ 1 then col ⟨z, h⟩ else !β
  have hu : c' (G.endAt e₀ 0) = !β := by simp [c']
  have hv : c' (G.endAt e₀ 1) = !β := by simp [c']
  have hP : ∀ z : VP (G := G) (e₀ := e₀), c' z.1 = col z := fun z ↦ by simp [c', z.2.1, z.2.2]
  -- an outer vertex `w4 m` whose edge is not `g4 i`, `g4 j` has colour `!β`
  have hout : ∀ m, g4 m ≠ g4 i → g4 m ≠ g4 j → col (w4 m) = !β := by
    intro m hi hj
    cases hβ : col (w4 m) <;> cases β <;> simp_all <;>
      rcases hij m (by simp [hβ]) with rfl | rfl <;> simp_all
  have hcond : ∀ g, g ≠ g4 i → g ≠ g4 j → c' (G.endAt g 0) = c' (G.endAt g 1) := by
    intro g hgi hgj
    rcases N.classify hs g with h | rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hP ⟨_, h 0⟩, hP ⟨_, h 1⟩]
      exact hcol ⟨g, h⟩
    · rw [hu, hv]
    · refine fin2_symm (fun i ↦ c' (G.endAt (N.a k) i)) (N.ia k) ?_
      show c' (G.endAt (N.a k) (N.ia k)) = c' (N.xo k)
      rw [N.a_end k, hu, hP ⟨N.xo k, N.xo_ne_u hs k, N.xo_ne_v hs k⟩]
      rcases fin2_cases k with rfl | rfl
      · exact (hout 0 hgi hgj).symm
      · exact (hout 1 hgi hgj).symm
    · refine fin2_symm (fun i ↦ c' (G.endAt (N.b k) i)) (N.ib k) ?_
      show c' (G.endAt (N.b k) (N.ib k)) = c' (N.yo k)
      rw [N.b_end k, hv, hP ⟨N.yo k, N.yo_ne_u hs k, N.yo_ne_v hs k⟩]
      rcases fin2_cases k with rfl | rfl
      · exact (hout 2 hgi hgj).symm
      · exact (hout 3 hgi hgj).symm
  have hall := h3 (g4 i) (g4 j) c' hcond
  have hx := hall x.1 (G.endAt e₀ 0)
  have hy := hall y.1 (G.endAt e₀ 0)
  rw [hP, hu] at hx hy
  exact hxy (hx.trans hy.symm)

/-! ### The graph `H` and the descent inequality -/

/-- `H`: the `2`-pole `Z(P)` closed by an edge between its two terminals. -/
abbrev descH := closeTwo (graphZ GP (N.attP hs)) (attZ (N.attP hs))

theorem cubic_descH (hcub : ∀ x, G.degree x = 3) : ∀ x, (N.descH hs).degree x = 3 := by
  rintro ((x | x) | x)
  · rw [degree_closeTwo_inl, mdeg_graphZ_inl]; exact N.cubic_GP hs hcub x
  · exact x.elim
  · exact x.elim

theorem card_descH : Fintype.card ((VP (G := G) (e₀ := e₀) ⊕ Empty) ⊕ Empty) + 2 =
    Fintype.card V := by
  simp only [Fintype.card_sum, Fintype.card_empty, add_zero]
  exact N.card_VP hs

theorem even_card_V (hcub : ∀ x, G.degree x = 3) : Even (Fintype.card V) := by
  have := sum_degree_cubic G hcub
  exact ⟨Fintype.card V / 2 + 0, by omega⟩

/-- **(eq:descent)**: `Δ(G) ≥ φ³ Δ(H)`. -/
theorem gap_descent (hcub : ∀ x, G.degree x = 3) (h3 : Planarity.IsThreeEdgeConnected G) :
    phi ^ 3 * gap (N.descH hs) ≤ gap G := by
  have hconn := N.connected_GP hs h3
  have hcubP := N.cubic_GP hs hcub
  have hev := N.even_card_V hs hcub
  have hVP := N.card_VP hs
  -- `D(Y) = Δ(G)`
  have hY : Dval (graphY GP (N.attP hs)) (attY (N.attP hs)) = gap G := by
    rw [Dval_three _ _ (by simp), EndpointIso.gap_eq (N.isoAY hs)]
    rw [Fintype.card_sum, Fintype.card_unit]
    obtain ⟨t, ht⟩ := hev
    exact ⟨t - 1, by omega⟩
  -- `D(Z) = φ Δ(H)`
  have hZ : Dval (graphZ GP (N.attP hs)) (attZ (N.attP hs)) = phi * gap (N.descH hs) := by
    refine Dval_two _ _ ?_
    rw [Fintype.card_sum, Fintype.card_empty, add_zero]
    obtain ⟨t, ht⟩ := hev
    exact ⟨t - 1, by omega⟩
  have hrec := Dval_graphY (GP (G := G) (e₀ := e₀)) (N.attP hs)
  have hDP := fragment_nonneg _ (GP (G := G) (e₀ := e₀)) (N.attP hs) rfl hcubP hconn
    ⟨Sum.inl 0⟩
  have hT := Tval_nonneg (GP (G := G) (e₀ := e₀)) (N.attP hs) hconn
  rw [hY, hZ] at hrec
  have hphi := phi_pos
  nlinarith [mul_nonneg hphi.le hDP]

end Simple

end EdgeNbhd

end GraphPuzzles.FlowPolynomial
