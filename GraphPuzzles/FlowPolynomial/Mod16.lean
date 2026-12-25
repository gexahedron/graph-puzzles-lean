module

public import GraphPuzzles.FlowPolynomial.Theta

@[expose] public section

/-!
# Lemma mod16: `F_G(8) ≡ 8 Θ(G) ≡ 0 (mod 16)`

We evaluate the terms of Lemma projection,
`F_G(8) = ∑_M F_{G-M}(4) · #{F₂-flows z of G with z = 1 on M}`, modulo `16`.  Put `J = E ∖ M`.

* If the term is non-zero, every vertex has degree `2` or `3` in `J` (degree `0` is excluded by
  the flow `z`, degree `1` by the nowhere-zero `F₂²`-flow), the second factor is the number
  `2^{b₁(J)}` of flows of `J`, and `b₁(J) = r + ℓ(J)` with `2r` vertices of degree `3`.
* `r = 0`: then `J` is a `2`-factor and `G` would be colourable (`false_of_even_flow`).
* `r ≥ 1`: swapping the two coordinates of `F₂²` is a fixed-point-free involution on the
  nowhere-zero `F₂²`-flows of `J`, so `F_J(4)` is even; if `r + ℓ ≥ 3` the term is divisible by
  `16`.
* `r = ℓ = 1`: `J` is connected with exactly two vertices of degree `3`.  If some edge of `J`
  lies on no cycle, then `F_J(4) = 0`; otherwise `J` is a spanning theta subgraph and the term is
  `6 · 4 = 24`.

Hence `F_G(8) ≡ 8 Θ(G) (mod 16)`, and `Θ(G)` is even by Lemma theta.

Deviation from the paper: the paper states Lemma mod16 for simple snarks and reduces
multigraphs to simple graphs by removing digons.  The argument above needs no simplicity
(Lemma theta is proved for loopless cubic multigraphs without Hamiltonian cycle, and a loopless
cubic multigraph without proper colouring has none), and loops kill all nowhere-zero flows; so we prove
`16 ∣ F_G(8)` directly for every cubic multigraph without a proper `3`-edge-colouring.  The
paper's statement for simple snarks, with theta graphs given by three paths, is
`lemma_mod16_simple` in `PaperTheta.lean`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph
open scoped BigOperators
open Classical

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A spanning theta subgraph: connected, degrees `2` and `3`, exactly two vertices of degree
`3`, and every edge on a cycle. -/
def IsThetaSub (G : LoopMultigraph V E) (J : Finset E) : Prop :=
  Conn G J ∧ (∀ y, dg G J y = 2 ∨ dg G J y = 3) ∧
    (Finset.univ.filter fun y ↦ dg G J y = 3).card = 2 ∧ ∀ e ∈ J, NB G J e

section

variable (G : LoopMultigraph V E)

/-- The number of flows equal to `1` on `M` is the number of flows vanishing on `M`, as soon as
there is one. -/
theorem zCount_eq (M : Finset E) {z₀ : E → F₂} (hz₀ : IsFlow G z₀) (h1 : ∀ e ∈ M, z₀ e = 1) :
    zCount G M = (Fl G Mᶜ).card := by
  unfold zCount
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨z.1 + z₀, mem_Fl.mpr ⟨z.2.1.add hz₀, fun e he ↦ by
          rw [Finset.mem_compl, not_not] at he
          simp [z.2.2 e he, h1 e he]⟩⟩
      invFun := fun w ↦ ⟨w.1 + z₀, (mem_Fl.mp w.2).1.add hz₀, fun e he ↦ by
          have := (mem_Fl.mp w.2).2 e (by rw [Finset.mem_compl, not_not]; exact he)
          simp [this, h1 e he]⟩
      left_inv := fun z ↦ by
        ext1; funext e; simp only [Pi.add_apply, add_assoc, F₂_add_self, add_zero]
      right_inv := fun w ↦ by
        ext1; funext e; simp only [Pi.add_apply, add_assoc, F₂_add_self, add_zero] }

/-- The nowhere-zero `F₂²`-flows of the subgraph `J`, as flows of `G`. -/
theorem nzCount_restrict_eq (J : Finset E) :
    nzCount Color (restrictTo G J) =
      (Finset.univ.filter fun f : E → Color ↦ IsFlow G f ∧ ∀ e, f e = 0 ↔ e ∉ J).card := by
  unfold nzCount
  rw [← Nat.card_congr (restrictNZEquiv G J Color), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The handshake lemma for subgraphs with degrees `2` and `3`. -/
theorem two_mul_card (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {J : Finset E}
    (hdeg : ∀ y, dg G J y = 2 ∨ dg G J y = 3) :
    2 * J.card = 2 * Fintype.card V + (Finset.univ.filter fun y ↦ dg G J y = 3).card := by
  rw [← sum_dg G hl J, Finset.card_filter]
  have : ∀ y, dg G J y = 2 + if dg G J y = 3 then 1 else 0 := fun y ↦ by
    rcases hdeg y with h | h <;> simp [h]
  conv_lhs => rw [Finset.sum_congr rfl fun y _ ↦ this y]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem color_three_sum (a : Color) (h : a = (1, 1)) : a + a + a ≠ 0 := by
  subst h; decide

/-- With a vertex of degree `3`, the number of nowhere-zero `F₂²`-flows is even. -/
theorem nzCount_even (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {J : Finset E} {y : V}
    (hy : dg G J y = 3) : Even (nzCount Color (restrictTo G J)) := by
  rw [nzCount_restrict_eq, ← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]
  set S := Finset.univ.filter fun f : E → Color ↦ IsFlow G f ∧ ∀ e, f e = 0 ↔ e ∉ J
  let σ : (E → Color) → (E → Color) := fun f e ↦ (f e).swap
  have hσσ : ∀ f, σ (σ f) = f := fun f ↦ by funext e; simp [σ]
  have hσS : ∀ f ∈ S, σ f ∈ S := by
    intro f hf
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨(isFlow_prod_iff G _).mpr ?_, fun e ↦ ?_⟩
    · have := (isFlow_prod_iff G f).mp hf.1
      exact ⟨this.2, this.1⟩
    · rw [← hf.2 e]
      simp only [σ, Prod.swap_eq_iff_eq_swap, Prod.swap_zero]
  have hne : ∀ f ∈ S, σ f ≠ f := by
    intro f hf hfix
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h11 : ∀ e ∈ J, f e = (1, 1) := by
      intro e he
      have hnz : f e ≠ 0 := fun h ↦ ((hf.2 e).mp h) he
      have hsw := congrFun hfix e
      simp only [σ] at hsw
      revert hnz hsw
      generalize f e = a
      revert a; decide
    have hflow := hf.1 y
    rw [inflow_eq_sum_inc G hl color_neg] at hflow
    have hsub : ∑ e ∈ inc G y, f e = ∑ e ∈ J ∩ inc G y, f e := by
      symm
      apply Finset.sum_subset Finset.inter_subset_right
      intro e he hne
      exact (hf.2 e).mpr fun hJ ↦ hne (Finset.mem_inter.mpr ⟨hJ, he⟩)
    rw [hsub, Finset.sum_congr rfl fun e he ↦ h11 e (Finset.mem_inter.mp he).1,
      Finset.sum_const] at hflow
    unfold dg at hy
    rw [hy] at hflow
    exact absurd hflow (by decide)
  exact Finset.sum_involution (fun f _ ↦ σ f) (fun _ _ ↦ by decide) (fun f hf _ ↦ hne f hf)
    (fun f hf ↦ hσS f hf) (fun f _ ↦ hσσ f)

/-- Four elements of a four-element set. -/
theorem eq_of_card_four {S : Finset (E → F₂)} (h4 : S.card = 4) {a b : E → F₂} (h0 : 0 ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + b ∈ S) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hne : a ≠ b) :
    ∀ w ∈ S, w = 0 ∨ w = a ∨ w = b ∨ w = a + b := by
  intro w hw
  by_contra hno
  push Not at hno
  obtain ⟨hw0, hwa, hwb, hwab⟩ := hno
  have hab0 : a + b ≠ 0 := fun h ↦ hne (funext fun e ↦ (F₂_add_eq_zero_iff _ _).mp (congrFun h e))
  have haab : a ≠ a + b := fun h ↦ hb0 (by
    funext e; have := congrFun h e; simp only [Pi.add_apply] at this
    simpa using this)
  have hbab : b ≠ a + b := fun h ↦ ha0 (by
    funext e; have := congrFun h e; simp only [Pi.add_apply] at this
    have h2 : a e + b e + b e = b e + b e := by rw [← this]
    simpa [add_assoc, F₂_add_self] using h2)
  have hsub : ({w, 0, a, b, a + b} : Finset (E → F₂)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hw0, hwa, hwb, hwab]),
    Finset.card_insert_of_notMem (by simp [Ne.symm ha0, Ne.symm hb0, Ne.symm hab0]),
    Finset.card_insert_of_notMem (by simp [hne, haab]), Finset.card_pair hbab, h4] at this
  omega

/-- A spanning theta subgraph has `6` nowhere-zero `F₂²`-flows: the ordered pairs of distinct
non-zero elements of its `2`-dimensional cycle space. -/
theorem nzCount_theta (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {J : Finset E}
    (h4 : (Fl G J).card = 4) {y : V} (hy : dg G J y = 3) (hNB : ∀ e ∈ J, NB G J e) :
    nzCount Color (restrictTo G J) = 6 := by
  rw [nzCount_restrict_eq]
  have hfull : ∀ w ∈ Fl G J, ¬ ∀ e ∈ J, w e = 1 := by
    intro w hw hall
    have := flow_sum_inc_zero G hl hw y
    rw [Finset.sum_congr rfl fun e he ↦ hall e (Finset.mem_inter.mp he).1, Finset.sum_const] at this
    unfold dg at hy
    rw [hy] at this
    exact absurd this (by decide)
  have hpairs : ((Fl G J) ×ˢ (Fl G J)).filter (fun p ↦ ∀ e ∈ J, p.1 e = 1 ∨ p.2 e = 1) =
      ((Fl G J).erase 0).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hb⟩, hcov⟩
      refine ⟨⟨?_, ha⟩, ⟨?_, hb⟩, ?_⟩
      · rintro rfl
        exact hfull b hb fun e he ↦ (hcov e he).resolve_left (by simp)
      · rintro rfl
        exact hfull a ha fun e he ↦ (hcov e he).resolve_right (by simp)
      · rintro rfl
        exact hfull a ha fun e he ↦ (hcov e he).elim id id
    · rintro ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩, hne⟩
      refine ⟨⟨ha, hb⟩, fun e he ↦ ?_⟩
      obtain ⟨w, hw, h1⟩ := hNB e he
      rcases eq_of_card_four h4 (zero_mem_Fl G J) ha hb (add_mem_Fl ha hb) ha0 hb0 hne w hw with
        rfl | rfl | rfl | rfl
      · exact absurd h1 (by simp)
      · exact Or.inl h1
      · exact Or.inr h1
      · simp only [Pi.add_apply] at h1
        revert h1
        generalize a e = s; generalize b e = t
        revert s t; decide
  have hcard : (Finset.univ.filter fun f : E → Color ↦ IsFlow G f ∧ ∀ e, f e = 0 ↔ e ∉ J).card =
      (((Fl G J) ×ˢ (Fl G J)).filter (fun p ↦ ∀ e ∈ J, p.1 e = 1 ∨ p.2 e = 1)).card := by
    refine Finset.card_bij' (fun f _ ↦ (fun e ↦ (f e).1, fun e ↦ (f e).2))
      (fun p _ ↦ fun e ↦ (p.1 e, p.2 e)) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hfl := (isFlow_prod_iff G f).mp hf.1
      simp only [Finset.mem_filter, Finset.mem_product, mem_Fl]
      refine ⟨⟨⟨hfl.1, fun e he ↦ ?_⟩, ⟨hfl.2, fun e he ↦ ?_⟩⟩, fun e he ↦ ?_⟩
      · rw [(hf.2 e).mpr he]; rfl
      · rw [(hf.2 e).mpr he]; rfl
      · have hnz : f e ≠ 0 := fun h ↦ ((hf.2 e).mp h) he
        revert hnz
        generalize f e = c
        revert c; decide
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_Fl] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(isFlow_prod_iff G _).mpr ⟨hp.1.1.1, hp.1.2.1⟩, fun e ↦ ⟨fun h0 he ↦ ?_, fun he ↦ ?_⟩⟩
      · have h1 := congrArg Prod.fst h0
        have h2 := congrArg Prod.snd h0
        simp only at h1 h2
        rcases hp.2 e he with h | h
        · rw [h1] at h; exact absurd h (by decide)
        · rw [h2] at h; exact absurd h (by decide)
      · simp [hp.1.1.2 e he, hp.1.2.2 e he]
    · intro f _; rfl
    · intro p _; rfl
  rw [hcard, hpairs, Finset.offDiag_card, Finset.card_erase_of_mem (zero_mem_Fl G J), h4]

end

section Terms

variable (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
  (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g)

include hl hc hnc in
/-- The term of a spanning theta subgraph is `24`. -/
theorem term_theta {M : Finset E} (hT : IsThetaSub G Mᶜ) :
    nzCount Color (restrictTo G Mᶜ) * zCount G M = 24 := by
  have := nonempty_vertex_of_not_colourable G hnc
  obtain ⟨hconn, hdeg, hD, hNB⟩ := hT
  obtain ⟨z₀, hz₀, hz1⟩ := exists_flow_one_off G hconn
  have hzc := zCount_eq G M hz₀ fun e he ↦ hz1 e (by rw [Finset.mem_compl, not_not]; exact he)
  have hcard := two_mul_card G hl hdeg
  rw [hD] at hcard
  have h4 : (Fl G Mᶜ).card = 4 := by
    have h := (conn_iff_card G Mᶜ).mp hconn
    have hJ : Mᶜ.card = Fintype.card V + 1 := by omega
    rw [hJ, pow_add, pow_add] at h
    have : (Fl G Mᶜ).card * 2 ^ Fintype.card V = 4 * 2 ^ Fintype.card V := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  obtain ⟨y, hy⟩ : ∃ y, dg G Mᶜ y = 3 := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun y ↦ dg G Mᶜ y = 3).card)
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  rw [hzc, h4, nzCount_theta G hl h4 hy hNB]

include hl hc hnc in
/-- Every other term is divisible by `16`. -/
theorem term_dvd {M : Finset E} (hT : ¬ IsThetaSub G Mᶜ) :
    16 ∣ nzCount Color (restrictTo G Mᶜ) * zCount G M := by
  have := nonempty_vertex_of_not_colourable G hnc
  set J := Mᶜ with hJdef
  by_cases hz : zCount G M = 0
  · rw [hz, mul_zero]; exact dvd_zero _
  by_cases hn : nzCount Color (restrictTo G J) = 0
  · rw [hn, zero_mul]; exact dvd_zero _
  -- a flow `z₀` and a nowhere-zero `F₂²`-flow `f`
  obtain ⟨z₀, hz₀, hz1⟩ : ∃ z₀ : E → F₂, IsFlow G z₀ ∧ ∀ e ∈ M, z₀ e = 1 := by
    unfold zCount at hz
    obtain ⟨⟨z, hz⟩⟩ := (Nat.card_ne_zero.mp hz).1
    exact ⟨z, hz⟩
  obtain ⟨f, hf, hf0⟩ : ∃ f : E → Color, IsFlow G f ∧ ∀ e, f e = 0 ↔ e ∉ J := by
    rw [nzCount_restrict_eq] at hn
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    exact ⟨f, (Finset.mem_filter.mp hf).2⟩
  have hnotJ : ∀ e, e ∉ J ↔ e ∈ M := fun e ↦ by rw [hJdef, Finset.mem_compl, not_not]
  rw [zCount_eq G M hz₀ hz1, card_Fl]
  have h3 : ∀ y, (inc G y).card = 3 := card_inc_three G hl hc
  -- degrees
  have hdeg : ∀ y, dg G J y = 2 ∨ dg G J y = 3 := by
    intro y
    have hle : dg G J y ≤ 3 := (dg_le G J y).trans (h3 y).le
    have h0 : dg G J y ≠ 0 := by
      intro h0
      have hflow := hz₀ y
      rw [inflow_F₂ G hl] at hflow
      have hall : ∀ e ∈ inc G y, z₀ e = 1 := by
        intro e he
        apply hz1
        rw [← hnotJ]
        intro heJ
        unfold dg at h0
        exact Finset.notMem_empty e (Finset.card_eq_zero.mp h0 ▸ Finset.mem_inter.mpr ⟨heJ, he⟩)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, h3] at hflow
      exact absurd hflow (by decide)
    have h1 : dg G J y ≠ 1 := by
      intro h1
      unfold dg at h1
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      have hflow := hf y
      rw [inflow_eq_sum_inc G hl color_neg] at hflow
      have hsub : ∑ e ∈ inc G y, f e = ∑ e ∈ J ∩ inc G y, f e := by
        symm
        apply Finset.sum_subset Finset.inter_subset_right
        intro e he hne
        exact (hf0 e).mpr fun hJ ↦ hne (Finset.mem_inter.mpr ⟨hJ, he⟩)
      rw [hsub, he, Finset.sum_singleton] at hflow
      have heJ : e ∈ J := (Finset.mem_inter.mp (he ▸ Finset.mem_singleton_self e)).1
      exact ((hf0 e).mp hflow) heJ
    omega
  have hcard := two_mul_card G hl hdeg
  have hb := bR_add G J
  set D := (Finset.univ.filter fun y ↦ dg G J y = 3).card with hDdef
  -- `D = 0` would give a colouring
  have hD0 : D ≠ 0 := by
    intro hD
    refine false_of_even_flow G hl hc hnc (J := J) (fun y ↦ ?_) hz₀
      (fun e he ↦ hz1 e ((hnotJ e).mp he))
    rcases hdeg y with h | h
    · exact h
    · have : y ∈ Finset.univ.filter fun y ↦ dg G J y = 3 := by simp [h]
      rw [Finset.card_eq_zero.mp hD] at this
      exact absurd this (Finset.notMem_empty _)
  obtain ⟨y, hy⟩ : ∃ y, dg G J y = 3 := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hD0)
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  obtain ⟨k, hk⟩ := nzCount_even G hl hy
  have hl1 := one_le_lR G J
  by_cases hbig : 3 ≤ bR G J
  · rw [hk]
    obtain ⟨m, hm⟩ : ∃ m, bR G J = 3 + m := ⟨bR G J - 3, by omega⟩
    rw [hm, pow_add]
    exact ⟨k * 2 ^ m, by ring⟩
  · -- `r = ℓ = 1`: a connected subgraph with two vertices of degree `3`
    exfalso
    have hl1' : lR G J = 1 := by omega
    have hconn : Conn G J := by
      by_contra hcn; have := two_le_lR G hcn; omega
    have hD2 : D = 2 := by omega
    apply hT
    refine ⟨hconn, hdeg, hD2, fun e he ↦ ?_⟩
    by_contra hNB
    have hfe : f e ≠ 0 := fun h ↦ ((hf0 e).mp h) he
    have hfl := (isFlow_prod_iff G f).mp hf
    have hm1 : (fun e ↦ (f e).1) ∈ Fl G J := mem_Fl.mpr ⟨hfl.1, fun e he ↦ by
      rw [(hf0 e).mpr he]; rfl⟩
    have hm2 : (fun e ↦ (f e).2) ∈ Fl G J := mem_Fl.mpr ⟨hfl.2, fun e he ↦ by
      rw [(hf0 e).mpr he]; rfl⟩
    have h1 : (f e).1 = 0 := by
      by_contra h; exact hNB ⟨_, hm1, (F₂_ne_zero_iff _).mp h⟩
    have h2 : (f e).2 = 0 := by
      by_contra h; exact hNB ⟨_, hm2, (F₂_ne_zero_iff _).mp h⟩
    exact hfe (Prod.ext h1 h2)

include hl hc hnc in
/-- **Lemma theta**, summed: the number of spanning theta subgraphs is even. -/
theorem thetaSub_even : Even (Finset.univ.filter (IsThetaSub G)).card := by
  let ι := Fintype.equivFin V
  -- each theta subgraph has exactly one ordered pair of branch vertices `(a, b)` with `ι a < ι b`
  have hone : ∀ J ∈ Finset.univ.filter (IsThetaSub G),
      ((Finset.univ : Finset (V × V)).filter fun p ↦
        dg G J p.1 = 3 ∧ dg G J p.2 = 3 ∧ ι p.1 < ι p.2).card = 1 := by
    intro J hJ
    have hD := (Finset.mem_filter.mp hJ).2.2.2.1
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hD
    have hmem : ∀ y, dg G J y = 3 ↔ y = a ∨ y = b := fun y ↦ by
      have : y ∈ Finset.univ.filter (fun y ↦ dg G J y = 3) ↔ y ∈ ({a, b} : Finset V) := by
        rw [hs]
      simpa using this
    have hιab : ι a ≠ ι b := fun h ↦ hab (ι.injective h)
    rcases lt_or_gt_of_ne hιab with hlt | hlt
    · rw [Finset.card_eq_one]
      refine ⟨(a, b), ?_⟩
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hp | hp, hq | hq, hpq⟩ <;> subst hp <;> subst hq
        · exact absurd hpq (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (hpq.trans hlt) (lt_irrefl _)
        · exact absurd hpq (lt_irrefl _)
      · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inr rfl, hlt⟩
    · rw [Finset.card_eq_one]
      refine ⟨(b, a), ?_⟩
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hp | hp, hq | hq, hpq⟩ <;> subst hp <;> subst hq
        · exact absurd hpq (lt_irrefl _)
        · exact absurd (hpq.trans hlt) (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd hpq (lt_irrefl _)
      · rintro ⟨rfl, rfl⟩; exact ⟨Or.inr rfl, Or.inl rfl, hlt⟩
  have hsum : (Finset.univ.filter (IsThetaSub G)).card =
      ∑ p : V × V, ((Finset.univ.filter (IsThetaSub G)).filter fun J ↦
        dg G J p.1 = 3 ∧ dg G J p.2 = 3 ∧ ι p.1 < ι p.2).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl fun J hJ ↦ (hone J hJ).symm]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  apply Finset.even_sum
  rintro ⟨u, v⟩ -
  by_cases huv : ι u < ι v
  · have hne : u ≠ v := fun h ↦ (lt_irrefl _) (h ▸ huv)
    have heq : ((Finset.univ.filter (IsThetaSub G)).filter fun J ↦
        dg G J u = 3 ∧ dg G J v = 3 ∧ ι u < ι v) = Finset.univ.filter (IsTheta' G u v) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, huv, and_true]
      constructor
      · rintro ⟨⟨hconn, hdeg, hD, hNB⟩, hu, hv⟩
        refine ⟨hconn, hu, hv, fun y hyu hyv ↦ ?_, fun e he ↦ hNB e (Finset.mem_inter.mp he).1⟩
        have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter fun y ↦ dg G J y = 3 := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp [hu, hv]
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hD, Finset.card_pair hne])
        rcases hdeg y with h | h
        · exact h
        · have : y ∈ Finset.univ.filter fun y ↦ dg G J y = 3 := by simp [h]
          rw [← heq] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact absurd h' hyu
          · exact absurd h' hyv
      · intro hT
        have hall := all_NB_of_theta' G hl hne hT
        obtain ⟨hconn, hu, hv, h2, -⟩ := hT
        refine ⟨⟨hconn, fun y ↦ ?_, ?_, hall⟩, hu, hv⟩
        · by_cases hyu : y = u
          · right; rw [hyu, hu]
          by_cases hyv : y = v
          · right; rw [hyv, hv]
          left; exact h2 y hyu hyv
        · have : (Finset.univ.filter fun y ↦ dg G J y = 3) = {u, v} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hy
              by_contra h
              push Not at h
              rw [h2 y h.1 h.2] at hy
              exact absurd hy (by decide)
            · rintro (rfl | rfl)
              · exact hu
              · exact hv
          rw [this, Finset.card_pair hne]
    rw [heq]
    exact theta'_even G hl hc (fun _ hJ h2 ↦ false_of_ham G hl hc hnc hJ h2) hne
  · have : ((Finset.univ.filter (IsThetaSub G)).filter fun J ↦
        dg G J u = 3 ∧ dg G J v = 3 ∧ ι u < ι v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro J _ h
      exact huv h.2.2
    rw [this, Finset.card_empty]
    exact ⟨0, rfl⟩

include hl hc hnc in
/-- The first congruence of Lemma mod16: `F_G(8) ≡ 8 Θ(G) (mod 16)`, as a count of nowhere-zero
`F₂³`-flows. -/
theorem nzCount_color3_cast_eq :
    (nzCount Color3 G : ZMod 16) = 8 * ((Finset.univ.filter (IsThetaSub G)).card : ZMod 16) := by
  rw [nzCount_color3_eq_sum, Nat.cast_sum]
  have hterm : ∀ M : Finset E, ((nzCount Color (restrictTo G Mᶜ) * zCount G M : ℕ) : ZMod 16) =
      if IsThetaSub G Mᶜ then 8 else 0 := by
    intro M
    by_cases hT : IsThetaSub G Mᶜ
    · rw [ite_eq_left hT, term_theta G hl hc hnc hT]; rfl
    · rw [ite_eq_right hT, (ZMod.natCast_eq_zero_iff _ _).mpr (term_dvd G hl hc hnc hT)]
  rw [Finset.sum_congr rfl fun M _ ↦ hterm M, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  have hcard : (Finset.univ.filter fun M : Finset E ↦ IsThetaSub G Mᶜ).card =
      (Finset.univ.filter (IsThetaSub G)).card :=
    Finset.card_bij' (fun M _ ↦ Mᶜ) (fun J _ ↦ Jᶜ) (fun M hM ↦ by simpa using hM)
      (fun J hJ ↦ by simpa using hJ) (fun M _ ↦ compl_compl M) (fun J _ ↦ compl_compl J)
  rw [hcard]

include hl hc hnc in
theorem nzCount_color3_dvd_of_loopless : 16 ∣ nzCount Color3 G := by
  rw [← ZMod.natCast_eq_zero_iff, nzCount_color3_cast_eq G hl hc hnc]
  obtain ⟨k, hk⟩ := thetaSub_even G hl hc hnc
  rw [hk, Nat.cast_add, ← two_mul, ← mul_assoc,
    show (8 : ZMod 16) * 2 = 0 from by decide, zero_mul]

end Terms

end GraphPuzzles.FlowPolynomial
