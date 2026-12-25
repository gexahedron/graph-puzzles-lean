module

public import GraphPuzzles.FlowPolynomial.TwoCut
public import GraphPuzzles.FlowPolynomial.PaperProjection

@[expose] public section

/-!
# Lemma sign-and-cut, full statement

Let `G` be a connected bridgeless cubic multigraph and `{e₁, e₂}` a `2`-edge cut: `e₁ ≠ e₂` and
`G - {e₁, e₂}` is disconnected.  Then a two-colouring `c` exhibits the cut (`IsTwoCut`), the
components of `G - {e₁, e₂}` are exactly the two colour classes (so there are two of them, and
each of `e₁, e₂` has one end in each), the two ends of `e₁, e₂` in one component are distinct,
and the closed sides `G₁`, `G₂` are connected, bridgeless and cubic, with
`|E(G)| = |E(G₁)| + |E(G₂)|` and `(q - 1) F_G = F_{G₁} F_{G₂}`.

The key step (`IsTwoCut.const_of_const`): a colouring constant along every edge other than `e₁, e₂`
is constant on each colour class of `c`.  If it is constant along `e₁`, bridgelessness at `e₂`
and connectivity make it constant; otherwise its exclusive or with `c` is constant along `e₁`,
hence constant.  If `e₁` and `e₂` had a common end `x`, recolouring `x` alone would be constant
along every edge except the third edge at `x`, which would then be a bridge.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial
open Classical

set_option linter.unusedSectionVars false

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem twoCut_xor_eq_of_ne (a b a' b' : Bool) (h : a ≠ b) (h' : a' ≠ b') :
    xor a a' = xor b b' := by
  revert a b a' b'; decide

theorem twoCut_eq_of_xor_eq (a b b' : Bool) (h : xor a b = xor a b') : b = b' := by
  revert a b b'; decide

theorem twoCut_ne_not (a : Bool) : a ≠ !a := by revert a; decide

namespace IsTwoCut

variable {G : LoopMultigraph V E} {c : V → Bool} {e₁ e₂ : E} (T : IsTwoCut G c e₁ e₂)
include T

theorem cross₁ : c (G.endAt e₁ 0) ≠ c (G.endAt e₁ 1) := T.cross 0

theorem cross₂ : c (G.endAt e₂ 0) ≠ c (G.endAt e₂ 1) := T.cross 1

/-- A colouring constant along all edges but `e₁, e₂` is constant on the colour classes. -/
theorem const_of_const (hconn : G.IsConnected) (hb : G.IsBridgeless) (c' : V → Bool)
    (hc' : ∀ g, g ≠ e₁ → g ≠ e₂ → c' (G.endAt g 0) = c' (G.endAt g 1)) {x y : V}
    (hxy : c x = c y) : c' x = c' y := by
  -- a colouring constant along all edges but `e₂` is constant
  have key : ∀ d : V → Bool, (∀ g, g ≠ e₂ → d (G.endAt g 0) = d (G.endAt g 1)) →
      ∀ x y, d x = d y := fun d hd ↦ by
    refine hconn d fun g ↦ ?_
    by_cases hg : g = e₂
    · rw [hg]; exact hb e₂ d hd
    · exact hd g hg
  by_cases h1 : c' (G.endAt e₁ 0) = c' (G.endAt e₁ 1)
  · refine key c' (fun g hg ↦ ?_) x y
    by_cases hg1 : g = e₁
    · rw [hg1]; exact h1
    · exact hc' g hg1 hg
  · have := key (fun v ↦ xor (c v) (c' v)) (fun g hg ↦ ?_) x y
    · simp only [hxy] at this
      exact twoCut_eq_of_xor_eq _ _ _ this
    by_cases hg1 : g = e₁
    · rw [hg1]; exact twoCut_xor_eq_of_ne _ _ _ _ T.cross₁ h1
    · simp only [T.const g hg1 hg, hc' g hg1 hg]

/-- `e₁` and `e₂` have no common end. -/
theorem no_common_end (hb : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) {i₁ i₂ : Fin 2}
    (h : G.endAt e₁ i₁ = G.endAt e₂ i₂) : False := by
  set x := G.endAt e₁ i₁ with hx
  -- the two half-edges of `e₁, e₂` at `x`
  have hcr : ∀ e, e = e₁ ∨ e = e₂ → c (G.endAt e 0) ≠ c (G.endAt e 1) := by
    rintro e (rfl | rfl)
    · exact T.cross₁
    · exact T.cross₂
  have hnot2 : ∀ e, e = e₁ ∨ e = e₂ → ∀ i j, i ≠ j → G.endAt e i = x → G.endAt e j = x →
      False := by
    intro e he i j hij hi hj
    apply hcr e he
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact absurd rfl hij
    · rw [hi, hj]
    · rw [hi, hj]
    · exact absurd rfl hij
  let T₀ : Finset (E × Fin 2) := {(e₁, i₁), (e₂, i₂)}
  have hT₀ : T₀.card = 2 := Finset.card_pair (by simp [T.ne])
  let S : Finset (E × Fin 2) := Finset.univ.filter fun h ↦ G.endAt h.1 h.2 = x
  have hS : S.card = 3 := by
    rw [← hcub x]
    unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
    rw [Fintype.card_subtype]
    rfl
  have hsub : T₀ ⊆ S := by
    intro p hp
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [S, x]
    · simp [S, x, h]
  obtain ⟨⟨g, j⟩, hgS, hgT⟩ : ∃ p ∈ S, p ∉ T₀ := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (fun p hp ↦ hall p hp : S ⊆ T₀)
    omega
  have hgx : G.endAt g j = x := (Finset.mem_filter.mp hgS).2
  simp only [T₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hgT
  have hg1 : g ≠ e₁ := by
    rintro rfl
    exact hnot2 g (Or.inl rfl) j i₁ (hgT.1 rfl) hgx rfl
  have hg2 : g ≠ e₂ := by
    rintro rfl
    exact hnot2 g (Or.inr rfl) j i₂ (hgT.2 rfl) hgx h.symm
  -- all half-edges at `x`
  let T₁ : Finset (E × Fin 2) := insert (g, j) T₀
  have hall := mem_of_degree_le G x T₁ (by
      intro p hp
      simp only [T₁, T₀, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hgx
      · rfl
      · exact h.symm)
    (by rw [hcub x, Finset.card_insert_of_notMem (by simp [T₀, hg1, hg2]), hT₀])
  have hmem : ∀ e i, G.endAt e i = x → e = g ∧ i = j ∨ e = e₁ ∨ e = e₂ := by
    intro e i he
    have := hall e i he
    simp only [T₁, T₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at this
    rcases this with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h'.1)
    · exact Or.inr (Or.inr h'.1)
  -- recolour `x`
  let c' : V → Bool := fun v ↦ if v = x then !c x else c v
  have hgc := hb g c' fun f hf ↦ by
    by_cases hf12 : f = e₁ ∨ f = e₂
    · have hfc := hcr f hf12
      have hx' : G.endAt f 0 = x ∨ G.endAt f 1 = x := by
        rcases hf12 with rfl | rfl
        · rcases fin2_cases i₁ with h0 | h0
          · left; rw [← h0]
          · right; rw [← h0]
        · rcases fin2_cases i₂ with h0 | h0
          · left; rw [← h0, ← h]
          · right; rw [← h0, ← h]
      rcases hx' with h0 | h0
      · have h1 : G.endAt f 1 ≠ x := fun h1 ↦ hfc (by rw [h0, h1])
        simp only [c', h0, h1, ite_true, ite_false]
        rw [h0] at hfc
        cases hcx : c x <;> cases hcy : c (G.endAt f 1) <;> simp_all
      · have h1 : G.endAt f 0 ≠ x := fun h1 ↦ hfc (by rw [h0, h1])
        simp only [c', h0, h1, ite_true, ite_false]
        rw [h0] at hfc
        cases hcx : c x <;> cases hcy : c (G.endAt f 0) <;> simp_all
    · push Not at hf12
      have hno : ∀ i, G.endAt f i ≠ x := fun i hi ↦ by
        rcases hmem f i hi with h' | h' | h'
        · exact hf h'.1
        · exact hf12.1 h'
        · exact hf12.2 h'
      simp only [c', hno, ite_false]
      exact T.const f hf12.1 hf12.2
  -- the other end of `g`
  have hz : G.endAt g (Fin.rev j) ≠ x := fun hz ↦ by
    rcases hmem g (Fin.rev j) hz with h' | h' | h'
    · rcases fin2_cases j with rfl | rfl
      · exact absurd h'.2 (by decide)
      · exact absurd h'.2 (by decide)
    · exact hg1 h'
    · exact hg2 h'
  have hgcol : c (G.endAt g (Fin.rev j)) = c x := by
    have := T.const g hg1 hg2
    rcases fin2_cases j with rfl | rfl
    · rw [← hgx]; exact this.symm
    · rw [← hgx]; exact this
  rcases fin2_cases j with rfl | rfl
  · have hz' : G.endAt g 1 ≠ x := hz
    have hgcol' : c (G.endAt g 1) = c x := hgcol
    simp only [c', hgx, ite_true] at hgc
    rw [ite_eq_right hz', hgcol'] at hgc
    exact twoCut_ne_not _ hgc.symm
  · have hz' : G.endAt g 0 ≠ x := hz
    have hgcol' : c (G.endAt g 0) = c x := hgcol
    simp only [c', hgx, ite_true] at hgc
    rw [ite_eq_right hz', hgcol'] at hgc
    exact twoCut_ne_not _ hgc

theorem attX_ne (hb : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) : T.attX 0 ≠ T.attX 1 :=
  fun h ↦ T.no_common_end hb hcub (congrArg Subtype.val h)

theorem attY_ne (hb : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) : T.attY 0 ≠ T.attY 1 :=
  fun h ↦ T.no_common_end hb hcub (congrArg Subtype.val h)

theorem connected_G₁ (hconn : G.IsConnected) (hb : G.IsBridgeless) : T.G₁.IsConnected := by
  intro d hd
  let d' : V → Bool := fun v ↦ if h : c v = true then d (Sum.inl ⟨v, h⟩) else false
  have hd' : ∀ g, g ≠ e₁ → g ≠ e₂ → d' (G.endAt g 0) = d' (G.endAt g 1) := by
    intro g hg1 hg2
    by_cases hc : c (G.endAt g 0) = true
    · have hc1 : c (G.endAt g 1) = true := by rw [← T.const g hg1 hg2]; exact hc
      simp only [d', hc, hc1, dite_eq_left]
      exact hd (Sum.inl ⟨g, hg1, hg2, hc⟩)
    · have hc1 : ¬ c (G.endAt g 1) = true := by rw [← T.const g hg1 hg2]; exact hc
      simp only [d']
      rw [dite_eq_right hc, dite_eq_right hc1]
  rintro (x | x) (y | y)
  · have := T.const_of_const hconn hb d' hd' (x := x.1) (y := y.1) (by rw [x.2, y.2])
    simpa [d', x.2, y.2] using this
  · exact y.elim
  · exact x.elim
  · exact x.elim

theorem connected_G₂ (hconn : G.IsConnected) (hb : G.IsBridgeless) : T.G₂.IsConnected := by
  intro d hd
  let d' : V → Bool := fun v ↦ if h : c v = false then d (Sum.inl ⟨v, h⟩) else false
  have hd' : ∀ g, g ≠ e₁ → g ≠ e₂ → d' (G.endAt g 0) = d' (G.endAt g 1) := by
    intro g hg1 hg2
    by_cases hc : c (G.endAt g 0) = false
    · have hc1 : c (G.endAt g 1) = false := by rw [← T.const g hg1 hg2]; exact hc
      simp only [d', hc, hc1, dite_eq_left]
      exact hd (Sum.inl ⟨g, hg1, hg2, hc⟩)
    · have hc1 : ¬ c (G.endAt g 1) = false := by rw [← T.const g hg1 hg2]; exact hc
      simp only [d']
      rw [dite_eq_right hc, dite_eq_right hc1]
  rintro (x | x) (y | y)
  · have := T.const_of_const hconn hb d' hd' (x := x.1) (y := y.1) (by rw [x.2, y.2])
    simpa [d', x.2, y.2] using this
  · exact y.elim
  · exact x.elim
  · exact x.elim

/-- The components of `G - {e₁, e₂}` are the colour classes. -/
theorem compOf_eq_iff_colour (hconn : G.IsConnected) (hb : G.IsBridgeless) (x y : V) :
    compOf (restrictTo G ({e₁, e₂}ᶜ)) x = compOf (restrictTo G ({e₁, e₂}ᶜ)) y ↔ c x = c y := by
  have hH : ∀ g, g ≠ e₁ → g ≠ e₂ → g ∈ ({e₁, e₂}ᶜ : Finset E) := fun g h1 h2 ↦ by simp [h1, h2]
  constructor
  · intro h
    have := (GraphPuzzles.FlowPolynomial.compOf_eq_iff (restrictTo G ({e₁, e₂}ᶜ))).mp h
    clear h
    induction this with
    | rel a b hab =>
      obtain ⟨⟨g, hg⟩, rfl, rfl⟩ := hab
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      exact T.const g hg.1 hg.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    have := T.const_of_const hconn hb
      (fun z ↦ decide (compOf (restrictTo G ({e₁, e₂}ᶜ)) z = compOf (restrictTo G ({e₁, e₂}ᶜ)) x))
      (fun g hg1 hg2 ↦ by
        have := compOf_eq_of_edge (restrictTo G ({e₁, e₂}ᶜ)) ⟨g, hH g hg1 hg2⟩
        change compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt g 0) =
          compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt g 1) at this
        simp only [this]) h
    simp only [decide_true, eq_comm (a := true), decide_eq_true_eq] at this
    exact this.symm

end IsTwoCut

/-- A two-edge cut of a connected bridgeless multigraph is exhibited by a two-colouring. -/
theorem isTwoCut_of_disconnected {G : LoopMultigraph V E} (hconn : G.IsConnected)
    (hb : G.IsBridgeless) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hcut : ¬ (restrictTo G ({e₁, e₂}ᶜ)).IsConnected) : ∃ c, IsTwoCut G c e₁ e₂ := by
  unfold LoopMultigraph.IsConnected at hcut
  push Not at hcut
  obtain ⟨c, hc, u, w, huw⟩ := hcut
  have hc' : ∀ g, g ≠ e₁ → g ≠ e₂ → c (G.endAt g 0) = c (G.endAt g 1) := fun g h1 h2 ↦
    hc ⟨g, by simp [h1, h2]⟩
  have hall : ∀ f g, f ≠ g → (f = e₁ ∧ g = e₂ ∨ f = e₂ ∧ g = e₁) →
      c (G.endAt f 0) = c (G.endAt f 1) → False := by
    intro f g _ hfg hf
    refine huw (hconn c (fun h ↦ ?_) u w)
    by_cases hh : h = g
    · rw [hh]
      refine hb g c fun h' hh' ↦ ?_
      by_cases hf' : h' = f
      · rw [hf']; exact hf
      · rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc' h' hf' hh'
        · exact hc' h' hh' hf'
    · by_cases hf' : h = f
      · rw [hf']; exact hf
      · rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc' h hf' hh
        · exact hc' h hh hf'
  refine ⟨c, hne, hc', fun k ↦ ?_⟩
  rcases fin2_cases k with rfl | rfl
  · exact hall e₁ e₂ hne (Or.inl ⟨rfl, rfl⟩)
  · exact hall e₂ e₁ (Ne.symm hne) (Or.inr ⟨rfl, rfl⟩)

/-- **Lemma sign-and-cut** (paper form).  Let `G` be a connected bridgeless cubic multigraph and
`{e₁, e₂}` a `2`-edge cut.  Then a two-colouring `c` exhibits the cut (`T : IsTwoCut`); the
components of `G - {e₁, e₂}` are the two colour classes, so there are exactly two and each of
`e₁, e₂` has one end in each; the two ends in one component are distinct; and the closed sides
`T.G₁`, `T.G₂` are connected bridgeless cubic multigraphs with `|E(G)| = |E(G₁)| + |E(G₂)|` and
`(q - 1) F_G = F_{G₁} F_{G₂}`. -/
theorem lemma_sign_and_cut_full {G : LoopMultigraph V E} (hconn : G.IsConnected)
    (hb : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (hcut : ¬ (restrictTo G ({e₁, e₂}ᶜ)).IsConnected) :
    ∃ c, ∃ T : IsTwoCut G c e₁ e₂,
      (∀ x y, compOf (restrictTo G ({e₁, e₂}ᶜ)) x = compOf (restrictTo G ({e₁, e₂}ᶜ)) y ↔
        c x = c y) ∧
      Planarity.numComponents (restrictTo G ({e₁, e₂}ᶜ)) = 2 ∧
      (∀ e, e = e₁ ∨ e = e₂ → compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt e 0) ≠
        compOf (restrictTo G ({e₁, e₂}ᶜ)) (G.endAt e 1)) ∧
      T.attX 0 ≠ T.attX 1 ∧ T.attY 0 ≠ T.attY 1 ∧
      T.G₁.IsConnected ∧ T.G₂.IsConnected ∧ T.G₁.IsBridgeless ∧ T.G₂.IsBridgeless ∧
      (∀ v, T.G₁.degree v = 3) ∧ (∀ v, T.G₂.degree v = 3) ∧
      Fintype.card E = Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = true} ⊕ Unit) +
        Fintype.card ({e // e ≠ e₁ ∧ e ≠ e₂ ∧ c (G.endAt e 0) = false} ⊕ Unit) ∧
      (X - 1) * flowPoly G = flowPoly T.G₁ * flowPoly T.G₂ := by
  obtain ⟨c, T⟩ := isTwoCut_of_disconnected hconn hb hne hcut
  have hiff := T.compOf_eq_iff_colour hconn hb
  refine ⟨c, T, hiff, ?_, ?_, T.attX_ne hb hcub, T.attY_ne hb hcub, T.connected_G₁ hconn hb,
    T.connected_G₂ hconn hb, T.bridgeless_G₁ hb, T.bridgeless_G₂ hb, T.cubic_G₁ hcub,
    T.cubic_G₂ hcub, ?_, T.flowPoly_twoCut⟩
  · set H := restrictTo G ({e₁, e₂}ᶜ)
    let f : Component H → Bool := Quotient.lift c fun x y h ↦ (hiff x y).mp (Quotient.sound h)
    have hbij : Function.Bijective f := by
      constructor
      · intro K L hKL
        induction K using Quotient.inductionOn
        induction L using Quotient.inductionOn
        exact (hiff _ _).mpr hKL
      · intro b
        have h0 := T.cross₁
        cases hb0 : c (G.endAt e₁ 0) <;> cases b
        · exact ⟨compOf H (G.endAt e₁ 0), hb0⟩
        · exact ⟨compOf H (G.endAt e₁ 1), by
            show c _ = _; rw [hb0] at h0; simpa using h0.symm⟩
        · exact ⟨compOf H (G.endAt e₁ 1), by
            show c _ = _; rw [hb0] at h0; simpa using h0.symm⟩
        · exact ⟨compOf H (G.endAt e₁ 0), hb0⟩
    unfold Planarity.numComponents
    rw [Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rintro e (rfl | rfl) h
    · exact T.cross₁ ((hiff _ _).mp h)
    · exact T.cross₂ ((hiff _ _).mp h)
  · simp only [Fintype.card_sum, Fintype.card_unit]
    have := T.card_edges_twoCut
    omega

end GraphPuzzles.FlowPolynomial
