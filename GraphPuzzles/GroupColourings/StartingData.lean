module

public import GraphPuzzles.GroupColourings.Frame
public import GraphPuzzles.Graph.Bridgeless

@[expose] public section

/-!
# Fano colourings and the starting data (GP V.3, Section 2, Lemma 2.1)

The points of the Fano plane `PG(2,2)` are the non-zero elements of `ℤ₂³ = F8`, and its lines
are the three-element sets of points with sum zero; a Fano colouring of a cubic graph is a
proper `ℤ₂³`-colouring.  `numLines G c` is the number of lines formed by the colours at the
vertices.

`startingData_of_fano` is the proof of Lemma 2.1 from a Fano colouring using at most six lines,
following the paper: a linear automorphism moves an unused line to the line `ℓ₀` of the points
with first coordinate `0`; the edges whose colour has first coordinate `0` form the `1`-factor
`M`; `W₂` and `W₃` are the edges of `M` whose colours have second, respectively third,
coordinate `0`; `U` is a parity subgraph of `Q` contained in `W₂` with the least number of
edges (the paper deletes circuits of `W₂` until none remains; a parity subgraph with the least
number of edges contains no circuit, by the same argument).

Condition (ii) of Lemma 2.1 is stated for every set of vertices of `Q` that is a union of
components of `R`, which is equivalent to the statement for components.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm Finset LoopMultigraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A bridgeless cubic graph has no loops (Section 2). -/
theorem loopless_of_bridgeless (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∀ e, G.endAt e 0 ≠ G.endAt e 1 := by
  classical
  intro e he
  set v := G.endAt e 0 with hv
  have hcard : (Finset.univ : Finset (G.halfEdgesAt v)).card = 3 := by
    rw [Finset.card_univ]; exact hcubic v
  let h0 : G.halfEdgesAt v := ⟨(e, 0), rfl⟩
  let h1 : G.halfEdgesAt v := ⟨(e, 1), he.symm⟩
  have h01 : h0 ≠ h1 := by
    intro h; have := congrArg (fun h : G.halfEdgesAt v ↦ h.1.2) h; simp [h0, h1] at this
  -- the third half-edge
  obtain ⟨h2, hh2⟩ : ∃ h2 : G.halfEdgesAt v, h2 ≠ h0 ∧ h2 ≠ h1 := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (G.halfEdgesAt v)) ⊆ {h0, h1} := by
      intro h _
      by_cases hh : h = h0
      · simp [hh]
      · simp [hno h hh]
    have := Finset.card_le_card hsub
    rw [hcard] at this
    have := Finset.card_le_two (a := h0) (b := h1)
    omega
  obtain ⟨⟨f, j⟩, hfj⟩ := h2
  change G.endAt f j = v at hfj
  have hfe : f ≠ e := by
    intro hfe; subst hfe
    have hc : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hc j with rfl | rfl
    · exact hh2.1 rfl
    · exact hh2.2 rfl
  -- every half-edge at `v` is one of the three
  have hall : ∀ h : G.halfEdgesAt v, h = h0 ∨ h = h1 ∨ h = ⟨(f, j), hfj⟩ := by
    intro h
    by_contra hno
    push Not at hno
    let h2 : G.halfEdgesAt v := ⟨(f, j), hfj⟩
    have hsub : ({h0, h1, h2, h} : Finset (G.halfEdgesAt v)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    · simp only [Finset.mem_singleton]; exact fun hEq ↦ hno.2.2 hEq.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hh2.2.symm, hno.2.1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, hh2.1.symm, hno.1.symm⟩
  -- the other end of `f` is not `v`
  have hother : G.endAt f (Fin.rev j) ≠ v := by
    intro hrev
    rcases hall ⟨(f, Fin.rev j), hrev⟩ with h | h | h
    · have := congrArg (fun h : G.halfEdgesAt v ↦ h.1.1) h; exact hfe this
    · have := congrArg (fun h : G.halfEdgesAt v ↦ h.1.1) h; exact hfe this
    · have := congrArg (fun h : G.halfEdgesAt v ↦ h.1.2) h
      simp only at this
      have hne : ∀ i : Fin 2, Fin.rev i ≠ i := by decide
      exact hne j this
  have hbr := hb f (fun w ↦ decide (w = v)) (by
    intro g hg
    by_cases hge : g = e
    · subst hge; simp [← hv, he]
    · have hgv : ∀ i, G.endAt g i ≠ v := by
        intro i hgi
        rcases hall ⟨(g, i), hgi⟩ with h | h | h
        · exact hge (congrArg (fun h : G.halfEdgesAt v ↦ h.1.1) h)
        · exact hge (congrArg (fun h : G.halfEdgesAt v ↦ h.1.1) h)
        · exact hg (congrArg (fun h : G.halfEdgesAt v ↦ h.1.1) h)
      simp [hgv 0, hgv 1])
  have hc : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hc j with rfl | rfl <;> simp [hfj] at hbr <;> exact hother (by simpa using hbr)

/-! ### The Fano plane -/

/-- The points of `ℤ₂³`. -/
abbrev F8 := ZMod 2 × ZMod 2 × ZMod 2

/-- The seven lines of the Fano plane; `fanoLine 0 = ℓ₀` consists of the points with first
coordinate `0`. -/
def fanoLine : Fin 7 → Finset F8
  | 0 => {(0, 0, 1), (0, 1, 0), (0, 1, 1)}
  | 1 => {(0, 0, 1), (1, 0, 0), (1, 0, 1)}
  | 2 => {(0, 0, 1), (1, 1, 0), (1, 1, 1)}
  | 3 => {(0, 1, 0), (1, 0, 0), (1, 1, 0)}
  | 4 => {(0, 1, 0), (1, 0, 1), (1, 1, 1)}
  | 5 => {(0, 1, 1), (1, 0, 0), (1, 1, 1)}
  | 6 => {(0, 1, 1), (1, 0, 1), (1, 1, 0)}

theorem fanoLine_injective : Function.Injective fanoLine := by decide

theorem card_fanoLines : (Finset.univ.image fanoLine).card = 7 := by
  rw [Finset.card_image_of_injective _ fanoLine_injective]; rfl

private theorem triple_mem_fanoLine' : ∀ a b c : F8, (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a + b + c = 0) →
    ∃ i, fanoLine i = {a, b, c} := by
  decide

theorem triple_mem_fanoLine (a b c : F8) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hs : a + b + c = 0) : ∃ i, fanoLine i = {a, b, c} :=
  triple_mem_fanoLine' a b c ⟨ha, hb, hab, hs⟩

/-- At a vertex whose colours do not form `ℓ₀`, exactly one colour has first coordinate `0`. -/
private theorem one_first_zero' : ∀ a b c : F8, (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a + b + c = 0 ∧
    ({a, b, c} : Finset F8) ≠ fanoLine 0) →
      (if a.1 = 0 then 1 else 0) + ((if b.1 = 0 then 1 else 0) + (if c.1 = 0 then 1 else 0)) =
        (1 : ℕ) := by
  decide

theorem one_first_zero (a b c : F8) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hs : a + b + c = 0) (hl : ({a, b, c} : Finset F8) ≠ fanoLine 0) :
    (if a.1 = 0 then 1 else 0) + ((if b.1 = 0 then 1 else 0) + (if c.1 = 0 then 1 else 0)) =
      (1 : ℕ) :=
  one_first_zero' a b c ⟨ha, hb, hab, hs, hl⟩

/-- The linear map with rows `r₀, r₁, r₂`. -/
def linMap (r₀ r₁ r₂ : F8) : F8 →+ F8 where
  toFun x := (r₀.1 * x.1 + r₀.2.1 * x.2.1 + r₀.2.2 * x.2.2,
    r₁.1 * x.1 + r₁.2.1 * x.2.1 + r₁.2.2 * x.2.2, r₂.1 * x.1 + r₂.2.1 * x.2.1 + r₂.2.2 * x.2.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- Linear automorphisms of `ℤ₂³` moving `fanoLine i` to `ℓ₀`. -/
def normMap : Fin 7 → F8 →+ F8
  | 0 => linMap (1, 0, 0) (0, 0, 1) (0, 1, 0)
  | 1 => linMap (0, 1, 0) (0, 0, 1) (1, 0, 0)
  | 2 => linMap (1, 1, 0) (0, 0, 1) (0, 1, 0)
  | 3 => linMap (0, 0, 1) (0, 1, 0) (1, 0, 0)
  | 4 => linMap (1, 0, 1) (0, 0, 1) (0, 1, 0)
  | 5 => linMap (0, 1, 1) (0, 0, 1) (1, 0, 0)
  | 6 => linMap (1, 1, 1) (0, 0, 1) (0, 1, 0)

theorem normMap_injective : ∀ i, Function.Injective (normMap i) := by decide

theorem normMap_line : ∀ i, (fanoLine i).image (normMap i) = fanoLine 0 := by decide

/-! ### Fano colourings -/

/-- The colours at a vertex. -/
def colourSet {P : Type*} [DecidableEq P] (G : LoopMultigraph V E) (c : E → P) (v : V) :
    Finset P :=
  Finset.univ.image fun h : G.halfEdgesAt v ↦ c h.1.1

/-- The number of lines of the Fano plane used by a Fano colouring. -/
def numLines (G : LoopMultigraph V E) (c : E → F8) : ℕ :=
  (Finset.univ.image (colourSet G c)).card

/-- The colours at a vertex of a cubic graph, as three distinct half-edges. -/
theorem exists_three_halfEdges (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (v : V) : ∃ h₁ h₂ h₃ : G.halfEdgesAt v, h₁ ≠ h₂ ∧ h₁ ≠ h₃ ∧ h₂ ≠ h₃ ∧
      (Finset.univ : Finset (G.halfEdgesAt v)) = {h₁, h₂, h₃} := by
  have hcard : (Finset.univ : Finset (G.halfEdgesAt v)).card = 3 := by
    rw [Finset.card_univ]; exact hcubic v
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := Finset.card_eq_three.mp hcard
  exact ⟨a, b, c, hab, hac, hbc, h⟩

/-- The colours at a vertex of a proper colouring, as a set of three colours. -/
theorem colourSet_eq_triple {A : Type*} [AddCommGroup A] [DecidableEq A]
    (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) {c : E → A}
    (hc : IsProperColouring G c) (v : V) :
    ∃ a b d : A, a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a + b + d = 0 ∧
      colourSet G c v = {a, b, d} := by
  obtain ⟨h₁, h₂, h₃, h12, h13, h23, hu⟩ := exists_three_halfEdges G hcubic v
  have hs := hc.2.1 v
  rw [hu, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton] at hs
  have hi := hc.2.2 v
  refine ⟨c h₁.1.1, c h₂.1.1, c h₃.1.1, hc.1 _, hc.1 _, hc.1 _,
    fun h ↦ h12 (hi _ _ h), fun h ↦ h13 (hi _ _ h), fun h ↦ h23 (hi _ _ h), ?_, ?_⟩
  · rw [← hs, add_assoc]
  · simp only [colourSet, hu, Finset.image_insert, Finset.image_singleton]

/-- The colours at a vertex of a Fano colouring form a line. -/
theorem colourSet_mem_fanoLines (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    {c : E → F8} (hc : IsProperColouring G c) (v : V) :
    colourSet G c v ∈ Finset.univ.image fanoLine := by
  obtain ⟨a, b, d, ha, hb, -, hab, -, -, hs, he⟩ := colourSet_eq_triple G hcubic hc v
  obtain ⟨i, hi⟩ := triple_mem_fanoLine a b d ha hb hab hs
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi, he]⟩

/-- Composing with an injective additive map preserves proper colourings. -/
theorem IsProperColouring.comp {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {G : LoopMultigraph V E} {c : E → A} (hc : IsProperColouring G c) (φ : A →+ B)
    (hφ : Function.Injective φ) : IsProperColouring G (fun e ↦ φ (c e)) := by
  refine ⟨fun e h ↦ hc.1 e (hφ (h.trans (map_zero φ).symm)), fun v ↦ ?_,
    fun v h₁ h₂ h ↦ hc.2.2 v h₁ h₂ (hφ h)⟩
  rw [← map_sum, hc.2.1 v, map_zero]

/-- A Fano colouring using at most six lines can be normalised so that `ℓ₀` is unused. -/
theorem exists_normalised_fano (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    {c : E → F8} (hc : IsProperColouring G c) (h6 : numLines G c ≤ 6) :
    ∃ c' : E → F8, IsProperColouring G c' ∧ ∀ v, colourSet G c' v ≠ fanoLine 0 := by
  classical
  have hsub : Finset.univ.image (colourSet G c) ⊆ Finset.univ.image fanoLine := by
    intro t ht
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
    exact colourSet_mem_fanoLines G hcubic hc v
  have hlt : (Finset.univ.image (colourSet G c)).card < (Finset.univ.image fanoLine).card := by
    rw [card_fanoLines]; unfold numLines at h6; omega
  obtain ⟨ℓ, hℓ, hℓn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hℓ
  refine ⟨fun e ↦ normMap i (c e), hc.comp (normMap i) (normMap_injective i), fun v hv ↦ ?_⟩
  apply hℓn
  refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
  have himg : (colourSet G c v).image (normMap i) = (fanoLine i).image (normMap i) := by
    rw [normMap_line, ← hv, colourSet, colourSet, Finset.image_image]; rfl
  exact Finset.image_injective (normMap_injective i) himg

/-- The edges whose colour has first coordinate `0` form a `1`-factor (proof of Lemma 2.1). -/
theorem degreeIn_firstZero (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    {c : E → F8} (hc : IsProperColouring G c) (h0 : ∀ v, colourSet G c v ≠ fanoLine 0)
    (v : V) : G.degreeIn (Finset.univ.filter fun e ↦ (c e).1 = 0) v = 1 := by
  classical
  obtain ⟨h₁, h₂, h₃, h12, h13, h23, hu⟩ := exists_three_halfEdges G hcubic v
  have hcases : ∀ x, x = h₁ ∨ x = h₂ ∨ x = h₃ := by
    intro x
    have : x ∈ (Finset.univ : Finset (G.halfEdgesAt v)) := Finset.mem_univ x
    rw [hu] at this
    simpa using this
  rw [degreeIn_eq_card_halfEdges (H := G), card_filter_of_three h₁ h₂ h₃ h12 h13 h23 hcases]
  have hs := hc.2.1 v
  rw [hu, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton] at hs
  have hi := hc.2.2 v
  have key := one_first_zero (c h₁.1.1) (c h₂.1.1) (c h₃.1.1) (hc.1 _) (hc.1 _)
    (fun h ↦ h12 (hi _ _ h)) (by rw [← hs, add_assoc]) (by
      intro heq
      apply h0 v
      rw [← heq]
      simp only [colourSet, hu, Finset.image_insert, Finset.image_singleton])
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using key

/-! ### Degrees in the quotient graph -/

theorem pdeg_qEnds (G : LoopMultigraph V E) (M S : Finset E) (C : Circ G M) :
    pdeg (qEnds G M) S C = (qdeg G M S C : ZMod 2) := by
  rw [pdeg, qdeg, ← Finset.sum_product', Finset.sum_boole]

theorem pdeg_sdiff_add {W : Type*} [DecidableEq W] (ends : E → Fin 2 → W) {Z S : Finset E}
    (hZ : Z ⊆ S) (w : W) : pdeg ends (S \ Z) w + pdeg ends Z w = pdeg ends S w := by
  rw [pdeg, pdeg, pdeg, Finset.sum_sdiff hZ]

theorem natCast_zmod2_eq_ite (n : ℕ) : (n : ZMod 2) = if Odd n then 1 else 0 := by
  by_cases h : Odd n
  · rw [ite_eq_left h]; exact (ZMod.natCast_eq_one_iff_odd).mpr h
  · rw [ite_eq_right h]; exact (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp h)

theorem card_filter_zero_cast {s : Finset V} {y : V → ZMod 2} (h : ∑ v ∈ s, y v = 0) :
    ((s.filter fun v ↦ y v = 0).card : ZMod 2) = s.card := by
  have hz : ∀ a : ZMod 2, a = if a = 0 then 0 else 1 := by decide
  have h' : ((s.filter fun v ↦ ¬ y v = 0).card : ZMod 2) = 0 := by
    calc ((s.filter fun v ↦ ¬ y v = 0).card : ZMod 2)
        = ∑ v ∈ s, (if y v = 0 then (0 : ZMod 2) else 1) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
      _ = ∑ v ∈ s, y v := Finset.sum_congr rfl (fun v _ ↦ (hz (y v)).symm)
      _ = 0 := h
  conv_rhs => rw [← Finset.card_filter_add_card_filter_not (s := s) (fun v ↦ y v = 0)]
  rw [Nat.cast_add, h', add_zero]

namespace Frame

variable {G : LoopMultigraph V E} {M : Finset E} (Fr : Frame G M)

theorem sum_fibre_symm {A : Type*} [AddCommMonoid A] (g : V → A) (C : Circ G M) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C), g (Fr.nx.symm v) =
      ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C), g v := by
  apply Finset.sum_nbij' (fun v ↦ Fr.nx.symm v) (fun v ↦ Fr.nx v)
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [Fr.circ_symm, hv]
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [Fr.circ_nx, hv]
  · intro v _; simp
  · intro v _; simp
  · intro v _; rfl

/-- The colours at a vertex of a proper colouring, read off the frame. -/
theorem sum_three {A : Type*} [AddCommGroup A] {c : E → A} (hc : IsProperColouring G c)
    (v : V) : c (Fr.outE v) + c (Fr.outE (Fr.nx.symm v)) + c (Fr.mE v) = 0 := by
  have hs := hc.2.1 v
  rw [Fr.univ_halfEdgesAt v, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    ← add_assoc] at hs
  · exact hs
  · simp only [Finset.mem_singleton]; exact Fr.hIn_ne_hM v
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Fr.hOut_ne_hIn v, Fr.hOut_ne_hM v⟩

/-- In characteristic two, the colours of `M` sum to zero along every circuit of `F`. -/
theorem sum_fibre_mE {c : E → F8} (hc : IsProperColouring G c) (C : Circ G M) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C), c (Fr.mE v) = 0 := by
  have h := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ.filter
    (fun v ↦ circ G M v = C)) ↦ Fr.sum_three hc v)
  rw [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fr.sum_fibre_symm (fun v ↦ c (Fr.outE v))] at h
  have h2 : ∀ x : F8, x + x = 0 := by decide
  rw [h2, zero_add] at h
  exact h

end Frame

/-- Edges of `M` whose colours have a coordinate `0` form a parity subgraph of `Q`. -/
theorem pdeg_coord {G : LoopMultigraph V E} {M : Finset E} (Fr : Frame G M) {c : E → F8} (hc : IsProperColouring G c) (p : F8 →+ ZMod 2)
    (C : Circ G M) :
    pdeg (qEnds G M) (M.filter fun e ↦ p (c e) = 0) C = pdeg (qEnds G M) M C := by
  rw [pdeg_qEnds, pdeg_qEnds, qdeg, qdeg]
  have h1 := Fr.card_halfEdges_eq (M.filter fun e ↦ p (c e) = 0) (Finset.filter_subset _ _)
    (fun v ↦ circ G M v = C)
  have h2 := Fr.card_halfEdges_eq M (subset_refl _) (fun v ↦ circ G M v = C)
  erw [h1, h2]
  have hsum : ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C), p (c (Fr.mE v)) = 0 := by
    rw [← map_sum, Fr.sum_fibre_mE hc C, map_zero]
  have := card_filter_zero_cast hsum
  rw [Finset.filter_filter] at this
  convert this using 3
  · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fr.mE_mem v]
  · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fr.mE_mem v, and_true]

/-- The projections to the second and third coordinates. -/
def proj₂ : F8 →+ ZMod 2 := (AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)

/-- The projection to the third coordinate. -/
def proj₃ : F8 →+ ZMod 2 := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)

/-- **Lemma 2.1 (starting data)**, from a Fano colouring using at most six lines. -/
theorem startingData_of_fano (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    {c : E → F8} (hc : IsProperColouring G c) (h6 : numLines G c ≤ 6) :
    ∃ M : Finset E, (∀ v, G.degreeIn M v = 1) ∧ ∃ U ⊆ M, IsAcyclicFor (qEnds G M) U ∧
      (∀ C, Even (qdeg G M (M \ U) C)) ∧
      ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
        Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card := by
  classical
  obtain ⟨c', hc', h0⟩ := exists_normalised_fano G hcubic hc h6
  set M : Finset E := Finset.univ.filter fun e ↦ (c' e).1 = 0 with hMdef
  have hM : ∀ v, G.degreeIn M v = 1 := degreeIn_firstZero G hcubic hc' h0
  obtain ⟨Fr⟩ := exists_frame G hcubic M hM
  set W₂ := M.filter fun e ↦ proj₂ (c' e) = 0 with hW₂
  set W₃ := M.filter fun e ↦ proj₃ (c' e) = 0 with hW₃
  have hdisj : ∀ e ∈ W₂, e ∉ W₃ := by
    intro e h2 h3
    simp only [hW₂, hW₃, hMdef, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
    apply hc'.1 e
    have : c' e = ((c' e).1, (c' e).2.1, (c' e).2.2) := rfl
    have e2 : (c' e).2.1 = 0 := h2.2
    have e3 : (c' e).2.2 = 0 := h3.2
    rw [this, h2.1, e2, e3]
    rfl
  set P := W₂.powerset.filter fun U ↦ ∀ C, pdeg (qEnds G M) U C = pdeg (qEnds G M) M C
  have hW₂P : W₂ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, pdeg_coord Fr hc' _⟩
  obtain ⟨U, hUP, hmin⟩ := Finset.exists_min_image P Finset.card ⟨W₂, hW₂P⟩
  obtain ⟨hUW, hUpar⟩ := Finset.mem_filter.mp hUP
  have hUW₂ : U ⊆ W₂ := Finset.mem_powerset.mp hUW
  have hUM : U ⊆ M := hUW₂.trans (Finset.filter_subset _ _)
  refine ⟨M, hM, U, hUM, ?_, ?_, ?_⟩
  · -- `U` has no circuit
    intro Z hZ hne hev
    have hmem : U \ Z ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hUW₂),
        fun C ↦ ?_⟩
      have := pdeg_sdiff_add (qEnds G M) hZ C
      rw [hev C, add_zero] at this
      rw [this, hUpar C]
    have hlt : (U \ Z).card < U.card := Finset.card_lt_card (Finset.sdiff_ssubset hZ hne)
    have := hmin _ hmem
    omega
  · -- (i)
    intro C
    apply (ZMod.natCast_eq_zero_iff_even).mp
    rw [← pdeg_qEnds]
    have := pdeg_sdiff_add (qEnds G M) hUM C
    rw [hUpar C] at this
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc pdeg (qEnds G M) (M \ U) C
        = pdeg (qEnds G M) (M \ U) C + pdeg (qEnds G M) M C + pdeg (qEnds G M) M C := by
          rw [add_assoc, h2, add_zero]
      _ = 0 := by rw [this, h2]
  · -- (ii)
    intro Z hZ
    apply (ZMod.natCast_eq_zero_iff_even).mp
    have hW₃R : ∀ e ∈ W₃, e ∈ M \ U := by
      intro e he
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, fun hU ↦ ?_⟩
      exact hdisj e (hUW₂ hU) he
    have hzero : ∑ C ∈ Z, pdeg (qEnds G M) W₃ C = 0 := by
      simp only [pdeg]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.sum_comm, Fin.sum_univ_two, Finset.sum_ite_eq, Finset.sum_ite_eq]
      have := hZ e (hW₃R e he)
      by_cases h : qEnds G M e 0 ∈ Z
      · rw [ite_eq_left h, ite_eq_left (this.mp h)]; decide
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (this.mpr h')), add_zero]
    have hpar : ∀ C, pdeg (qEnds G M) W₃ C = pdeg (qEnds G M) U C := by
      intro C; rw [pdeg_coord Fr hc', hUpar C]
    rw [Finset.sum_congr rfl (fun C _ ↦ hpar C)] at hzero
    rw [← hzero, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro C _
    rw [pdeg_qEnds, natCast_zmod2_eq_ite (qdeg G M U C), Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]

end GraphPuzzles.GroupColourings
