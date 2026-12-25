module

public import GraphPuzzles.Graph.Model
public import GraphPuzzles.SixPoles.Words

@[expose] public section

/-!
# Ordered cubic poles inside a multigraph

An ordered `k`-pole is described inside an ambient loop multigraph `H`: a set `Es` of pole
edges, a set `inner` of ordinary vertices (all three half-edges of an inner vertex are pole
edges) and `k` terminal vertices `term t`.  Each terminal carries at most one half-edge of a pole
edge; a terminal without one is a *dead* slot and reads the colour `0` in boundary words.  A
free edge is a pole edge joining two terminals.

A colouring is a proper `3`-edge-colouring of the pole edges; it is `0` off `Es`, so the
colourings form a finite set.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The reversed half-edge: the other numbered end of the same edge. -/
def rv (d : HalfEdge E) : HalfEdge E := (d.1, Fin.rev d.2)

@[simp] theorem rv_rv (d : HalfEdge E) : rv (rv d) = d := by
  simp [rv]

@[simp] theorem rv_fst (d : HalfEdge E) : (rv d).1 = d.1 := rfl

theorem rv_ne (d : HalfEdge E) : rv d ≠ d := by
  intro h
  have h2 := congrArg Prod.snd h
  have : ∀ i : Fin 2, Fin.rev i ≠ i := by decide
  exact this d.2 h2

theorem rv_injective : Function.Injective (rv : HalfEdge E → HalfEdge E) := by
  intro d d' h
  rw [← rv_rv d, h, rv_rv]

/-- Two half-edges of the same edge are equal or reverse. -/
theorem eq_or_eq_rv {d d' : HalfEdge E} (h : d'.1 = d.1) : d' = d ∨ d' = rv d := by
  obtain ⟨e, i⟩ := d
  obtain ⟨e', i'⟩ := d'
  simp only at h
  subst h
  have : ∀ a b : Fin 2, a = b ∨ a = Fin.rev b := by decide
  rcases this i' i with h | h
  · left; rw [h]
  · right; rw [h]; rfl

/-- An ordered cubic `k`-pole inside `H`. -/
structure Pole (H : LoopMultigraph V E) (k : ℕ) where
  /-- The pole edges. -/
  Es : Finset E
  /-- The ordinary vertices. -/
  inner : Finset V
  /-- The terminal vertices, in boundary order. -/
  term : Fin k → V
  term_injective : Function.Injective term
  term_not_inner : ∀ t, term t ∉ inner
  /-- Every end of a pole edge is an ordinary vertex or a terminal. -/
  ends_mem : ∀ e ∈ Es, ∀ i, H.endAt e i ∈ inner ∨ ∃ t, H.endAt e i = term t
  inner_cubic : ∀ v ∈ inner, H.degree v = 3
  /-- All half-edges at an ordinary vertex are pole edges. -/
  inner_closed : ∀ d : HalfEdge E, H.vertex d ∈ inner → d.1 ∈ Es
  /-- A terminal carries at most one half-edge of a pole edge. -/
  term_unique : ∀ t (d d' : HalfEdge E), H.vertex d = term t → d.1 ∈ Es →
    H.vertex d' = term t → d'.1 ∈ Es → d = d'

namespace Pole

variable {H : LoopMultigraph V E} {k : ℕ} (P : Pole H k)

/-- A terminal carrying a pole edge. -/
def Live (t : Fin k) : Prop := ∃ d : HalfEdge E, H.vertex d = P.term t ∧ d.1 ∈ P.Es

open Classical in
/-- The half-edge at a live terminal. -/
noncomputable def termHalf {t : Fin k} (h : P.Live t) : HalfEdge E := h.choose

theorem termHalf_vertex {t : Fin k} (h : P.Live t) : H.vertex (P.termHalf h) = P.term t :=
  h.choose_spec.1

theorem termHalf_mem {t : Fin k} (h : P.Live t) : (P.termHalf h).1 ∈ P.Es :=
  h.choose_spec.2

theorem eq_termHalf {t : Fin k} (h : P.Live t) {d : HalfEdge E} (hd : H.vertex d = P.term t)
    (he : d.1 ∈ P.Es) : d = P.termHalf h :=
  P.term_unique t d _ hd he (P.termHalf_vertex h) (P.termHalf_mem h)

/-- A proper colouring of the pole edges, zero off the pole. -/
def IsColouring (g : E → Color) : Prop :=
  (∀ e ∈ P.Es, g e ≠ 0) ∧ (∀ e, e ∉ P.Es → g e = 0) ∧
  ∀ d d' : HalfEdge E, H.vertex d ∈ P.inner → H.vertex d' = H.vertex d → g d.1 = g d'.1 → d = d'

open Classical in
/-- The boundary word of a colouring; dead terminals read `0`. -/
noncomputable def bd (g : E → Color) : Word k :=
  fun t ↦ if h : P.Live t then g (P.termHalf h).1 else 0

theorem bd_of_live {g : E → Color} {t : Fin k} (h : P.Live t) : P.bd g t = g (P.termHalf h).1 := by
  simp [bd, h]

theorem bd_of_not_live {g : E → Color} {t : Fin k} (h : ¬ P.Live t) : P.bd g t = 0 := by
  simp [bd, h]

theorem bd_eq {g : E → Color} {t : Fin k} {d : HalfEdge E} (hd : H.vertex d = P.term t)
    (he : d.1 ∈ P.Es) : P.bd g t = g d.1 := by
  have hl : P.Live t := ⟨d, hd, he⟩
  rw [P.bd_of_live hl, ← P.eq_termHalf hl hd he]

/-! ## The local structure of a colouring at an ordinary vertex -/

variable {P}

/-- At an ordinary vertex every nonzero colour occurs on some half-edge. -/
theorem IsColouring.exists_half {g : E → Color} (hg : P.IsColouring g) {v : V} (hv : v ∈ P.inner)
    {c : Color} (hc : c ≠ 0) : ∃ d : HalfEdge E, H.vertex d = v ∧ g d.1 = c := by
  let φ : H.halfEdgesAt v → {c : Color // c ≠ 0} := fun x ↦
    ⟨g x.1.1, hg.1 _ (P.inner_closed x.1 (by rw [x.2]; exact hv))⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    have hv' : H.vertex x.1 ∈ P.inner := by rw [x.2]; exact hv
    exact Subtype.ext (hg.2.2 x.1 y.1 hv' (by rw [x.2, y.2]) h)
  have hcard : Fintype.card {c : Color // c ≠ 0} = Fintype.card (H.halfEdgesAt v) := by
    rw [show Fintype.card (H.halfEdgesAt v) = H.degree v from rfl, P.inner_cubic v hv]
    decide
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard.symm⟩
  obtain ⟨x, hx⟩ := hbij.2 ⟨c, hc⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- The three colours at an ordinary vertex sum to zero. -/
theorem IsColouring.sum_at_inner {g : E → Color} (hg : P.IsColouring g) {v : V}
    (hv : v ∈ P.inner) : ∑ x : H.halfEdgesAt v, g x.1.1 = 0 := by
  let φ : H.halfEdgesAt v → {c : Color // c ≠ 0} := fun x ↦
    ⟨g x.1.1, hg.1 _ (P.inner_closed x.1 (by rw [x.2]; exact hv))⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    have hv' : H.vertex x.1 ∈ P.inner := by rw [x.2]; exact hv
    exact Subtype.ext (hg.2.2 x.1 y.1 hv' (by rw [x.2, y.2]) h)
  have hcard : Fintype.card {c : Color // c ≠ 0} = Fintype.card (H.halfEdgesAt v) := by
    rw [show Fintype.card (H.halfEdgesAt v) = H.degree v from rfl, P.inner_cubic v hv]
    decide
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard.symm⟩
  have h := Fintype.sum_bijective φ hbij (fun x ↦ g x.1.1) (fun c ↦ c.1) (fun x ↦ rfl)
  rw [h]
  decide

/-! ## Global colour permutations of colourings -/

theorem IsColouring.permute {g : E → Color} (hg : P.IsColouring g) (s : Fin 6) :
    P.IsColouring (fun e ↦ SixPoles.cperm s (g e)) := by
  refine ⟨fun e he ↦ cperm_ne_zero (hg.1 e he), fun e he ↦ ?_, ?_⟩
  · show SixPoles.cperm s (g e) = 0
    rw [hg.2.1 e he, cperm_zero]
  intro d d' hd hdd' h
  exact hg.2.2 d d' hd hdd' (cperm_injective s h)

theorem bd_cperm (g : E → Color) (s : Fin 6) :
    P.bd (fun e ↦ cperm s (g e)) = act s (P.bd g) := by
  funext t
  by_cases h : P.Live t
  · simp [bd, h, act]
  · simp [bd, h, act, cperm_zero]

/-! ## The parity lemma -/

/-- The boundary colours of a colouring sum to zero in `F₂²`. -/
theorem IsColouring.sum_bd {g : E → Color} (hg : P.IsColouring g) : ∑ t, P.bd g t = 0 := by
  classical
  -- Sum of `g` over all half-edges of pole edges.
  let D : Finset (HalfEdge E) := (P.Es ×ˢ Finset.univ)
  have htot : ∑ d ∈ D, g d.1 = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Fin.sum_univ_two]
    exact color_add_self (g e)
  -- Split `D` into half-edges at ordinary vertices and at terminals.
  have hsplit : ∑ d ∈ D, g d.1 =
      ∑ d ∈ D.filter (fun d ↦ H.vertex d ∈ P.inner), g d.1 +
        ∑ d ∈ D.filter (fun d ↦ H.vertex d ∉ P.inner), g d.1 :=
    (Finset.sum_filter_add_sum_filter_not D _ _).symm
  have hinner : ∑ d ∈ D.filter (fun d ↦ H.vertex d ∈ P.inner), g d.1 = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : HalfEdge E ↦ H.vertex d)
      (t := P.inner) (fun d hd ↦ (Finset.mem_filter.mp hd).2)]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [← hg.sum_at_inner hv]
    refine Finset.sum_bij (fun d hd ↦ ⟨d, (Finset.mem_filter.mp hd).2⟩) ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_univ _
    · intro d _ d' _ h; exact congrArg Subtype.val h
    · intro x _
      refine ⟨x.1, ?_, rfl⟩
      have hx : H.vertex x.1 ∈ P.inner := by rw [x.2]; exact hv
      simp only [Finset.mem_filter, D, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨⟨P.inner_closed x.1 hx, hx⟩, x.2⟩
    · intro d _; rfl
  have hterm : ∑ d ∈ D.filter (fun d ↦ H.vertex d ∉ P.inner), g d.1 = ∑ t, P.bd g t := by
    have hU : D.filter (fun d ↦ H.vertex d ∉ P.inner) =
        Finset.univ.biUnion (fun t ↦ D.filter (fun d ↦ H.vertex d = P.term t)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hdD, hd⟩
        have hdD' := hdD
        simp only [D, Finset.mem_product, Finset.mem_univ, and_true] at hdD'
        rcases P.ends_mem d.1 hdD' d.2 with h | ⟨t, ht⟩
        · exact absurd h hd
        · exact ⟨t, hdD, ht⟩
      · rintro ⟨t, hdD, ht⟩
        refine ⟨hdD, ?_⟩
        rw [ht]
        exact P.term_not_inner t
    rw [hU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hl : P.Live t
      · rw [P.bd_of_live hl]
        refine Finset.sum_eq_single_of_mem (P.termHalf hl) ?_ ?_
        · simp only [Finset.mem_filter, D, Finset.mem_product, Finset.mem_univ, and_true]
          exact ⟨P.termHalf_mem hl, P.termHalf_vertex hl⟩
        · intro d hd hne
          exfalso
          simp only [Finset.mem_filter, D, Finset.mem_product, Finset.mem_univ, and_true] at hd
          exact hne (P.eq_termHalf hl hd.2 hd.1)
      · rw [P.bd_of_not_live hl]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        exfalso
        simp only [Finset.mem_filter, D, Finset.mem_product, Finset.mem_univ, and_true] at hd
        exact hl ⟨d, hd.2, hd.1⟩
    · intro t _ t' _ htt'
      refine Finset.disjoint_left.mpr fun d hd hd' ↦ htt' ?_
      simp only [Finset.mem_filter] at hd hd'
      exact P.term_injective (hd.2.symm.trans hd'.2)
  rw [← hterm]
  have := htot
  rw [hsplit, hinner, zero_add] at this
  exact this

end Pole
end SixPoles
end GraphPuzzles
