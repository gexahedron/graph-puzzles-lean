module

public import GraphPuzzles.SixPoles.Colourings
public import GraphPuzzles.DefectThree.StrongFive

@[expose] public section

/-!
# Six-cycles, their chords and their exterior poles

A six-cycle `C` of a cubic loopless multigraph has, at each vertex `vᵢ`, a third half-edge
besides its two cycle half-edges.  Its far end is either outside `C` (a spoke) or another cycle
vertex `v_{μ i}` (a chord, possibly parallel to a cycle edge).  The chords define an involution
`μ` of the positions.  Deleting the cycle edges and the chords leaves the *exterior pole*, an
ordered `6`-pole whose terminals are the cycle vertices; its dead slots are exactly the chord
positions.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A six-cycle `v₀ v₁ … v₅` of `H`: the edge `h i` has the end `o i` at `v i` and the other end
at `v (i + 1)`. -/
structure SixCycle (H : LoopMultigraph V E) where
  v : Fin 6 → V
  h : Fin 6 → E
  o : Fin 6 → Fin 2
  v_injective : Function.Injective v
  h_start : ∀ i, H.endAt (h i) (o i) = v i
  h_finish : ∀ i, H.endAt (h i) (Fin.rev (o i)) = v (i + 1)

/-- In a type with three elements, two distinct elements determine the third. -/
theorem card_three_third {α : Type*} [Fintype α] [DecidableEq α] (h3 : Fintype.card α = 3)
    {x y : α} (hxy : x ≠ y) : ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ w, w ≠ x → w ≠ y → w = z := by
  have hcard : (Finset.univ \ {x, y}).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, y} : Finset α))
    rw [Finset.card_pair hxy, Finset.card_univ, h3] at this
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ w, w ≠ x → w ≠ y → w ∈ Finset.univ \ {x, y} := by
    intro w hwx hwy
    simp [hwx, hwy]
  have hz' : z ∈ Finset.univ \ {x, y} := by rw [hz]; exact Finset.mem_singleton_self z
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hz'
  refine ⟨z, hz'.1, hz'.2, fun w hwx hwy ↦ ?_⟩
  have := hmem w hwx hwy
  rw [hz] at this
  exact Finset.mem_singleton.mp this

private theorem fin2_eq_or_rev (a b : Fin 2) : a = b ∨ a = Fin.rev b := by revert a b; decide

namespace SixCycle

variable {H : LoopMultigraph V E} (C : SixCycle H)

/-- The vertex set of the cycle. -/
def vset : Finset V := Finset.univ.image C.v

theorem mem_vset {w : V} : w ∈ C.vset ↔ ∃ i, C.v i = w := by
  simp [vset]

theorem v_mem_vset (i : Fin 6) : C.v i ∈ C.vset := C.mem_vset.mpr ⟨i, rfl⟩

/-- The half-edge of `h i` at `v i`. -/
def fwd (i : Fin 6) : HalfEdge E := (C.h i, C.o i)

/-- The half-edge of `h (i - 1)` at `v i`. -/
def bwd (i : Fin 6) : HalfEdge E := (C.h (i - 1), Fin.rev (C.o (i - 1)))

theorem fwd_vertex (i : Fin 6) : H.vertex (C.fwd i) = C.v i := C.h_start i

theorem bwd_vertex (i : Fin 6) : H.vertex (C.bwd i) = C.v i := by
  have := C.h_finish (i - 1)
  rwa [sub_add_cancel] at this

theorem h_injective : Function.Injective C.h := by
  intro i j hij
  rcases fin2_eq_or_rev (C.o i) (C.o j) with ho | ho
  · apply C.v_injective
    rw [← C.h_start i, ← C.h_start j, hij, ho]
  · exfalso
    have h1 : C.v i = C.v (j + 1) := by
      rw [← C.h_start i, ← C.h_finish j, hij, ho]
    have h2 : C.v (i + 1) = C.v j := by
      rw [← C.h_finish i, ← C.h_start j, hij, ho, Fin.rev_rev]
    have e1 := C.v_injective h1
    have e2 := C.v_injective h2
    subst e1
    have : ∀ j : Fin 6, j + 1 + 1 ≠ j := by decide
    exact this j e2

/-- Both ends of a cycle edge are cycle vertices. -/
theorem h_end_mem (m : Fin 6) (k : Fin 2) : H.endAt (C.h m) k ∈ C.vset := by
  rcases fin2_eq_or_rev k (C.o m) with rfl | rfl
  · rw [C.h_start]; exact C.v_mem_vset m
  · rw [C.h_finish]; exact C.v_mem_vset _

theorem fwd_ne_bwd (i : Fin 6) : C.fwd i ≠ C.bwd i := by
  intro h
  have := C.h_injective (congrArg Prod.fst h)
  have h' : ∀ i : Fin 6, i ≠ i - 1 := by decide
  exact h' i this

/-- A half-edge of a cycle edge at `v i` is `fwd i` or `bwd i`. -/
theorem eq_fwd_or_bwd {i m : Fin 6} {d : HalfEdge E} (hd : H.vertex d = C.v i)
    (hm : d.1 = C.h m) : d = C.fwd i ∨ d = C.bwd i := by
  obtain ⟨e, k⟩ := d
  simp only at hm
  subst hm
  change H.endAt (C.h m) k = C.v i at hd
  rcases fin2_eq_or_rev k (C.o m) with rfl | rfl
  · left
    rw [C.h_start] at hd
    have := C.v_injective hd
    subst this
    rfl
  · right
    rw [C.h_finish] at hd
    have := C.v_injective hd
    subst this
    simp [bwd]

variable {C}
variable (hc : ∀ w, H.degree w = 3)
include hc

theorem exists_third (i : Fin 6) :
    ∃ d : HalfEdge E, H.vertex d = C.v i ∧ d ≠ C.fwd i ∧ d ≠ C.bwd i ∧
      ∀ d' : HalfEdge E, H.vertex d' = C.v i → d' ≠ C.fwd i → d' ≠ C.bwd i → d' = d := by
  classical
  have h3 : Fintype.card (H.halfEdgesAt (C.v i)) = 3 := hc (C.v i)
  let x : H.halfEdgesAt (C.v i) := ⟨C.fwd i, C.fwd_vertex i⟩
  let y : H.halfEdgesAt (C.v i) := ⟨C.bwd i, C.bwd_vertex i⟩
  have hxy : x ≠ y := fun h ↦ C.fwd_ne_bwd i (congrArg Subtype.val h)
  obtain ⟨z, hzx, hzy, hz⟩ := card_three_third h3 hxy
  refine ⟨z.1, z.2, fun h ↦ hzx (Subtype.ext h), fun h ↦ hzy (Subtype.ext h), ?_⟩
  intro d' hd' hx hy
  have := hz ⟨d', hd'⟩ (fun h ↦ hx (congrArg Subtype.val h)) (fun h ↦ hy (congrArg Subtype.val h))
  exact congrArg Subtype.val this

variable (C) in
/-- The third half-edge at `v i`. -/
noncomputable def third (i : Fin 6) : HalfEdge E := (exists_third (C := C) hc i).choose

theorem third_vertex (i : Fin 6) : H.vertex (C.third hc i) = C.v i :=
  (exists_third (C := C) hc i).choose_spec.1

theorem third_ne_fwd (i : Fin 6) : C.third hc i ≠ C.fwd i :=
  (exists_third (C := C) hc i).choose_spec.2.1

theorem third_ne_bwd (i : Fin 6) : C.third hc i ≠ C.bwd i :=
  (exists_third (C := C) hc i).choose_spec.2.2.1

theorem eq_third {i : Fin 6} {d : HalfEdge E} (hd : H.vertex d = C.v i) (hf : d ≠ C.fwd i)
    (hb : d ≠ C.bwd i) : d = C.third hc i :=
  (exists_third (C := C) hc i).choose_spec.2.2.2 d hd hf hb

/-- Every half-edge at `v i` is `fwd i`, `bwd i` or the third one. -/
theorem half_cases {i : Fin 6} {d : HalfEdge E} (hd : H.vertex d = C.v i) :
    d = C.fwd i ∨ d = C.bwd i ∨ d = C.third hc i := by
  by_cases hf : d = C.fwd i
  · exact Or.inl hf
  by_cases hb : d = C.bwd i
  · exact Or.inr (Or.inl hb)
  exact Or.inr (Or.inr (eq_third hc hd hf hb))

/-- The third half-edge is not on a cycle edge. -/
theorem third_edge_ne (i m : Fin 6) : (C.third hc i).1 ≠ C.h m := by
  intro hm
  rcases C.eq_fwd_or_bwd (third_vertex hc i) hm with h | h
  · exact third_ne_fwd hc i h
  · exact third_ne_bwd hc i h

/-- A half-edge at `v i` not on a cycle edge is the third half-edge. -/
theorem eq_third_of_not_h {i : Fin 6} {d : HalfEdge E} (hd : H.vertex d = C.v i)
    (hm : ∀ m, d.1 ≠ C.h m) : d = C.third hc i := by
  refine eq_third hc hd (fun h ↦ hm i ?_) (fun h ↦ hm (i - 1) ?_)
  · rw [h]; rfl
  · rw [h]; rfl

/-- The far end of the third half-edge at `v i`. -/
theorem third_rv_eq {i j : Fin 6} (hj : H.vertex (rv (C.third hc i)) = C.v j) :
    C.third hc j = rv (C.third hc i) := by
  refine (eq_third_of_not_h hc hj fun m ↦ ?_).symm
  exact third_edge_ne hc i m

variable (C) in
open Classical in
/-- The chord involution: `μ i = j` if the third half-edge at `v i` ends at `v j`. -/
noncomputable def chord (i : Fin 6) : Fin 6 :=
  if h : ∃ j, H.vertex (rv (C.third hc i)) = C.v j then h.choose else i

theorem chord_spec {i : Fin 6} (h : ∃ j, H.vertex (rv (C.third hc i)) = C.v j) :
    H.vertex (rv (C.third hc i)) = C.v (C.chord hc i) := by
  unfold chord
  rw [dite_eq_left h]
  exact h.choose_spec

theorem chord_of_not {i : Fin 6} (h : ¬ ∃ j, H.vertex (rv (C.third hc i)) = C.v j) :
    C.chord hc i = i := by
  unfold chord
  rw [dite_eq_right h]

variable (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1)
include hl

private theorem vertex_rv_ne (d : HalfEdge E) : H.vertex (rv d) ≠ H.vertex d := by
  obtain ⟨e, k⟩ := d
  change H.endAt e (Fin.rev k) ≠ H.endAt e k
  rcases fin2_eq_or_rev k 0 with rfl | rfl
  · exact (hl e).symm
  · exact hl e

theorem chord_involutive (i : Fin 6) : C.chord hc (C.chord hc i) = i := by
  by_cases h : ∃ j, H.vertex (rv (C.third hc i)) = C.v j
  · have hs := chord_spec hc h
    have ht := third_rv_eq hc hs
    have h' : ∃ j, H.vertex (rv (C.third hc (C.chord hc i))) = C.v j :=
      ⟨i, by rw [ht, rv_rv, third_vertex]⟩
    have hs' := chord_spec hc h'
    rw [ht, rv_rv, third_vertex] at hs'
    exact (C.v_injective hs').symm
  · rw [chord_of_not hc h, chord_of_not hc h]

theorem chord_eq_self_iff (i : Fin 6) :
    C.chord hc i = i ↔ H.vertex (rv (C.third hc i)) ∉ C.vset := by
  constructor
  · intro heq hmem
    obtain ⟨j, hj⟩ := C.mem_vset.mp hmem
    have hs := chord_spec hc ⟨j, hj.symm⟩
    rw [heq, ← third_vertex hc i] at hs
    exact vertex_rv_ne hc hl _ hs
  · intro hn
    refine chord_of_not hc fun ⟨j, hj⟩ ↦ hn ?_
    rw [hj]; exact C.v_mem_vset j

omit hl in
/-- An edge with both ends on the cycle is a cycle edge or a chord. -/
theorem edge_cases {e : E} (he : ∀ k, H.endAt e k ∈ C.vset) :
    (∃ m, C.h m = e) ∨ ∃ i, (C.third hc i).1 = e ∧ H.vertex (rv (C.third hc i)) ∈ C.vset := by
  obtain ⟨i, hi⟩ := C.mem_vset.mp (he 0)
  have hd : H.vertex ((e, 0) : HalfEdge E) = C.v i := hi.symm
  rcases half_cases hc hd with h | h | h
  · exact Or.inl ⟨i, (congrArg Prod.fst h).symm⟩
  · exact Or.inl ⟨i - 1, (congrArg Prod.fst h).symm⟩
  · refine Or.inr ⟨i, (congrArg Prod.fst h).symm, ?_⟩
    rw [← h]
    exact he 1

/-! ## The exterior pole -/

variable (C) in
/-- The exterior pole of the six-cycle: the edges with an end off the cycle, the vertices off
the cycle, and the cycle vertices as terminals. -/
noncomputable def ext : Pole H 6 where
  Es := Finset.univ.filter fun e ↦ ∃ k, H.endAt e k ∉ C.vset
  inner := Finset.univ.filter (· ∉ C.vset)
  term := C.v
  term_injective := C.v_injective
  term_not_inner t := by simp [C.v_mem_vset t]
  ends_mem e _ k := by
    by_cases h : H.endAt e k ∈ C.vset
    · obtain ⟨t, ht⟩ := C.mem_vset.mp h
      exact Or.inr ⟨t, ht.symm⟩
    · exact Or.inl (by simpa using h)
  inner_cubic w _ := hc w
  inner_closed d hd := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨d.2, hd⟩
  term_unique t d d' hd hdE hd' hd'E := by
    have hnot : ∀ x : HalfEdge E, H.vertex x = C.v t →
        x.1 ∈ Finset.univ.filter (fun e ↦ ∃ k, H.endAt e k ∉ C.vset) → x = C.third hc t := by
      intro x hx hxE
      refine eq_third_of_not_h hc hx fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxE
      obtain ⟨k, hk⟩ := hxE
      rw [hm] at hk
      exact hk (C.h_end_mem m k)
    rw [hnot d hd hdE, hnot d' hd' hd'E]

omit hl in
theorem mem_ext_Es {e : E} : e ∈ (C.ext hc).Es ↔ ∃ k, H.endAt e k ∉ C.vset := by
  simp [ext]

omit hl in
theorem mem_ext_inner {w : V} : w ∈ (C.ext hc).inner ↔ w ∉ C.vset := by
  simp [ext]

omit hl in
theorem ext_term : (C.ext hc).term = C.v := rfl

omit hl in
theorem h_not_mem_Es (m : Fin 6) : C.h m ∉ (C.ext hc).Es := by
  rw [mem_ext_Es]
  rintro ⟨k, hk⟩
  exact hk (C.h_end_mem m k)

/-- The third edge at `v i` is a pole edge exactly when it is a spoke. -/
theorem third_mem_Es_iff (i : Fin 6) :
    (C.third hc i).1 ∈ (C.ext hc).Es ↔ C.chord hc i = i := by
  rw [mem_ext_Es, chord_eq_self_iff hc hl]
  have hv : H.endAt (C.third hc i).1 (C.third hc i).2 = C.v i := third_vertex hc i
  have hfar : H.endAt (C.third hc i).1 (Fin.rev (C.third hc i).2) =
      H.vertex (rv (C.third hc i)) := rfl
  constructor
  · rintro ⟨k, hk⟩
    rcases fin2_eq_or_rev k (C.third hc i).2 with rfl | rfl
    · exact absurd (hv ▸ C.v_mem_vset i) hk
    · rwa [hfar] at hk
  · intro h
    exact ⟨Fin.rev (C.third hc i).2, by rwa [hfar]⟩

/-- A terminal of the exterior pole is live exactly at spoke positions. -/
theorem live_iff (i : Fin 6) : (C.ext hc).Live i ↔ C.chord hc i = i := by
  rw [← third_mem_Es_iff hc hl]
  constructor
  · rintro ⟨d, hd, hdE⟩
    have : d = C.third hc i := by
      refine eq_third_of_not_h hc hd fun m hm ↦ ?_
      rw [hm] at hdE
      exact h_not_mem_Es hc m hdE
    rw [← this]; exact hdE
  · intro h
    exact ⟨C.third hc i, third_vertex hc i, h⟩

theorem bd_eq_zero_iff {g : E → Color} (hg : (C.ext hc).IsColouring g) (i : Fin 6) :
    (C.ext hc).bd g i = 0 ↔ C.chord hc i ≠ i := by
  rw [Ne, ← live_iff hc hl]
  constructor
  · intro h hl'
    obtain ⟨d, hd, hdE⟩ := hl'
    rw [(C.ext hc).bd_eq hd hdE] at h
    exact hg.1 _ hdE h
  · intro h
    exact (C.ext hc).bd_of_not_live h

theorem bd_eq_third {g : E → Color} {i : Fin 6} (hi : C.chord hc i = i) :
    (C.ext hc).bd g i = g (C.third hc i).1 :=
  (C.ext hc).bd_eq (third_vertex hc i) ((third_mem_Es_iff hc hl i).mpr hi)

/-! ## Extending a colouring of `G - V(C)` to the exterior pole -/

omit hl in
/-- A colouring of the graph with the cycle vertices deleted extends to the exterior pole. -/
theorem exists_ext_colouring {g₀ : E → Color} (hg₀ : H.ProperOff C.vset g₀) :
    ∃ g, (C.ext hc).IsColouring g := by
  classical
  -- `Avoid e`: both ends of `e` are off the cycle.
  let Avoid : E → Prop := fun e ↦ ∀ k, H.endAt e k ∉ C.vset
  -- At every vertex `w` off the cycle, embed the spoke half-edges into the missing colours.
  have hemb : ∀ w : V, w ∉ C.vset →
      Nonempty ({x : H.halfEdgesAt w // ¬ Avoid x.1.1} ↪
        {c : Color // c ≠ 0 ∧ ∀ x : H.halfEdgesAt w, Avoid x.1.1 → g₀ x.1.1 ≠ c}) := by
    intro w hw
    apply Function.Embedding.nonempty_of_card_le
    let K := {x : H.halfEdgesAt w // Avoid x.1.1}
    have hK : Fintype.card K + Fintype.card {x : H.halfEdgesAt w // ¬ Avoid x.1.1} = 3 := by
      rw [Fintype.card_subtype_compl]
      change Fintype.card K + (Fintype.card (H.halfEdgesAt w) - Fintype.card K) = 3
      have : Fintype.card K ≤ Fintype.card (H.halfEdgesAt w) := Fintype.card_subtype_le _
      have h3 : Fintype.card (H.halfEdgesAt w) = 3 := hc w
      omega
    -- the known colours at `w` are injective and nonzero
    let φ : K → {c : Color // c ≠ 0} := fun x ↦ ⟨g₀ x.1.1.1, hg₀.1 _ x.2⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      exact Subtype.ext (hg₀.2 w hw x.1 y.1 x.2 y.2 (congrArg Subtype.val hxy))
    have hK3 : Fintype.card K ≤ 3 := by omega
    have hcard : Fintype.card {c : Color // c ≠ 0 ∧ ∀ x : H.halfEdgesAt w, Avoid x.1.1 →
        g₀ x.1.1 ≠ c} + Fintype.card K = 3 := by
      let M := {c : {c : Color // c ≠ 0} // c ∉ Set.range φ}
      have e1 : Fintype.card {c : Color // c ≠ 0 ∧ ∀ x : H.halfEdgesAt w, Avoid x.1.1 →
          g₀ x.1.1 ≠ c} = Fintype.card M := by
        refine Fintype.card_congr
          { toFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, fun ⟨x, hx⟩ ↦ c.2.2 x.1 x.2 (congrArg Subtype.val hx)⟩
            invFun := fun c ↦ ⟨c.1.1, c.1.2, fun x hx h ↦ c.2 ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have e2 : Fintype.card M = 3 - Fintype.card K := by
        have h3 : Fintype.card {c : Color // c ≠ 0} = 3 := by decide
        rw [Fintype.card_subtype_compl, h3]
        congr 1
        rw [← Set.card_range_of_injective hφ]
      rw [e1, e2]
      omega
    omega
  -- The outside end of an edge.
  let outEnd : E → Fin 2 := fun e ↦ if h : ∃ k, H.endAt e k ∉ C.vset then h.choose else 0
  have houtEnd : ∀ e, (∃ k, H.endAt e k ∉ C.vset) → H.endAt e (outEnd e) ∉ C.vset := by
    intro e h
    simp only [outEnd, dite_eq_left h]
    exact h.choose_spec
  -- The outside end of a spoke is unique.
  have hout_eq : ∀ d : HalfEdge E, H.vertex d ∉ C.vset → ¬ Avoid d.1 → outEnd d.1 = d.2 := by
    intro d hd hna
    have h1 := houtEnd d.1 ⟨d.2, hd⟩
    rcases fin2_eq_or_rev (outEnd d.1) d.2 with h | h
    · exact h
    · exfalso
      apply hna
      intro k
      rcases fin2_eq_or_rev k d.2 with rfl | rfl
      · exact hd
      · rwa [← h]
  let σ : ∀ w, w ∉ C.vset → _ := fun w hw ↦ (hemb w hw).some
  let g : E → Color := fun e ↦
    if ha : Avoid e then g₀ e
    else if hx : ∃ k, H.endAt e k ∉ C.vset then
      (σ (H.endAt e (outEnd e)) (houtEnd e hx) ⟨⟨(e, outEnd e), rfl⟩, ha⟩).1
    else 0
  have hg_avoid : ∀ e, Avoid e → g e = g₀ e := by
    intro e ha
    simp only [g, dite_eq_left ha]
  have hg_spoke : ∀ d : HalfEdge E, ∀ hd : H.vertex d ∉ C.vset, ∀ hna : ¬ Avoid d.1,
      g d.1 = (σ (H.vertex d) hd ⟨⟨d, rfl⟩, hna⟩).1 := by
    intro d hd hna
    have hx : ∃ k, H.endAt d.1 k ∉ C.vset := ⟨d.2, hd⟩
    simp only [g, dite_eq_right hna, dite_eq_left hx]
    have key : ∀ k (hk : H.endAt d.1 k ∉ C.vset), k = d.2 →
        (σ (H.endAt d.1 k) hk ⟨⟨(d.1, k), rfl⟩, hna⟩).1 =
          (σ (H.vertex d) hd ⟨⟨d, rfl⟩, hna⟩).1 := by
      rintro k hk rfl
      rfl
    exact key (outEnd d.1) (houtEnd d.1 hx) (hout_eq d hd hna)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro e he
    by_cases ha : Avoid e
    · rw [hg_avoid e ha]; exact hg₀.1 e ha
    · have hx : ∃ k, H.endAt e k ∉ C.vset := (mem_ext_Es hc).mp he
      simp only [g, dite_eq_right ha, dite_eq_left hx]
      exact (σ _ (houtEnd e hx) ⟨⟨(e, outEnd e), rfl⟩, ha⟩).2.1
  · intro e he
    have hx : ¬ ∃ k, H.endAt e k ∉ C.vset := fun h ↦ he ((mem_ext_Es hc).mpr h)
    have ha : ¬ Avoid e := fun h ↦ hx ⟨0, h 0⟩
    simp only [g, dite_eq_right ha, dite_eq_right hx]
  · intro d d' hd hdd' h
    have hd' : H.vertex d ∉ C.vset := (mem_ext_inner hc).mp hd
    have hd'' : H.vertex d' ∉ C.vset := hdd' ▸ hd'
    by_cases ha : Avoid d.1 <;> by_cases ha' : Avoid d'.1
    · rw [hg_avoid _ ha, hg_avoid _ ha'] at h
      have := hg₀.2 (H.vertex d) hd' ⟨d, rfl⟩ ⟨d', hdd'⟩ ha ha' h
      exact congrArg Subtype.val this
    · exfalso
      rw [hg_avoid _ ha, hg_spoke d' hd'' ha'] at h
      have hmiss := (σ (H.vertex d') hd'' ⟨⟨d', rfl⟩, ha'⟩).2.2 ⟨d, hdd'.symm⟩ ha
      exact hmiss h
    · exfalso
      rw [hg_spoke d hd' ha, hg_avoid _ ha'] at h
      have hmiss := (σ (H.vertex d) hd' ⟨⟨d, rfl⟩, ha⟩).2.2 ⟨d', hdd'⟩ ha'
      exact hmiss h.symm
    · have hsp : ∀ w (hw : w ∉ C.vset) (x : {x : H.halfEdgesAt w // ¬ Avoid x.1.1}),
          g x.1.1.1 = (σ w hw x).1 := by
        rintro w hw ⟨⟨d₁, hd₁⟩, hna⟩
        subst hd₁
        exact hg_spoke d₁ hw hna
      let x : {x : H.halfEdgesAt (H.vertex d) // ¬ Avoid x.1.1} := ⟨⟨d, rfl⟩, ha⟩
      let y : {x : H.halfEdgesAt (H.vertex d) // ¬ Avoid x.1.1} := ⟨⟨d', hdd'⟩, ha'⟩
      have hxy : (σ _ hd' x).1 = (σ _ hd' y).1 := by
        rw [← hsp _ hd' x, ← hsp _ hd' y]
        exact h
      have := (hemb _ hd').some.injective (Subtype.ext hxy)
      exact congrArg (fun z ↦ z.1.1) this

end SixCycle

end SixPoles
end GraphPuzzles
