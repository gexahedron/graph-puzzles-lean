module

public import GraphPuzzles.Core.Tactics
public import GraphPuzzles.CycleCovers.TJoin
public import GraphPuzzles.Circuits.OrdinaryCircuit
public import GraphPuzzles.RemovableCircuits.Defs

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The weighted statement: basic lemmas

Incidences, circuits against vertex colourings, parity of cuts, and counting in lists.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Weighted

open LoopMultigraph
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

/-- The numbered edge ends at a vertex. -/
def inc (x : V) : Finset (E × Fin 2) := Finset.univ.filter fun h ↦ G.endAt h.1 h.2 = x

variable {G}

theorem mem_inc {x : V} {h : E × Fin 2} : h ∈ inc G x ↔ G.endAt h.1 h.2 = x := by
  simp [inc]

theorem card_inc (x : V) : (inc G x).card = G.degree x := by
  unfold LoopMultigraph.degree inc
  exact (Fintype.card_subtype _).symm

theorem degreeIn_eq (F : Finset E) (x : V) :
    G.degreeIn F x = ((inc G x).filter fun h ↦ h.1 ∈ F).card := by
  unfold LoopMultigraph.degreeIn inc
  congr 1
  ext h
  simp [and_comm]

/-- A cubic bridgeless graph has no loop. -/
theorem noLoop (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) (e : E) :
    G.endAt e 0 ≠ G.endAt e 1 := by
  intro hl
  set x := G.endAt e 0 with hx
  have hc : (inc G x).card = 3 := (card_inc x).trans (h3 x)
  have h0 : (e, (0 : Fin 2)) ∈ inc G x := mem_inc.mpr hx.symm
  have h1 : (e, (1 : Fin 2)) ∈ inc G x := mem_inc.mpr hl.symm
  have hp : ({(e, 0), (e, 1)} : Finset (E × Fin 2)).card = 2 := Finset.card_pair (by simp)
  obtain ⟨h, hh, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {(e, 0), (e, 1)}) (t := inc G x) (by omega)
  have hn' : h ≠ (e, 0) ∧ h ≠ (e, 1) := by simpa using hn
  have hfe : h.1 ≠ e := by
    intro hfe
    obtain ⟨f, i⟩ := h
    simp only at hfe
    subst hfe
    fin_cases i <;> simp at hn'
  have hall : ∀ k ∈ inc G x, k = h ∨ k = (e, 0) ∨ k = (e, 1) := by
    have hs : insert h ({(e, 0), (e, 1)} : Finset (E × Fin 2)) = inc G x := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem hn, hp, hc]
    intro k hk
    rw [← hs] at hk
    simpa using hk
  have hoff : ∀ g, g ≠ h.1 → g ≠ e → ∀ i, G.endAt g i ≠ x := by
    intro g hg hge i hi
    rcases hall (g, i) (mem_inc.mpr hi) with hk | hk | hk
    · exact hg (congrArg Prod.fst hk)
    · exact hge (congrArg Prod.fst hk)
    · exact hge (congrArg Prod.fst hk)
  have key := hb h.1 (fun z ↦ decide (z = x)) (by
    intro g hg
    by_cases hge : g = e
    · subst hge
      simp [← hx, ← hl]
    · simp [hoff g hg hge])
  have hmem : ∀ i, (h.1, i) ∈ inc G x := by
    have hhx := mem_inc.mp hh
    obtain ⟨f, i⟩ := h
    simp only [decide_eq_decide] at key hhx
    intro j
    rw [mem_inc]
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨f, i⟩ := h
  have hh0 := hall _ (hmem 0)
  have hh1 := hall _ (hmem 1)
  simp only [Prod.mk.injEq] at hh0 hh1 hfe
  have a0 : (0 : Fin 2) = i := by tauto
  have a1 : (1 : Fin 2) = i := by tauto
  exact absurd (a0.trans a1.symm) (by decide)

/-- A colouring constant along the edges of a circuit is constant on its vertices. -/
theorem circuit_const {α : Type*} (C : G.OrdinaryCircuit) (c : V → α)
    (hc : ∀ e ∈ C.edges, c (G.endAt e 0) = c (G.endAt e 1)) {x y : V}
    (hx : x ∈ G.edgeSupport C.edges) (hy : y ∈ G.edgeSupport C.edges) : c x = c y := by
  obtain ⟨r, hr, hconn⟩ := C.connected
  have hend : ∀ e ∈ C.edges, ∀ i, c (G.endAt e i) = c (G.endAt e 0) := by
    intro e he i
    fin_cases i
    · rfl
    · exact (hc e he).symm
  have key : ∀ e ∈ C.edges, c (G.endAt e 0) = c (G.endAt r 0) := by
    intro e he
    have := hconn e he
    clear he
    induction this with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨ha, hb, i, j, hij⟩ := hab
      rw [← ih, ← hend _ hb j, ← hij, hend _ ha i]
  obtain ⟨e, he, i, rfl⟩ := G.mem_edgeSupport_iff.mp hx
  obtain ⟨f, hf, j, rfl⟩ := G.mem_edgeSupport_iff.mp hy
  rw [hend e he, hend f hf, key e he, key f hf]

theorem mem_support {F : Finset E} {e : E} (he : e ∈ F) (i : Fin 2) :
    G.endAt e i ∈ G.edgeSupport F := G.mem_edgeSupport_iff.mpr ⟨e, he, i, rfl⟩

theorem mem_cutEdges {X : Finset V} {e : E} :
    e ∈ cutEdges G X ↔ ¬ (G.endAt e 0 ∈ X ↔ G.endAt e 1 ∈ X) := by
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- An even edge set meets every cut evenly. -/
theorem even_cut {D : Finset E} (hD : G.IsEvenEdgeSet D) (X : Finset V) :
    Even (D.filter fun e ↦ e ∈ cutEdges G X).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter]
  push_cast
  have h1 : ∀ e, (if e ∈ cutEdges G X then (1 : F₂) else 0) =
      ∑ v, (if v ∈ X then (1 : F₂) else 0) * G.edgeIncidence v e := by
    intro e
    rw [G.sum_mul_edgeIncidence]
    by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
      simp [mem_cutEdges, h0, h1, F₂_add_self]
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  rw [← Finset.mul_sum, hD v, mul_zero]

/-- No edge of an even set is the only one with ends of different colours. -/
theorem even_no_single {D : Finset E} (hD : G.IsEvenEdgeSet D) {e : E} (he : e ∈ D)
    (c : V → Bool) (hc : ∀ f ∈ D, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) :
    c (G.endAt e 0) = c (G.endAt e 1) := by
  by_contra hne
  have h := even_cut hD (Finset.univ.filter fun v ↦ c v = true)
  have hs : (D.filter fun f ↦ f ∈ cutEdges G (Finset.univ.filter fun v ↦ c v = true)) = {e} := by
    ext f
    simp only [Finset.mem_filter, mem_cutEdges, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hf, hf'⟩
      by_contra hfe
      exact hf' (by rw [hc f hf hfe])
    · rintro rfl
      refine ⟨he, fun h' ↦ hne ?_⟩
      exact Bool.eq_iff_iff.mpr h'
  rw [hs, Finset.card_singleton] at h
  exact absurd h (by decide)

/-- Counting in a list through its positions. -/
theorem filter_length {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length = (Finset.univ.filter fun i : Fin L.length ↦ p (L.get i) = true).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    rw [Finset.card_filter] at ih
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ] at ih ⊢
    rw [← ih, List.filter_cons]
    by_cases hp : p a = true <;> simp [hp, add_comm]

/-- A 2-connected graph is bridgeless. -/
theorem bridgeless_of_twoConnected {E' : Type*} [Fintype E'] [DecidableEq E']
    {H : LoopMultigraph V E'} (h : IsTwoConnected H) : H.IsBridgeless := by
  obtain ⟨h3, -, h2⟩ := h
  intro e c hc
  by_contra hne
  have hne' : H.endAt e 0 ≠ H.endAt e 1 := fun h ↦ hne (congrArg c h)
  have hp : ({H.endAt e 0, H.endAt e 1} : Finset V).card = 2 := Finset.card_pair hne'
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {H.endAt e 0, H.endAt e 1}) (t := (Finset.univ : Finset V))
    (by rw [hp, Finset.card_univ]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have a0 := h2 (H.endAt e 0) c (fun f h0 h1 ↦ hc f (by rintro rfl; exact h0 rfl))
    z (H.endAt e 1) hz.1 hne'.symm
  have a1 := h2 (H.endAt e 1) c (fun f h0 h1 ↦ hc f (by rintro rfl; exact h1 rfl))
    z (H.endAt e 0) hz.2 hne'
  exact hne (a1.symm.trans a0)

end Weighted
end RemovableCircuits
end GraphPuzzles
