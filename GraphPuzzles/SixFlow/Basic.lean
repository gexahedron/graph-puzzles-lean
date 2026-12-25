module

public import GraphPuzzles.Graph.Bridgeless
public import GraphPuzzles.Graph.LoopMultigraph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Flows on endpoint multigraphs

We fix the reference orientation `endAt e 0 → endAt e 1`. The divergence of a function on
the edges is the outflow minus the inflow; a loop contributes zero. A flow is a function of
divergence zero. This file contains the linear algebra of divergences, the cut-sum identity,
and the parity of the support of an integer function.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

section Divergence

variable (G : LoopMultigraph V E)

/-- The divergence (outflow minus inflow) of an edge function at a vertex, for the reference
orientation `endAt e 0 → endAt e 1`. -/
def div {A : Type*} [AddCommGroup A] (f : E → A) (v : V) : A :=
  (∑ e, if G.endAt e 0 = v then f e else 0) - ∑ e, if G.endAt e 1 = v then f e else 0

/-- A flow is an edge function of divergence zero at every vertex. -/
def IsFlow {A : Type*} [AddCommGroup A] (f : E → A) : Prop := ∀ v, div G f v = 0

variable {G}
variable {A : Type*} [AddCommGroup A]

theorem div_add (f g : E → A) (v : V) : div G (f + g) v = div G f v + div G g v := by
  unfold div
  simp only [Pi.add_apply]
  have h0 : (∑ e, if G.endAt e 0 = v then f e + g e else 0) =
      (∑ e, if G.endAt e 0 = v then f e else 0) + ∑ e, if G.endAt e 0 = v then g e else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  have h1 : (∑ e, if G.endAt e 1 = v then f e + g e else 0) =
      (∑ e, if G.endAt e 1 = v then f e else 0) + ∑ e, if G.endAt e 1 = v then g e else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [h0, h1]
  abel

theorem div_zero (v : V) : div G (0 : E → A) v = 0 := by
  simp [div]

theorem div_neg (f : E → A) (v : V) : div G (-f) v = -div G f v := by
  have h := div_add (G := G) f (-f) v
  rw [add_neg_cancel, div_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem div_sub (f g : E → A) (v : V) : div G (f - g) v = div G f v - div G g v := by
  rw [sub_eq_add_neg, div_add, div_neg, ← sub_eq_add_neg]

theorem div_map {B : Type*} [AddCommGroup B] (φ : A →+ B) (f : E → A) (v : V) :
    div G (fun e ↦ φ (f e)) v = φ (div G f v) := by
  unfold div
  rw [map_sub, map_sum, map_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

theorem div_zsmul (n : ℤ) (f : E → A) (v : V) : div G (n • f) v = n • div G f v :=
  div_map (G := G) (DistribSMul.toAddMonoidHom A n) f v

theorem IsFlow.add {f g : E → A} (hf : IsFlow G f) (hg : IsFlow G g) : IsFlow G (f + g) :=
  fun v ↦ by rw [div_add, hf v, hg v, add_zero]

theorem IsFlow.neg {f : E → A} (hf : IsFlow G f) : IsFlow G (-f) :=
  fun v ↦ by rw [div_neg, hf v, neg_zero]

theorem IsFlow.sub {f g : E → A} (hf : IsFlow G f) (hg : IsFlow G g) : IsFlow G (f - g) :=
  fun v ↦ by rw [div_sub, hf v, hg v, sub_zero]

theorem IsFlow.zsmul (n : ℤ) {f : E → A} (hf : IsFlow G f) : IsFlow G (n • f) :=
  fun v ↦ by rw [div_zsmul, hf v, smul_zero]

theorem IsFlow.map {B : Type*} [AddCommGroup B] (φ : A →+ B) {f : E → A} (hf : IsFlow G f) :
    IsFlow G (fun e ↦ φ (f e)) :=
  fun v ↦ by rw [div_map, hf v, map_zero]

theorem isFlow_zero : IsFlow G (0 : E → A) := fun v ↦ div_zero v

/-- The sum of the divergences over a vertex set is the outflow minus the inflow of the set. -/
theorem sum_div (f : E → A) (Y : Finset V) :
    ∑ v ∈ Y, div G f v =
      (∑ e, if G.endAt e 0 ∈ Y then f e else 0) - ∑ e, if G.endAt e 1 ∈ Y then f e else 0 := by
  unfold div
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := Y)]
  congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by
    rw [Finset.sum_ite_eq]

/-- The cut-sum identity in the crossing form: only edges with exactly one end in `Y`
contribute. -/
theorem sum_div_eq_cross (f : E → A) (Y : Finset V) :
    ∑ v ∈ Y, div G f v =
      (∑ e, if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∉ Y then f e else 0) -
        ∑ e, if G.endAt e 0 ∉ Y ∧ G.endAt e 1 ∈ Y then f e else 0 := by
  rw [sum_div]
  have key : ∀ e : E,
      ((if G.endAt e 0 ∈ Y then f e else 0) - if G.endAt e 1 ∈ Y then f e else 0) =
      ((if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∉ Y then f e else 0) -
        if G.endAt e 0 ∉ Y ∧ G.endAt e 1 ∈ Y then f e else 0) := by
    intro e
    by_cases h0 : G.endAt e 0 ∈ Y <;> by_cases h1 : G.endAt e 1 ∈ Y <;> simp [h0, h1]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ key e

theorem sum_univ_div (f : E → A) : ∑ v, div G f v = 0 := by
  rw [sum_div_eq_cross]
  simp

/-- A function of divergence zero everywhere except possibly at one vertex is a flow. -/
theorem isFlow_of_forall_ne {f : E → A} (w : V) (h : ∀ v, v ≠ w → div G f v = 0) :
    IsFlow G f := by
  intro v
  by_cases hv : v = w
  · subst hv
    have hs := sum_univ_div (G := G) f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at hs
    rwa [Finset.sum_eq_zero (fun u hu ↦ h u (Finset.ne_of_mem_erase hu)), zero_add] at hs
  · exact h v hv

end Divergence

section Integer

variable {G : LoopMultigraph V E}

/-- Reduction of an integer divergence modulo `n`. -/
theorem div_intCast (n : ℕ) (f : E → ℤ) (v : V) :
    div G (fun e ↦ (f e : ZMod n)) v = ((div G f v : ℤ) : ZMod n) :=
  div_map (G := G) (Int.castAddHom (ZMod n)) f v

/-- The set of edges on which an integer function is odd. -/
def oddSupport (f : E → ℤ) : Finset E := Finset.univ.filter fun e ↦ ¬ 2 ∣ f e

/-- The parity of the divergence of an integer function is the binary boundary of its odd
support. -/
theorem div_cast_two_eq (f : E → ℤ) (v : V) :
    ((div G f v : ℤ) : ZMod 2) = ∑ e ∈ oddSupport f, G.edgeIncidence v e := by
  rw [← div_intCast]
  unfold div oddSupport
  rw [Finset.sum_filter, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hcast : ((f e : ℤ) : ZMod 2) = if 2 ∣ f e then 0 else 1 := by
    rw [← ZMod.intCast_mod (f e) 2]
    rcases Int.emod_two_eq_zero_or_one (f e) with h2 | h2
    · have h2' : f e % ((2 : ℕ) : ℤ) = 0 := by exact_mod_cast h2
      rw [h2', ite_eq_left (Int.dvd_of_emod_eq_zero h2)]
      simp
    · have h2' : f e % ((2 : ℕ) : ℤ) = 1 := by exact_mod_cast h2
      rw [h2', ite_eq_right (by omega)]
      simp
  simp only [hcast]
  by_cases h : 2 ∣ f e
  · simp [h]
  · simp [h, LoopMultigraph.edgeIncidence]

/-- An integer function whose divergence is even everywhere has even odd support. -/
theorem oddSupport_even {f : E → ℤ} (hf : ∀ v, 2 ∣ div G f v) :
    G.IsEvenEdgeSet (oddSupport f) := by
  intro v
  rw [← div_cast_two_eq]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hf v)

/-- Conversely, the divergence of any integer function with even odd support is even. -/
theorem two_dvd_div_of_even {f : E → ℤ} (hf : G.IsEvenEdgeSet (oddSupport f)) (v : V) :
    2 ∣ div G f v := by
  have h := div_cast_two_eq (G := G) f v
  rw [hf v] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

/-- The divergence of the indicator of an even edge set is even. -/
theorem two_dvd_div_indicator [DecidableEq E] {D : Finset E} (hD : G.IsEvenEdgeSet D) (v : V) :
    2 ∣ div G (fun e ↦ if e ∈ D then (1 : ℤ) else 0) v := by
  apply two_dvd_div_of_even
  have : oddSupport (fun e ↦ if e ∈ D then (1 : ℤ) else 0) = D := by
    ext e
    by_cases he : e ∈ D <;> simp [oddSupport, he]
  rw [this]
  exact hD

end Integer

end GraphPuzzles.SixFlow
