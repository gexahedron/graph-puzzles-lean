module

public import GraphPuzzles.Graph.Bridgeless
public import GraphPuzzles.Graph.Connectivity
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Flows on endpoint multigraphs

Every edge of a `LoopMultigraph` is oriented from its end `0` to its end `1`.  A flow with values
in an abelian group `A` is a function on the edges whose net inflow vanishes at every vertex.  A
loop contributes nothing to the net inflow.  `nzCount A G` is the number of nowhere-zero
`A`-flows.

The main tool of this file is `nzCount_eq_of_relabel`: the number of nowhere-zero flows is
unchanged by a bijection of the edges, reversal of some edges, and a vertex map that is injective
on the vertices carrying an edge.  Isolated vertices are therefore irrelevant.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph
open scoped BigOperators

universe u uV uE uV' uE'

section Flows

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V]
variable {A : Type u} [AddCommGroup A]

/-- The contribution of an edge to the net inflow at a vertex. -/
def contrib (G : LoopMultigraph V E) (f : E → A) (v : V) (e : E) : A :=
  (if G.endAt e 1 = v then f e else 0) - (if G.endAt e 0 = v then f e else 0)

/-- The net inflow at a vertex. -/
def inflow (G : LoopMultigraph V E) (f : E → A) (v : V) : A :=
  ∑ e, contrib G f v e

/-- A flow: the net inflow vanishes at every vertex. -/
def IsFlow (G : LoopMultigraph V E) (f : E → A) : Prop :=
  ∀ v, inflow G f v = 0

/-- A nowhere-zero flow. -/
def IsNZFlow (G : LoopMultigraph V E) (f : E → A) : Prop :=
  IsFlow G f ∧ ∀ e, f e ≠ 0

variable (A) in
/-- The number of nowhere-zero `A`-flows. -/
noncomputable def nzCount (G : LoopMultigraph V E) : ℕ :=
  Nat.card {f : E → A // IsNZFlow G f}

theorem contrib_loop (G : LoopMultigraph V E) (f : E → A) (v : V) {e : E}
    (he : G.endAt e 0 = G.endAt e 1) : contrib G f v e = 0 := by
  simp [contrib, he]

theorem contrib_neg (G : LoopMultigraph V E) (f : E → A) (v : V) (e : E) :
    contrib G (-f) v e = -contrib G f v e := by
  unfold contrib
  split_ifs <;> simp

theorem inflow_neg (G : LoopMultigraph V E) (f : E → A) (v : V) :
    inflow G (-f) v = -inflow G f v := by
  simp [inflow, contrib_neg, Finset.sum_neg_distrib]

theorem contrib_add (G : LoopMultigraph V E) (f g : E → A) (v : V) (e : E) :
    contrib G (f + g) v e = contrib G f v e + contrib G g v e := by
  unfold contrib
  split_ifs <;> simp
  abel

theorem inflow_add (G : LoopMultigraph V E) (f g : E → A) (v : V) :
    inflow G (f + g) v = inflow G f v + inflow G g v := by
  simp [inflow, contrib_add, Finset.sum_add_distrib]

theorem contrib_sub (G : LoopMultigraph V E) (f g : E → A) (v : V) (e : E) :
    contrib G (f - g) v e = contrib G f v e - contrib G g v e := by
  unfold contrib
  split_ifs <;> simp
  abel

theorem inflow_sub (G : LoopMultigraph V E) (f g : E → A) (v : V) :
    inflow G (f - g) v = inflow G f v - inflow G g v := by
  simp [inflow, contrib_sub, Finset.sum_sub_distrib]

theorem inflow_zero (G : LoopMultigraph V E) (v : V) :
    inflow G (0 : E → A) v = 0 := by
  simp [inflow, contrib]

theorem IsFlow.neg {G : LoopMultigraph V E} {f : E → A} (hf : IsFlow G f) : IsFlow G (-f) := by
  intro v
  rw [inflow_neg, hf v, neg_zero]

theorem IsFlow.add {G : LoopMultigraph V E} {f g : E → A} (hf : IsFlow G f) (hg : IsFlow G g) :
    IsFlow G (f + g) := by
  intro v
  rw [inflow_add, hf v, hg v, add_zero]

theorem IsFlow.sub {G : LoopMultigraph V E} {f g : E → A} (hf : IsFlow G f) (hg : IsFlow G g) :
    IsFlow G (f - g) := by
  intro v
  rw [inflow_sub, hf v, hg v, sub_zero]

theorem isFlow_zero (G : LoopMultigraph V E) : IsFlow G (0 : E → A) := fun v ↦ inflow_zero G v

/-- The net inflow into a set of vertices. -/
theorem sum_inflow (G : LoopMultigraph V E) (f : E → A) (S : Finset V) :
    ∑ v ∈ S, inflow G f v =
      ∑ e, ((if G.endAt e 1 ∈ S then f e else 0) - (if G.endAt e 0 ∈ S then f e else 0)) := by
  unfold inflow contrib
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- A vertex that is no end of any edge has zero inflow. -/
theorem inflow_of_isolated (G : LoopMultigraph V E) (f : E → A) {v : V}
    (hv : ∀ e i, G.endAt e i ≠ v) : inflow G f v = 0 := by
  unfold inflow contrib
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simp [hv e 0, hv e 1]

/-- The total inflow vanishes. -/
theorem sum_inflow_univ (G : LoopMultigraph V E) (f : E → A) :
    ∑ v, inflow G f v = 0 := by
  rw [sum_inflow]
  simp

/-- A flow vanishes on every edge separated by a two-colouring that is constant on the other
edges. -/
theorem IsFlow.eq_zero_of_separating {G : LoopMultigraph V E} {f : E → A} (hf : IsFlow G f)
    (c : V → Bool) (e₀ : E) (hc : ∀ e, e ≠ e₀ → c (G.endAt e 0) = c (G.endAt e 1))
    (hne : c (G.endAt e₀ 0) ≠ c (G.endAt e₀ 1)) : f e₀ = 0 := by
  classical
  have h := sum_inflow G f (Finset.univ.filter fun v ↦ c v = true)
  rw [Finset.sum_eq_zero (fun v _ ↦ hf v)] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)] at h
  rw [Finset.sum_eq_zero (fun e he ↦ by
    have he' : e ≠ e₀ := Finset.ne_of_mem_erase he
    have := hc e he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this]; simp)] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at h
  cases h0 : c (G.endAt e₀ 0) <;> cases h1 : c (G.endAt e₀ 1) <;> simp_all

/-- A graph with a bridge has no nowhere-zero flow. -/
theorem nzCount_eq_zero_of_not_bridgeless {G : LoopMultigraph V E} (hG : ¬ G.IsBridgeless) :
    nzCount A G = 0 := by
  unfold IsBridgeless at hG
  push Not at hG
  obtain ⟨e₀, c, hc, hne⟩ := hG
  unfold nzCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨f, hf, hnz⟩
  exact hnz e₀ (hf.eq_zero_of_separating c e₀ hc hne)

end Flows

section Relabel

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V]
variable {V' : Type uV'} {E' : Type uE'} [Fintype V'] [Fintype E'] [DecidableEq V']

set_option linter.unusedSectionVars false

/-- A relabelling of `G` onto `G'`: a bijection of the edges, a choice of edges to reverse, and a
vertex map that is injective on the ends of edges. -/
structure Relabel (G : LoopMultigraph V E) (G' : LoopMultigraph V' E') where
  edge : E ≃ E'
  vert : V → V'
  flip : E → Bool
  endAt_edge : ∀ e i, G'.endAt (edge e) i = vert (G.endAt e (if flip e then Fin.rev i else i))
  inj : ∀ e i e' i', vert (G.endAt e i) = vert (G.endAt e' i') → G.endAt e i = G.endAt e' i'

namespace Relabel

variable {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (R : Relabel G G')
variable {A : Type u} [AddCommGroup A]

/-- Transport of an edge function along a relabelling. -/
def push (f : E → A) : E' → A :=
  fun e' ↦ if R.flip (R.edge.symm e') then -f (R.edge.symm e') else f (R.edge.symm e')

/-- Transport back. -/
def pull (f' : E' → A) : E → A :=
  fun e ↦ if R.flip e then -f' (R.edge e) else f' (R.edge e)

theorem pull_push (f : E → A) : R.pull (R.push f) = f := by
  funext e
  unfold pull push
  split_ifs <;> simp_all

theorem push_pull (f' : E' → A) : R.push (R.pull f') = f' := by
  funext e'
  unfold pull push
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> simp_all

theorem push_apply_edge (f : E → A) (e : E) :
    R.push f (R.edge e) = if R.flip e then -f e else f e := by
  simp [push]

theorem contrib_push (f : E → A) (v' : V') (e : E) :
    contrib G' (R.push f) v' (R.edge e) =
      (if R.vert (G.endAt e 1) = v' then f e else 0) -
        (if R.vert (G.endAt e 0) = v' then f e else 0) := by
  unfold contrib
  rw [R.endAt_edge, R.endAt_edge, R.push_apply_edge]
  have h0 : Fin.rev (1 : Fin 2) = 0 := by decide
  have h1 : Fin.rev (0 : Fin 2) = 1 := by decide
  cases R.flip e
  · simp
  · simp only [ite_true, h0, h1]
    split_ifs <;> simp_all

theorem inflow_push (f : E → A) (v' : V') :
    inflow G' (R.push f) v' = ∑ x ∈ Finset.univ.filter (fun x ↦ R.vert x = v'), inflow G f x := by
  classical
  rw [sum_inflow]
  unfold inflow
  rw [← R.edge.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [R.contrib_push]
  simp

theorem isFlow_push_iff (f : E → A) : IsFlow G' (R.push f) ↔ IsFlow G f := by
  classical
  constructor
  · intro hf x
    by_cases hx : ∃ e i, G.endAt e i = x
    · obtain ⟨e, i, rfl⟩ := hx
      have h := hf (R.vert (G.endAt e i))
      rw [R.inflow_push] at h
      have hmem : G.endAt e i ∈
          Finset.univ.filter (fun x ↦ R.vert x = R.vert (G.endAt e i)) := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at h
      rw [Finset.sum_eq_zero (fun y hy ↦ ?_), add_zero] at h
      · exact h
      · apply inflow_of_isolated
        intro e' i' hy'
        have hy1 := Finset.ne_of_mem_erase hy
        have hy2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
        subst hy'
        exact hy1 (R.inj e' i' e i hy2)
    · push Not at hx
      exact inflow_of_isolated G f hx
  · intro hf v'
    rw [R.inflow_push]
    exact Finset.sum_eq_zero fun x _ ↦ hf x

theorem isFlow_pull_iff (f' : E' → A) : IsFlow G (R.pull f') ↔ IsFlow G' f' := by
  rw [← R.isFlow_push_iff, R.push_pull]

theorem nz_push_iff (f : E → A) : (∀ e', R.push f e' ≠ 0) ↔ ∀ e, f e ≠ 0 := by
  constructor
  · intro h e
    have := h (R.edge e)
    rw [R.push_apply_edge] at this
    split_ifs at this <;> simpa using this
  · intro h e'
    unfold push
    split_ifs <;> simpa using h _

/-- The nowhere-zero flows of `G` and `G'` correspond. -/
def nzEquiv : {f : E → A // IsNZFlow G f} ≃ {f' : E' → A // IsNZFlow G' f'} where
  toFun f := ⟨R.push f.1, (R.isFlow_push_iff f.1).mpr f.2.1, (R.nz_push_iff f.1).mpr f.2.2⟩
  invFun f' := ⟨R.pull f'.1, (R.isFlow_pull_iff f'.1).mpr f'.2.1, by
    rw [← R.nz_push_iff, R.push_pull]; exact f'.2.2⟩
  left_inv f := by ext1; exact R.pull_push f.1
  right_inv f' := by ext1; exact R.push_pull f'.1

end Relabel

theorem nzCount_eq_of_relabel {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (R : Relabel G G') (A : Type u) [AddCommGroup A] : nzCount A G = nzCount A G' :=
  Nat.card_congr R.nzEquiv

/-- The identity relabelling with a bijection of edges. -/
def Relabel.ofEdgeEquiv {G : LoopMultigraph V E} {G' : LoopMultigraph V E'} (τ : E ≃ E')
    (h : ∀ e i, G'.endAt (τ e) i = G.endAt e i) : Relabel G G' where
  edge := τ
  vert := id
  flip := fun _ ↦ false
  endAt_edge e i := by simpa using h e i
  inj _ _ _ _ h := h

/-- The inverse of a relabelling whose vertex map is a bijection. -/
def Relabel.symmOfEquiv {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (R : Relabel G G')
    (σ : V ≃ V') (hσ : ∀ v, R.vert v = σ v) : Relabel G' G where
  edge := R.edge.symm
  vert := σ.symm
  flip := fun e' ↦ R.flip (R.edge.symm e')
  endAt_edge e' i := by
    have := R.endAt_edge (R.edge.symm e') (if R.flip (R.edge.symm e') then Fin.rev i else i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, hσ, Equiv.symm_apply_apply]
    congr 1
    split_ifs <;> simp
  inj _ _ _ _ h := by simpa using h

end Relabel

end GraphPuzzles.FlowPolynomial
