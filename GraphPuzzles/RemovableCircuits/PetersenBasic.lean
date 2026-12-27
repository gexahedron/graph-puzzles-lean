module

public import GraphPuzzles.RemovableCircuits.BridgeMain
public import GraphPuzzles.RemovableCircuits.WeightedBasic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The exception: no circuit of the Petersen graph is removable

A circuit whose rim edges can be deleted leaving a bridgeless graph uses at most one rim edge at
every vertex, so it alternates between rim edges and spokes. Then it uses four spokes, and the
omitted spoke is a bridge of the residual graph.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Petersen

open LoopMultigraph

/-- The edge of the outer circuit joining `i` and `i + 1`. -/
def outer (i : Fin 5) : Fin 15 := ⟨i.1, by omega⟩

/-- The spoke with label `i`. -/
def spoke (i : Fin 5) : Fin 15 := ⟨5 + i.1, by omega⟩

/-- The edge of the inner pentagram joining the labels `i` and `i + 2`. -/
def inner (i : Fin 5) : Fin 15 := ⟨10 + i.1, by omega⟩

/-- The outer vertex with label `i`. -/
def outV (i : Fin 5) : Fin 10 := ⟨i.1, by omega⟩

/-- The inner vertex with label `i`. -/
def inV (i : Fin 5) : Fin 10 := ⟨5 + i.1, by omega⟩

theorem edge_cases : ∀ e : Fin 15, (∃ i, e = outer i) ∨ (∃ i, e = spoke i) ∨ ∃ i, e = inner i := by
  decide

theorem outer_mem : ∀ i, outer i ∈ petersenRim := by decide
theorem inner_mem : ∀ i, inner i ∈ petersenRim := by decide
theorem spoke_notMem : ∀ i, spoke i ∉ petersenRim := by decide

/-- If the ends of an edge set at `v` are the ends of three given edges, the degree at `v` counts
those of the three edges that belong to the set. -/
theorem degreeIn_eq_three (F : Finset (Fin 15)) (v : Fin 10) (a b s : Fin 15)
    (h : ∀ e, (∑ i : Fin 2, if petersen.endAt e i = v then 1 else 0) =
      (if e = a then 1 else 0) + (if e = b then 1 else 0) + (if e = s then 1 else 0)) :
    petersen.degreeIn F v =
      (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) + (if s ∈ F then 1 else 0) := by
  simp only [degreeIn, Finset.card_filter, Finset.sum_product]
  rw [Finset.sum_congr rfl fun e _ ↦ h e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']

theorem degreeIn_outV (F : Finset (Fin 15)) (i : Fin 5) :
    petersen.degreeIn F (outV i) = (if outer i ∈ F then 1 else 0) +
      (if outer (i + 4) ∈ F then 1 else 0) + (if spoke i ∈ F then 1 else 0) :=
  degreeIn_eq_three F _ _ _ _ (by revert i; decide +kernel)

theorem degreeIn_inV (F : Finset (Fin 15)) (i : Fin 5) :
    petersen.degreeIn F (inV i) = (if inner i ∈ F then 1 else 0) +
      (if inner (i + 3) ∈ F then 1 else 0) + (if spoke i ∈ F then 1 else 0) :=
  degreeIn_eq_three F _ _ _ _ (by revert i; decide +kernel)

/-- A circuit has degree zero or two at every vertex. -/
theorem degreeIn_circuit {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : LoopMultigraph V E} (C : G.OrdinaryCircuit) (v : V) :
    G.degreeIn C.edges v = 0 ∨ G.degreeIn C.edges v = 2 := by
  by_cases h : v ∈ G.edgeSupport C.edges
  · exact Or.inr (C.twoRegular v h)
  · left
    rw [← G.degreeIn_pos_iff_mem_edgeSupport] at h
    omega

/-- Apart from the three edges at an outer vertex, no edge has an end there. -/
theorem off_outV : ∀ i : Fin 5, ∀ e, e ≠ outer i → e ≠ outer (i + 4) → e ≠ spoke i →
    decide (petersen.endAt e 0 = outV i) = decide (petersen.endAt e 1 = outV i) := by
  decide +kernel

theorem off_inV : ∀ i : Fin 5, ∀ e, e ≠ inner i → e ≠ inner (i + 3) → e ≠ spoke i →
    decide (petersen.endAt e 0 = inV i) = decide (petersen.endAt e 1 = inV i) := by
  decide +kernel

theorem spoke_outV : ∀ i : Fin 5,
    decide (petersen.endAt (spoke i) 0 = outV i) ≠ decide (petersen.endAt (spoke i) 1 = outV i) := by
  decide

theorem spoke_inV : ∀ i : Fin 5,
    decide (petersen.endAt (spoke i) 0 = inV i) ≠ decide (petersen.endAt (spoke i) 1 = inV i) := by
  decide

/-- The side of the omitted spoke `k`: the outer path with labels `k - 1, k, k + 1` and the inner
path with labels `k - 1, k + 1`. -/
def side (k : Fin 5) (v : Fin 10) : Bool :=
  decide (v = outV k ∨ v = outV (k + 1) ∨ v = outV (k + 4) ∨ v = inV (k + 1) ∨ v = inV (k + 4))

/-- The spoke `k` joins the two sides, and every other spoke stays on one side. -/
theorem side_spoke : ∀ k i : Fin 5,
    side k (petersen.endAt (spoke i) 0) = side k (petersen.endAt (spoke i) 1) ↔ i ≠ k := by
  decide +kernel

/-- The spoke `k` separates the rim edges outside the sets `o` and `p`. -/
def Separates (o p : Fin 5 → Bool) (k : Fin 5) : Prop :=
  (∀ i, o i = false →
      side k (petersen.endAt (outer i) 0) = side k (petersen.endAt (outer i) 1)) ∧
    ∀ i, p i = false →
      side k (petersen.endAt (inner i) 0) = side k (petersen.endAt (inner i) 1)

instance (o p : Fin 5 → Bool) (k : Fin 5) : Decidable (Separates o p k) := by
  unfold Separates
  infer_instance

/-- The case check of the manuscript. If the used rim edges form a matching on each rim and cover
the same labels on the two rims, some spoke separates the retained rim edges. -/
theorem exists_side : ∀ o : Fin 5 → Bool, (∀ i, ¬ (o i = true ∧ o (i + 4) = true)) →
    ∀ p : Fin 5 → Bool, (∀ i, ¬ (p i = true ∧ p (i + 3) = true)) →
    (∀ i, xor (o i) (o (i + 4)) = xor (p i) (p (i + 3))) → (∃ i, o i = true ∨ p i = true) →
    ∃ k, Separates o p k := by
  decide +kernel

/-- **The exception.** Deleting the rim edges of a circuit from the Petersen graph always creates a
bridge. -/
theorem not_bridgeless (C : petersen.OrdinaryCircuit) :
    ¬ (deleteEdges petersen (C.edges ∩ petersenRim)).IsBridgeless := by
  intro hB
  have hs : ∀ i, spoke i ∉ C.edges ∩ petersenRim :=
    fun i h ↦ spoke_notMem i (Finset.mem_inter.mp h).2
  -- at most one rim edge at every vertex
  have ho : ∀ i, ¬ (outer i ∈ C.edges ∧ outer (i + 4) ∈ C.edges) := by
    rintro i ⟨h1, h2⟩
    refine spoke_outV i (hB ⟨spoke i, hs i⟩ (fun v ↦ decide (v = outV i)) fun f hf ↦ ?_)
    refine off_outV i f.1 ?_ ?_ fun h ↦ hf (Subtype.ext h)
    · exact fun h ↦ f.2 (h ▸ Finset.mem_inter.mpr ⟨h1, outer_mem i⟩)
    · exact fun h ↦ f.2 (h ▸ Finset.mem_inter.mpr ⟨h2, outer_mem _⟩)
  have hp : ∀ i, ¬ (inner i ∈ C.edges ∧ inner (i + 3) ∈ C.edges) := by
    rintro i ⟨h1, h2⟩
    refine spoke_inV i (hB ⟨spoke i, hs i⟩ (fun v ↦ decide (v = inV i)) fun f hf ↦ ?_)
    refine off_inV i f.1 ?_ ?_ fun h ↦ hf (Subtype.ext h)
    · exact fun h ↦ f.2 (h ▸ Finset.mem_inter.mpr ⟨h1, inner_mem i⟩)
    · exact fun h ↦ f.2 (h ▸ Finset.mem_inter.mpr ⟨h2, inner_mem _⟩)
  -- a spoke is used exactly when a rim edge is used at either of its ends
  have hos : ∀ i, spoke i ∈ C.edges ↔ (outer i ∈ C.edges ∨ outer (i + 4) ∈ C.edges) := by
    intro i
    have h := degreeIn_circuit C (outV i)
    rw [degreeIn_outV] at h
    have := ho i
    split_ifs at h <;> simp_all
  have hps : ∀ i, spoke i ∈ C.edges ↔ (inner i ∈ C.edges ∨ inner (i + 3) ∈ C.edges) := by
    intro i
    have h := degreeIn_circuit C (inV i)
    rw [degreeIn_inV] at h
    have := hp i
    split_ifs at h <;> simp_all
  obtain ⟨k, hk1, hk2⟩ := exists_side (fun i ↦ decide (outer i ∈ C.edges))
    (fun i ↦ by simpa using ho i) (fun i ↦ decide (inner i ∈ C.edges))
    (fun i ↦ by simpa using hp i)
    (fun i ↦ by
      have h1 := (hos i).symm.trans (hps i)
      have h2 := ho i
      have h3 := hp i
      by_cases a : outer i ∈ C.edges <;> by_cases b : outer (i + 4) ∈ C.edges <;>
        by_cases c : inner i ∈ C.edges <;> by_cases d : inner (i + 3) ∈ C.edges <;> simp_all)
    (by
      obtain ⟨e, he⟩ := C.nonempty
      rcases edge_cases e with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨i, Or.inl (by simpa using he)⟩
      · rcases (hos i).mp he with h | h
        · exact ⟨i, Or.inl (by simpa using h)⟩
        · exact ⟨i + 4, Or.inl (by simpa using h)⟩
      · exact ⟨i, Or.inr (by simpa using he)⟩)
  -- the spoke `k` is a bridge
  refine (side_spoke k k).mp (hB ⟨spoke k, hs k⟩ (side k) fun f hf ↦ ?_) rfl
  obtain ⟨f, hfD⟩ := f
  change side k (petersen.endAt f 0) = side k (petersen.endAt f 1)
  rcases edge_cases f with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact hk1 i (decide_eq_false fun h ↦ hfD (Finset.mem_inter.mpr ⟨h, outer_mem i⟩))
  · exact (side_spoke k i).mpr fun h ↦ hf (Subtype.ext (congrArg spoke h))
  · exact hk2 i (decide_eq_false fun h ↦ hfD (Finset.mem_inter.mpr ⟨h, inner_mem i⟩))

universe u v

/-- The standard Petersen display has no removable circuit. -/
theorem petersenDisplayStatement : PetersenDisplayStatement.{u, v} := by
  rintro V E _ _ _ _ G D ⟨f, hf⟩ ⟨C, hC⟩
  refine not_bridgeless (f.ordinaryCircuit C) (Bridge.isBridgeless_of_isTwoConnected
    (Bridge.isTwoConnected_of_joins f.vertexEquiv (fun x ↦ ?_) hC))
  have hx : f.edgeEquiv x.1 ∉ (f.ordinaryCircuit C).edges ∩ petersenRim := by
    intro hh
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hh
    exact x.2 (Finset.mem_inter.mpr ⟨(f.mem_mapEdges C.edges x.1).mp h1, (hf x.1).mpr h2⟩)
  exact ⟨⟨_, hx⟩, Bridge.joins_of_iso f x.1⟩

end Petersen
end RemovableCircuits
end GraphPuzzles
