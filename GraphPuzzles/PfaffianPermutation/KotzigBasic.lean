module

public import GraphPuzzles.PfaffianPermutation.StatementsKotzig
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-!
# Kotzig's theorem: cuts, exchanges and the contraction step

A bridge of the matching is described by a vertex set whose boundary is this one edge
(`HasBridge`). The file contains the exchange along a 4-cycle, the choice of a small cut and the
step that removes a vertex of degree two together with its mate.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Kotzig

variable {V : Type}

/-- Some edge `{v, μ v}` is the whole boundary of a vertex set. -/
def HasBridge (G : SimpleGraph V) (μ : V → V) : Prop :=
  ∃ (v : V) (A : Set V), μ v ≠ v ∧ v ∈ A ∧ μ v ∉ A ∧
    ∀ x y, G.Adj x y → x ∈ A → y ∉ A → x = v ∧ y = μ v

/-- The boundary of `A` consists of the edge `p q`, not in the matching, and `c (μ c)`; the ends
`p` and `c` lie in `A`. -/
def IsCut (G : SimpleGraph V) (μ : V → V) (A : Set V) (p q c : V) : Prop :=
  G.Adj p q ∧ μ p ≠ q ∧ p ∈ A ∧ q ∉ A ∧ μ c ≠ c ∧ c ∈ A ∧ μ c ∉ A ∧
    ∀ x y, G.Adj x y → x ∈ A → y ∉ A → (x = p ∧ y = q) ∨ (x = c ∧ y = μ c)

theorem not_reachable_of_hasBridge {G : SimpleGraph V} {μ : V → V} (h : HasBridge G μ) :
    ∃ v, μ v ≠ v ∧ ¬ (G.deleteEdges {s(v, μ v)}).Reachable v (μ v) := by
  obtain ⟨v, A, hv, hvA, hmA, hA⟩ := h
  refine ⟨v, hv, fun ⟨p⟩ => ?_⟩
  have key : ∀ x y, (G.deleteEdges {s(v, μ v)}).Walk x y → x ∈ A → y ∈ A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      refine ih (by_contra fun hy => ?_)
      rw [SimpleGraph.deleteEdges_adj] at hxy
      obtain ⟨rfl, rfl⟩ := hA x y hxy.1 hx hy
      exact hxy.2 rfl
  exact hmA (key _ _ p hvA)

/-- Exchange: `a`, `b` become mates, and so do their former mates. -/
noncomputable def exch (μ : V → V) (a b x : V) : V :=
  open Classical in
  if x = a then b else if x = b then a else if x = μ a then μ b else if x = μ b then μ a else μ x

theorem exch_mate {G : SimpleGraph V} {μ : V → V} {a b : V} (hinv : ∀ v, μ (μ v) = v)
    (hmove : ∀ v w, G.Adj v w → μ v ≠ v) (hab : a ≠ b)
    (hba : b ≠ μ a) (h1 : G.Adj a b) (h2 : G.Adj (μ a) (μ b))
    (hrest : ∀ v, v ≠ a → v ≠ b → v ≠ μ a → v ≠ μ b → μ v ≠ v → G.Adj v (μ v)) :
    IsMateFunction G (exch μ a b) := by
  have h1' := h1.symm
  have h2' := h2.symm
  refine ⟨fun v => ?_, fun v => ?_, fun v w hvw => ?_⟩
  · have := hinv v; have := hinv a; have := hinv b
    unfold exch; grind
  · have := hrest v
    unfold exch; grind
  · have := hmove v w hvw; have := hinv a; have := hinv b
    unfold exch; grind

/-- In a graph with only one mate function there is no alternating 4-cycle. -/
theorem no_square {G : SimpleGraph V} {μ : V → V} (hμ : IsMateFunction G μ)
    (huniq : ∀ ν : V → V, IsMateFunction G ν → ν = μ) {a b : V} (h1 : G.Adj a b)
    (hba : b ≠ μ a) : ¬ G.Adj (μ a) (μ b) := by
  intro h2
  obtain ⟨hinv, hadj, hmove⟩ := hμ
  have h := huniq _ (exch_mate hinv hmove h1.ne hba h1 h2
    fun v _ _ _ _ hv => hadj v hv)
  have := congrFun h a
  simp only [exch, ↓reduceIte] at this
  exact hba this

/-- Step (a0): an edge outside the matching is no bridge. -/
theorem no_other_bridge {G : SimpleGraph V} {μ : V → V} (hinv : ∀ v, μ (μ v) = v)
    (hadj : ∀ v, μ v ≠ v → G.Adj v (μ v)) (hno : ¬ HasBridge G μ)
    (hcut : ∀ x y, G.Adj x y → μ x ≠ y → ∃ A c, IsCut G μ A x y c)
    {x y : V} (hxy : G.Adj x y) (hm : μ x ≠ y) {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    ¬ ∀ u v, G.Adj u v → u ∈ X → v ∉ X → u = x ∧ v = y := by
  intro hX
  obtain ⟨A, c, -, -, hxA, hyA, hc, hcA, hmA, hA⟩ := hcut x y hxy hm
  -- the symmetric difference of `X` and `A` has the boundary `{c, μ c}`
  have hcc := hinv c
  have h1 := hX c (μ c) (hadj c hc)
  have h2 := hX (μ c) c (hadj c hc).symm
  by_cases hcX : c ∈ X
  · refine hno ⟨μ c, {u | ¬ (u ∈ X ↔ u ∈ A)}, ?_, ?_, ?_, fun u v h => ?_⟩
    · grind
    · simp only [Set.mem_ofPred_eq]; grind
    · simp only [Set.mem_ofPred_eq]; grind
    · have := hX u v h; have := hX v u h.symm; have := hA u v h; have := hA v u h.symm
      simp only [Set.mem_ofPred_eq]
      grind
  · refine hno ⟨c, {u | ¬ (u ∈ X ↔ u ∈ A)}, hc, ?_, ?_, fun u v h => ?_⟩
    · simp only [Set.mem_ofPred_eq]; grind
    · simp only [Set.mem_ofPred_eq]; grind
    · have := hX u v h; have := hX v u h.symm; have := hA u v h; have := hA v u h.symm
      simp only [Set.mem_ofPred_eq]
      grind

end Kotzig
end PfaffianPermutation
end GraphPuzzles
