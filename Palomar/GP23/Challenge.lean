module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Graph Puzzles II.3 · A universal S⁵-flow

Theorem 1.1 gives a single explicit set of 64 unit vectors that works for every finite
bridgeless graph. It suffices to look for a flow in this finite set to detect bridgelessness.
The first four declarations about the set check its size, central symmetry, lengths and field
of coordinates. The flow equivalence quantifies over all finite multigraphs, including loops,
parallel edges and disconnected graphs. Each edge runs from its end numbered 0 to its end
numbered 1. At every vertex the sum of outgoing vectors equals the sum of incoming vectors.
Reversing one edge and negating its value preserves this rule and the allowed set.

Seymour's six-flow theorem gives every bridgeless graph an integer flow with values in
`{±1, …, ±5}`. This input to the proof is also compared here. Proposition 5.1 adds eight
signed coordinate vectors to obtain the 72 unit roots of type E₆ and shows that any real
field of coordinates for a congruent copy of the original set contains √3. We specify the
type by a base with the E₆ Cartan matrix. These comparisons concern the two numbered
results and the six-flow theorem. They leave the auxiliary constructions in the proof
development and make no claim of minimality for the size or dimension of the set.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends per edge. Loops and parallel edges are allowed. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

end GraphPuzzles

namespace GraphPuzzles.Palomar.GP23

open scoped BigOperators RealInnerProductSpace

/-- An encoded vector `(a U + b V, w / 2)`. -/
abbrev Code := ℤ × ℤ × (Fin 4 → ℤ)

/-- `U = (1/2, 1/2)`. -/
noncomputable def U : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]

/-- `V = ((1+√3)/4, (1-√3)/4)`. -/
noncomputable def V : EuclideanSpace ℝ (Fin 2) := !₂[(1 + √3) / 4, (1 - √3) / 4]

/-- The vector `(p, w) ∈ ℝ² × ℝ⁴ = ℝ⁶`. -/
noncomputable def join (p : EuclideanSpace ℝ (Fin 2)) (w : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  !₂[p 0, p 1, w 0, w 1, w 2, w 3]

/-- The vector `(a U + b V, w / 2)` encoded by a code. -/
noncomputable def vec (c : Code) : EuclideanSpace ℝ (Fin 6) :=
  join ((c.1 : ℝ) • U + (c.2.1 : ℝ) • V) (fun i ↦ (c.2.2 i : ℝ) / 2)

/-! ### Codes -/

/-- `(a, b) ∈ {±(1,0), ±(0,1), ±(1,-1)}`, i.e. `a U + b V ∈ {±U, ±V, ±(U - V)}`. -/
def IsPair (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
    (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)

instance (a b : ℤ) : Decidable (IsPair a b) := by unfold IsPair; infer_instance

/-- The support of an integer vector of length four. -/
def supp (w : Fin 4 → ℤ) : Finset (Fin 4) := Finset.univ.filter fun i ↦ w i ≠ 0

/-- The two supports allowed for `p = a U + b V` are
`{1,3}, {0,2}` for `p = ±U`, `{2,3}, {0,1}` for `p = ±V`, and `{1,2}, {0,3}` for `p = ±(U - V)`.
Indices `0,1,2,3` correspond to `00,10,01,11` in the paper. -/
def allowedSupports (a b : ℤ) : Finset (Fin 4) × Finset (Fin 4) :=
  if b = 0 then ({1, 3}, {0, 2}) else if a = 0 then ({2, 3}, {0, 1}) else ({1, 2}, {0, 3})

/-- Codes of `𝒫₁`. -/
def IsP1Code (c : Code) : Prop :=
  IsPair c.1 c.2.1 ∧ (∀ i, c.2.2 i = -1 ∨ c.2.2 i = 0 ∨ c.2.2 i = 1) ∧
    (supp c.2.2 = (allowedSupports c.1 c.2.1).1 ∨ supp c.2.2 = (allowedSupports c.1 c.2.1).2)

/-- Codes of `𝒫₂`. -/
def IsP2Code (c : Code) : Prop :=
  c.1 = 0 ∧ c.2.1 = 0 ∧ ∀ i, c.2.2 i = -1 ∨ c.2.2 i = 1

instance (c : Code) : Decidable (IsP1Code c) := by unfold IsP1Code; infer_instance
instance (c : Code) : Decidable (IsP2Code c) := by unfold IsP2Code; infer_instance

/-- The values `{-1, 0, 1}`. -/
def trit : Finset ℤ := {-1, 0, 1}

/-- The box `{-1,0,1}⁶` of codes. -/
def box : Finset Code :=
  trit ×ˢ trit ×ˢ Fintype.piFinset fun _ ↦ trit

/-- The codes of `𝒫₁`. -/
def P1codes : Finset Code := box.filter IsP1Code

/-- The codes of `𝒫₂`. -/
def P2codes : Finset Code := box.filter IsP2Code

/-- The codes of `𝒫`. -/
def Pcodes : Finset Code := P1codes ∪ P2codes

/-- The set `𝒫 = 𝒫₁ ∪ 𝒫₂ ⊂ S⁵ ∩ ℚ(√3)⁶` of Theorem 1.1. -/
noncomputable def P : Finset (EuclideanSpace ℝ (Fin 6)) := Pcodes.image vec

/-- The values `{-2, 0, 2}`. -/
def evenTrit : Finset ℤ := {-2, 0, 2}

/-- Codes for `𝒫₀` have one coordinate `±2` in `w` (giving `±1` in `ℝ⁶`) and three zeros. -/
def P0codes : Finset Code :=
  ((Fintype.piFinset fun _ : Fin 4 ↦ evenTrit).filter fun w ↦ ∑ i, w i * w i = 4).image
    fun w ↦ ((0 : ℤ), (0 : ℤ), w)

/-- The codes of `𝒫 ∪ 𝒫₀`. -/
def rootCodes : Finset Code := Pcodes ∪ P0codes

/-- The set `𝒫₀ ⊂ ℝ⁶` of the eight vectors `(0, ±e_i)`. -/
noncomputable def P0 : Finset (EuclideanSpace ℝ (Fin 6)) := P0codes.image vec

/-- The root system `𝒫 ∪ 𝒫₀`. -/
noncomputable def Phi : Finset (EuclideanSpace ℝ (Fin 6)) := rootCodes.image vec

universe u v

/-- A crystallographic root system in the sense of the paper is a finite set of
unit vectors spanning the space, with `2⟨r, u⟩ ∈ ℤ` and `u - 2⟨r, u⟩ r ∈ Φ` for `r, u ∈ Φ`. -/
def IsRootSystem {n : ℕ} (Φ : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ r ∈ Φ, ‖r‖ = 1) ∧ Submodule.span ℝ (Φ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ ∧
    ∀ r ∈ Φ, ∀ u ∈ Φ, (∃ m : ℤ, 2 * ⟪r, u⟫ = m) ∧ u - (2 * ⟪r, u⟫) • r ∈ Φ

/-- A base of type `E₆` consists of six linearly independent roots in `Φ` with Cartan matrix
`2⟨bᵢ, bⱼ⟩ / ⟨bⱼ, bⱼ⟩ = (CartanMatrix.E 6)`, such that every root is an integer combination of them
with all coefficients `≥ 0` or all `≤ 0`. -/
def HasBaseOfTypeE6 (Φ : Finset (EuclideanSpace ℝ (Fin 6))) : Prop :=
  ∃ b : Fin 6 → EuclideanSpace ℝ (Fin 6), (∀ i, b i ∈ Φ) ∧ LinearIndependent ℝ b ∧
    (∀ i j, 2 * ⟪b i, b j⟫ / ⟪b j, b j⟫ = CartanMatrix.E 6 i j) ∧
    ∀ r ∈ Φ, ∃ k : Fin 6 → ℤ, r = ∑ i, (k i : ℝ) • b i ∧ ((∀ i, 0 ≤ k i) ∨ ∀ i, k i ≤ 0)

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless {V : Type u} {E : Type v} [Fintype V] [Fintype E] (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

/-- The set in Theorem 1.1 has exactly 64 elements. -/
theorem card_P : P.card = 64 := by sorry

/-- Negation preserves the set in Theorem 1.1. -/
theorem P_centrallySymmetric (x : EuclideanSpace ℝ (Fin 6)) : -x ∈ P ↔ x ∈ P := by sorry

/-- Every vector in the set has Euclidean norm one. -/
theorem norm_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) : ‖x‖ = 1 := by sorry

/-- Each coordinate lies in `ℚ(√3)`. -/
theorem coord_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) (i : Fin 6) :
    ∃ q r : ℚ, x i = q + r * √3 := by sorry

/-- **Theorem 1.1.** A finite graph has a `𝒫`-flow if and only if it is bridgeless. -/
theorem theorem_1_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) :
    (∃ F : E → EuclideanSpace ℝ (Fin 6),
        (∀ x, (∑ e, if G.endAt e 0 = x then F e else 0) -
          (∑ e, if G.endAt e 1 = x then F e else 0) = 0) ∧ ∀ e, F e ∈ P) ↔
      IsBridgeless G := by sorry

/-- **Seymour's 6-flow theorem** (Seymour 1981), for graphs with loops and multiple edges. -/
theorem seymour_six_flow {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (hG : IsBridgeless G) :
    ∃ φ : E → ℤ, (∀ x, (∑ e, if G.endAt e 0 = x then φ e else 0) -
        (∑ e, if G.endAt e 1 = x then φ e else 0) = 0) ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 6 := by sorry

/-- **Proposition 5.1.** `𝒫 ∪ 𝒫₀` has `72` elements and is a crystallographic root system in
`ℝ⁶` (unit vectors spanning `ℝ⁶`, `2⟨r,u⟩ ∈ ℤ`, closed under the reflections). -/
theorem proposition_5_1_root_system : Phi = P ∪ P0 ∧ Phi.card = 72 ∧ IsRootSystem Phi := by sorry

/-- **Proposition 5.1, type `E₆`.** `𝒫 ∪ 𝒫₀` has a base with Cartan matrix
`CartanMatrix.E 6`. -/
theorem proposition_5_1_type_E6 : HasBaseOfTypeE6 Phi := by sorry

/-- **Proposition 5.1, field of definition.** If `L ⊆ ℝ` is a subfield and `L⁶` contains a set
congruent to `𝒫` (the image of `𝒫` under an isometry `g` of `ℝ⁶`), then `√3 ∈ L`. -/
theorem proposition_5_1_sqrt3 (L : Subfield ℝ)
    {g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)} (hg : Isometry g)
    (hL : ∀ x ∈ P, ∀ i, g x i ∈ L) : √3 ∈ L := by sorry

end GraphPuzzles.Palomar.GP23
