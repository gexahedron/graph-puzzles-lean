module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Graph Puzzles V.2 — The complex flow number of the Petersen graph

Theorem 1.1 determines the least possible ratio of the largest to the smallest edge
length of a nowhere-zero complex flow on the Petersen graph. It gives the exact complex
and two-dimensional flow numbers and classifies all minimisers. Theorem 6.1 determines
exactly which triangle expansions preserve that optimum, for every attachment of the
old edges. Corollary 6.2 compares the full expansion and the first flower snark.

Fixing the orientations in the edge tables entails no restriction. Reversing an edge
negates its value and preserves its norm. This comparison concerns the results above
and the single-vertex expansion giving the first flower snark. It excludes the separate
geometric statements about tessellations and the estimates for larger flower snarks.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with labelled edges. Edge `e` runs from `endAt e 0` to `endAt e 1`. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V₁ E₁ V₂ E₂ : Type*}
  [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]

/-- An isomorphism relabels vertices and edges, allowing an independent reversal on each edge. -/
structure EndpointIso (G₁ : LoopMultigraph V₁ E₁) (G₂ : LoopMultigraph V₂ E₂) where
  vertexEquiv : V₁ ≃ V₂
  edgeEquiv : E₁ ≃ E₂
  endEquiv : ∀ _e : E₁, Fin 2 ≃ Fin 2
  map_endAt : ∀ (e : E₁) (i : Fin 2),
    vertexEquiv (G₁.endAt e i) = G₂.endAt (edgeEquiv e) (endEquiv e i)

end LoopMultigraph

end GraphPuzzles

namespace Palomar.GP52

open GraphPuzzles

/-- The Petersen graph has the outer circuit `0 … 4`, the spokes `i — 5 + i`, and the inner pentagram
`5 + i — 5 + (i + 2 mod 5)`. -/
def petersen : LoopMultigraph (Fin 10) (Fin 15) :=
  ⟨![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 0],
     ![0, 5], ![1, 6], ![2, 7], ![3, 8], ![4, 9],
     ![5, 7], ![6, 8], ![7, 9], ![8, 5], ![9, 6]]⟩

section Flows

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The net inflow of an edge function at a vertex. -/
def inflowV {M : Type*} [AddCommGroup M] (G : LoopMultigraph V E) (f : E → M) (v : V) : M :=
  ∑ e, ((if G.endAt e 1 = v then f e else 0) - (if G.endAt e 0 = v then f e else 0))

/-- An abelian-group-valued flow has zero net inflow at every vertex. -/
def IsVFlow {M : Type*} [AddCommGroup M] (G : LoopMultigraph V E) (f : E → M) : Prop :=
  ∀ v, inflowV G f v = 0

/-- An admissible flow for `r` has every edge length in `[1, r - 1]`. -/
def IsRFlow {M : Type*} [NormedAddCommGroup M] (G : LoopMultigraph V E) (r : ℝ) (f : E → M) :
    Prop :=
  IsVFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1

/-- The infimum of all admissible real parameters for flows in `M`. -/
noncomputable def flowNum (M : Type*) [NormedAddCommGroup M] (G : LoopMultigraph V E) : ℝ :=
  sInf {r : ℝ | ∃ f : E → M, IsRFlow G r f}

/-- The complex flow number `φ_c`. -/
noncomputable def phiC (G : LoopMultigraph V E) : ℝ := flowNum ℂ G

/-- The flow number `φ_d` for the Euclidean norm in dimension `d`. -/
noncomputable def phiD (d : ℕ) (G : LoopMultigraph V E) : ℝ :=
  flowNum (EuclideanSpace ℝ (Fin d)) G

/-- The ratio `rad f = max_e ‖f e‖ / min_e ‖f e‖`. -/
noncomputable def rad (f : E → ℂ) : ℝ := (⨆ e, ‖f e‖) / (⨅ e, ‖f e‖)

end Flows

section Pull

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}

/-- Relabelling an edge function, with a sign change on each reversed edge. -/
def pullIso {M : Type*} [Neg M] (σ : LoopMultigraph.EndpointIso G G') (f : E' → M) (e : E) : M :=
  if σ.endEquiv e 0 = 0 then f (σ.edgeEquiv e) else -f (σ.edgeEquiv e)

end Pull

/-! ## Triangle expansions and the first flower snark -/

/-- The ends of the edges of `petersen`. -/
abbrev pE (e : Fin 15) (i : Fin 2) : Fin 10 := petersen.endAt e i

/-- The three neighbours of each vertex, in increasing order. -/
def nb : Fin 10 → Fin 3 → Fin 10 :=
  ![![1, 4, 5], ![0, 2, 6], ![1, 3, 7], ![2, 4, 8], ![0, 3, 9],
    ![0, 7, 8], ![1, 8, 9], ![2, 5, 9], ![3, 5, 6], ![4, 6, 7]]

section Expansions

variable (S : Finset (Fin 10))

/-- In `P_S`, each vertex in `S` becomes a triangle. All others retain just index zero. -/
abbrev VS := {p : Fin 10 × Fin 3 // p.1 ∈ S ∨ p.2 = 0}
/-- Each triangle edge runs from `(x, j)` to `(x, j + 1)` for `x ∈ S`. -/
abbrev TS := {q : Fin 10 × Fin 3 // q.1 ∈ S}
/-- The edges of `P_S` comprise the old edges and the triangle edges. -/
abbrev ES := Fin 15 ⊕ TS S

/-- For neighbours `x,y`, the index `j` with `nb x j = y`. -/
def slot (x y : Fin 10) : Fin 3 := if nb x 0 = y then 0 else if nb x 1 = y then 1 else 2

/-- The end `i` of the old edge `e` in `P_S`. -/
def attach (e : Fin 15) (i : Fin 2) : VS S :=
  if h : pE e i ∈ S then ⟨(pE e i, slot (pE e i) (pE e (1 - i))), Or.inl h⟩
  else ⟨(pE e i, 0), Or.inr rfl⟩

/-- The end `i` of a triangle edge. -/
def triEnd (q : TS S) (i : Fin 2) : VS S :=
  if i = 0 then ⟨q.1, Or.inl q.2⟩ else ⟨(q.1.1, q.1.2 + 1), Or.inl q.2⟩

/-- Triangle expansion joining the edge towards neighbour number `j` at triangle vertex `j`. -/
def PS : LoopMultigraph (VS S) (ES S) :=
  ⟨fun e i => Sum.elim (fun e => attach S e i) (fun q => triEnd S q i) e⟩

/-- The full expansion `P_Δ`. -/
abbrev PDelta : LoopMultigraph (VS Finset.univ) (ES Finset.univ) := PS Finset.univ

variable (π : Fin 10 → Equiv.Perm (Fin 3))

/-- The end `i` of the old edge `e` in `PSG S π`. -/
def attachG (e : Fin 15) (i : Fin 2) : VS S :=
  if h : pE e i ∈ S then ⟨(pE e i, π (pE e i) (slot (pE e i) (pE e (1 - i)))), Or.inl h⟩
  else ⟨(pE e i, 0), Or.inr rfl⟩

/-- At each expanded `x`, attach the edge towards neighbour `j` at triangle vertex `π x j`. -/
def PSG : LoopMultigraph (VS S) (ES S) :=
  ⟨fun e i => Sum.elim (fun e => attachG S π e i) (fun q => triEnd S q i) e⟩

end Expansions

/-- Isaacs' flower snark `J₃` with claw centres 0, 1, 2, triangle 3–5 and hexagon 6–11. -/
def flowerJ3 : LoopMultigraph (Fin 12) (Fin 18) :=
  ⟨![![0, 3], ![0, 6], ![0, 9], ![1, 4], ![1, 7], ![1, 10], ![2, 5], ![2, 8], ![2, 11],
     ![3, 4], ![4, 5], ![5, 3], ![6, 7], ![7, 8], ![8, 9], ![9, 10], ![10, 11], ![11, 6]]⟩

/-- Theorem 1.1. Every nowhere-zero complex flow on the Petersen graph has ratio at least `√(7/3)`. -/
theorem theorem_1_1_rad_ge {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (hne : ∀ e, f e ≠ 0) :
    √(7 / 3) ≤ rad f := by sorry

/-- Theorem 1.1. Some nowhere-zero flow attains the bound. -/
theorem theorem_1_1_attained :
    ∃ f : Fin 15 → ℂ, IsVFlow petersen f ∧ (∀ e, f e ≠ 0) ∧ rad f = √(7 / 3) := by sorry

/-- Theorem 1.1. Both the complex and the two-dimensional flow numbers are `1 + √(7/3)`. -/
theorem theorem_1_1_phi : phiC petersen = 1 + √(7 / 3) ∧ phiD 2 petersen = 1 + √(7 / 3) := by sorry

/-- Theorem 1.1. The optimal flows form a single orbit under graph automorphisms,
positive real scaling and real-linear isometries of the complex plane. -/
theorem theorem_1_1_orbit : ∃ f₀ : Fin 15 → ℂ, ∀ f : Fin 15 → ℂ,
    (IsVFlow petersen f ∧ (∀ e, f e ≠ 0) ∧ rad f = √(7 / 3)) ↔
      ∃ σ : LoopMultigraph.EndpointIso petersen petersen, ∃ c : ℝ, 0 < c ∧ ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
        ∀ e, f e = c • L (pullIso σ f₀ e) := by sorry

/-- Theorem 6.1. No triangle expansion lowers the complex flow number. Equality holds
exactly when four distinct, pairwise nonadjacent vertices remain unexpanded. -/
theorem theorem_6_1_attach (S : Finset (Fin 10)) (π : Fin 10 → Equiv.Perm (Fin 3)) :
    phiC petersen ≤ phiC (PSG S π) ∧
    (phiC (PSG S π) = phiC petersen ↔
      ∃ v : Fin 4 → Fin 10, Function.Injective v ∧
        (∀ i j, ¬ ∃ e, (pE e 0 = v i ∧ pE e 1 = v j) ∨ (pE e 0 = v j ∧ pE e 1 = v i)) ∧
        ∀ i, v i ∉ S) := by sorry

/-- Expanding vertex 1 of the Petersen graph gives a graph isomorphic to `J₃`. -/
theorem flowerJ3_iso : Nonempty (LoopMultigraph.EndpointIso (PS {1}) flowerJ3) := by sorry

/-- Corollary 6.2. The full expansion raises the complex flow number, whereas `J₃`
has the same value as the Petersen graph. -/
theorem corollary_6_2 : phiC petersen < phiC PDelta ∧ phiC petersen = phiC flowerJ3 ∧
    phiC flowerJ3 = 1 + √(7 / 3) := by sorry

end Palomar.GP52
