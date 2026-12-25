# FourColour — Tait's reduction of the four-colour theorem

The four-colour theorem itself is **not** proved here. This directory states it in Gonthier's
hypermap form and proves the classical, route-independent reduction (Tait 1880): the face
four-colouring theorem for planar bridgeless maps implies that every bridgeless planar cubic
multigraph is 3-edge-colourable (`FlowPolynomial.Final.TaitStatement`), hence the strict case of
the lower golden inequality in Graph Puzzles V.4. The reduction takes either
`FourColourHypermapStatement` or `FourColourMapStatement` as a hypothesis.

All theorems in `Claims.lean` depend only on `propext`, `Classical.choice`, `Quot.sound`
(`Audit.lean`).

## Statements (`Statement.lean`)

Gonthier, *Formal proof — the four-colour theorem*, Notices AMS 55 (2008); Coq development
`fourcolor`, files `hypermap.v` (`hypermap`, `glink`, `euler_lhs`, `euler_rhs`, `genus`,
`planar`), `geometry.v` (`bridgeless`), `color.v` (`coloring`, `four_colorable`), `fourcolor.v`
(`four_color_hypermap`).

| Gonthier | Lean |
|---|---|
| `hypermap`: darts with `edge`, `node`, `face`, `cancel3 edge node face` (`node (face (edge x)) = x`) | `FourColour.Hypermap` |
| `glink`, `n_comp glink` | `Hypermap.glink`, `Hypermap.numComponents` |
| `euler_lhs = 2·n_comp glink + #darts`, `euler_rhs = fcard edge + fcard node + fcard face` | `Hypermap.eulerLhs`, `Hypermap.eulerRhs` |
| `genus = (euler_lhs - euler_rhs)./2`, `planar := genus == 0` | `Hypermap.genus`, `Hypermap.Planar` |
| `bridgeless`: no `x` with `cface x (edge x)` | `Hypermap.Bridgeless` |
| `four_colorable`: `k` with `k (edge x) ≠ k x`, `k (face x) = k x` | `Hypermap.FourColourable` |
| `four_color_hypermap : planar_bridgeless G -> four_colorable G` | `FourColourHypermapStatement` (a `Prop`, not proved) |

The map form, over the combinatorial maps `(σ, α)` of `GraphPuzzles/Planarity/Map.lean`
(faces = cycles of `σ * α`, planarity = `IsPlanarMap σ α`):

```lean
def IsBridgelessMap (σ α : Perm D) : Prop := ∀ x, ¬ (σ * α).SameCycle x (α x)

def IsFaceColouring (σ α : Perm D) (k : D → Fin 4) : Prop :=
  (∀ x, k ((σ * α) x) = k x) ∧ ∀ x, k (α x) ≠ k x

def FourColourMapStatement : Prop :=
  ∀ (D : Type u) [Fintype D] [DecidableEq D] (σ α : Perm D),
    (∀ x, α (α x) = x) → (∀ x, α x ≠ x) → IsPlanarMap σ α → IsBridgelessMap σ α →
      ∃ k : D → Fin 4, IsFaceColouring σ α k
```

`fourColourMap_of_hypermap : FourColourHypermapStatement → FourColourMapStatement` via the
hypermap `edge = α`, `node = σ⁻¹`, `face = σ * α` (`hypermapOfMap`); for a fixed-point-free
involution `α`, `IsPlanarMap σ α` gives Gonthier's `genus = 0` (`hypermapOfMap_planar`: the
number of darts is `2·#cycles α`, `σ⁻¹` has the cycles of `σ`, and `glink` has the components of
`⟨σ, α⟩`).

## Tait's reduction (`Tait.lean`)

| Step | Declaration |
|---|---|
| In a planar map, splicing a dart `x` whose edge mate lies in its own face disconnects `x` from its vertex (Euler count: the vertex and the face both split, so the components grow by one) | `not_orbit_splice_of_sameCycle_face` |
| **Main lemma**: in a genus-zero rotation system an edge with the same face on both sides is a bridge (explicit cut two-colouring; pendant edges handled separately) | `exists_cut_of_sameCycle_face` |
| The planar map of a bridgeless multigraph is bridgeless (any degrees, any number of components) | `isBridgelessMap_of_isBridgeless` |
| At a cubic vertex the rotation is a 3-cycle through all three half-edges | `rot_cubic` |
| Tait's colouring `e ↦ k (e,0) + k (e,1)` in `Color = F₂ × F₂` is a proper 3-edge-colouring | `taitColouring`, `properOff_taitColouring` |
| Tait's direction | `taitStatement_of_fourColourMap`, `taitStatement_of_fourColourHypermap` |

## Claims (`Claims.lean`)

* `fourColourMap_of_hypermap`, `hypermapOfMap_planar`
* `exists_cut_of_sameCycle_face`, `isBridgelessMap_of_isBridgeless`, `properOff_taitColouring`
  (unconditional)
* `taitStatement_of_fourColourMap : FourColourMapStatement.{u₂} → Final.TaitStatement.{u₁, u₂}`
* `taitStatement_of_fourColourHypermap`
* `not_isPlanar_of_fourColourMap`: given the four-colour theorem, snarks (bridgeless cubic,
  not 3-edge-colourable) are not planar
* `golden_strict_of_fourColourMap`, `golden_strict_of_fourColourHypermap`: given the
  four-colour theorem, `F_G(2 - φ)² < (-φ)^m F_G(3 - φ)` for every bridgeless cubic `G` without a
  proper 3-edge-colouring (via `Final.theorem_golden_strict_of_tait`)

## Deviations and conventions

* **Node orientation.** In the map form Gonthier's `node` is `σ⁻¹`, the inverse of the rotation
  of `Planarity`; `edge` and `face` are literally `α` and `σ * α`. This only reverses the
  orientation of the vertex cycles; it is forced by `cancel3` once the faces are `σ * α`.
* **Permutations instead of functions.** Gonthier's `edge`, `node`, `face` are functions on a
  finite type satisfying `cancel3`; here they are `Equiv.Perm D` (on a finite type `cancel3`
  makes all three bijective). Cycle counts are `Planarity.numCycles` (fixed points count), the
  components are the classes of the equivalence closure of `glink` (for permutations the same
  as Gonthier's `connect glink`).
* **Colours** are `Fin 4` (Gonthier: a four-constructor type). Tait's colouring reads `Fin 4` as
  the Klein group `GraphPuzzles.Color = F₂ × F₂` through `finFourToColor`
  (`0, 1, 2, 3 ↦ (0,0), (1,0), (0,1), (1,1)`).
* **Maps only.** `FourColourMapStatement` is Gonthier's statement for hypermaps whose edge
  permutation is a fixed-point-free involution (plain maps), which is all Tait's reduction
  needs. The hypothesis `∀ x, α x ≠ x` is implied by bridgelessness and is kept for readability.
* The Coq definitions were transcribed from the `fourcolor` development as described above.
* The converse (a 3-edge-colouring of a planar cubic map gives a face four-colouring) is not
  formalized; it is not needed.
