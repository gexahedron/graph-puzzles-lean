module

public import GraphPuzzles.FrankNonStrong.StatementsPre

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 6

Critical snarks with a cyclic 4-edge cut (`sec:fourcut` of *Graph Puzzles IV.10*).

* The four edges of the cut are numbered by `j : Fin 4 → E` (`IsNumbering`).
* A pattern is a number `t : Fin 4` (`IsPattern`): `t = 0` means that all four terminals have the
  same colour, and `t ≠ 0` that the terminals `0`, `t` have one colour and the other two another
  colour.
* A shore is isochromatic if it has a colouring with four equal terminals, and heterochromatic
  otherwise. By Lemma 6.3 exactly one shore of each cyclic 4-edge cut is isochromatic.
* `IsFourSetting G B j` is the choice of the cut: `B` is heterochromatic and minimal, `A = Bᶜ`, and
  `{0, 1}`, `{2, 3}` are the pairs. The ends of `j i` are `innerEnd G Bᶜ (j i) = A_i` and
  `innerEnd G B (j i) = B_i`.
* Values and signs at a vertex are given by `valueAt`: positive if directed out of the vertex.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `j` numbers the four edges of the cut of `S`. -/
def IsNumbering (G : LoopMultigraph V E) (S : Finset V) (j : Fin 4 → E) : Prop :=
  Function.Injective j ∧ Finset.univ.image j = ports G S

/-- The colouring `c` has the pattern `t` on the edges `j 0, …, j 3`. For `t = 0` all colours are
equal; for `t ≠ 0` the terminals `0`, `t` have the same colour, the other two have the same colour,
and these two colours are different. -/
def IsPattern (j : Fin 4 → E) (c : E → Fin 3) (t : Fin 4) : Prop :=
  if t = 0 then ∀ i, c (j i) = c (j 0)
  else (∀ i, c (j i) = c (j 0) ↔ i = 0 ∨ i = t) ∧
    ∀ i i', i ≠ 0 → i ≠ t → i' ≠ 0 → i' ≠ t → c (j i) = c (j i')

/-- Some colouring of `S` has the pattern `t`. -/
def HasPattern (G : LoopMultigraph V E) (S : Finset V) (j : Fin 4 → E) (t : Fin 4) : Prop :=
  ∃ c, IsShoreColouring G S c ∧ IsPattern j c t

/-- `S` is isochromatic: it has a colouring in which all terminals have the same colour. -/
def IsIsochromatic (G : LoopMultigraph V E) (S : Finset V) : Prop :=
  ∃ c, IsShoreColouring G S c ∧ ∀ e ∈ ports G S, ∀ f ∈ ports G S, c e = c f

/-- "The choice of the cut": `B` is a heterochromatic shore of a cyclic 4-edge cut, every shore of a
cyclic 4-edge cut properly contained in `B` is isochromatic, and `j` numbers the joining edges so
that `{0, 1}` and `{2, 3}` are the pairs, that is, the second pattern of the isochromatic shore `Bᶜ`
is `1`. -/
structure IsFourSetting (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E) : Prop where
  snark : IsSnark G
  critical : IsCritical G
  shore : IsShore G B 4
  hetero : ¬ IsIsochromatic G B
  minimal : ∀ X, X ⊂ B → IsShore G X 4 → IsIsochromatic G X
  numbering : IsNumbering G B j
  pairs : HasPattern G Bᶜ j 1

/-- A configuration on `B`: a colouring with the colours `X, Y, X, Y` on the terminals `0, 1, 2, 3`,
a direction `F` of the `XZ`-paths and `XZ`-circuits in which the path leads from terminal `2` to
terminal `0`, and a direction `U` of the `YZ`-paths and `YZ`-circuits in which the path leads from
terminal `3` to terminal `1`. A path starts at a terminal directed into `B` and ends at one directed
out of `B`. -/
structure IsConfiguration (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E) (X Y Z : Fin 3)
    (c : E → Fin 3) (F U : E → ℤ) : Prop where
  neXY : X ≠ Y
  neXZ : X ≠ Z
  neYZ : Y ≠ Z
  colouring : IsShoreColouring G B c
  col0 : c (j 0) = X
  col1 : c (j 1) = Y
  col2 : c (j 2) = X
  col3 : c (j 3) = Y
  dirF : Directs G B c X Z F
  dirU : Directs G B c Y Z U
  start2 : valueAt G F (j 2) (innerEnd G B (j 2)) = -1
  stop0 : valueAt G F (j 0) (innerEnd G B (j 0)) = 1
  start3 : valueAt G U (j 3) (innerEnd G B (j 3)) = -1
  stop1 : valueAt G U (j 1) (innerEnd G B (j 1)) = 1

/-- The assignment `f` on `G`: `F + 2 U` on the edges with both ends in `B` with the assignments of
`B`, and `F + 2 U` with those of `A = Bᶜ` on the other edges, in particular on the joining edges. -/
def joinF (G : LoopMultigraph V E) (B : Finset V) (FA UA FB UB : E → ℤ) : E → ℤ := fun e ↦
  if Inside G B e then FB e + 2 * UB e else FA e + 2 * UA e

/-- The assignment `g` on `G`: `-2 F + U` on the edges with both ends in `B`, and `2 F - U` with the
assignments of `A = Bᶜ` on the other edges. -/
def joinG (G : LoopMultigraph V E) (B : Finset V) (FA UA FB UB : E → ℤ) : E → ℤ := fun e ↦
  if Inside G B e then -2 * FB e + UB e else 2 * FA e - UA e

end Defs

/-- **Lemma 6.2** (`fc:lem:shore`). -/
def FourShoreStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → IsCritical G → ∀ S : Finset V, IsShore G S 4 →
    DistinctPorts G S ∧
      ∀ S' : Finset V, S' ⊂ S → S'.Nonempty → 2 ≤ between G S' (S \ S')

/-- **Lemma 6.3** (`fc:lem:patterns`), with the preceding remark that every colouring has one of the
four patterns. Each shore has exactly two patterns `t ≠ t'`; the statement for the shore `Sᶜ` is the
instance `S := Sᶜ`. No pattern occurs on both shores. -/
def PatternsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → IsCritical G → ∀ (S : Finset V) (j : Fin 4 → E),
    IsShore G S 4 → IsNumbering G S j →
    (∀ c, IsShoreColouring G S c → ∃! t, IsPattern j c t) ∧
    (∃ t t', t ≠ t' ∧ ∀ i, HasPattern G S j i ↔ i = t ∨ i = t') ∧
    ∀ t, ¬ (HasPattern G S j t ∧ HasPattern G Sᶜ j t)

/-- **Lemma 6.4** (`fc:lem:separate`). The two shores of the cut are `R` and its complement. -/
def SeparateStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E), IsFourSetting G B j →
    ∀ R : Finset V, innerEnd G B (j 0) ∈ R → innerEnd G B (j 1) ∈ R → innerEnd G B (j 2) ∉ R →
      innerEnd G B (j 3) ∉ R → 5 < cutCard G R

/-- **Lemma 6.5** (`fc:lem:sign`). `C` is the isochromatic shore of a cyclic 4-edge cut, and
`j 0, j 1, j 2, j 3` are the terminals `p, q, r, s`, with the pairs `{p, q}` and `{r, s}`; `v` is
the end of `p` in `C`. For either sign `y` there are a colouring of `C` with the colours `X, X, Z,
Z` on `p, q, r, s` and a direction `U` of the `YZ`-path from `r` to `s` and of the `YZ`-circuits
such that the edge of colour `Y` at `v` has the value `y` at `v`: it leaves `v` for `y = 1` and
enters `v` for `y = -1`. -/
def SignStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → IsCritical G → ∀ (C : Finset V) (j : Fin 4 → E),
    IsShore G C 4 → IsNumbering G C j → IsIsochromatic G C → HasPattern G C j 1 →
    ∀ X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z → ∀ y : ℤ, y = 1 ∨ y = -1 →
    ∃ (c : E → Fin 3) (U : E → ℤ), IsShoreColouring G C c ∧
      c (j 0) = X ∧ c (j 1) = X ∧ c (j 2) = Z ∧ c (j 3) = Z ∧ Directs G C c Y Z U ∧
      valueAt G U (j 2) (innerEnd G C (j 2)) = -1 ∧ valueAt G U (j 3) (innerEnd G C (j 3)) = 1 ∧
      ∃ e, AtVertex G e (innerEnd G C (j 0)) ∧ c e = Y ∧ valueAt G U e (innerEnd G C (j 0)) = y

/-- **"Joining the shores"** (with "Two assignments on each shore").
(1) On `A = Bᶜ` there is a colouring in which all four terminals have colour `X`. For each such
colouring the signs `x` at `A_0, …, A_3` can be chosen to be `x₀, -x₀, x₂, -x₂` with any `x₀`, `x₂`,
and at any one vertex `A_i` the sign `y`, the value of the edge of colour `Y`, can be prescribed.
(2) For such a colouring of `A`, any colouring of `B` and any directions on both shores, the
assignments `f` and `g` have no zero values; at `B_i` the joining edge has the values `-x_i` and `-2
x_i` (`fc:eq:joinvalue`); the divergences vanish except at the `B_i`, where they are the value of
the joining edge minus the value of the terminal `i` in `f_B` or `g_B` (`fc:eq:divergence`). -/
def JoinStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E), IsFourSetting G B j →
    ∀ X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z →
    (∃ c, IsShoreColouring G Bᶜ c ∧ ∀ i, c (j i) = X) ∧
    ∀ cA, IsShoreColouring G Bᶜ cA → (∀ i, cA (j i) = X) →
      (∀ x₀ x₂ : ℤ, (x₀ = 1 ∨ x₀ = -1) → (x₂ = 1 ∨ x₂ = -1) →
        ∃ FA, Directs G Bᶜ cA X Z FA ∧
          valueAt G FA (j 0) (innerEnd G Bᶜ (j 0)) = x₀ ∧
          valueAt G FA (j 1) (innerEnd G Bᶜ (j 1)) = -x₀ ∧
          valueAt G FA (j 2) (innerEnd G Bᶜ (j 2)) = x₂ ∧
          valueAt G FA (j 3) (innerEnd G Bᶜ (j 3)) = -x₂) ∧
      (∀ (i : Fin 4) (y : ℤ), (y = 1 ∨ y = -1) →
        ∃ UA, Directs G Bᶜ cA Y Z UA ∧ ∃ e, AtVertex G e (innerEnd G Bᶜ (j i)) ∧ cA e = Y ∧
          valueAt G UA e (innerEnd G Bᶜ (j i)) = y) ∧
      ∀ cB, IsShoreColouring G B cB → ∀ FA UA FB UB : E → ℤ,
        Directs G Bᶜ cA X Z FA → Directs G Bᶜ cA Y Z UA →
        Directs G B cB X Z FB → Directs G B cB Y Z UB →
        (∀ e, joinF G B FA UA FB UB e ≠ 0 ∧ joinG G B FA UA FB UB e ≠ 0) ∧
        (∀ i, valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
            -valueAt G FA (j i) (innerEnd G Bᶜ (j i)) ∧
          valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
            -2 * valueAt G FA (j i) (innerEnd G Bᶜ (j i))) ∧
        (∀ x, (∀ i, x ≠ innerEnd G B (j i)) →
          divergence G (joinF G B FA UA FB UB) x = 0 ∧
            divergence G (joinG G B FA UA FB UB) x = 0) ∧
        ∀ i, divergence G (joinF G B FA UA FB UB) (innerEnd G B (j i)) =
            valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
              valueAt G (fun e ↦ FB e + 2 * UB e) (j i) (innerEnd G B (j i)) ∧
          divergence G (joinG G B FA UA FB UB) (innerEnd G B (j i)) =
            valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
              valueAt G (fun e ↦ -2 * FB e + UB e) (j i) (innerEnd G B (j i))

/-- **Lemma 6.6** (`fc:lem:favourable`). The signs at `B_i` are the values there of the edge `a` of
colour `X` in `F` and of the edge `b` of colour `Y` in `U`; one of the two is the joining edge `j
i`. -/
def FavourableStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E), IsFourSetting G B j →
    ∀ (X Y Z : Fin 3) (c : E → Fin 3) (F U : E → ℤ), IsConfiguration G B j X Y Z c F U →
    (∃ (i : Fin 4) (a b : E), AtVertex G a (innerEnd G B (j i)) ∧
      AtVertex G b (innerEnd G B (j i)) ∧ c a = X ∧ c b = Y ∧
      valueAt G F a (innerEnd G B (j i)) ≠ valueAt G U b (innerEnd G B (j i))) → HasPair G

/-- **Theorem 6.1** (`thm:fourcut`). -/
def FourCutStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → IsCritical G →
    ∀ X : Finset V, IsCyclicCut G X → cutCard G X = 4 → HasPair G

end FrankNonStrong
end GraphPuzzles
