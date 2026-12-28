module

public import GraphPuzzles.FrankNonStrong.StatementsPre

@[expose] public section

/-!
# Frank number of non-strong snarks: the statements of Section 3 and of Section 7

A critical edge next to a non-critical edge (`sec:adj`), the 2-factor of a critical edge
(Lemma 7.1), the graph `G ∼ e`, and the critical edges of the classes of Corollary 1.3.

The colourings of `G - {u, v}` are the colourings of the shore `S = V \ {u, v}`; its terminals are
the four edges `eP = up`, `eQ = uq`, `eR = vr`, `eS = vs` (`EdgeNbhd`).
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The conclusion of Lemma 3.4 and hypothesis of Lemma 3.1 for a colouring `c` of `G - {u, v}`: all
four terminals have colour `X`, and `p`, `r` are on different `YZ`-circuits or at odd distance on
one.

[R13] All edges of colours `Y`, `Z` have both ends in `S`, and the `YZ`-circuits are even. "On
different circuits or at odd distance on one" is expressed by a 2-colouring `χ` of the vertices that
alternates along all `YZ`-circuits and has different values at `p` and `r`: on one circuit the
values at `p` and `r` differ exactly at odd distance, and on different circuits they can be chosen
independently. -/
structure IsOddColouring (G : LoopMultigraph V E) (u v p r : V) (eP eQ eR eS : E) (X : Fin 3)
    (c : E → Fin 3) : Prop where
  colouring : IsShoreColouring G ({u, v} : Finset V)ᶜ c
  colP : c eP = X
  colQ : c eQ = X
  colR : c eR = X
  colS : c eS = X
  odd : ∃ χ : V → Bool, (∀ f, Inside G ({u, v} : Finset V)ᶜ f → c f ≠ X →
    χ (G.endAt f 0) ≠ χ (G.endAt f 1)) ∧ χ p ≠ χ r

/-- The setting of "Six terminals": `uv` is critical, `up` is not, `eA`, `eB` are the edges at `p`
other than `up`, and `eC`, `eD` are the edges at `r` other than `rv`. The six terminals of
`N = G - {p, u, v, r}` are `eA, eB, eQ, eS, eC, eD`; two of them may have the same end in `N`. -/
structure SixTerminals (G : LoopMultigraph V E) (e : E) (u v p q r s : V)
    (eP eQ eR eS eA eB eC eD : E) : Prop where
  nbhd : EdgeNbhd G e u v p q r s eP eQ eR eS
  critical : IsCriticalEdge G e
  nonCritical : ¬ IsCriticalEdge G eP
  atA : AtVertex G eA p
  atB : AtVertex G eB p
  atC : AtVertex G eC r
  atD : AtVertex G eD r
  neAP : eA ≠ eP
  neBP : eB ≠ eP
  neAB : eA ≠ eB
  neCR : eC ≠ eR
  neDR : eD ≠ eR
  neCD : eC ≠ eD

/-- The set `N_i` of colourings of `N`: `q`, `s` have colour `X`, `a`, `b` have colour `Y`, and `c`,
`d` have colour `i`. -/
noncomputable def sixClass (G : LoopMultigraph V E) (N : Finset V) (eA eB eQ eS eC eD : E)
    (X Y i : Fin 3) : Finset (E → Fin 3) := by
  classical
  exact Finset.univ.filter fun c ↦ IsShoreColouring G N c ∧ c eQ = X ∧ c eS = X ∧ c eA = Y ∧
    c eB = Y ∧ c eC = i ∧ c eD = i

/-- The colouring is crossing: each of the two `YZ`-paths joins one of `a`, `b` to one of `c`, `d`.
-/
def IsCrossing (G : LoopMultigraph V E) (N : Finset V) (eA eB eC eD : E) (Y Z : Fin 3)
    (c : E → Fin 3) : Prop :=
  (SameKempe G N c Y Z eA eC ∧ SameKempe G N c Y Z eB eD) ∨
    (SameKempe G N c Y Z eA eD ∧ SameKempe G N c Y Z eB eC)

end Defs

/-- **Lemma 3.1** (`adj:criterion`). -/
def CriterionStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS : E), EdgeNbhd G e u v p q r s eP eQ eR eS →
    IsCriticalEdge G e → ∀ (X : Fin 3) (c : E → Fin 3),
    IsOddColouring G u v p r eP eQ eR eS X c → HasPair G

/-- **Lemma 3.2** (`adj:restriction`). -/
def RestrictionStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS eA eB eC eD : E),
    SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD →
    ∀ c, IsShoreColouring G ({p, u, v, r} : Finset V)ᶜ c → c eC ≠ c eD →
      c eA ≠ c eB ∧ c eA ≠ c eQ ∧ c eB ≠ c eQ

open Classical in
/-- **Lemma 3.3** (`adj:count`). The three classes have the same size, and `N_Y`, `N_Z` have equally
many crossing colourings. -/
def CrossingCountStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS eA eB eC eD : E),
    SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD →
    ∀ X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z →
      let N := ({p, u, v, r} : Finset V)ᶜ
      let cl := sixClass G N eA eB eQ eS eC eD X Y
      (cl X).card = (cl Y).card ∧ (cl Y).card = (cl Z).card ∧
        ((cl Y).filter (IsCrossing G N eA eB eC eD Y Z)).card =
          ((cl Z).filter (IsCrossing G N eA eB eC eD Y Z)).card

/-- **Lemma 3.4** (`adj:odd`). The vertex `r` is any neighbour of `v` other than `u`, since the
names `r` and `s` in `EdgeNbhd` can be exchanged. -/
def OddDistanceStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    ∀ (e : E) (u v p q r s : V) (eP eQ eR eS : E), EdgeNbhd G e u v p q r s eP eQ eR eS →
    IsCriticalEdge G e → ¬ IsCriticalEdge G eP →
    ∀ X : Fin 3, ∃ c, IsOddColouring G u v p r eP eQ eR eS X c

/-- **Theorem 3.5** (`thm:adjacent`). -/
def AdjacentStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → ∀ (e f : E) (i j : Fin 2),
    G.endAt e i = G.endAt f j → IsCriticalEdge G e → ¬ IsCriticalEdge G f → HasPair G

/-! ### Section 7 -/

/-- **Lemma 7.1** (`main:twofactor`). The circuits of a 2-factor `F` are the components of the
spanning subgraph `F`. -/
def TwoFactorStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → ∀ e : E,
    IsCriticalEdge G e ↔ ∃ F : Finset E, IsTwoFactor G F ∧ ∃ Cu Cv : Finset V, Cu ≠ Cv ∧
      oddComponents G F = {Cu, Cv} ∧ G.endAt e 0 ∈ Cu ∧ G.endAt e 1 ∈ Cv

/-- **Nedela and Škoviera, Proposition 4.2**, for snarks (Section 1). The neighbours used for `G ∼
e` exist, and for every way to name them `e` is critical if and only if `G ∼ e` is
3-edge-colourable. -/
def SuppressStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → ∀ e : E, (∃ nb, IsOtherEnds G e nb) ∧
    ∀ nb, IsOtherEnds G e nb → (IsCriticalEdge G e ↔ IsColourable (suppressed G e nb))

/-- **Proof of Corollary 1.3**: a snark in one of the classes has a critical edge. The Petersen
graph is not excluded. -/
def ClassesStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G →
    (IsCritical G ∨ IsBicriticalSnark G ∨ IsHypohamiltonian G ∨ HasNearHamiltonCircuit G ∨
      HasTwoCircuitFactor G) → IsNonStrong G

end FrankNonStrong
end GraphPuzzles
