module

public import GraphPuzzles.PfaffianPermutation.CutsWord

@[expose] public section

/-!
# The finite data of the three statements
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

/-- The slots of anchors in `K`, statement 1. -/
def K1 (b : Bool) : Fin 9 → Bool :=
  cond b ![false, false, false, false, true, true, true, true, false]
    ![false, false, true, true, true, true, true, true, false]

/-- The terminals, statement 1. -/
def tn1 : Fin 6 → Nm :=
  ![.S 4, .S 6, .O true 7, .I true 4, .O false 7, .I false 2]

/-- Colourings at `K`, statement 1 (first exchange). -/
def tabs1a : List Table := [
  ⟨![0, 0, 2, 1, 0, 2, 2, 2, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 1, 0, 1, 0] ![0, 0, 0, 2, 1, 0, 1, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 0, 1, 0, 0] ![0, 0, 1, 0, 2, 1, 0, 1, 0])⟩,
  ⟨![0, 0, 0, 1, 2, 0, 0, 2, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 1, 2, 1, 0] ![0, 0, 2, 0, 1, 2, 1, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 0, 1, 2, 0] ![0, 0, 1, 2, 0, 1, 2, 1, 0])⟩]

/-- Colourings at `K`, statement 1 (second exchange). -/
def tabs1b : List Table := [
  ⟨![0, 0, 0, 1, 1, 1, 1, 1, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 0, 2, 1, 0] ![0, 0, 2, 0, 2, 0, 2, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 2, 0, 2, 0] ![0, 0, 1, 2, 0, 2, 0, 2, 0])⟩,
  ⟨![0, 0, 2, 1, 1, 2, 0, 1, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 0, 1, 0, 0] ![0, 0, 0, 2, 0, 1, 2, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 2, 0, 1, 0] ![0, 0, 1, 0, 2, 0, 1, 2, 0])⟩,
  ⟨![0, 0, 2, 1, 1, 2, 0, 0, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 1, 0, 1, 0] ![0, 0, 0, 2, 0, 1, 2, 1, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 2, 1, 0, 0] ![0, 0, 1, 0, 2, 0, 1, 2, 0])⟩,
  ⟨![0, 0, 2, 1, 0, 2, 1, 1, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 2, 0, 1, 0, 0] ![0, 0, 0, 2, 1, 0, 2, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 2, 0, 1, 0] ![0, 0, 1, 0, 2, 1, 0, 2, 0])⟩,
  ⟨![0, 0, 2, 2, 0, 1, 1, 0, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 1, 2, 0, 1, 0] ![0, 0, 0, 1, 2, 0, 2, 1, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 1, 2, 0, 0] ![0, 0, 1, 0, 1, 2, 0, 2, 0])⟩,
  ⟨![0, 0, 2, 2, 0, 0, 0, 0, 0],
    (fun b ↦ cond b ![0, 0, 0, 0, 1, 2, 1, 0, 0] ![0, 0, 0, 1, 2, 1, 2, 1, 0]),
    (fun b ↦ cond b ![0, 0, 0, 0, 0, 1, 2, 1, 0] ![0, 0, 1, 0, 1, 2, 1, 2, 0])⟩]

/-- The slots of anchors in `K`, statement 2. -/
def K2 (b : Bool) : Fin 9 → Bool :=
  cond b ![true, true, true, true, true, true, false, false, false]
    ![true, false, false, false, false, false, true, true, true]

/-- The terminals, statement 2. -/
def tn2 : Fin 6 → Nm :=
  ![.S 1, .S 3, .O false 0, .I false 6, .O true 5, .I true 0]

/-- Colourings at `K`, statement 2 (first exchange). -/
def tabs2a : List Table := [
  ⟨![2, 0, 0, 2, 0, 0, 1, 2, 2],
    (fun b ↦ cond b ![0, 2, 1, 0, 1, 0, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 1, 0]),
    (fun b ↦ cond b ![1, 0, 2, 1, 0, 1, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 2, 0, 1])⟩,
  ⟨![0, 2, 0, 0, 0, 0, 1, 2, 0],
    (fun b ↦ cond b ![2, 0, 1, 2, 1, 0, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 1, 2]),
    (fun b ↦ cond b ![1, 2, 0, 1, 2, 1, 0, 0, 0] ![2, 0, 0, 0, 0, 0, 2, 0, 1])⟩]

/-- Colourings at `K`, statement 2 (second exchange). -/
def tabs2b : List Table := [
  ⟨![0, 1, 0, 1, 0, 0, 1, 1, 1],
    (fun b ↦ cond b ![2, 0, 2, 0, 2, 0, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 2, 0, 2]),
    (fun b ↦ cond b ![1, 2, 0, 2, 0, 2, 0, 0, 0] ![2, 0, 0, 0, 0, 0, 0, 2, 0])⟩,
  ⟨![2, 1, 0, 0, 0, 0, 1, 1, 2],
    (fun b ↦ cond b ![0, 2, 0, 1, 2, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 2, 0, 1]),
    (fun b ↦ cond b ![1, 0, 2, 0, 1, 2, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 2, 0])⟩,
  ⟨![2, 1, 0, 0, 0, 0, 1, 0, 2],
    (fun b ↦ cond b ![0, 2, 0, 1, 2, 1, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 2, 1, 0]),
    (fun b ↦ cond b ![1, 0, 2, 0, 1, 2, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 2, 1])⟩,
  ⟨![2, 0, 0, 1, 0, 0, 1, 1, 2],
    (fun b ↦ cond b ![0, 2, 1, 0, 2, 0, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 2, 0, 1]),
    (fun b ↦ cond b ![1, 0, 2, 1, 0, 2, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 2, 0])⟩,
  ⟨![2, 0, 0, 1, 0, 0, 2, 0, 1],
    (fun b ↦ cond b ![0, 1, 2, 0, 2, 1, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 1, 2, 0]),
    (fun b ↦ cond b ![1, 0, 1, 2, 0, 2, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 0, 1, 2])⟩,
  ⟨![2, 0, 0, 0, 0, 0, 2, 0, 0],
    (fun b ↦ cond b ![0, 1, 2, 1, 2, 1, 0, 0, 0] ![0, 0, 0, 0, 0, 0, 1, 2, 1]),
    (fun b ↦ cond b ![1, 0, 1, 2, 1, 2, 0, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 1, 2])⟩]

/-- The slots of anchors in `K`, statement 3. -/
def K3 (b : Bool) : Fin 9 → Bool :=
  cond b ![true, false, true, true, true, false, true, true, true]
    ![true, true, true, true, true, true, false, false, false]

/-- The terminals, statement 3. -/
def tn3 : Fin 7 → Nm :=
  ![.S 8, .O false 5, .I false 0, .O true 0, .I true 2, .O true 4, .I true 6]

/-- Colourings at `K`, statement 3. -/
def tabs3 : List Table := [
  ⟨![2, 2, 0, 1, 2, 0, 0, 0, 0],
    (fun b ↦ cond b ![1, 0, 1, 2, 0, 0, 2, 1, 0] ![0, 1, 2, 0, 1, 2, 0, 0, 0]),
    (fun b ↦ cond b ![0, 0, 0, 1, 2, 0, 1, 2, 1] ![1, 0, 1, 2, 0, 1, 0, 0, 0])⟩,
  ⟨![0, 0, 2, 1, 0, 2, 0, 0, 0],
    (fun b ↦ cond b ![1, 0, 1, 2, 0, 0, 0, 1, 2] ![2, 1, 0, 2, 1, 0, 0, 0, 0]),
    (fun b ↦ cond b ![2, 0, 2, 1, 2, 0, 1, 0, 1] ![1, 2, 1, 0, 2, 1, 0, 0, 0])⟩,
  ⟨![2, 1, 0, 2, 2, 0, 0, 0, 2],
    (fun b ↦ cond b ![1, 0, 0, 1, 0, 0, 2, 1, 0] ![0, 2, 1, 0, 1, 2, 0, 0, 0]),
    (fun b ↦ cond b ![0, 0, 2, 0, 1, 0, 1, 2, 1] ![1, 0, 2, 1, 0, 1, 0, 0, 0])⟩]

end Cuts
end PfaffianPermutation
end GraphPuzzles
