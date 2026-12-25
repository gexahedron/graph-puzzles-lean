module

public import GraphPuzzles.EvenCycles.AlgoStepSuppClaims
public import GraphPuzzles.EvenCycles.AlgoRec4
meta import GraphPuzzles.EvenCycles.AlgoStepSuppClaims
meta import GraphPuzzles.EvenCycles.AlgoRec4

@[expose] public section

/-! Exact standard-axiom guards for the claims of `AlgoStepSuppClaims` (GP III.4, Theorem 1.3,
the case steps `supp`, Lemma 2.4, and `theta`, Lemma 4.2), and runs of the programs. -/

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepSuppClaims.stepOK_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepSuppClaims.stepOK_supp

/--
info: 'GraphPuzzles.EvenCycles.AlgoStepSuppClaims.stepOK_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GraphPuzzles.EvenCycles.AlgoStepSuppClaims.stepOK_theta

namespace GraphPuzzles.EvenCycles.AlgoStepSuppAudit

open GraphPuzzles.EvenCycles.Algo GraphPuzzles.EvenCycles.Algo.Supp

/-- An unmarked dart record. -/
def udr (mv : ℕ) (mi : Fin 3) (nu : ℕ) : DR := ⟨mv, mi, false, nu, 0, 0, 0⟩

/-- The frame a cycle of length two, all signs `0`: `H` is two triangles on `{100, 20, 21}`
and `{101, 20, 21}`. -/
def cyc2 : Inst :=
  [⟨0, udr 0 0 100, udr 1 1 20, udr 1 2 21, 0, 0, 0⟩,
   ⟨1, udr 1 0 101, udr 0 1 20, udr 0 2 21, 0, 0, 0⟩]

/-- The frame a cycle of length three, signs `τ_0 = (s, 0, 0)`, `τ_1 = (s, 0, 0)`, `τ_2 = 0`;
private vertices `100, 101, 102`, edge vertices `10, 11, 12`. -/
def cyc3 (s : GraphPuzzles.F₂) : Inst :=
  [⟨0, udr 0 0 100, udr 1 2 10, udr 2 1 11, s, 0, 0⟩,
   ⟨1, udr 1 0 101, udr 2 2 12, udr 0 1 10, s, 0, 0⟩,
   ⟨2, udr 2 0 102, udr 0 2 11, udr 1 1 12, 0, 0, 0⟩]

/-- Two levels of the recursion (enough for frames with at most three vertices). -/
def solve2 (I : Inst) : Out := (suppStep (suppStep fun _ => pure []) I).val

/-! The base case: the `4`-cycle through both private vertices and the digon `20 21`. -/

#guard (suppStep (fun _ => pure []) cyc2).val =
  [[(21, 0), (101, 0), (20, 0), (100, 0)], [(21, 0), (20, 0)]]

/-! Case B (`s = 0`): vertex `0` is suppressed, `ν (2, 1) := ν (1, 2) = 10`; the returned
decomposition of the cycle of length two is turned into the `4`-cycle `10 100 11 12` and the
`5`-cycle `101 10 11 102 12` (Operation II undone, `p_0 = 100` restored). -/

#guard (suppBI (cyc3 0) 0 1 2 2 1 10 0).map (fun r => (r.v, r.d1.mv, r.d1.nu, r.d2.mv, r.d2.nu)) =
  [(1, 2, 12, 2, 10), (2, 1, 10, 1, 12)]

#guard solve2 (cyc3 0) =
  [[(10, 0), (100, 0), (11, 0), (12, 0)], [(101, 0), (10, 0), (11, 0), (102, 0), (12, 0)]]

/-! Case A (`s = 1`): the chain `[(1, 0, 11)]` is odd; the new edge `(1, 2)–(2, 1)` gets a
mark of parity `1`; Lemma 2.1 gives the `6`-cycle through all private vertices and the
triangle `10 11 12` of signs `1, 0, 1`. -/

#guard (suppAI (cyc3 1) 0 1 2 2 1 100 1).map (fun r => (r.v, r.d2.mark, r.d1.mark, r.d2.mu,
    r.d1.mu)) = [(1, true, false, 100, 0), (2, false, true, 0, 100)]

#guard (suppAI (cyc3 1) 0 1 2 2 1 100 1).map (fun r => [r.d2.kp, r.d2.ep, r.d1.kp, r.d1.ep]) =
  ([[1, 0, 0, 0], [0, 0, 1, 1]] : List (List GraphPuzzles.F₂))

#guard solve2 (cyc3 1) =
  [[(10, 0), (100, 0), (11, 0), (102, 0), (12, 0), (101, 0)], [(10, 1), (11, 0), (12, 1)]]

/-! The theta graph: the three digons when they are all even, and otherwise (here two odd
triangles, `H` = three digons of signs `(0, 0)`, `(1, 1)`, `(0, 0)` after pairing) the cycles
of the oriented chain. -/

#guard (thetaStep (fun _ => pure []) (initT [(0, 1), (0, 1), (0, 1)] 2 [0, 0, 0, 0, 0, 0]).val).val =
  [[(0, 0), (1, 0)], [(1, 0), (2, 0)], [(2, 0), (0, 0)]]

#guard (thetaStep (fun _ => pure []) (initT [(0, 1), (0, 1), (0, 1)] 2 [1, 0, 0, 1, 0, 0]).val).val =
  [[(0, 0), (1, 0)], [(1, 1), (2, 1)], [(2, 0), (0, 0)]]

#guard (thetaStep (fun _ => pure []) (initT [(0, 1), (0, 1), (0, 1)] 2 [1, 0, 0, 0, 1, 0]).val).val.length = 2

end GraphPuzzles.EvenCycles.AlgoStepSuppAudit
