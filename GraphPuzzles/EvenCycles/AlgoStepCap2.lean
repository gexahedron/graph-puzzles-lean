module

public import GraphPuzzles.EvenCycles.AlgoStepCap1

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 2: the program

The program of §6 (`sec:cap`, proof of Theorem 2.2 for a cubic, `3`-edge-connected, simple,
unmarked graph all of whose triangles are odd; existential proof `Pres.lemma_cap`, Cap11),
written on instances (`Inst`) and outputs (`Out`). The induced cycle `Z = G[C]` of Lemma 5.1 is
the output `zs` of the cycle-finding program `cyc` (Lemma 7.1, a parameter of the step).

1. `findPair`: two vertices `z_a ≠ z_b` of `Z` whose attachment edges `e_a`, `e_b` have ends
   `u_a`, `u_b` in `O = G − V(C)` separated by every bridge of `O` (`sideOK`); they exist by
   `BridgePath5.attach_pair` (`findPair_spec`, AlgoStepCap8).
2. `walk`: the vertices of `Z` in cyclic order from `z_a`, each with its arrival dart `a`, its
   departure dart `b` and its attachment dart `k` (the Euler tour of `C`, `circOf`).
3. `Lof I W A pos`: the two cycles `L_1 = Lof … false`, `L_2 = Lof … true` of the triangles of
   `Z` (`Pres.segL`, `Pres.Lcyc`): at a vertex of `A` the cycle `L_2` goes through the name
   `x_{e}` of the attachment edge, at the other vertices `L_1` does.
4. `chooseA`: `A = {z_a, z_b}` if `σ(L_1) = 0`, else `A = {z_a, z_b, z_c}` (`z_c` the first other
   vertex of the walk); then `σ(L_1) = 0` since all triangles are odd.
5. `cut`: `L_2` cut at its active names `x_{e}` (`e` at `A`) into the arcs suppressed in `S`.
6. The sub-instance (one recursive call, Lemma 2.4 on `S`): `inst2` (Case 2, the attachment
   edges of `A` joined to the edge `f`, marked with `ε` if `D_L` is odd, Cap7 `S2`/`pres2odd`;
   unmarked with `x_{e_a}`, `x_{e_b}` identified if `D_L` is even, Cap8 `pres2even`) or `inst3`
   (Case 3, the new vertex `w = z_a` joined to the three active attachment edges, Cap9
   `S3`/`pres3`); in Case 1 (`|A| = 2`, `|V(O)| = 1`) no call: the decomposition `pre` of
   `D_L + T_u` is written down (Lemma 2.3 on the chain of two digons, `Pres.case1`).
7. `restore`: undo the identification (Operation II, `unsplitOut`, Case 2 with `D_L` even),
   put the arcs back (`replOut`, `HasECD.subdivide`) and add `L_1`.

Costs (bulk charges): the plan is charged `200 (|I| + |zs| + 1)⁶` (the pair search runs
`sideOK`, `O(|I|⁴)` list operations, on at most `|zs|²` pairs; everything else is
`O((|I| + |zs|)²)`), the restoration `100 (‖o‖ + |I| + |zs| + 1)²` (at most four linear passes
over the output, each with a path of length `≤ 2|zs|`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Timed

/-! ### The cycle and its attachment edges -/

/-- The attachment index at a vertex `z` of `Z`: the first dart of `z` whose mate is not at a
vertex of `zs`. -/
def attIdx (I : Inst) (zs : List ℕ) (z : ℕ) : Fin 3 :=
  if !zs.contains (mateI I (z, 0)).1 then 0
  else if !zs.contains (mateI I (z, 1)).1 then 1 else 2

/-- The dart in `O` of the attachment edge at `z`. -/
def attO (I : Inst) (zs : List ℕ) (z : ℕ) : Dart ℕ := mateI I (z, attIdx I zs z)

/-- The name `x_e` of the attachment edge at `z`. -/
def xeOf (I : Inst) (zs : List ℕ) (z : ℕ) : ℕ := nuI I (z, attIdx I zs z)

/-- **The pair search**: two distinct vertices of `Z` whose attachment ends are separated by
every bridge of `O`. -/
def findPair (I : Inst) (zs : List ℕ) : ℕ × ℕ :=
  ((zs.flatMap fun a => zs.map fun b => (a, b)).find? fun p =>
    p.1 != p.2 && sideOK I zs (attO I zs p.1).1 (attO I zs p.2).1).getD (0, 0)

/-! ### The walk around `Z` -/

/-- An entry of the walk: a vertex `z` of `Z`, its arrival dart `a`, departure dart `b` and
attachment dart `k`. -/
structure WE where
  z : ℕ
  a : Fin 3
  b : Fin 3
  k : Fin 3

/-- The next entry: across the departure edge. -/
def wstep (I : Inst) (zs : List ℕ) (e : WE) : WE :=
  ⟨(mateI I (e.z, e.b)).1, (mateI I (e.z, e.b)).2,
    -((mateI I (e.z, e.b)).2 + attIdx I zs (mateI I (e.z, e.b)).1),
    attIdx I zs (mateI I (e.z, e.b)).1⟩

/-- The first entry, at `z`. -/
def wstart (I : Inst) (zs : List ℕ) (z : ℕ) : WE :=
  ⟨z, attIdx I zs z + 1, attIdx I zs z + 2, attIdx I zs z⟩

/-- `n` entries from `e`. -/
def walkL (I : Inst) (zs : List ℕ) : ℕ → WE → List WE
  | 0, _ => []
  | n + 1, e => e :: walkL I zs n (wstep I zs e)

/-- **The walk around `Z`** from `z`. -/
def walk (I : Inst) (zs : List ℕ) (z : ℕ) : List WE := walkL I zs zs.length (wstart I zs z)

/-! ### The cycles `L_1`, `L_2` -/

/-- The segment of an entry: through `x_e` (`act`) or directly. -/
def seg (I : Inst) (act : Bool) (e : WE) : List (ℕ × F₂) :=
  if act then [(nuI I (e.z, e.a), tauI I e.z e.b), (nuI I (e.z, e.k), tauI I e.z e.a)]
  else [(nuI I (e.z, e.a), tauI I e.z e.k)]

/-- `L_2(A)` (`pos = true`) and `L_1(A)` (`pos = false`). -/
def Lof (I : Inst) (W : List WE) (A : List ℕ) (pos : Bool) : List (ℕ × F₂) :=
  W.flatMap fun e => seg I (A.contains e.z == pos) e

/-- The parity of a list of steps. -/
def par (l : List (ℕ × F₂)) : F₂ := (l.map Prod.snd).sum

/-- **The choice of `A`**. -/
def chooseA (I : Inst) (W : List WE) (za zb : ℕ) : List ℕ :=
  if par (Lof I W [za, zb] false) = 0 then [za, zb]
  else [za, zb, ((W.find? fun e => e.z != za && e.z != zb).map WE.z).getD 0]

/-- A step whose vertex is not an active name. -/
def notAct (ys : List ℕ) (p : ℕ × F₂) : Bool := !ys.contains p.1

/-- Cut a list of steps after its first step, before the next active name. -/
def cut (ys : List ℕ) : List (ℕ × F₂) → List (ℕ × F₂) × List (ℕ × F₂)
  | [] => ([], [])
  | h :: R => (h :: R.takeWhile (notAct ys), R.dropWhile (notAct ys))

/-! ### The sub-instances -/

/-- Change the three dart records of a vertex record. -/
def mapDR (f : Fin 3 → DR → DR) (r : VR) : VR :=
  { r with d0 := f 0 r.d0, d1 := f 1 r.d1, d2 := f 2 r.d2 }

/-- Add `ε` to the signs `τ_j`, `j ≠ j₀`. -/
def shiftT (j₀ : Fin 3) (ε : F₂) (r : VR) : VR :=
  ⟨r.v, r.d0, r.d1, r.d2, if j₀ = 0 then r.t0 else r.t0 + ε, if j₀ = 1 then r.t1 else r.t1 + ε,
    if j₀ = 2 then r.t2 else r.t2 + ε⟩

/-- Case 2: the dart `(v, i)` of `O`; the attachment darts `da`, `db` are joined (with the mark
data `mk`, `sa`, `sb`, and the name `nuB` at `db`), the other attachment darts dangle. -/
def dr2 (zs : List ℕ) (da db : Dart ℕ) (mk : Bool) (sa sb : F₂) (nuB : ℕ) (v : ℕ) (i : Fin 3)
    (x : DR) : DR :=
  if zs.contains x.mv then
    if (v, i) = da then { x with mv := db.1, mi := db.2, mark := mk, kp := 1, ep := sa }
    else if (v, i) = db then
      { x with mv := da.1, mi := da.2, mark := mk, kp := 1, ep := sb, nu := nuB }
    else { x with mv := v, mi := i, mark := false }
  else x

/-- Case 2: a vertex record of `O`. -/
def rec2 (zs : List ℕ) (da db : Dart ℕ) (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂)
    (r : VR) : VR :=
  if r.v = da.1 then shiftT da.2 sh (mapDR (dr2 zs da db mk sa sb nuB r.v) r)
  else mapDR (dr2 zs da db mk sa sb nuB r.v) r

/-- **The instance `S` of Case 2.** -/
def inst2 (I : Inst) (zs : List ℕ) (da db : Dart ℕ) (mk : Bool) (sa sb : F₂) (nuB : ℕ)
    (sh : F₂) : Inst :=
  I.filterMap fun r => if zs.contains r.v then none else some (rec2 zs da db mk sa sb nuB sh r)

/-- Case 3: the dart `(v, i)` of `O`; the active attachment darts `t₀, t₁, t₂` go to
`(w, 0), (w, 1), (w, 2)`, the other attachment darts dangle. -/
def dr3 (zs : List ℕ) (w : ℕ) (t₀ t₁ t₂ : Dart ℕ) (v : ℕ) (i : Fin 3) (x : DR) : DR :=
  if zs.contains x.mv then
    if (v, i) = t₀ then { x with mv := w, mi := 0 }
    else if (v, i) = t₁ then { x with mv := w, mi := 1 }
    else if (v, i) = t₂ then { x with mv := w, mi := 2 }
    else { x with mv := v, mi := i }
  else x

/-- Case 3: the record of the new vertex `w`. -/
def recW (w : ℕ) (t₀ t₁ t₂ : Dart ℕ) (n₀ n₁ n₂ : ℕ) (s₀ s₁ s₂ : F₂) : VR :=
  ⟨w, ⟨t₀.1, t₀.2, false, n₀, 0, 0, 0⟩, ⟨t₁.1, t₁.2, false, n₁, 0, 0, 0⟩,
    ⟨t₂.1, t₂.2, false, n₂, 0, 0, 0⟩, s₀, s₁, s₂⟩

/-- **The instance `S` of Case 3.** -/
def inst3 (I : Inst) (zs : List ℕ) (w : ℕ) (t₀ t₁ t₂ : Dart ℕ) (s₀ s₁ s₂ : F₂) : Inst :=
  I.filterMap fun r =>
    if r.v = w then some (recW w t₀ t₁ t₂ (nuI I t₀) (nuI I t₁) (nuI I t₂) s₀ s₁ s₂)
    else if zs.contains r.v then none else some (mapDR (dr3 zs w t₀ t₁ t₂ r.v) r)

/-! ### The plan and the restoration -/

/-- A replacement of an edge `(s(a, b), t)` by the path `P` from `a` to `b`. -/
abbrev Rep := ℕ × ℕ × F₂ × List (ℕ × F₂)

/-- The parameters of Operation II read backwards (`unsplitOut`). -/
structure UnP where
  x : ℕ
  Y : ℕ
  a : ℕ
  b : ℕ
  a' : ℕ
  b' : ℕ
  α₁ : F₂
  β₁ : F₂
  γ : F₂
  δ : F₂
  c : F₂

/-- The plan of the step: the recursive instance (none in Case 1), the decomposition of Case 1,
the identification to undo, the arcs to put back, and `L_1`. -/
structure Plan where
  sub : Option Inst
  pre : Out
  un : Option UnP
  reps : List Rep
  L1 : List (ℕ × F₂)

/-- Put the arcs back, in order. -/
def replAll : List Rep → Out → Out
  | [], o => o
  | (a, b, t, P) :: rs, o => replAll rs (replOut a b t P o)

/-- Undo the identification, if any. -/
def unsplitOpt : Option UnP → Out → Out
  | none, o => o
  | some u, o => unsplitOut u.x u.Y u.a u.b u.a' u.b' u.α₁ u.β₁ u.γ u.δ u.c o

/-- **The restoration.** -/
def restore (pl : Plan) (o : Out) : Out := pl.L1 :: replAll pl.reps (unsplitOpt pl.un o)

/-- Case 1: the decomposition of `D_L + T_u` (`D_L` the digon of signs `s`, `t` on the names
`xa = ν(u, ka)`, `xb = ν(u, kb)`; Lemma 2.3 on the chain of the two digons `D_L` and
`T_u` at `x_k = ν(u, k)`, `k = -(ka + kb)`). -/
def pre1 (xa xb xk : ℕ) (s t τa τb τk : F₂) : Out :=
  if s + τk = 0 then [[(xa, s), (xb, τk)], [(xa, t), (xb, τa), (xk, τb)]]
  else [[(xa, t), (xb, τk)], [(xa, s), (xb, τa), (xk, τb)]]

section Plan

variable (I : Inst) (zs : List ℕ)

/-- The pair `z_a`, `z_b`. -/
def pza : ℕ := (findPair I zs).1
def pzb : ℕ := (findPair I zs).2

/-- The walk from `z_a`. -/
def pW : List WE := walk I zs (pza I zs)

/-- The set `A`. -/
def pA : List ℕ := chooseA I (pW I zs) (pza I zs) (pzb I zs)

/-- The active names `x_{e}`, `e` at `A`. -/
def pys : List ℕ := (pA I zs).map (xeOf I zs)

/-- `L_1(A)`. -/
def pL1 : List (ℕ × F₂) := Lof I (pW I zs) (pA I zs) false

/-- `L_2(A)`, rotated to start at `x_{e_a}`. -/
def pL2r : List (ℕ × F₂) :=
  (Lof I (pW I zs) (pA I zs) true).drop 1 ++ (Lof I (pW I zs) (pA I zs) true).take 1

/-- The first arc and the rest. -/
def pc1 : List (ℕ × F₂) × List (ℕ × F₂) := cut (pys I zs) (pL2r I zs)

/-- The second arc and the third (`|A| = 3`). -/
def pc2 : List (ℕ × F₂) × List (ℕ × F₂) := cut (pys I zs) (pc1 I zs).2

/-- The active names in the order of `L_2`. -/
def py0 : ℕ := firstOr (pL2r I zs) 0
def py1 : ℕ := firstOr (pc1 I zs).2 0
def py2 : ℕ := firstOr (pc2 I zs).2 0

/-- The attachment darts in `O` at `z_a`, `z_b`. -/
def pda : Dart ℕ := attO I zs (pza I zs)
def pdb : Dart ℕ := attO I zs (pzb I zs)

/-- The vertex of `A` with the active name `y`. -/
def zOfName (y : ℕ) : ℕ := ((pA I zs).find? fun z => xeOf I zs z == y).getD 0

/-- The arcs of Cases 1 and 2. -/
def reps2 : List Rep :=
  [(py0 I zs, py1 I zs, par (pc1 I zs).1, (pc1 I zs).1),
    (py1 I zs, py0 I zs, par (pc1 I zs).2, (pc1 I zs).2)]

/-- **Case 1** (`|A| = 2`, `|V(O)| = 1`). -/
def plan1 : Plan :=
  ⟨none, pre1 (py0 I zs) (py1 I zs) (nuI I ((pda I zs).1, -((pda I zs).2 + (pdb I zs).2)))
    (par (pc1 I zs).1) (par (pc1 I zs).2) (tauI I (pda I zs).1 (pda I zs).2)
    (tauI I (pda I zs).1 (pdb I zs).2) (tauI I (pda I zs).1 (-((pda I zs).2 + (pdb I zs).2))),
    none, reps2 I zs, pL1 I zs⟩

/-- **Case 2, `D_L` odd**: `f` marked. -/
def plan2o : Plan :=
  ⟨some (inst2 I zs (pda I zs) (pdb I zs) true (par (pc1 I zs).1) (par (pc1 I zs).2)
    (nuI I (pdb I zs)) 0), [], none, reps2 I zs, pL1 I zs⟩

/-- The identification of Case 2 with `D_L` even, to undo. -/
def un2 : UnP :=
  ⟨py0 I zs, py1 I zs, nuI I ((pda I zs).1, (pda I zs).2 + 2),
    nuI I ((pda I zs).1, (pda I zs).2 + 1), nuI I ((pdb I zs).1, (pdb I zs).2 + 2),
    nuI I ((pdb I zs).1, (pdb I zs).2 + 1), tauI I (pda I zs).1 ((pda I zs).2 + 1),
    tauI I (pda I zs).1 ((pda I zs).2 + 2), tauI I (pdb I zs).1 ((pdb I zs).2 + 1),
    tauI I (pdb I zs).1 ((pdb I zs).2 + 2), par (pc1 I zs).1⟩

/-- **Case 2, `D_L` even**: `x_{e_a}` and `x_{e_b}` identified. -/
def plan2e : Plan :=
  ⟨some (inst2 I zs (pda I zs) (pdb I zs) false 0 0 (nuI I (pda I zs)) (par (pc1 I zs).1)), [],
    some (un2 I zs), reps2 I zs, pL1 I zs⟩

/-- **Case 3** (`|A| = 3`). -/
def plan3 : Plan :=
  ⟨some (inst3 I zs (pza I zs) (pda I zs) (attO I zs (zOfName I zs (py1 I zs)))
      (attO I zs (zOfName I zs (py2 I zs))) (par (pc2 I zs).1) (par (pc2 I zs).2)
      (par (pc1 I zs).1)), [], none,
    [(py0 I zs, py1 I zs, par (pc1 I zs).1, (pc1 I zs).1),
      (py1 I zs, py2 I zs, par (pc2 I zs).1, (pc2 I zs).1),
      (py2 I zs, py0 I zs, par (pc2 I zs).2, (pc2 I zs).2)], pL1 I zs⟩

/-- **The plan.** -/
def plan : Plan :=
  if (pA I zs).length = 2 then
    if (oList I zs).length = 1 then plan1 I zs
    else if par (pc1 I zs).1 + par (pc1 I zs).2 = 1 then plan2o I zs else plan2e I zs
  else plan3 I zs

end Plan

/-- The charge of the plan. -/
def planCost (I : Inst) (zs : List ℕ) : ℕ := 200 * (I.length + zs.length + 1) ^ 6

/-- The charge of the restoration. -/
def restCost (I : Inst) (zs : List ℕ) (o : Out) : ℕ :=
  100 * (outSize o + I.length + zs.length + 1) ^ 2

/-- **The step `cap`** (§6): the induced cycle from `cyc`, the plan, at most one recursive call,
the restoration. -/
def capStep (cyc : Inst → Timed (List ℕ)) (rec : Inst → Timed Out) (I : Inst) : Timed Out :=
  cyc I >>= fun zs =>
    charge (planCost I zs) (plan I zs) >>= fun pl =>
      match pl.sub with
      | none => charge (restCost I zs pl.pre) (restore pl pl.pre)
      | some y => rec y >>= fun o => charge (restCost I zs o) (restore pl o)

end GraphPuzzles.EvenCycles.Algo.StepCap
