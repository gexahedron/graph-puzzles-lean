module

public import GraphPuzzles.AK18.Maps

@[expose] public section

/-!
# Loop insertions and cuts on maps of half-edges

On the half-edges `E × Fin 2` with the end flip as involution we use two moves:

* `insL σ b e j`: the parked edge `e` is inserted as an empty loop after `b`,
  `b → (e, j) → (e, rev j) → σ b`;
* `cut σ a b = σ * swap a b`: a vertex cycle through `a` and `b` is cut into two.

Both keep planar maps planar (`Maps.lean`, `Planarity.Insert`).  The two compound moves used
for a wiring diagram are proved here once and for all: the creation of a crossing at two
consecutive darts of the hub (`cross_spec`) and the three local gadgets `P`, `Q`, `I` on a plain
crossing (`gadget*_spec`).
-/

namespace GraphPuzzles.AK18

open GraphPuzzles GraphPuzzles.Planarity Equiv LoopMultigraph

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Insert the parked edge `e` as an empty loop after `b`: `b → (e, j) → (e, rev j) → σ b`. -/
def insL (σ : Perm (HalfEdge E)) (b : HalfEdge E) (e : E) (j : Fin 2) : Perm (HalfEdge E) :=
  σ * swap b (e, Fin.rev j) * swap b (e, j)

/-- Cut a vertex cycle. -/
def cut (σ : Perm (HalfEdge E)) (a b : HalfEdge E) : Perm (HalfEdge E) := σ * swap a b

theorem endFlip_invol : ∀ x : HalfEdge E, endFlip E (endFlip E x) = x := endFlip_endFlip

theorem insL_apply {σ : Perm (HalfEdge E)} {b : HalfEdge E} {e : E} (j : Fin 2) (hb : b.1 ≠ e)
    (hσ : ∀ i, σ (e, i) = (e, i)) (z : HalfEdge E) :
    insL σ b e j z = if z = b then (e, j) else if z = (e, j) then (e, Fin.rev j) else
      if z = (e, Fin.rev j) then σ b else σ z := by
  have h1 : b ≠ (e, j) := fun h ↦ hb (congrArg Prod.fst h)
  have h2 : b ≠ (e, Fin.rev j) := fun h ↦ hb (congrArg Prod.fst h)
  have h3 : (e, j) ≠ (e, Fin.rev j) := by
    intro h; have := congrArg Prod.snd h; fin_cases j <;> simp_all
  unfold insL
  simp only [Perm.mul_apply]
  by_cases hz : z = b
  · subst hz
    rw [swap_apply_left, swap_apply_of_ne_of_ne h1.symm h3, hσ]; simp
  by_cases hz' : z = (e, j)
  · subst hz'
    rw [swap_apply_right, swap_apply_left, hσ]; simp [hz]
  by_cases hz'' : z = (e, Fin.rev j)
  · subst hz''
    rw [swap_apply_of_ne_of_ne hz hz', swap_apply_right]; simp [hz, hz']
  rw [swap_apply_of_ne_of_ne hz hz', swap_apply_of_ne_of_ne hz hz'']
  simp [hz, hz', hz'']

theorem cut_apply (σ : Perm (HalfEdge E)) (a b z : HalfEdge E) :
    cut σ a b z = if z = a then σ b else if z = b then σ a else σ z := by
  unfold cut
  rw [Perm.mul_apply, swap_apply_def]
  split_ifs with h1 h2 <;> simp_all

theorem isPlanarMap_insL {σ : Perm (HalfEdge E)} (hp : IsPlanarMap σ (endFlip E))
    {b : HalfEdge E} {e : E} (j : Fin 2) (hb : b.1 ≠ e) (hσ : ∀ i, σ (e, i) = (e, i)) :
    IsPlanarMap (insL σ b e j) (endFlip E) := by
  have h3 : (e, Fin.rev j) ≠ (e, j) := by
    intro h; have := congrArg Prod.snd h; fin_cases j <;> simp_all
  exact isPlanarMap_insert endFlip_invol hp h3 (by simp) (hσ _) (hσ _)
    ⟨fun h ↦ hb (congrArg Prod.fst h), fun h ↦ hb (congrArg Prod.fst h)⟩
    ⟨fun h ↦ hb (congrArg Prod.fst h), fun h ↦ hb (congrArg Prod.fst h)⟩
    (Perm.SameCycle.refl _ _)

theorem isPlanarMap_cut {σ : Perm (HalfEdge E)} (hp : IsPlanarMap σ (endFlip E))
    {a b : HalfEdge E} (hab : σ.SameCycle a b) (hne : a ≠ b) :
    IsPlanarMap (cut σ a b) (endFlip E) :=
  isPlanarMap_split endFlip_invol hp hab hne

theorem isPlanarMap_one_endFlip : IsPlanarMap (1 : Perm (HalfEdge E)) (endFlip E) := by
  unfold IsPlanarMap
  rw [numCycles_one, one_mul, numOrbits_one, numCycles_endFlip, Nat.card_eq_fintype_card]
  simp only [HalfEdge, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The first edge, as a loop at a single vertex. -/
theorem isPlanarMap_swap_edge (x : E) :
    IsPlanarMap (swap ((x, 0) : HalfEdge E) (x, 1)) (endFlip E) := by
  have h := isPlanarMap_merge_face endFlip_invol isPlanarMap_one_endFlip (a := ((x, 0) : HalfEdge E))
    (b := (x, 1)) (by simp [Perm.SameCycle]) ⟨1, by simp⟩
  simpa using h

theorem sameCycle_of_apply {σ : Perm (HalfEdge E)} {a b : HalfEdge E} (h : σ a = b) :
    σ.SameCycle a b := ⟨1, by simpa using h⟩

theorem ne_of_moved {σ : Perm (HalfEdge E)} {z : HalfEdge E} (hz : σ z ≠ z) {e : E}
    (he : ∀ i, σ (e, i) = (e, i)) (i : Fin 2) : z ≠ (e, i) := by
  rintro rfl; exact hz (he i)

/-! ### Creating a crossing -/

/-- The crossing created at the consecutive hub darts `P → B → A`: the new edges `e1`, `e2` are the
two output ports, `f1`, `f2` the edges leaving the two new segments. -/
def crossOp (σ : Perm (HalfEdge E)) (P A : HalfEdge E) (e1 e2 f1 f2 : E) : Perm (HalfEdge E) :=
  cut (cut (cut (insL (insL (insL (insL σ A e1 1) (e1, 1) e2 1) (e2, 0) f2 0) (e1, 0) f1 0)
    P (e2, 1)) P (f2, 0)) (f2, 1) (f1, 0)

section Cross

variable {σ : Perm (HalfEdge E)} {P A B Q : HalfEdge E} {e1 e2 f1 f2 : E}
  (hPB : σ P = B) (hBA : σ B = A) (hAQ : σ A = Q) (hPA : P ≠ A) (hPB' : P ≠ B) (hAB : A ≠ B)
  (h1 : ∀ i, σ (e1, i) = (e1, i)) (h2 : ∀ i, σ (e2, i) = (e2, i))
  (h3 : ∀ i, σ (f1, i) = (f1, i)) (h4 : ∀ i, σ (f2, i) = (f2, i))
  (d12 : e1 ≠ e2) (d13 : e1 ≠ f1) (d14 : e1 ≠ f2) (d23 : e2 ≠ f1) (d24 : e2 ≠ f2) (d34 : f1 ≠ f2)
include hPB hBA hAQ hPA hPB' hAB h1 h2 h3 h4 d12 d13 d14 d23 d24 d34

theorem cross_values :
    crossOp σ P A e1 e2 f1 f2 P = (f2, 1) ∧ crossOp σ P A e1 e2 f1 f2 (f2, 1) = (f1, 1) ∧
    crossOp σ P A e1 e2 f1 f2 (f1, 1) = Q ∧ crossOp σ P A e1 e2 f1 f2 B = A ∧
    crossOp σ P A e1 e2 f1 f2 A = (e1, 1) ∧ crossOp σ P A e1 e2 f1 f2 (e1, 1) = (e2, 1) ∧
    crossOp σ P A e1 e2 f1 f2 (e2, 1) = B ∧ crossOp σ P A e1 e2 f1 f2 (e2, 0) = (f2, 0) ∧
    crossOp σ P A e1 e2 f1 f2 (f2, 0) = (e2, 0) ∧ crossOp σ P A e1 e2 f1 f2 (e1, 0) = (f1, 0) ∧
    crossOp σ P A e1 e2 f1 f2 (f1, 0) = (e1, 0) ∧
    ∀ z, z ≠ P → z ≠ A → z ≠ B → z.1 ≠ e1 → z.1 ≠ e2 → z.1 ≠ f1 → z.1 ≠ f2 →
      crossOp σ P A e1 e2 f1 f2 z = σ z := by
  have hQA : Q ≠ A := by
    intro h; rw [h] at hAQ; exact hAB (σ.injective (hAQ.trans hBA.symm))
  have mP : σ P ≠ P := by rw [hPB]; exact hPB'.symm
  have mA : σ A ≠ A := by rw [hAQ]; exact hQA
  have mB : σ B ≠ B := by rw [hBA]; exact hAB
  have nP1 := ne_of_moved mP h1; have nP2 := ne_of_moved mP h2
  have nP3 := ne_of_moved mP h3; have nP4 := ne_of_moved mP h4
  have nA1 := ne_of_moved mA h1; have nA2 := ne_of_moved mA h2
  have nA3 := ne_of_moved mA h3; have nA4 := ne_of_moved mA h4
  have nB1 := ne_of_moved mB h1; have nB2 := ne_of_moved mB h2
  have nB3 := ne_of_moved mB h3; have nB4 := ne_of_moved mB h4
  have nP1' := fun i ↦ (nP1 i).symm; have nP2' := fun i ↦ (nP2 i).symm
  have nP3' := fun i ↦ (nP3 i).symm; have nP4' := fun i ↦ (nP4 i).symm
  have nA1' := fun i ↦ (nA1 i).symm; have nA2' := fun i ↦ (nA2 i).symm
  have nA3' := fun i ↦ (nA3 i).symm; have nA4' := fun i ↦ (nA4 i).symm
  have nB1' := fun i ↦ (nB1 i).symm; have nB2' := fun i ↦ (nB2 i).symm
  have nB3' := fun i ↦ (nB3 i).symm; have nB4' := fun i ↦ (nB4 i).symm
  have hPA' := hPA.symm; have hPB'' := hPB'.symm; have hAB' := hAB.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [crossOp, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2,
    h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm,
    d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4',
    nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB']; done)
  intro z hzP hzA hzB hz1 hz2 hz3 hz4
  have k1 : ∀ i, z ≠ (e1, i) := fun i h ↦ hz1 (congrArg Prod.fst h)
  have k2 : ∀ i, z ≠ (e2, i) := fun i h ↦ hz2 (congrArg Prod.fst h)
  have k3 : ∀ i, z ≠ (f1, i) := fun i h ↦ hz3 (congrArg Prod.fst h)
  have k4 : ∀ i, z ≠ (f2, i) := fun i h ↦ hz4 (congrArg Prod.fst h)
  simp [crossOp, cut, insL, Perm.mul_apply, swap_apply_def, hzP, hzA, k1, k2, k3, k4]

theorem cross_planar (hp : IsPlanarMap σ (endFlip E)) :
    IsPlanarMap (crossOp σ P A e1 e2 f1 f2) (endFlip E) := by
  have hQA : Q ≠ A := by
    intro h; rw [h] at hAQ; exact hAB (σ.injective (hAQ.trans hBA.symm))
  have mP : σ P ≠ P := by rw [hPB]; exact hPB'.symm
  have mA : σ A ≠ A := by rw [hAQ]; exact hQA
  have mB : σ B ≠ B := by rw [hBA]; exact hAB
  have nP1 := ne_of_moved mP h1; have nP2 := ne_of_moved mP h2
  have nP3 := ne_of_moved mP h3; have nP4 := ne_of_moved mP h4
  have nA1 := ne_of_moved mA h1; have nA2 := ne_of_moved mA h2
  have nA3 := ne_of_moved mA h3; have nA4 := ne_of_moved mA h4
  have nB1 := ne_of_moved mB h1; have nB2 := ne_of_moved mB h2
  have nB3 := ne_of_moved mB h3; have nB4 := ne_of_moved mB h4
  have nP1' := fun i ↦ (nP1 i).symm; have nP2' := fun i ↦ (nP2 i).symm
  have nP3' := fun i ↦ (nP3 i).symm; have nP4' := fun i ↦ (nP4 i).symm
  have nA1' := fun i ↦ (nA1 i).symm; have nA2' := fun i ↦ (nA2 i).symm
  have nA3' := fun i ↦ (nA3 i).symm; have nA4' := fun i ↦ (nA4 i).symm
  have nB1' := fun i ↦ (nB1 i).symm; have nB2' := fun i ↦ (nB2 i).symm
  have nB3' := fun i ↦ (nB3 i).symm; have nB4' := fun i ↦ (nB4 i).symm
  have hPA' := hPA.symm; have hPB'' := hPB'.symm; have hAB' := hAB.symm
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have hA1 : A.1 ≠ e1 := fun h ↦ nA1 A.2 (by rw [← h])
  have p1 := isPlanarMap_insL hp 1 hA1 h1
  have p2 := isPlanarMap_insL p1 1 (b := (e1, 1)) d12 (fun i ↦ by simp [cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1])
  have p3 := isPlanarMap_insL p2 0 (b := (e2, 0)) d24 (fun i ↦ by simp [cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1])
  have p4 := isPlanarMap_insL p3 0 (b := (e1, 0)) d13 (fun i ↦ by simp [cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1])
  set S4 := insL (insL (insL (insL σ A e1 1) (e1, 1) e2 1) (e2, 0) f2 0) (e1, 0) f1 0 with hS4
  have q1 : S4 P = B := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have q2 : S4 B = A := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have q3 : S4 A = (e1, 1) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have q4 : S4 (e1, 1) = (e2, 1) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have p5 := isPlanarMap_cut p4 (a := P) (b := (e2, 1))
    ((((sameCycle_of_apply q1).trans (sameCycle_of_apply q2)).trans (sameCycle_of_apply q3)).trans
      (sameCycle_of_apply q4)) (nP2 1)
  have q5 : cut S4 P (e2, 1) P = (e2, 0) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have q6 : cut S4 P (e2, 1) (e2, 0) = (f2, 0) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have p6 := isPlanarMap_cut p5 (a := P) (b := (f2, 0))
    ((sameCycle_of_apply q5).trans (sameCycle_of_apply q6)) (nP4 0)
  have q7 : cut (cut S4 P (e2, 1)) P (f2, 0) (f2, 1) = (e1, 0) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have q8 : cut (cut S4 P (e2, 1)) P (f2, 0) (e1, 0) = (f1, 0) := by simp [S4, cut, insL, Perm.mul_apply, swap_apply_def, hPB, hBA, hAQ, h1, h2, h3, h4, d12, d13, d14, d23, d24, d34, d12.symm, d13.symm, d14.symm, d23.symm, d24.symm, d34.symm, nP1, nP2, nP3, nP4, nA1, nA2, nA3, nA4, nB1, nB2, nB3, nB4, nP1', nP2', nP3', nP4', nA1', nA2', nA3', nA4', nB1', nB2', nB3', nB4', hPA, hPB', hAB, hPA', hPB'', hAB', r0, r1]
  have p7 := isPlanarMap_cut p6 (a := (f2, 1)) (b := (f1, 0))
    ((sameCycle_of_apply q7).trans (sameCycle_of_apply q8)) (by simp [d34.symm])
  exact p7

end Cross

/-! ### The three planar gadgets on a plain crossing -/

/-- The gadget `X`: the edge `g` subdivides the port `a1`. -/
def gadX (σ : Perm (HalfEdge E)) (a0 a1 : HalfEdge E) (g : E) : Perm (HalfEdge E) :=
  cut (insL σ a0 g 1) (g, 1) a1

/-- The gadget `P`. -/
def gadP (σ : Perm (HalfEdge E)) (a0 a1 a3 : HalfEdge E) (g : E) : Perm (HalfEdge E) :=
  cut (gadX σ a0 a1 g) (g, 1) a3

/-- The gadget `Q`. -/
def gadQ (σ : Perm (HalfEdge E)) (a0 a1 a2 : HalfEdge E) (g : E) : Perm (HalfEdge E) :=
  cut (gadX σ a0 a1 g) a2 a0

/-- The gadget `I`. -/
def gadI (σ : Perm (HalfEdge E)) (a1 a3 : HalfEdge E) (g : E) : Perm (HalfEdge E) :=
  cut (insL σ a1 g 1) (g, 1) a3

section Gadget

variable {σ : Perm (HalfEdge E)} {a0 a1 a2 a3 : HalfEdge E} {g : E}
  (h0 : σ a0 = a1) (h1 : σ a1 = a2) (h2 : σ a2 = a3) (h3 : σ a3 = a0)
  (d01 : a0 ≠ a1) (d02 : a0 ≠ a2) (d03 : a0 ≠ a3) (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d23 : a2 ≠ a3)
  (hg : ∀ i, σ (g, i) = (g, i))
include h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg

theorem gadP_spec (hp : IsPlanarMap σ (endFlip E)) :
    IsPlanarMap (gadP σ a0 a1 a3 g) (endFlip E) ∧
    gadP σ a0 a1 a3 g a0 = (g, 1) ∧ gadP σ a0 a1 a3 g (g, 1) = a0 ∧
    gadP σ a0 a1 a3 g a2 = a3 ∧ gadP σ a0 a1 a3 g a3 = a2 ∧
    gadP σ a0 a1 a3 g (g, 0) = a1 ∧ gadP σ a0 a1 a3 g a1 = (g, 0) ∧
    ∀ z, z ≠ a0 → z ≠ a1 → z ≠ a2 → z ≠ a3 → z.1 ≠ g → gadP σ a0 a1 a3 g z = σ z := by
  have m0 : σ a0 ≠ a0 := by rw [h0]; exact d01.symm
  have m1 : σ a1 ≠ a1 := by rw [h1]; exact d12.symm
  have m2 : σ a2 ≠ a2 := by rw [h2]; exact d23.symm
  have m3 : σ a3 ≠ a3 := by rw [h3]; exact d03
  have n0 := ne_of_moved m0 hg; have n1 := ne_of_moved m1 hg
  have n2 := ne_of_moved m2 hg; have n3 := ne_of_moved m3 hg
  have n0' := fun i ↦ (n0 i).symm; have n1' := fun i ↦ (n1 i).symm
  have n2' := fun i ↦ (n2 i).symm; have n3' := fun i ↦ (n3 i).symm
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have e01 := d01.symm; have e02 := d02.symm; have e03 := d03.symm
  have e12 := d12.symm; have e13 := d13.symm; have e23 := d23.symm
  have hA : a0.1 ≠ g := fun h ↦ n0 a0.2 (by rw [← h])
  have p1 := isPlanarMap_insL hp 1 hA hg
  have q1 : insL σ a0 g 1 (g, 1) = (g, 0) := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q2 : insL σ a0 g 1 (g, 0) = a1 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have p2 := isPlanarMap_cut p1 ((sameCycle_of_apply q1).trans (sameCycle_of_apply q2)) (n1' 1)
  have q3 : gadX σ a0 a1 g (g, 1) = a2 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q4 : gadX σ a0 a1 g a2 = a3 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have p3 := isPlanarMap_cut p2 ((sameCycle_of_apply q3).trans (sameCycle_of_apply q4)) (n3' 1)
  refine ⟨p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [gadP, gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]; done)
  intro z k0 k1 k2 k3 kg
  have kg' : ∀ i, z ≠ (g, i) := fun i h ↦ kg (congrArg Prod.fst h)
  simp [gadP, gadX, cut, insL, Perm.mul_apply, swap_apply_def, k0, k1, k3, kg']

theorem gadQ_spec (hp : IsPlanarMap σ (endFlip E)) :
    IsPlanarMap (gadQ σ a0 a1 a2 g) (endFlip E) ∧
    gadQ σ a0 a1 a2 g (g, 1) = a2 ∧ gadQ σ a0 a1 a2 g a2 = (g, 1) ∧
    gadQ σ a0 a1 a2 g a0 = a3 ∧ gadQ σ a0 a1 a2 g a3 = a0 ∧
    gadQ σ a0 a1 a2 g (g, 0) = a1 ∧ gadQ σ a0 a1 a2 g a1 = (g, 0) ∧
    ∀ z, z ≠ a0 → z ≠ a1 → z ≠ a2 → z ≠ a3 → z.1 ≠ g → gadQ σ a0 a1 a2 g z = σ z := by
  have m0 : σ a0 ≠ a0 := by rw [h0]; exact d01.symm
  have m1 : σ a1 ≠ a1 := by rw [h1]; exact d12.symm
  have m2 : σ a2 ≠ a2 := by rw [h2]; exact d23.symm
  have m3 : σ a3 ≠ a3 := by rw [h3]; exact d03
  have n0 := ne_of_moved m0 hg; have n1 := ne_of_moved m1 hg
  have n2 := ne_of_moved m2 hg; have n3 := ne_of_moved m3 hg
  have n0' := fun i ↦ (n0 i).symm; have n1' := fun i ↦ (n1 i).symm
  have n2' := fun i ↦ (n2 i).symm; have n3' := fun i ↦ (n3 i).symm
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have e01 := d01.symm; have e02 := d02.symm; have e03 := d03.symm
  have e12 := d12.symm; have e13 := d13.symm; have e23 := d23.symm
  have hA : a0.1 ≠ g := fun h ↦ n0 a0.2 (by rw [← h])
  have p1 := isPlanarMap_insL hp 1 hA hg
  have q1 : insL σ a0 g 1 (g, 1) = (g, 0) := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q2 : insL σ a0 g 1 (g, 0) = a1 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have p2 := isPlanarMap_cut p1 ((sameCycle_of_apply q1).trans (sameCycle_of_apply q2)) (n1' 1)
  have q3 : gadX σ a0 a1 g a2 = a3 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q4 : gadX σ a0 a1 g a3 = a0 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have p3 := isPlanarMap_cut p2 ((sameCycle_of_apply q3).trans (sameCycle_of_apply q4)) e02
  refine ⟨p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [gadQ, gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]; done)
  intro z k0 k1 k2 k3 kg
  have kg' : ∀ i, z ≠ (g, i) := fun i h ↦ kg (congrArg Prod.fst h)
  simp [gadQ, gadX, cut, insL, Perm.mul_apply, swap_apply_def, k0, k1, k2, kg']

theorem gadI_spec (hp : IsPlanarMap σ (endFlip E)) :
    IsPlanarMap (gadI σ a1 a3 g) (endFlip E) ∧
    gadI σ a1 a3 g a0 = a1 ∧ gadI σ a1 a3 g a1 = (g, 1) ∧ gadI σ a1 a3 g (g, 1) = a0 ∧
    gadI σ a1 a3 g (g, 0) = a2 ∧ gadI σ a1 a3 g a2 = a3 ∧ gadI σ a1 a3 g a3 = (g, 0) ∧
    ∀ z, z ≠ a0 → z ≠ a1 → z ≠ a2 → z ≠ a3 → z.1 ≠ g → gadI σ a1 a3 g z = σ z := by
  have m0 : σ a0 ≠ a0 := by rw [h0]; exact d01.symm
  have m1 : σ a1 ≠ a1 := by rw [h1]; exact d12.symm
  have m2 : σ a2 ≠ a2 := by rw [h2]; exact d23.symm
  have m3 : σ a3 ≠ a3 := by rw [h3]; exact d03
  have n0 := ne_of_moved m0 hg; have n1 := ne_of_moved m1 hg
  have n2 := ne_of_moved m2 hg; have n3 := ne_of_moved m3 hg
  have n0' := fun i ↦ (n0 i).symm; have n1' := fun i ↦ (n1 i).symm
  have n2' := fun i ↦ (n2 i).symm; have n3' := fun i ↦ (n3 i).symm
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have e01 := d01.symm; have e02 := d02.symm; have e03 := d03.symm
  have e12 := d12.symm; have e13 := d13.symm; have e23 := d23.symm
  have hA : a1.1 ≠ g := fun h ↦ n1 a1.2 (by rw [← h])
  have p1 := isPlanarMap_insL hp 1 hA hg
  have q1 : insL σ a1 g 1 (g, 1) = (g, 0) := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q2 : insL σ a1 g 1 (g, 0) = a2 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have q3 : insL σ a1 g 1 a2 = a3 := by simp [gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]
  have p2 := isPlanarMap_cut p1 (((sameCycle_of_apply q1).trans (sameCycle_of_apply q2)).trans
    (sameCycle_of_apply q3)) (n3' 1)
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [gadI, gadX, cut, insL, Perm.mul_apply, swap_apply_def, h0, h1, h2, h3, hg, d01, d02, d03, d12, d13, d23, e01, e02, e03, e12, e13, e23, n0, n1, n2, n3, n0', n1', n2', n3', r0, r1]; done)
  intro z k0 k1 k2 k3 kg
  have kg' : ∀ i, z ≠ (g, i) := fun i h ↦ kg (congrArg Prod.fst h)
  simp [gadI, cut, insL, Perm.mul_apply, swap_apply_def, k1, k3, kg']

end Gadget

end GraphPuzzles.AK18
