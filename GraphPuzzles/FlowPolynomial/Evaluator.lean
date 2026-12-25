module

public import GraphPuzzles.FlowPolynomial.Poly

@[expose] public section

/-!
# A verified deletion–contraction evaluator

Finite graphs are given as lists of edges `(a, b)` with `a, b < n`.  The function `fpEvalF q k l`
evaluates the flow polynomial of the graph of `l` at `q` by deletion–contraction along the first
edge (with fuel `k`), using three rules:

* a loop contributes the factor `q - 1`;
* if an end of the first edge meets no other edge, the edge is a bridge and the value is `0`;
* if an end of the first edge meets exactly one other edge-end, deleting the first edge leaves a
  bridge, so only the contraction term survives.

`eval_flowPoly_listGraph` proves that the evaluator computes `(flowPoly G).eval q`.  The vector
version `fpEvalV` evaluates at several points at once, and `fpEvalM` consults a table of
precomputed values (each one a separate kernel-checked theorem), so that long computations can be
split into several declarations.  All computations use `Nat.beq` and `cond`, so that they reduce
well in the kernel (`decide +kernel`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

/-! ### The computation -/

/-- The number of ends equal to `a`. -/
def degL (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: t => cond (Nat.beq p.1 a) 1 0 + cond (Nat.beq p.2 a) 1 0 + degL a t

/-- Renaming the vertex `a` to `b`. -/
def renV (a b x : ℕ) : ℕ := cond (Nat.beq x a) b x

/-- Renaming the vertex `a` to `b` in an edge. -/
def ren (a b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (renV a b p.1, renV a b p.2)

/-- Deletion–contraction evaluation of the flow polynomial at `q`, with fuel `k`. -/
def fpEvalF (q : ℤ) : ℕ → List (ℕ × ℕ) → ℤ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, p :: t =>
    cond (Nat.beq p.1 p.2) ((q - 1) * fpEvalF q k t) <|
      cond (Nat.beq (degL p.1 t) 0 || Nat.beq (degL p.2 t) 0) 0 <|
        cond (Nat.beq (degL p.1 t) 1 || Nat.beq (degL p.2 t) 1)
          (fpEvalF q k (t.map (ren p.1 p.2))) <|
          fpEvalF q k (t.map (ren p.1 p.2)) - fpEvalF q k t

/-- The same evaluation at all points of `qs` simultaneously. -/
def fpEvalV (qs : List ℤ) : ℕ → List (ℕ × ℕ) → List ℤ
  | 0, _ => qs.map fun _ ↦ 1
  | _ + 1, [] => qs.map fun _ ↦ 1
  | k + 1, p :: t =>
    cond (Nat.beq p.1 p.2) (List.zipWith (fun q x ↦ (q - 1) * x) qs (fpEvalV qs k t)) <|
      cond (Nat.beq (degL p.1 t) 0 || Nat.beq (degL p.2 t) 0) (qs.map fun _ ↦ 0) <|
        cond (Nat.beq (degL p.1 t) 1 || Nat.beq (degL p.2 t) 1)
          (fpEvalV qs k (t.map (ren p.1 p.2))) <|
          List.zipWith (· - ·) (fpEvalV qs k (t.map (ren p.1 p.2))) (fpEvalV qs k t)

/-- A table of precomputed values, indexed by fuel and edge list. -/
abbrev Memo := List ((ℕ × List (ℕ × ℕ)) × List ℤ)

/-- Look a key up in a table. -/
def memoFind (key : ℕ × List (ℕ × ℕ)) : Memo → Option (List ℤ)
  | [] => none
  | x :: m => if x.1 = key then some x.2 else memoFind key m

/-- The vector evaluation, consulting the table `m` first. -/
def fpEvalM (qs : List ℤ) (m : Memo) : ℕ → List (ℕ × ℕ) → List ℤ
  | 0, _ => qs.map fun _ ↦ 1
  | _ + 1, [] => qs.map fun _ ↦ 1
  | k + 1, p :: t =>
    match memoFind (k + 1, p :: t) m with
    | some v => v
    | none =>
      cond (Nat.beq p.1 p.2) (List.zipWith (fun q x ↦ (q - 1) * x) qs (fpEvalM qs m k t)) <|
        cond (Nat.beq (degL p.1 t) 0 || Nat.beq (degL p.2 t) 0) (qs.map fun _ ↦ 0) <|
          cond (Nat.beq (degL p.1 t) 1 || Nat.beq (degL p.2 t) 1)
            (fpEvalM qs m k (t.map (ren p.1 p.2))) <|
            List.zipWith (· - ·) (fpEvalM qs m k (t.map (ren p.1 p.2))) (fpEvalM qs m k t)

/-! ### Bookkeeping lemmas -/

theorem beq_eq_decide (x y : ℕ) : Nat.beq x y = decide (x = y) := by
  cases h : Nat.beq x y
  · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem cond_beq {α : Type*} (x y : ℕ) (a b : α) :
    cond (Nat.beq x y) a b = if x = y then a else b := by
  rw [beq_eq_decide, Bool.cond_decide]

theorem cond_beq_or {α : Type*} (x y z w : ℕ) (a b : α) :
    cond (Nat.beq x y || Nat.beq z w) a b = if x = y ∨ z = w then a else b := by
  rw [beq_eq_decide, beq_eq_decide, ← Bool.decide_or, Bool.cond_decide]

theorem renV_eq (a b x : ℕ) : renV a b x = if x = a then b else x := cond_beq _ _ _ _

theorem degL_cons (a : ℕ) (p : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    degL a (p :: t) = (if p.1 = a then 1 else 0) + (if p.2 = a then 1 else 0) + degL a t := by
  simp only [degL, cond_beq]

theorem degL_eq_zero {a : ℕ} : ∀ {l : List (ℕ × ℕ)}, degL a l = 0 → ∀ p ∈ l, p.1 ≠ a ∧ p.2 ≠ a
  | [], _, p, hp => by simp at hp
  | q :: t, h, p, hp => by
    rw [degL_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · constructor <;> intro hc <;> simp [hc] at h
    · exact degL_eq_zero (by omega) p hp

theorem fpEvalF_cons (q : ℤ) (k : ℕ) (p : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    fpEvalF q (k + 1) (p :: t) =
      if p.1 = p.2 then (q - 1) * fpEvalF q k t
      else if degL p.1 t = 0 ∨ degL p.2 t = 0 then 0
      else if degL p.1 t = 1 ∨ degL p.2 t = 1 then fpEvalF q k (t.map (ren p.1 p.2))
      else fpEvalF q k (t.map (ren p.1 p.2)) - fpEvalF q k t := by
  simp only [fpEvalF, cond_beq, cond_beq_or]

theorem fpEvalV_cons (qs : List ℤ) (k : ℕ) (p : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    fpEvalV qs (k + 1) (p :: t) =
      if p.1 = p.2 then List.zipWith (fun q x ↦ (q - 1) * x) qs (fpEvalV qs k t)
      else if degL p.1 t = 0 ∨ degL p.2 t = 0 then qs.map fun _ ↦ 0
      else if degL p.1 t = 1 ∨ degL p.2 t = 1 then fpEvalV qs k (t.map (ren p.1 p.2))
      else List.zipWith (· - ·) (fpEvalV qs k (t.map (ren p.1 p.2))) (fpEvalV qs k t) := by
  simp only [fpEvalV, cond_beq, cond_beq_or]

/-- The vector evaluation is the list of the scalar evaluations. -/
theorem fpEvalV_eq (qs : List ℤ) : ∀ (k : ℕ) (l : List (ℕ × ℕ)),
    fpEvalV qs k l = qs.map fun q ↦ fpEvalF q k l
  | 0, _ => by simp [fpEvalV, fpEvalF]
  | _ + 1, [] => by simp [fpEvalV, fpEvalF]
  | k + 1, p :: t => by
    rw [fpEvalV_cons]
    simp only [fpEvalF_cons]
    split_ifs
    · rw [fpEvalV_eq qs k t, List.zipWith_map_right, List.zipWith_self]
    · rfl
    · exact fpEvalV_eq qs k _
    · rw [fpEvalV_eq qs k, fpEvalV_eq qs k, List.zipWith_map, List.zipWith_self]

theorem memoFind_mem {key : ℕ × List (ℕ × ℕ)} {v : List ℤ} :
    ∀ {m : Memo}, memoFind key m = some v → (key, v) ∈ m
  | [], h => by simp [memoFind] at h
  | x :: m, h => by
    unfold memoFind at h
    split_ifs at h with hx
    · cases h; rw [← hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memoFind_mem h)

/-- The table lookup is sound when every entry of the table is correct. -/
theorem fpEvalM_eq (qs : List ℤ) (m : Memo) (hm : ∀ x ∈ m, fpEvalV qs x.1.1 x.1.2 = x.2) :
    ∀ (k : ℕ) (l : List (ℕ × ℕ)), fpEvalM qs m k l = fpEvalV qs k l
  | 0, _ => by simp [fpEvalM, fpEvalV]
  | _ + 1, [] => by simp [fpEvalM, fpEvalV]
  | k + 1, p :: t => by
    cases hf : memoFind (k + 1, p :: t) m with
    | some v =>
      simp only [fpEvalM, hf]
      exact (hm _ (memoFind_mem hf)).symm
    | none =>
      simp only [fpEvalM, hf, fpEvalV, fpEvalM_eq qs m hm k]

/-! ### The graph of an edge list -/

/-- All ends are smaller than `n`. -/
def Valid (n : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, p.1 < n ∧ p.2 < n

instance (n : ℕ) (l : List (ℕ × ℕ)) : Decidable (Valid n l) := by
  unfold Valid; infer_instance

/-- The end `i` of an edge. -/
def pt (p : ℕ × ℕ) (i : Fin 2) : ℕ := if i = 0 then p.1 else p.2

theorem pt_lt {n : ℕ} {l : List (ℕ × ℕ)} (hl : Valid n l) (k : Fin l.length) (i : Fin 2) :
    pt l[k] i < n := by
  have h := hl _ (List.getElem_mem k.2)
  unfold pt; split_ifs
  · exact h.1
  · exact h.2

/-- The graph on `Fin n` with the edges of `l`. -/
def listGraph (n : ℕ) (l : List (ℕ × ℕ)) (hl : Valid n l) : LoopMultigraph (Fin n) (Fin l.length) :=
  ⟨fun k i ↦ ⟨pt l[k] i, pt_lt hl k i⟩⟩

theorem listGraph_endAt_val {n : ℕ} {l : List (ℕ × ℕ)} (hl : Valid n l) (k : Fin l.length)
    (i : Fin 2) : ((listGraph n l hl).endAt k i).val = pt l[k] i := rfl

theorem Valid.tail {n : ℕ} {p : ℕ × ℕ} {t : List (ℕ × ℕ)} (hl : Valid n (p :: t)) : Valid n t :=
  fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)

theorem Valid.ren {n : ℕ} {p : ℕ × ℕ} {t : List (ℕ × ℕ)} (hl : Valid n (p :: t)) :
    Valid n (t.map (ren p.1 p.2)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hp := hl p List.mem_cons_self
  have h := hl y (List.mem_cons_of_mem _ hy)
  simp only [FlowPolynomial.ren, renV_eq]
  constructor <;> split_ifs <;> omega

/-- The first edge. -/
def e0 (p : ℕ × ℕ) (t : List (ℕ × ℕ)) : Fin (p :: t).length := ⟨0, by simp⟩

/-- The other edges. -/
def succEquiv (m : ℕ) : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} where
  toFun k := ⟨k.succ, Fin.succ_ne_zero k⟩
  invFun x := x.1.pred x.2
  left_inv k := Fin.pred_succ k
  right_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)

@[simp] theorem succEquiv_apply_val (m : ℕ) (k : Fin m) : (succEquiv m k).1 = k.succ := rfl

theorem deleteEdge_endAt {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (e : E)
    (x : {x // x ≠ e}) (i : Fin 2) : (deleteEdge G e).endAt x i = G.endAt x.1 i := rfl

theorem contractEdge_endAt {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E)
    (e : E) (x : {x // x ≠ e}) (i : Fin 2) :
    (contractEdge G e).endAt x i = contractVertex G e (G.endAt x.1 i) := rfl

theorem listGraph_cons_succ {n : ℕ} {p : ℕ × ℕ} {t : List (ℕ × ℕ)} (hl : Valid n (p :: t))
    (k : Fin t.length) (i : Fin 2) :
    ((listGraph n (p :: t) hl).endAt k.succ i).val = pt t[k.1] i := by
  rw [listGraph_endAt_val]
  simp

theorem flowPoly_listGraph_delete {n : ℕ} {p : ℕ × ℕ} {t : List (ℕ × ℕ)}
    (hl : Valid n (p :: t)) :
    flowPoly (deleteEdge (listGraph n (p :: t) hl) (e0 p t)) = flowPoly (listGraph n t hl.tail) := by
  refine (flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv (succEquiv t.length) fun k i ↦ ?_)).symm
  apply Fin.ext
  erw [deleteEdge_endAt, succEquiv_apply_val, listGraph_cons_succ]

theorem flowPoly_listGraph_contract {n : ℕ} {p : ℕ × ℕ} {t : List (ℕ × ℕ)}
    (hl : Valid n (p :: t)) :
    flowPoly (contractEdge (listGraph n (p :: t) hl) (e0 p t)) =
      flowPoly (listGraph n (t.map (ren p.1 p.2)) hl.ren) := by
  refine (flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv
    ((finCongr (List.length_map _)).trans (succEquiv t.length)) fun k i ↦ ?_)).symm
  apply Fin.ext
  erw [contractEdge_endAt, Equiv.trans_apply, succEquiv_apply_val]
  generalize hy : (listGraph n (p :: t) hl).endAt
    ((finCongr (List.length_map (ren p.1 p.2)) k).succ) i = y
  have h1 : y.val = pt t[k.val] i := by rw [← hy, listGraph_cons_succ]; rfl
  have h2 : ((listGraph n (p :: t) hl).endAt (e0 p t) 0).val = p.1 := rfl
  have h3 : ((listGraph n (p :: t) hl).endAt (e0 p t) 1).val = p.2 := rfl
  have h4 : ((listGraph n (t.map (ren p.1 p.2)) hl.ren).endAt k i).val =
      renV p.1 p.2 (pt t[k.val] i) := by
    rw [listGraph_endAt_val]
    simp only [Fin.getElem_fin, List.getElem_map, pt, FlowPolynomial.ren]
    split_ifs <;> rfl
  unfold contractVertex
  rw [h4, renV_eq]
  by_cases h : y = (listGraph n (p :: t) hl).endAt (e0 p t) 0
  · have h' : pt t[k.val] i = p.1 := by rw [← h1, h, h2]
    rw [ite_eq_left h, ite_eq_left h', h3]
  · have h' : pt t[k.val] i ≠ p.1 := fun h' ↦ h (Fin.ext (by rw [h1, h2, h']))
    rw [ite_eq_right h, ite_eq_right h', h1]

theorem degL_eq_one {a : ℕ} : ∀ {l : List (ℕ × ℕ)}, degL a l = 1 →
    ∃ j : Fin l.length, ((l[j.1]).1 = a ∧ (l[j.1]).2 ≠ a ∨ (l[j.1]).1 ≠ a ∧ (l[j.1]).2 = a) ∧
      ∀ j' : Fin l.length, j' ≠ j → (l[j'.1]).1 ≠ a ∧ (l[j'.1]).2 ≠ a
  | [], h => by simp [degL] at h
  | p :: t, h => by
    rw [degL_cons] at h
    by_cases ha1 : p.1 = a <;> by_cases ha2 : p.2 = a <;> simp only [ha1, ha2] at h <;>
      simp only [ite_true, ite_false] at h
    · omega
    · have h0 : degL a t = 0 := by omega
      refine ⟨⟨0, by simp⟩, by simp [ha1, ha2], fun j' hj' ↦ ?_⟩
      obtain ⟨j'', rfl⟩ : ∃ j'' : Fin t.length, j' = j''.succ := by
        cases j' using Fin.cases with
        | zero => exact absurd rfl hj'
        | succ j'' => exact ⟨j'', rfl⟩
      simpa using degL_eq_zero h0 _ (List.getElem_mem j''.2)
    · have h0 : degL a t = 0 := by omega
      refine ⟨⟨0, by simp⟩, by simp [ha1, ha2], fun j' hj' ↦ ?_⟩
      obtain ⟨j'', rfl⟩ : ∃ j'' : Fin t.length, j' = j''.succ := by
        cases j' using Fin.cases with
        | zero => exact absurd rfl hj'
        | succ j'' => exact ⟨j'', rfl⟩
      simpa using degL_eq_zero h0 _ (List.getElem_mem j''.2)
    · obtain ⟨j, hj, hj'⟩ := degL_eq_one (a := a) (l := t) (by omega)
      refine ⟨j.succ, by simpa using hj, fun j' hj'' ↦ ?_⟩
      cases j' using Fin.cases with
      | zero => simpa using And.intro ha1 ha2
      | succ j'' =>
        have := hj' j'' (fun hc ↦ hj'' (by rw [hc]))
        simpa using this

/-- A vertex meeting exactly one edge-end lies on a bridge. -/
theorem not_bridgeless_of_degL_eq_one {n : ℕ} {l : List (ℕ × ℕ)} (hl : Valid n l) {a : ℕ}
    (h : degL a l = 1) : ¬ (listGraph n l hl).IsBridgeless := by
  intro hb
  obtain ⟨j, hj, hj'⟩ := degL_eq_one h
  have := hb j (fun v ↦ decide (v.val = a)) (fun f hf ↦ by
    have h1 := hj' f hf
    simp only [listGraph_endAt_val, pt, Fin.getElem_fin]
    simp [h1.1, h1.2])
  simp only [listGraph_endAt_val, pt, Fin.getElem_fin] at this
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at this

/-- **Soundness of the evaluator.** -/
theorem eval_flowPoly_listGraph (q : ℤ) (n : ℕ) : ∀ (k : ℕ) (l : List (ℕ × ℕ)) (hl : Valid n l),
    l.length ≤ k → (flowPoly (listGraph n l hl)).eval q = fpEvalF q k l
  | 0, l, hl, hk => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have : IsEmpty (Fin ([] : List (ℕ × ℕ)).length) := inferInstanceAs (IsEmpty (Fin 0))
    simp [flowPoly_of_isEmpty, fpEvalF]
  | k + 1, [], hl, _ => by
    have : IsEmpty (Fin ([] : List (ℕ × ℕ)).length) := inferInstanceAs (IsEmpty (Fin 0))
    simp [flowPoly_of_isEmpty, fpEvalF]
  | k + 1, p :: t, hl, hk => by
    have hkt : t.length ≤ k := by simpa using hk
    have hkm : (t.map (ren p.1 p.2)).length ≤ k := by simpa using hkt
    set G := listGraph n (p :: t) hl
    have h0 : (G.endAt (e0 p t) 0).val = p.1 := rfl
    have h1 : (G.endAt (e0 p t) 1).val = p.2 := rfl
    rw [fpEvalF_cons]
    split_ifs with hloop hz hs
    · have he : G.endAt (e0 p t) 0 = G.endAt (e0 p t) 1 := Fin.ext (by rw [h0, h1, hloop])
      rw [flowPoly_loop G _ he, flowPoly_listGraph_delete, eval_mul,
        eval_flowPoly_listGraph q n k t _ hkt]
      simp
    · have hne : ¬ G.IsBridgeless := by
        rcases hz with hz | hz
        · refine not_bridgeless_of_degL_eq_one hl (a := p.1) ?_
          rw [degL_cons, hz]; simp [Ne.symm hloop]
        · refine not_bridgeless_of_degL_eq_one hl (a := p.2) ?_
          rw [degL_cons, hz]; simp [hloop]
      rw [flowPoly_eq_zero_of_not_bridgeless hne, eval_zero]
    · have he : G.endAt (e0 p t) 0 ≠ G.endAt (e0 p t) 1 := fun hc ↦ hloop (by
        rw [← h0, ← h1, hc])
      have hdel : flowPoly (listGraph n t hl.tail) = 0 := by
        apply flowPoly_eq_zero_of_not_bridgeless
        rcases hs with hs | hs
        · exact not_bridgeless_of_degL_eq_one hl.tail hs
        · exact not_bridgeless_of_degL_eq_one hl.tail hs
      rw [flowPoly_delete_contract G _ he, flowPoly_listGraph_delete, flowPoly_listGraph_contract,
        hdel, sub_zero, eval_flowPoly_listGraph q n k _ _ hkm]
    · have he : G.endAt (e0 p t) 0 ≠ G.endAt (e0 p t) 1 := fun hc ↦ hloop (by
        rw [← h0, ← h1, hc])
      rw [flowPoly_delete_contract G _ he, flowPoly_listGraph_delete, flowPoly_listGraph_contract,
        eval_sub, eval_flowPoly_listGraph q n k _ _ hkm, eval_flowPoly_listGraph q n k t _ hkt]

/-- The evaluator with fuel equal to the number of edges. -/
theorem eval_flowPoly_listGraph' (q : ℤ) {n : ℕ} {l : List (ℕ × ℕ)} (hl : Valid n l) :
    (flowPoly (listGraph n l hl)).eval q = fpEvalF q l.length l :=
  eval_flowPoly_listGraph q n _ l hl le_rfl

/-! ### The degree of the flow polynomial -/

universe uV uE

theorem natDegree_flowPoly_aux {V : Type uV} [Fintype V] [DecidableEq V] (n : ℕ) :
    ∀ {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E),
      Fintype.card E = n → (flowPoly G).natDegree ≤ n := by
  induction n with
  | zero =>
    intro E _ _ G hE
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    simp [flowPoly_of_isEmpty]
  | succ n ih =>
    intro E _ _ G hE
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {x // x ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]; rfl
    have hd := ih (deleteEdge G e) hcard
    by_cases hloop : G.endAt e 0 = G.endAt e 1
    · rw [flowPoly_loop G e hloop]
      refine natDegree_mul_le.trans ?_
      have : (X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      omega
    · rw [flowPoly_delete_contract G e hloop]
      refine (natDegree_sub_le _ _).trans ?_
      have hc := ih (contractEdge G e) hcard
      omega

/-- The flow polynomial has degree at most the number of edges. -/
theorem natDegree_flowPoly_le {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : LoopMultigraph V E) : (flowPoly G).natDegree ≤ Fintype.card E :=
  natDegree_flowPoly_aux _ G rfl

end GraphPuzzles.FlowPolynomial
