module

public import GraphPuzzles.FlowPolynomial.Flows
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The flow polynomial

Tutte (1954, Section 2): for every multigraph `G` there is a polynomial `F_G ∈ ℤ[X]` such that
`F_G(|A|)` is the number of nowhere-zero `A`-flows on `G` for every finite abelian group `A`.
We prove existence by Tutte's deletion–contraction induction on the number of edges, and define
`flowPoly G` as this polynomial; it is unique because it is determined by its values at all
positive integers.  This file also records Tutte's rules used in the paper: deletion–contraction
`F_G = F_{G/f} - F_{G-f}` (eq:dc) for a non-loop `f`, the loop rule `F_G = (q-1) F_{G-f}`,
`F_G = 0` for a graph with a bridge, `F = 1` without edges, the product rule for disjoint unions,
and invariance under relabelling.

Contraction keeps the vertex type: the end `0` of the contracted edge becomes isolated.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial
open scoped BigOperators

universe u uV uE uV' uE' uV₂ uE₂

set_option linter.unusedSectionVars false

section DelCon

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Deletion of an edge. -/
def deleteEdge (G : LoopMultigraph V E) (e : E) : LoopMultigraph V {x // x ≠ e} :=
  ⟨fun x i ↦ G.endAt x.1 i⟩

/-- The vertex map of a contraction: the end `0` of `e` is sent to its end `1`. -/
def contractVertex (G : LoopMultigraph V E) (e : E) (y : V) : V :=
  if y = G.endAt e 0 then G.endAt e 1 else y

/-- Contraction of an edge: the end `0` of `e` is moved onto the end `1`, and becomes isolated. -/
def contractEdge (G : LoopMultigraph V E) (e : E) : LoopMultigraph V {x // x ≠ e} :=
  ⟨fun x i ↦ contractVertex G e (G.endAt x.1 i)⟩

theorem sum_split_ne {M : Type*} [AddCommMonoid M] (φ : E → M) (e : E) :
    ∑ x, φ x = φ e + ∑ x : {x // x ≠ e}, φ x.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  congr 1
  exact Finset.sum_subtype _ (by simp) _

variable {A : Type u} [AddCommGroup A]

/-- Extension of a function on the other edges by a value on `e`. -/
def extendAt (e : E) (a : A) (g : {x // x ≠ e} → A) : E → A :=
  fun x ↦ if h : x = e then a else g ⟨x, h⟩

@[simp] theorem extendAt_self (e : E) (a : A) (g : {x // x ≠ e} → A) : extendAt e a g e = a := by
  simp [extendAt]

@[simp] theorem extendAt_ne (e : E) (a : A) (g : {x // x ≠ e} → A) (x : {x // x ≠ e}) :
    extendAt e a g x.1 = g x := by
  simp [extendAt, x.2]

theorem restrict_extendAt (e : E) (a : A) (g : {x // x ≠ e} → A) :
    (fun x : {x // x ≠ e} ↦ extendAt e a g x.1) = g := by
  funext x; simp

theorem extendAt_restrict (e : E) (f : E → A) :
    extendAt e (f e) (fun x : {x // x ≠ e} ↦ f x.1) = f := by
  funext x
  by_cases h : x = e
  · subst h; simp
  · simp [extendAt, h]

theorem inflow_extendAt (G : LoopMultigraph V E) (e : E) (a : A) (g : {x // x ≠ e} → A) (v : V) :
    inflow G (extendAt e a g) v =
      inflow (deleteEdge G e) g v +
        ((if G.endAt e 1 = v then a else 0) - (if G.endAt e 0 = v then a else 0)) := by
  unfold inflow
  rw [sum_split_ne _ e, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [contrib, extendAt_ne]
    rfl
  · simp [contrib]

theorem contrib_contractEdge (G : LoopMultigraph V E) (e : E) (g : {x // x ≠ e} → A) (v : V)
    (x : {x // x ≠ e}) :
    contrib (contractEdge G e) g v x =
      (if contractVertex G e (G.endAt x.1 1) = v then g x else 0) -
        (if contractVertex G e (G.endAt x.1 0) = v then g x else 0) := rfl

theorem contrib_deleteEdge (G : LoopMultigraph V E) (e : E) (g : {x // x ≠ e} → A) (v : V)
    (x : {x // x ≠ e}) :
    contrib (deleteEdge G e) g v x =
      (if G.endAt x.1 1 = v then g x else 0) - (if G.endAt x.1 0 = v then g x else 0) := rfl

theorem inflow_contract_of_ne (G : LoopMultigraph V E) (e : E) (g : {x // x ≠ e} → A) {v : V}
    (hu : v ≠ G.endAt e 0) (hw : v ≠ G.endAt e 1) :
    inflow (contractEdge G e) g v = inflow (deleteEdge G e) g v := by
  unfold inflow
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [contrib_contractEdge, contrib_deleteEdge]
  have key : ∀ y : V, (if contractVertex G e y = v then g x else 0) =
      (if y = v then g x else 0) := by
    intro y
    unfold contractVertex
    by_cases h0 : y = G.endAt e 0
    · subst h0; simp [Ne.symm hu, Ne.symm hw]
    · simp [h0]
  rw [key, key]

theorem inflow_contract_tail (G : LoopMultigraph V E) (e : E) (g : {x // x ≠ e} → A)
    (huw : G.endAt e 0 ≠ G.endAt e 1) :
    inflow (contractEdge G e) g (G.endAt e 0) = 0 := by
  unfold inflow
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [contrib_contractEdge]
  have : ∀ y : V, contractVertex G e y ≠ G.endAt e 0 := by
    intro y; unfold contractVertex; split_ifs with h
    · exact fun h' ↦ huw h'.symm
    · exact h
  simp [this]

theorem inflow_contract_head (G : LoopMultigraph V E) (e : E) (g : {x // x ≠ e} → A)
    (huw : G.endAt e 0 ≠ G.endAt e 1) :
    inflow (contractEdge G e) g (G.endAt e 1) =
      inflow (deleteEdge G e) g (G.endAt e 0) + inflow (deleteEdge G e) g (G.endAt e 1) := by
  unfold inflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [contrib_contractEdge, contrib_deleteEdge, contrib_deleteEdge]
  have key : ∀ y : V, (if contractVertex G e y = G.endAt e 1 then g x else 0) =
      (if y = G.endAt e 0 then g x else 0) + (if y = G.endAt e 1 then g x else 0) := by
    intro y
    unfold contractVertex
    by_cases h0 : y = G.endAt e 0
    · subst h0; simp [huw]
    · simp [h0]
  rw [key, key]
  abel

theorem inflow_restrict (G : LoopMultigraph V E) (e : E) (f : E → A) (v : V) :
    inflow G f v = inflow (deleteEdge G e) (fun x ↦ f x.1) v +
      ((if G.endAt e 1 = v then f e else 0) - (if G.endAt e 0 = v then f e else 0)) := by
  conv_lhs => rw [← extendAt_restrict e f]
  rw [inflow_extendAt]

/-- Flows of `G/e` and flows of `G` correspond (for a non-loop `e`). -/
def contractFlowEquiv (G : LoopMultigraph V E) (e : E) (huw : G.endAt e 0 ≠ G.endAt e 1) :
    {g : {x // x ≠ e} → A // IsFlow (contractEdge G e) g ∧ ∀ x, g x ≠ 0} ≃
      {f : E → A // IsFlow G f ∧ ∀ x, x ≠ e → f x ≠ 0} where
  toFun g := ⟨extendAt e (inflow (deleteEdge G e) g.1 (G.endAt e 0)) g.1, by
    refine ⟨fun v ↦ ?_, fun x hx ↦ by simpa [extendAt, hx] using g.2.2 ⟨x, hx⟩⟩
    rw [inflow_extendAt]
    by_cases hu : v = G.endAt e 0
    · subst hu; simp [Ne.symm huw]
    by_cases hw : v = G.endAt e 1
    · subst hw
      have := g.2.1 (G.endAt e 1)
      rw [inflow_contract_head G e g.1 huw] at this
      simp only [ite_true, ite_eq_right huw, sub_zero]
      rw [add_comm]; exact this
    · have := g.2.1 v
      rw [inflow_contract_of_ne G e g.1 hu hw] at this
      simp [Ne.symm hu, Ne.symm hw, this]⟩
  invFun f := ⟨fun x ↦ f.1 x.1, by
    refine ⟨fun v ↦ ?_, fun x ↦ f.2.2 x.1 x.2⟩
    have h0 := inflow_restrict G e f.1 (G.endAt e 0)
    have h1 := inflow_restrict G e f.1 (G.endAt e 1)
    rw [f.2.1] at h0 h1
    simp only [ite_eq_right (Ne.symm huw), ite_eq_right huw, ite_true, zero_sub, sub_zero] at h0 h1
    by_cases hu : v = G.endAt e 0
    · subst hu; exact inflow_contract_tail G e _ huw
    by_cases hw : v = G.endAt e 1
    · subst hw
      rw [inflow_contract_head G e _ huw]
      have e0 : inflow (deleteEdge G e) (fun x ↦ f.1 x.1) (G.endAt e 0) = f.1 e := by
        rw [← sub_eq_zero, sub_eq_add_neg]; exact h0.symm
      have e1 : inflow (deleteEdge G e) (fun x ↦ f.1 x.1) (G.endAt e 1) = -f.1 e := by
        rw [eq_neg_iff_add_eq_zero]; exact h1.symm
      rw [e0, e1, add_neg_cancel]
    · rw [inflow_contract_of_ne G e _ hu hw]
      have := inflow_restrict G e f.1 v
      rw [f.2.1] at this
      simpa [Ne.symm hu, Ne.symm hw] using this.symm⟩
  left_inv g := by
    ext1
    exact restrict_extendAt e _ g.1
  right_inv f := by
    ext1
    have h0 := inflow_restrict G e f.1 (G.endAt e 0)
    rw [f.2.1] at h0
    simp only [ite_eq_right (Ne.symm huw), ite_true, zero_sub] at h0
    have h : inflow (deleteEdge G e) (fun x : {x // x ≠ e} ↦ f.1 x.1) (G.endAt e 0) = f.1 e := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h0.symm
    change extendAt e (inflow (deleteEdge G e) (fun x : {x // x ≠ e} ↦ f.1 x.1) (G.endAt e 0))
      (fun x ↦ f.1 x.1) = f.1
    rw [h, extendAt_restrict]

/-- Flows of `G - e` are the flows of `G` vanishing on `e`. -/
def deleteFlowEquiv (G : LoopMultigraph V E) (e : E) :
    {g : {x // x ≠ e} → A // IsNZFlow (deleteEdge G e) g} ≃
      {f : E → A // (IsFlow G f ∧ ∀ x, x ≠ e → f x ≠ 0) ∧ f e = 0} where
  toFun g := ⟨extendAt e 0 g.1, ⟨fun v ↦ by rw [inflow_extendAt, g.2.1 v]; simp,
    fun x hx ↦ by simpa [extendAt, hx] using g.2.2 ⟨x, hx⟩⟩, by simp⟩
  invFun f := ⟨fun x ↦ f.1 x.1, fun v ↦ by
    have := f.2.1.1 v
    rw [← extendAt_restrict e f.1, inflow_extendAt, f.2.2] at this
    simpa using this, fun x ↦ f.2.1.2 x.1 x.2⟩
  left_inv g := by ext1; exact restrict_extendAt e _ g.1
  right_inv f := by
    ext1
    funext x
    by_cases h : x = e
    · subst h; simp [f.2.2]
    · simp [extendAt, h]

theorem card_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ ¬ Q x} + Nat.card {x // P x ∧ Q x} := by
  classical
  have e : {x // P x} ≃ {x // P x ∧ ¬ Q x} ⊕ {x // P x ∧ Q x} :=
    (Equiv.sumCompl (fun y : {x // P x} ↦ ¬ Q y.1)).symm.trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x ↦ ¬ Q x))
        ((Equiv.subtypeEquivRight (by simp)).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter P Q)))
  rw [Nat.card_congr e, Nat.card_sum]

theorem card_ne_zero_elems (A : Type u) [AddCommGroup A] [Finite A] :
    Nat.card {a : A // a ≠ 0} = Nat.card A - 1 := by
  classical
  have := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

theorem one_le_card (A : Type u) [AddCommGroup A] [Finite A] : 1 ≤ Nat.card A :=
  Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := A)).ne'

variable [Finite A]

/-- Deletion–contraction for the numbers of nowhere-zero flows. -/
theorem nzCount_contract (G : LoopMultigraph V E) (e : E) (huw : G.endAt e 0 ≠ G.endAt e 1) :
    nzCount A (contractEdge G e) = nzCount A G + nzCount A (deleteEdge G e) := by
  unfold nzCount
  calc Nat.card {g : {x // x ≠ e} → A // IsNZFlow (contractEdge G e) g}
      = Nat.card {f : E → A // IsFlow G f ∧ ∀ x, x ≠ e → f x ≠ 0} :=
        Nat.card_congr (contractFlowEquiv G e huw)
    _ = _ := card_subtype_split _ (fun f : E → A ↦ f e = 0)
    _ = _ := by
      congr 1
      · refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun x ↦ if hx : x = e then hx ▸ h3 else h2 x hx⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun x _ ↦ h2 x⟩, h2 e⟩
      · exact (Nat.card_congr (deleteFlowEquiv G e)).symm

/-- The loop rule for the numbers of nowhere-zero flows. -/
theorem nzCount_loop (G : LoopMultigraph V E) (e : E) (hloop : G.endAt e 0 = G.endAt e 1) :
    nzCount A G = (Nat.card A - 1) * nzCount A (deleteEdge G e) := by
  have hinf : ∀ (f : E → A) v, inflow G f v = inflow (deleteEdge G e) (fun x ↦ f x.1) v := by
    intro f v
    rw [inflow_restrict G e f v, hloop]
    simp
  let eqv : {f : E → A // IsNZFlow G f} ≃
      {g : {x // x ≠ e} → A // IsNZFlow (deleteEdge G e) g} × {a : A // a ≠ 0} :=
    { toFun := fun f ↦ (⟨fun x ↦ f.1 x.1, fun v ↦ by rw [← hinf]; exact f.2.1 v,
          fun x ↦ f.2.2 x.1⟩, ⟨f.1 e, f.2.2 e⟩)
      invFun := fun p ↦ ⟨extendAt e p.2.1 p.1.1, fun v ↦ by
          rw [hinf, restrict_extendAt]; exact p.1.2.1 v, fun x ↦ by
          by_cases hx : x = e
          · subst hx; simpa using p.2.2
          · simpa [extendAt, hx] using p.1.2.2 ⟨x, hx⟩⟩
      left_inv := fun f ↦ by
        ext1
        exact extendAt_restrict e f.1
      right_inv := fun p ↦ by
        ext1
        · ext1; exact restrict_extendAt e _ _
        · ext1; exact extendAt_self e _ _ }
  unfold nzCount
  rw [Nat.card_congr eqv, Nat.card_prod, card_ne_zero_elems, mul_comm]

/-- A graph without edges has exactly one nowhere-zero flow. -/
theorem nzCount_of_isEmpty (G : LoopMultigraph V E) [IsEmpty E] : nzCount A G = 1 := by
  unfold nzCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g ↦ ?_⟩, ⟨⟨isEmptyElim, fun v ↦ by simp [inflow], isEmptyElim⟩⟩⟩
  ext1; funext x; exact isEmptyElim x

end DelCon

section Poly

variable {V : Type uV} [Fintype V] [DecidableEq V]

theorem exists_flowPoly_aux (n : ℕ) :
    ∀ {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E),
      Fintype.card E = n → ∃ P : Polynomial ℤ, ∀ (A : Type u) [AddCommGroup A] [Finite A],
        (nzCount A G : ℤ) = P.eval (Nat.card A : ℤ) := by
  induction n with
  | zero =>
    intro E _ _ G hE
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    exact ⟨1, fun A _ _ ↦ by simp [nzCount_of_isEmpty]⟩
  | succ n ih =>
    intro E _ _ G hE
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {x // x ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]; rfl
    obtain ⟨P, hP⟩ := ih (deleteEdge G e) hcard
    by_cases hloop : G.endAt e 0 = G.endAt e 1
    · refine ⟨(X - 1) * P, fun A _ _ ↦ ?_⟩
      rw [nzCount_loop G e hloop, eval_mul, ← hP A]
      have := one_le_card A
      simp [Nat.cast_sub this]
    · obtain ⟨Q, hQ⟩ := ih (contractEdge G e) hcard
      refine ⟨Q - P, fun A _ _ ↦ ?_⟩
      have h := nzCount_contract (A := A) G e hloop
      rw [eval_sub, ← hP A, ← hQ A, h]
      push_cast; ring

variable {E : Type uE} [Fintype E] [DecidableEq E]

theorem exists_flowPoly₀ (G : LoopMultigraph V E) :
    ∃ P : Polynomial ℤ, ∀ (A : Type) [AddCommGroup A] [Finite A],
      (nzCount A G : ℤ) = P.eval (Nat.card A : ℤ) :=
  exists_flowPoly_aux _ G rfl

/-- **The flow polynomial** `F_G ∈ ℤ[X]`. -/
noncomputable def flowPoly (G : LoopMultigraph V E) : Polynomial ℤ :=
  Classical.choose (exists_flowPoly₀ G)

/-- Two integer polynomials agreeing at all positive integers are equal. -/
theorem poly_eq_of_eval_nat {P Q : Polynomial ℤ}
    (h : ∀ q : ℕ, 0 < q → P.eval (q : ℤ) = Q.eval (q : ℤ)) : P = Q := by
  apply eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) ?_ ?_
  · intro a b hab; simpa using hab
  · intro n; exact h (n + 1) (Nat.succ_pos n)

theorem nzCount_congr (G : LoopMultigraph V E) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A ≃+ B) : nzCount A G = nzCount B G := by
  have hinf : ∀ (f : E → A) v, inflow G (fun e ↦ φ (f e)) v = φ (inflow G f v) := by
    intro f v
    unfold inflow contrib
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_sub]
    split_ifs <;> simp
  unfold nzCount
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨fun e ↦ φ (f.1 e), fun v ↦ by rw [hinf, f.2.1 v, map_zero],
        fun e ↦ by simpa using f.2.2 e⟩
      invFun := fun g ↦ ⟨fun e ↦ φ.symm (g.1 e), fun v ↦ by
        have := hinf (fun e ↦ φ.symm (g.1 e)) v
        simp only [AddEquiv.apply_symm_apply] at this
        rw [← map_eq_zero_iff φ φ.injective, ← this]; exact g.2.1 v,
        fun e ↦ by simpa using g.2.2 e⟩
      left_inv := fun f ↦ by ext1; funext e; simp
      right_inv := fun g ↦ by ext1; funext e; simp }

/-- **Counting property** (Tutte 1954): `F_G(|A|)` is the number of nowhere-zero `A`-flows, for
every finite abelian group `A`. -/
theorem flowPoly_eval_card (G : LoopMultigraph V E) (A : Type u) [AddCommGroup A] [Finite A] :
    (flowPoly G).eval (Nat.card A : ℤ) = nzCount A G := by
  have hex : ∃ P : Polynomial ℤ, ∀ (A' : Type u) [AddCommGroup A'] [Finite A'],
      (nzCount A' G : ℤ) = P.eval (Nat.card A' : ℤ) := exists_flowPoly_aux _ G rfl
  obtain ⟨P, hP⟩ := hex
  have hspec := Classical.choose_spec (exists_flowPoly₀ G)
  have hPeq : P = flowPoly G := by
    apply poly_eq_of_eval_nat
    intro q hq
    have : NeZero q := ⟨hq.ne'⟩
    have h1 := hP (ULift.{u} (ZMod q))
    have h2 := hspec (ZMod q)
    rw [Nat.card_ulift, Nat.card_zmod] at h1
    rw [Nat.card_zmod] at h2
    rw [← h1, flowPoly, ← h2, nzCount_congr G (AddEquiv.ulift)]
  rw [← hPeq, hP A]

theorem flowPoly_eval_nat (G : LoopMultigraph V E) (q : ℕ) [NeZero q] :
    (flowPoly G).eval (q : ℤ) = nzCount (ZMod q) G := by
  rw [← flowPoly_eval_card G (ZMod q), Nat.card_zmod]

/-- To prove an identity between flow polynomials it suffices to compare flow counts over
`ZMod q` for all `q ≥ 1`. -/
theorem poly_eq_of_zmod {P Q : Polynomial ℤ}
    (h : ∀ q : ℕ, [NeZero q] → P.eval (q : ℤ) = Q.eval (q : ℤ)) : P = Q :=
  poly_eq_of_eval_nat fun q hq ↦ by have : NeZero q := ⟨hq.ne'⟩; exact h q

/-- **Deletion–contraction** (eq:dc): `F_G = F_{G/f} - F_{G-f}` for every non-loop edge. -/
theorem flowPoly_delete_contract (G : LoopMultigraph V E) (e : E)
    (huw : G.endAt e 0 ≠ G.endAt e 1) :
    flowPoly G = flowPoly (contractEdge G e) - flowPoly (deleteEdge G e) := by
  apply poly_eq_of_zmod
  intro q _
  rw [eval_sub, flowPoly_eval_nat, flowPoly_eval_nat, flowPoly_eval_nat,
    nzCount_contract G e huw]
  push_cast; ring

/-- The loop rule `F_G = (q - 1) F_{G - f}`. -/
theorem flowPoly_loop (G : LoopMultigraph V E) (e : E) (hloop : G.endAt e 0 = G.endAt e 1) :
    flowPoly G = (X - 1) * flowPoly (deleteEdge G e) := by
  apply poly_eq_of_zmod
  intro q hq
  rw [eval_mul, flowPoly_eval_nat, flowPoly_eval_nat, nzCount_loop G e hloop, Nat.card_zmod]
  have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq.out
  simp [Nat.cast_sub this]

/-- `F = 1` for a graph without edges. -/
theorem flowPoly_of_isEmpty (G : LoopMultigraph V E) [IsEmpty E] : flowPoly G = 1 := by
  apply poly_eq_of_zmod
  intro q _
  rw [flowPoly_eval_nat, nzCount_of_isEmpty]
  simp

/-- `F_G = 0` if `G` has a bridge. -/
theorem flowPoly_eq_zero_of_not_bridgeless {G : LoopMultigraph V E} (hG : ¬ G.IsBridgeless) :
    flowPoly G = 0 := by
  apply poly_eq_of_zmod
  intro q _
  rw [flowPoly_eval_nat, nzCount_eq_zero_of_not_bridgeless hG]
  simp

/-- Relabelling invariance. -/
theorem flowPoly_eq_of_relabel {V' : Type uV'} {E' : Type uE'} [Fintype V'] [Fintype E']
    [DecidableEq V'] [DecidableEq E'] {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (R : Relabel G G') : flowPoly G = flowPoly G' := by
  apply poly_eq_of_zmod
  intro q _
  rw [flowPoly_eval_nat, flowPoly_eval_nat, nzCount_eq_of_relabel R]

end Poly

end GraphPuzzles.FlowPolynomial
