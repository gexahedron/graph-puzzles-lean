module

public import GraphPuzzles.GroupColourings.TourCore
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The construction of Section 3 (GP V.3), in abstract form

The vertices of `G` form a finite set `V`.  The oriented circuits of the `2`-factor `F` are the
cycles of a permutation `nx` (the successor along the orientation), labelled by `cyc : V → W`;
the edge of `F` leaving `v` is denoted `e⁺(v)`, so `e⁻(v) = e⁺(nx⁻¹ v)`.  The `1`-factor `M`
is the fixed-point-free involution `m` (the other end of `e_v`).  The edges of `U` are given by
a set `U ⊆ V` of representatives, one end of each edge of `U`, and `U` is acyclic in the quotient
graph `Q = G/F`, whose edge `u ↦ m u` joins `cyc u` and `cyc (m u)`.

A colour of `e⁺(v)` is `x v` and the colour of `e_v` is `y v`; the colouring is proper at `v`
when `x v`, `x (nx⁻¹ v)` and `y v` are non-zero, pairwise distinct and sum to zero
(`ProperTriple`).  Theorem `core_colouring` is the proof of Theorem 1.1 in Section 3 of the
paper from the starting data of Lemma 2.1.

The first paragraph of the proof of Lemma 3.1 (both signs occur equally often on every
circuit) is proved here by a telescoping sum over `ℤ` instead of the alternation of `ε`
along the circuit.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-- Three colours at a vertex of a proper colouring: non-zero, pairwise distinct, sum zero. -/
def ProperTriple {A : Type*} [AddCommGroup A] (a b c : A) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 0

instance {A : Type*} [AddCommGroup A] [DecidableEq A] (a b c : A) :
    Decidable (ProperTriple a b c) := by
  unfold ProperTriple; infer_instance

/-- The colours at an ordinary vertex (Figure 1(a)). -/
theorem properTriple_ordinary : ∀ s Q h : ZMod 3, (s = 1 ∨ s = -1) → (Q = 1 ∨ Q = -1) →
    ProperTriple ((-s, -s * (h + s * Q)) : ZMod 3 × ZMod 3) (s, s * h) (0, Q) := by
  decide

/-- The colours at a special vertex (Figure 1(b)). -/
theorem properTriple_special : ∀ s h D : ZMod 3, (s = 1 ∨ s = -1) → (D = 1 ∨ D = -1) →
    ProperTriple ((s, s * (h + D)) : ZMod 3 × ZMod 3) (s, s * h) (s, s * (-h - (h + D))) := by
  decide

/-- Signs `±1` with a prescribed sum on a set of size `d` exist when `d ≥ 2`, or `d = 0` and
the sum is `0`, or `d = 1` and the sum is non-zero. -/
theorem exists_signs {V : Type*} [DecidableEq V] (s : Finset V) (t : ZMod 3)
    (h : 2 ≤ s.card ∨ (s.card = 0 ∧ t = 0) ∨ (s.card = 1 ∧ t ≠ 0)) :
    ∃ Δ : V → ZMod 3, (∀ v ∈ s, Δ v = 1 ∨ Δ v = -1) ∧ ∑ v ∈ s, Δ v = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rcases h with h | ⟨-, rfl⟩ | ⟨h, -⟩
    · simp at h
    · exact ⟨fun _ ↦ 1, by simp, by simp⟩
    · simp at h
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    -- choose the value at `a` and recurse
    have key : ∃ c : ZMod 3, (c = 1 ∨ c = -1) ∧
        (2 ≤ s.card ∨ (s.card = 0 ∧ t - c = 0) ∨ (s.card = 1 ∧ t - c ≠ 0)) := by
      rcases h with h | ⟨h, -⟩ | ⟨h, ht⟩
      · by_cases h2 : 2 ≤ s.card
        · exact ⟨1, Or.inl rfl, Or.inl h2⟩
        · have h1 : s.card = 1 := by omega
          by_cases ht : t = 1
          · subst ht; exact ⟨-1, Or.inr rfl, Or.inr (Or.inr ⟨h1, by decide⟩)⟩
          · exact ⟨1, Or.inl rfl, Or.inr (Or.inr ⟨h1, sub_ne_zero.mpr ht⟩)⟩
      · omega
      · have h0 : s.card = 0 := by omega
        have : ∀ t : ZMod 3, t ≠ 0 → ∃ c : ZMod 3, (c = 1 ∨ c = -1) ∧ t - c = 0 := by decide
        obtain ⟨c, hc, htc⟩ := this t ht
        exact ⟨c, hc, Or.inr (Or.inl ⟨h0, htc⟩)⟩
    obtain ⟨c, hc, hs⟩ := key
    obtain ⟨Δ, hΔ, hsum⟩ := ih (t - c) hs
    refine ⟨Function.update Δ a c, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [Function.update_self]; exact hc
      · have hva : v ≠ a := fun h ↦ ha (h ▸ hvs)
        rw [Function.update_of_ne hva]; exact hΔ v hvs
    · have hsum' : ∑ v ∈ s, Function.update Δ a c v = ∑ v ∈ s, Δ v := by
        apply Finset.sum_congr rfl
        intro v hvs
        have hva : v ≠ a := fun h ↦ ha (h ▸ hvs)
        exact Function.update_of_ne hva c Δ
      rw [Finset.sum_insert ha, Function.update_self, hsum', hsum]
      abel

section Core

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The signs along the circuits (the first coordinate `f` of Section 3.1): `f` changes sign
exactly at the ordinary vertices, and it agrees at the two ends of every edge of `U`. -/
theorem exists_first_coordinate (nx : Perm V) (m : V → V) (hm : ∀ v, m (m v) = v)
    (cyc : V → W) (hc1 : ∀ v, cyc (nx v) = cyc v)
    (hc2 : ∀ v w, cyc v = cyc w → nx.SameCycle v w) (U : Finset V)
    (hUac : IsAcyclicFor (fun u ↦ ![cyc u, cyc (m u)]) U)
    (hi : ∀ C, Even (univ.filter fun v ↦ cyc v = C ∧ ¬ (v ∈ U ∨ m v ∈ U)).card) :
    ∃ σ : V → ZMod 2,
      (∀ v, ¬ (v ∈ U ∨ m v ∈ U) → σ v = σ (nx.symm v) + 1) ∧
      (∀ v, (v ∈ U ∨ m v ∈ U) → σ v = σ (nx.symm v)) ∧
      (∀ v, (v ∈ U ∨ m v ∈ U) → σ (m v) = σ v) := by
  classical
  let δ : V → ZMod 2 := fun v ↦ if v ∈ U ∨ m v ∈ U then 0 else 1
  obtain ⟨a, ha⟩ := exists_potential_perm nx cyc hc2 δ (by
    intro C
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.filter_filter]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (hi C))
  obtain ⟨c, hc⟩ := exists_potential_of_acyclic U (fun u ↦ ![cyc u, cyc (m u)]) hUac
    (fun u ↦ a u - a (m u))
  have hcp : ∀ v, cyc (nx.symm v) = cyc v := fun v ↦ by
    simpa using (hc1 (nx.symm v)).symm
  refine ⟨fun v ↦ a v + c (cyc v), ?_, ?_, ?_⟩
  · intro v hv
    have := ha v
    simp only [δ, ite_eq_right hv] at this
    show a v + c (cyc v) = a (nx.symm v) + c (cyc (nx.symm v)) + 1
    rw [hcp, ← this]; abel
  · intro v hv
    have := ha v
    simp only [δ, ite_eq_left hv] at this
    show a v + c (cyc v) = a (nx.symm v) + c (cyc (nx.symm v))
    rw [hcp, sub_eq_zero.mp this]
  · have hU : ∀ u ∈ U, a (m u) + c (cyc (m u)) = a u + c (cyc u) := by
      intro u hu
      have := hc u hu
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rw [eq_sub_iff_add_eq] at this
      rw [← sub_eq_zero]
      linear_combination this
    rintro v (hv | hv)
    · exact hU v hv
    · have := hU (m v) hv
      rw [hm] at this
      exact this.symm

/-- Both signs occur equally often among the ordinary vertices of every circuit
(telescoping over `ℤ`). -/
theorem balance_of_first_coordinate (nx : Perm V) (cyc : V → W)
    (hc1 : ∀ v, cyc (nx v) = cyc v) (ord : V → Prop) [DecidablePred ord] (σ : V → ZMod 2)
    (h1 : ∀ v, ord v → σ v = σ (nx.symm v) + 1) (h2 : ∀ v, ¬ ord v → σ v = σ (nx.symm v))
    (C : W) :
    (univ.filter fun v ↦ (cyc v = C ∧ ord v) ∧ σ (nx.symm v) = 0).card =
      (univ.filter fun v ↦ (cyc v = C ∧ ord v) ∧ σ (nx.symm v) = 1).card := by
  classical
  let φ : V → ℤ := fun v ↦ if σ v = 0 then 1 else -1
  have hcp : ∀ v, cyc (nx.symm v) = cyc v := fun v ↦ by
    simpa using (hc1 (nx.symm v)).symm
  have hshift : ∑ v ∈ univ.filter (fun v ↦ cyc v = C), φ (nx.symm v) =
      ∑ v ∈ univ.filter (fun v ↦ cyc v = C), φ v := by
    apply Finset.sum_nbij' (fun v ↦ nx.symm v) (fun v ↦ nx v)
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hcp, hv]
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hc1, hv]
    · intro v _; simp
    · intro v _; simp
    · intro v _; rfl
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hterm : ∀ v ∈ univ.filter (fun v ↦ cyc v = C), φ (nx.symm v) - φ v =
      if ord v then 2 * φ (nx.symm v) else 0 := by
    intro v _
    by_cases hv : ord v
    · rw [ite_eq_left hv]
      simp only [φ, h1 v hv]
      rcases hz2 (σ (nx.symm v)) with h | h <;> rw [h] <;> decide
    · rw [ite_eq_right hv]
      simp only [φ, h2 v hv, sub_self]
  have hsum : ∑ v ∈ univ.filter (fun v ↦ cyc v = C),
      (if ord v then 2 * φ (nx.symm v) else 0) = 0 := by
    rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hshift, sub_self]
  rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.filter_filter] at hsum
  have hsum' : ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ ord v), φ (nx.symm v) = 0 := by
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v ↦ σ (nx.symm v) = 0)] at hsum'
  have hA : ∑ v ∈ (univ.filter fun v ↦ cyc v = C ∧ ord v).filter (fun v ↦ σ (nx.symm v) = 0),
      φ (nx.symm v) = ((univ.filter fun v ↦ (cyc v = C ∧ ord v) ∧ σ (nx.symm v) = 0).card : ℤ) := by
    rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)), Finset.sum_const,
      nsmul_one]
    intro v hv
    simp only [φ, (Finset.mem_filter.mp hv).2.2, ite_true]
  have hB : ∑ v ∈ (univ.filter fun v ↦ cyc v = C ∧ ord v).filter (fun v ↦ ¬ σ (nx.symm v) = 0),
      φ (nx.symm v) =
        -((univ.filter fun v ↦ (cyc v = C ∧ ord v) ∧ σ (nx.symm v) = 1).card : ℤ) := by
    rw [Finset.filter_filter, Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)), Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one]
    · congr 2
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, h0⟩; exact ⟨h, (hz2 _).resolve_left h0⟩
      · rintro ⟨h, h0⟩; exact ⟨h, by rw [h0]; decide⟩
    · intro v hv
      simp only [φ, ite_eq_right (Finset.mem_filter.mp hv).2.2]
  rw [hA, hB] at hsum'
  omega

/-- Sums over a subtype of `V` filtered by a predicate. -/
theorem sum_subtype_filter {A : Type*} [AddCommMonoid A] (P : V → Prop) [DecidablePred P]
    (R : V → Prop) [DecidablePred R] (g : V → A) :
    ∑ x ∈ univ.filter (fun x : {v // P v} ↦ R x.1), g x.1 =
      ∑ v ∈ univ.filter (fun v ↦ R v ∧ P v), g v := by
  apply Finset.sum_bij (fun x _ ↦ x.1)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, x.2⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v, hv.2⟩, by simp [hv.1], rfl⟩
  · intro x _; rfl

/-- **Theorem 1.1 from the starting data (Section 3).** -/
theorem core_colouring (nx : Perm V) (m : V → V) (hm : ∀ v, m (m v) = v)
    (hm0 : ∀ v, m v ≠ v) (cyc : V → W) (hc1 : ∀ v, cyc (nx v) = cyc v)
    (hc2 : ∀ v w, cyc v = cyc w → nx.SameCycle v w) (U : Finset V)
    (hUac : IsAcyclicFor (fun u ↦ ![cyc u, cyc (m u)]) U)
    (hi : ∀ C, Even (univ.filter fun v ↦ cyc v = C ∧ ¬ (v ∈ U ∨ m v ∈ U)).card)
    (hii : ∀ Z : Finset W, (∀ v, ¬ (v ∈ U ∨ m v ∈ U) → cyc v ∈ Z → cyc (m v) ∈ Z) →
      Even (Z.filter fun C ↦ Odd (univ.filter fun v ↦ cyc v = C ∧ (v ∈ U ∨ m v ∈ U)).card).card) :
    ∃ x y : V → ZMod 3 × ZMod 3, (∀ v, y (m v) = y v) ∧
      ∀ v, ProperTriple (x v) (x (nx.symm v)) (y v) := by
  classical
  -- special vertices
  let sp : V → Prop := fun v ↦ v ∈ U ∨ m v ∈ U
  have hsp_m : ∀ v, sp (m v) ↔ sp v := by
    intro v; simp only [sp, hm]; exact or_comm
  have hcp : ∀ v, cyc (nx.symm v) = cyc v := fun v ↦ by
    simpa using (hc1 (nx.symm v)).symm
  -- the first coordinate
  obtain ⟨σ, hσo, hσs, hσm⟩ := exists_first_coordinate nx m hm cyc hc1 hc2 U hUac hi
  let f : V → ZMod 3 := fun v ↦ sgn (σ v)
  have hf : ∀ v, f v = 1 ∨ f v = -1 := fun v ↦ sgn_cases _
  have hfo : ∀ v, ¬ sp v → f v = -f (nx.symm v) := by
    intro v hv
    simp only [f, hσo v hv, sgn_add, sgn_one]; ring
  have hfs : ∀ v, sp v → f v = f (nx.symm v) := by
    intro v hv; simp only [f, hσs v hv]
  have hfm : ∀ v, sp v → f (m v) = f v := by
    intro v hv; simp only [f, hσm v hv]
  -- the ordinary vertices and the edges of `R`
  let X := {v : V // ¬ sp v}
  have hXm : ∀ v, ¬ sp v → ¬ sp (m v) := fun v hv h ↦ hv ((hsp_m v).mp h)
  let rf : X → X := fun x ↦ ⟨m x.1, hXm x.1 x.2⟩
  have hrf : Function.Involutive rf := fun x ↦ Subtype.ext (hm x.1)
  let r : Perm X := hrf.toPerm
  have hr : ∀ x, r (r x) = x := hrf
  have hr0 : ∀ x, r x ≠ x := fun x h ↦ hm0 x.1 (congrArg Subtype.val h)
  let cX : X → W := fun x ↦ cyc x.1
  let εX : X → ZMod 3 := fun x ↦ f (nx.symm x.1)
  have hεX : ∀ x, εX x = 1 ∨ εX x = -1 := fun x ↦ hf _
  let d : W → ℕ := fun C ↦ (univ.filter fun v ↦ cyc v = C ∧ sp v).card
  have hbal : ∀ C, (univ.filter fun x ↦ cX x = C ∧ εX x = 1).card =
      (univ.filter fun x ↦ cX x = C ∧ εX x = -1).card := by
    intro C
    have hb := balance_of_first_coordinate nx cyc hc1 (fun v ↦ ¬ sp v) σ
      (fun v hv ↦ hσo v hv) (fun v hv ↦ hσs v (not_not.mp hv)) C
    have e : ∀ (P : V → Prop) [DecidablePred P],
        (univ.filter fun x : X ↦ P x.1).card = (univ.filter fun v ↦ P v ∧ ¬ sp v).card := by
      intro P _
      have := sum_subtype_filter (fun v ↦ ¬ sp v) P (fun _ ↦ (1 : ℕ))
      simpa using this
    have e1 := e (fun v ↦ cyc v = C ∧ f (nx.symm v) = 1)
    have e2 := e (fun v ↦ cyc v = C ∧ f (nx.symm v) = -1)
    simp only [cX, εX]
    rw [e1, e2]
    have hs1 : ∀ a : ZMod 2, sgn a = 1 ↔ a = 0 := by decide
    have hs2 : ∀ a : ZMod 2, sgn a = -1 ↔ a = 1 := by decide
    convert hb using 2
    · apply Finset.filter_congr; intro v _
      simp only [f, hs1]; tauto
    · apply Finset.filter_congr; intro v _
      simp only [f, hs2]; tauto
  have hpar : ∀ Z : Finset W, (∀ x, cX x ∈ Z → cX (r x) ∈ Z) →
      Even (Z.filter fun C ↦ Odd (d C)).card := by
    intro Z hZ
    exact hii Z (fun v hv hvZ ↦ hZ ⟨v, hv⟩ hvZ)
  obtain ⟨q, hq1, hqr, hqb⟩ := q_exists cX εX hεX hr hr0 d hbal hpar
  -- `q` as a function on `V`
  let Q : V → ZMod 3 := fun v ↦ if h : sp v then 0 else q ⟨v, h⟩
  have hQ1 : ∀ v, ¬ sp v → Q v = 1 ∨ Q v = -1 := by
    intro v hv; simp only [Q, dite_eq_right hv]; exact hq1 _
  have hQm : ∀ v, ¬ sp v → Q (m v) = Q v := by
    intro v hv
    simp only [Q, dite_eq_right hv, dite_eq_right (hXm v hv)]
    exact hqr ⟨v, hv⟩
  let b : W → ZMod 3 := fun C ↦
    ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ ¬ sp v), f (nx.symm v) * Q v
  have hbX : ∀ C, ∑ x ∈ univ.filter (fun x ↦ cX x = C), εX x * q x = b C := by
    intro C
    have : ∀ x ∈ univ.filter (fun x ↦ cX x = C), εX x * q x = f (nx.symm x.1) * Q x.1 := by
      intro x _
      simp only [εX, Q, dite_eq_right x.2]
      rfl
    rw [Finset.sum_congr rfl this]
    exact sum_subtype_filter (fun v ↦ ¬ sp v) (fun v ↦ cyc v = C) (fun v ↦ f (nx.symm v) * Q v)
  -- the increments at the special vertices
  have hΔex : ∀ C, ∃ Δ : V → ZMod 3,
      (∀ v ∈ univ.filter (fun v ↦ cyc v = C ∧ sp v), Δ v = 1 ∨ Δ v = -1) ∧
      ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ sp v), Δ v = -b C := by
    intro C
    apply exists_signs
    obtain ⟨hq0, hq1'⟩ := hqb C
    rw [hbX] at hq0 hq1'
    change 2 ≤ d C ∨ (d C = 0 ∧ -b C = 0) ∨ (d C = 1 ∧ -b C ≠ 0)
    by_cases h0 : d C = 0
    · exact Or.inr (Or.inl ⟨h0, by rw [hq0 h0, neg_zero]⟩)
    · by_cases h1 : d C = 1
      · exact Or.inr (Or.inr ⟨h1, neg_ne_zero.mpr (hq1' h1)⟩)
      · exact Or.inl (by omega)
  choose Δs hΔs1 hΔs2 using hΔex
  let Δ : V → ZMod 3 := fun v ↦ if sp v then Δs (cyc v) v else f (nx.symm v) * Q v
  obtain ⟨H, hH⟩ := exists_potential_perm nx cyc hc2 Δ (by
    intro C
    rw [← Finset.sum_filter_add_sum_filter_not _ sp, Finset.filter_filter,
      Finset.filter_filter]
    have e1 : ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ sp v), Δ v =
        ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ sp v), Δs C v := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨hvC, hvs⟩ := (Finset.mem_filter.mp hv).2
      simp only [Δ, ite_eq_left hvs, hvC]
    have e2 : ∑ v ∈ univ.filter (fun v ↦ cyc v = C ∧ ¬ sp v), Δ v = b C := by
      apply Finset.sum_congr rfl
      intro v hv
      simp only [Δ, ite_eq_right (Finset.mem_filter.mp hv).2.2]
    rw [e1, e2, hΔs2]
    abel)
  -- the constants on the circuits
  let t₀ : V → ZMod 3 := fun v ↦ -H (nx.symm v) - H v
  obtain ⟨γ, hγ⟩ := exists_potential_of_acyclic U (fun u ↦ ![cyc u, cyc (m u)]) hUac
    (fun u ↦ t₀ u - t₀ (m u))
  have hT : ∀ v, sp v → t₀ (m v) + γ (cyc (m v)) = t₀ v + γ (cyc v) := by
    have hU : ∀ u ∈ U, t₀ (m u) + γ (cyc (m u)) = t₀ u + γ (cyc u) := by
      intro u hu
      have := hγ u hu
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linear_combination this
    rintro v (hv | hv)
    · exact hU v hv
    · have := hU (m v) hv
      rw [hm] at this
      exact this.symm
  let hh : V → ZMod 3 := fun v ↦ H v + γ (cyc v)
  have hhΔ : ∀ v, hh v = hh (nx.symm v) + Δ v := by
    intro v
    simp only [hh, hcp, ← hH v]
    abel
  refine ⟨fun v ↦ (f v, f v * hh v),
    fun v ↦ if sp v then (f v, f v * (t₀ v + γ (cyc v))) else (0, Q v), ?_, ?_⟩
  · intro v
    by_cases hv : sp v
    · have hv' : sp (m v) := (hsp_m v).mpr hv
      simp only [ite_eq_left hv, ite_eq_left hv', hfm v hv, hT v hv]
    · have hv' : ¬ sp (m v) := hXm v hv
      simp only [ite_eq_right hv, ite_eq_right hv', hQm v hv]
  · intro v
    by_cases hv : sp v
    · simp only [ite_eq_left hv]
      have hΔv : Δ v = 1 ∨ Δ v = -1 := by
        simp only [Δ, ite_eq_left hv]
        exact hΔs1 (cyc v) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv⟩)
      have h3 : ∀ z : ZMod 3, z + z + z = 0 := by decide
      have key := properTriple_special (f (nx.symm v)) (hh (nx.symm v)) (Δ v) (hf _) hΔv
      rw [hfs v hv, hhΔ v]
      convert key using 3
      simp only [t₀, hh, hcp]
      have := hhΔ v
      simp only [hh, hcp] at this
      linear_combination (-1 : ZMod 3) * this + h3 (γ (cyc v))
    · simp only [ite_eq_right hv]
      have key := properTriple_ordinary (f (nx.symm v)) (Q v) (hh (nx.symm v)) (hf _)
        (hQ1 v hv)
      rw [hfo v hv, hhΔ v]
      convert key using 4
      simp only [Δ, ite_eq_right hv]

end Core

end GraphPuzzles.GroupColourings
