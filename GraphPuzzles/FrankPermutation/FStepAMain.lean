module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.PathCover
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Two successive steps: the assignments and the unit arcs

The parts "The assignments" and "Unit arcs" of the proof of Lemma 4.3 (`fr:twostep`) of
*Graph Puzzles IV.9*. The divergences of `f` and `g` vanish outside the ends `a` and `b` of the
root spoke, where they are `1, -1` and `-1, 1`. A unit arc that passes the local test and is not
deletable is the only exit of a set `X` with a cyclic cut of at most `1 + (1 + 1)` edges.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepA

open LoopMultigraph Frank FiveFlowOddness SixFlow RemovableCircuits BergeFulkersonPermutation
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U w : PEdge n → ℤ}

/-! ### Directions and divergences in the model -/

theorem tail_of_pos {e : PEdge n} (h : 0 < w e) :
    tail (permGraph π) (orientationOf w) e = (permGraph π).endAt e 0 := by
  simp [tail, orientationOf, not_lt.2 h.le]

theorem head_of_pos {e : PEdge n} (h : 0 < w e) :
    head (permGraph π) (orientationOf w) e = (permGraph π).endAt e 1 := by
  have r0 : Fin.rev (0 : Fin 2) = 1 := rfl
  simp [head, orientationOf, not_lt.2 h.le, r0]

theorem tail_of_neg {e : PEdge n} (h : w e < 0) :
    tail (permGraph π) (orientationOf w) e = (permGraph π).endAt e 1 := by
  simp [tail, orientationOf, h]

theorem head_of_neg {e : PEdge n} (h : w e < 0) :
    head (permGraph π) (orientationOf w) e = (permGraph π).endAt e 0 := by
  have r1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp [head, orientationOf, h, r1]

theorem rim0 (b : Bool) (i : Fin n) : (permGraph π).endAt (.inl (b, i)) 0 = (b, i) := rfl
theorem rim1 (b : Bool) (i : Fin n) :
    (permGraph π).endAt (.inl (b, i)) 1 = (b, finRotate n i) := rfl
theorem spoke0 (i : Fin n) : (permGraph π).endAt (.inr i) 0 = (false, i) := rfl
theorem spoke1 (i : Fin n) : (permGraph π).endAt (.inr i) 1 = (true, π i) := rfl

/-- The divergence at a vertex: the rim edge leaving it, the one arriving at it, the spoke. -/
theorem div_perm (w : PEdge n → ℤ) (b : Bool) (q : Fin n) :
    divergence (permGraph π) w (b, q) = w (.inl (b, q)) - w (.inl (b, (finRotate n).symm q)) +
      if b then -w (.inr (π.symm q)) else w (.inr q) := by
  have e1 : ∀ i, finRotate n i = q ↔ i = (finRotate n).symm q := fun i ↦
    (Equiv.eq_symm_apply _).symm
  have e2 : ∀ i, π i = q ↔ i = π.symm q := fun i ↦ (Equiv.eq_symm_apply _).symm
  unfold divergence
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [rim0, rim1, spoke0, spoke1]
  cases b <;>
    simp [-finRotate_apply, Finset.sum_sub_distrib, e1, e2]

/-- The divergence of the root spoke, directed from `a` to `b`. -/
def mark (π : Equiv.Perm (Fin n)) (r : Fin n) (v : Bool × Fin n) : ℤ :=
  (if v = (false, r) then 1 else 0) - if v = (true, π r) then 1 else 0

theorem div_step (hU : ∀ v, divergence (permGraph π) U v = 0) (v : Bool × Fin n) :
    divergence (permGraph π) (stepF r U) v = mark π r v ∧
      divergence (permGraph π) (stepG r U) v = -mark π r v := by
  obtain ⟨b, q⟩ := v
  have h := hU (b, q)
  have e2 : π.symm q = r ↔ q = π r := Equiv.symm_apply_eq _
  rw [div_perm] at h ⊢
  rw [div_perm]
  cases b
  · by_cases hq : q = r <;>
      simp [-finRotate_apply, stepF, stepG, rimF, rootF, mark, hq] at h ⊢ <;> omega
  · by_cases hq : q = π r <;>
      simp [-finRotate_apply, stepF, stepG, rimF, rootF, mark, e2, hq] at h ⊢ <;> omega

theorem abs_sum_mark (X : Finset (Bool × Fin n)) : |∑ v ∈ X, mark π r v| ≤ 1 := by
  unfold mark
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  split_ifs <;> simp

theorem mark_ne {v : Bool × Fin n} (h : mark π r v ≠ 0) : v = (false, r) ∨ v = (true, π r) := by
  by_contra hv
  push Not at hv
  exact h (by simp [mark, hv.1, hv.2])

/-! ### A unit arc that passes the local test is deletable -/

theorem unit_deletable (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0}) (hL : UnitLocalStatement.{0, 0})
    (hn : 5 ≤ n) (hw : ∀ e, w e ≠ 0)
    (hd : ∀ X : Finset (Bool × Fin n), |∑ v ∈ X, divergence (permGraph π) w v| ≤ 1)
    (hs : IsStrong (permGraph π) (orientationOf w)) {e : PEdge n} (he : |w e| = 1)
    (h1 : divergence (permGraph π) w (tail (permGraph π) (orientationOf w) e) ≠ 0 →
      ∃ e', e' ≠ e ∧ tail (permGraph π) (orientationOf w) e' =
        tail (permGraph π) (orientationOf w) e)
    (h2 : divergence (permGraph π) w (head (permGraph π) (orientationOf w) e) ≠ 0 →
      ∃ e', e' ≠ e ∧ head (permGraph π) (orientationOf w) e' =
        head (permGraph π) (orientationOf w) e) :
    IsDeletable (permGraph π) (orientationOf w) e := by
  obtain ⟨l1, l2⟩ := hL _ _ (permGraph π) w (fun v ↦ Path.degree_perm v) hw e he
  have hp : PassesLocal (permGraph π) (orientationOf w) e :=
    ⟨(em _).elim l1 h1, (em _).elim l2 h2⟩
  obtain ⟨s1, s2⟩ := hE _ _ (permGraph π) (orientationOf w)
  refine (s2 e).2 fun X hX hX' ↦ ?_
  by_contra hcon
  push Not at hcon
  have hall : ∀ e', IsExit (permGraph π) (orientationOf w) X e' → e' = e := fun e' h' ↦ by
    by_contra hne
    exact hcon e' hne h'
  obtain ⟨e₀, h₀⟩ := s1.1 hs X hX hX'
  have ho : IsOnlyExit (permGraph π) (orientationOf w) X e := ⟨hall e₀ h₀ ▸ h₀, hall⟩
  have h4 := ((hM n π (by omega)).2.2 hn X (hC _ _ _ _ hs e X hp ho)).1
  obtain ⟨-, -, c1, c2⟩ := hO _ _ (permGraph π) w X
  have c1 := c1 hw
  obtain ⟨c2, c3⟩ := c2 hw e ho
  have := (abs_le.1 (hd X)).1
  rw [c2, c3, he] at c1
  omega

/-- Two arcs leaving `v`: each arc leaving `v` has a companion. The same for arcs entering. -/
theorem companion {α : Type*} {t : PEdge n → α} {e₁ e₂ e : PEdge n} (h : e₁ ≠ e₂)
    (h1 : t e₁ = t e) (h2 : t e₂ = t e) : ∃ e', e' ≠ e ∧ t e' = t e := by
  by_cases he : e₁ = e
  · exact ⟨e₂, fun h' ↦ h (he.trans h'.symm), h2⟩
  · exact ⟨e₁, he, h1⟩

/-! ### Ranks at the root and values of `U` -/

theorem symm_rot (i : Fin n) : (finRotate n).symm i = sh i (n - 1) := by
  have hi := i.pos
  have h := rot_symm_sh i (n - 1)
  rwa [Nat.sub_add_cancel hi, show sh i n = i from
    Fin.ext (by simp [sh, Nat.mod_eq_of_lt i.isLt])] at h

/-- The start of a rim at the root. -/
def base (π : Equiv.Perm (Fin n)) (r : Fin n) (b : Bool) : Fin n := if b then π r else r

theorem rank_base (b : Bool) : rank π r (b, base π r b) = 0 := by
  have h := off_sh (base π r b) (k := 0) r.pos
  rw [sh_zero] at h
  exact h

theorem rank_pred (b : Bool) : rank π r (b, (finRotate n).symm (base π r b)) = n - 1 := by
  rw [symm_rot]
  exact off_sh (base π r b) (k := n - 1) (by have := r.pos; omega)

theorem U_even (hS : IsSigns (PSet π r ∪ SSet r) U) {v : Bool × Fin n}
    (h : rank π r v % 2 = 0) : U (.inl v) = 0 := by
  refine hS.1 _ fun hv ↦ ?_
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨v', h1, h2⟩ := (Finset.mem_filter.1 hv).2
    obtain rfl := Sum.inl.inj h1
    omega
  · obtain ⟨i, h1, -⟩ := (Finset.mem_filter.1 hv).2
    simp at h1

theorem U_root (hS : IsSigns (PSet π r ∪ SSet r) U) : U (.inr r) = 0 :=
  hS.1 _ (by simp [PSet, SSet])

theorem U_spoke (hS : IsSigns (PSet π r ∪ SSet r) U) {i : Fin n} (h : i ≠ r) :
    U (.inr i) = 1 ∨ U (.inr i) = -1 :=
  hS.2 _ (by simp [SSet, h])

theorem U_cases (hS : IsSigns (PSet π r ∪ SSet r) U) (e : PEdge n) :
    U e = 0 ∨ U e = 1 ∨ U e = -1 := by
  by_cases h : e ∈ PSet π r ∪ SSet r
  · exact Or.inr (hS.2 e h)
  · exact Or.inl (hS.1 e h)

theorem F_rim (v : Bool × Fin n) : stepF r U (.inl v) = 1 + 2 * U (.inl v) := by
  simp [stepF, rimF, rootF]

theorem G_rim (v : Bool × Fin n) : stepG r U (.inl v) = 2 - U (.inl v) := by
  simp [stepG, rimF, rootF]

theorem F_root (hS : IsSigns (PSet π r ∪ SSet r) U) : stepF r U (.inr r) = 1 := by
  simp [stepF, rimF, rootF, U_root hS]

theorem G_root (hS : IsSigns (PSet π r ∪ SSet r) U) : stepG r U (.inr r) = -1 := by
  simp [stepG, rimF, rootF, U_root hS]

theorem F_spoke {i : Fin n} (h : i ≠ r) : stepF r U (.inr i) = 2 * U (.inr i) := by
  simp [stepF, rimF, rootF, h]

theorem G_spoke {i : Fin n} (h : i ≠ r) : stepG r U (.inr i) = -U (.inr i) := by
  simp [stepG, rimF, rootF, h]

theorem F_ne (hS : IsSigns (PSet π r ∪ SSet r) U) (e : PEdge n) : stepF r U e ≠ 0 := by
  rcases e with v | i
  · rw [F_rim]; omega
  · by_cases h : i = r
    · subst h; rw [F_root hS]; omega
    · rw [F_spoke h]; have := U_spoke hS h; omega

theorem G_rim_pos (hS : IsSigns (PSet π r ∪ SSet r) U) (v : Bool × Fin n) :
    0 < stepG r U (.inl v) := by
  rw [G_rim]; have := U_cases hS (.inl v); omega

theorem G_ne (hS : IsSigns (PSet π r ∪ SSet r) U) (e : PEdge n) : stepG r U e ≠ 0 := by
  rcases e with v | i
  · exact (G_rim_pos hS v).ne'
  · by_cases h : i = r
    · subst h; rw [G_root hS]; omega
    · rw [G_spoke h]; have := U_spoke hS h; omega

/-! ### The arcs at the ends of the root spoke -/

section Arcs

variable (hS : IsSigns (PSet π r ∪ SSet r) U) (hn : n % 2 = 1)
include hS

/-- In `f` two arcs leave `a`: the rim edge and the root spoke. -/
theorem F_tail_a {e : PEdge n}
    (h : tail (permGraph π) (orientationOf (stepF r U)) e = (false, r)) :
    ∃ e', e' ≠ e ∧ tail (permGraph π) (orientationOf (stepF r U)) e' =
      tail (permGraph π) (orientationOf (stepF r U)) e := by
  refine companion (e₁ := .inl (false, r)) (e₂ := .inr r) (by simp) ?_ ?_ <;> rw [h]
  · rw [tail_of_pos, rim0]
    rw [F_rim, U_even hS (v := (false, r)) (congrArg (· % 2) (rank_base (π := π) (r := r) false))]; omega
  · rw [tail_of_pos (by rw [F_root hS]; omega), spoke0]

include hn in
/-- In `f` two arcs enter `b`: the rim edge and the root spoke. -/
theorem F_head_b {e : PEdge n}
    (h : head (permGraph π) (orientationOf (stepF r U)) e = (true, π r)) :
    ∃ e', e' ≠ e ∧ head (permGraph π) (orientationOf (stepF r U)) e' =
      head (permGraph π) (orientationOf (stepF r U)) e := by
  refine companion (e₁ := .inl (true, (finRotate n).symm (π r))) (e₂ := .inr r) (by simp) ?_ ?_ <;>
    rw [h]
  · rw [head_of_pos, rim1, Equiv.apply_symm_apply]
    rw [F_rim, U_even hS (v := (true, (finRotate n).symm (π r)))
      ((congrArg (· % 2) (rank_pred (π := π) (r := r) true)).trans (by omega))]
    omega
  · rw [head_of_pos (by rw [F_root hS]; omega), spoke1]

/-- In `g` two arcs enter `a`. -/
theorem G_head_a {e : PEdge n}
    (h : head (permGraph π) (orientationOf (stepG r U)) e = (false, r)) :
    ∃ e', e' ≠ e ∧ head (permGraph π) (orientationOf (stepG r U)) e' =
      head (permGraph π) (orientationOf (stepG r U)) e := by
  refine companion (e₁ := .inl (false, (finRotate n).symm r)) (e₂ := .inr r) (by simp) ?_ ?_ <;>
    rw [h]
  · rw [head_of_pos (G_rim_pos hS _), rim1, Equiv.apply_symm_apply]
  · rw [head_of_neg (by rw [G_root hS]; omega), spoke0]

/-- In `g` two arcs leave `b`. -/
theorem G_tail_b {e : PEdge n}
    (h : tail (permGraph π) (orientationOf (stepG r U)) e = (true, π r)) :
    ∃ e', e' ≠ e ∧ tail (permGraph π) (orientationOf (stepG r U)) e' =
      tail (permGraph π) (orientationOf (stepG r U)) e := by
  refine companion (e₁ := .inl (true, π r)) (e₂ := .inr r) (by simp) ?_ ?_ <;> rw [h]
  · rw [tail_of_pos (G_rim_pos hS _), rim0]
  · rw [tail_of_neg (by rw [G_root hS]; omega), spoke1]

end Arcs

/-- A rim edge of odd rank neither starts nor ends at an end of the root spoke. -/
theorem odd_rim (hn : n % 2 = 1) {b : Bool} {q : Fin n} (h : rank π r (b, q) % 2 = 1) :
    q ≠ base π r b ∧ finRotate n q ≠ base π r b := by
  constructor
  · rintro rfl
    rw [rank_base] at h; omega
  · intro h'
    rw [← Equiv.eq_symm_apply] at h'
    rw [h', rank_pred] at h; omega

/-! ### The contract theorem -/

/-- "The assignments" and "Unit arcs" of the proof of Lemma 4.3 (`fr:twostep`). -/
theorem stepUnitStatement (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0}) (hW : FlowStatement.{0, 0})
    (hL : UnitLocalStatement.{0, 0}) : StepUnitStatement := by
  intro n π r U hn h5 hS hU
  have h3 := (hM n π (by omega)).2.1
  have dF : ∀ v, divergence (permGraph π) (stepF r U) v = mark π r v := fun v ↦ (div_step hU v).1
  have dG : ∀ v, divergence (permGraph π) (stepG r U) v = -mark π r v := fun v ↦ (div_step hU v).2
  have sF : ∀ X : Finset (Bool × Fin n),
      |∑ v ∈ X, divergence (permGraph π) (stepF r U) v| ≤ 1 := fun X ↦ by
    simp only [dF]; exact abs_sum_mark X
  have sG : ∀ X : Finset (Bool × Fin n),
      |∑ v ∈ X, divergence (permGraph π) (stepG r U) v| ≤ 1 := fun X ↦ by
    simp only [dG, Finset.sum_neg_distrib, abs_neg]; exact abs_sum_mark X
  have tF := (hW _ _ (permGraph π) (stepF r U) h3 (F_ne hS)).1 fun X ↦ (sF X).trans (by omega)
  have tG := (hW _ _ (permGraph π) (stepG r U) h3 (G_ne hS)).1 fun X ↦ (sG X).trans (by omega)
  -- a unit arc of `f` that does not enter `a` and does not leave `b`
  have uF : ∀ e, |stepF r U e| = 1 →
      head (permGraph π) (orientationOf (stepF r U)) e ≠ (false, r) →
      tail (permGraph π) (orientationOf (stepF r U)) e ≠ (true, π r) →
      IsDeletable (permGraph π) (orientationOf (stepF r U)) e := fun e he ha hb ↦ by
    refine unit_deletable hE hC hM hO hL h5 (F_ne hS) sF tF he (fun h ↦ ?_) fun h ↦ ?_
    · rw [dF] at h
      exact F_tail_a hS ((mark_ne h).resolve_right hb)
    · rw [dF] at h
      exact F_head_b hS hn ((mark_ne h).resolve_left ha)
  -- a unit arc of `g` that does not leave `a` and does not enter `b`
  have uG : ∀ e, |stepG r U e| = 1 →
      tail (permGraph π) (orientationOf (stepG r U)) e ≠ (false, r) →
      head (permGraph π) (orientationOf (stepG r U)) e ≠ (true, π r) →
      IsDeletable (permGraph π) (orientationOf (stepG r U)) e := fun e he ha hb ↦ by
    refine unit_deletable hE hC hM hO hL h5 (G_ne hS) sG tG he (fun h ↦ ?_) fun h ↦ ?_
    · rw [dG, neg_ne_zero] at h
      exact G_tail_b hS ((mark_ne h).resolve_left ha)
    · rw [dG, neg_ne_zero] at h
      exact G_head_a hS ((mark_ne h).resolve_right hb)
  refine ⟨tF, tG, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hya hbz
    obtain ⟨⟨b, q⟩, rfl, hq⟩ : ∃ v, e = .inl v ∧ rank π r v % 2 = 0 := by simpa [QSet] using he
    have hf : stepF r U (.inl (b, q)) = 1 := by rw [F_rim, U_even hS hq]; rfl
    refine uF _ (by rw [hf]; rfl) ?_ ?_
    · rw [head_of_pos (by omega), rim1]
      intro h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      rw [← Equiv.eq_symm_apply, symm_rot] at h2
      exact hya (by rw [h2])
    · rw [tail_of_pos (by omega), rim0]
      intro h
      exact hbz (by rw [h])
  · intro e he hu
    obtain ⟨⟨b, q⟩, rfl, hq⟩ : ∃ v, e = .inl v ∧ rank π r v % 2 = 1 := by simpa [PSet] using he
    have hf : stepF r U (.inl (b, q)) = -1 := by rw [F_rim, hu]; rfl
    obtain ⟨o1, o2⟩ := odd_rim hn hq
    refine uF _ (by rw [hf]; rfl) ?_ ?_
    · rw [head_of_neg (by omega), rim0]
      intro h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact o1 h2
    · rw [tail_of_neg (by omega), rim1]
      intro h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact o2 h2
  · have hf := F_root hS
    refine uF _ (by rw [hf]; rfl) ?_ ?_
    · rw [head_of_pos (by omega), spoke1]; simp
    · rw [tail_of_pos (by omega), spoke0]; simp
  · intro e he hu
    obtain ⟨⟨b, q⟩, rfl, hq⟩ : ∃ v, e = .inl v ∧ rank π r v % 2 = 1 := by simpa [PSet] using he
    have hg : stepG r U (.inl (b, q)) = 1 := by rw [G_rim, hu]; rfl
    obtain ⟨o1, o2⟩ := odd_rim hn hq
    refine uG _ (by rw [hg]; rfl) ?_ ?_
    · rw [tail_of_pos (by omega), rim0]
      intro h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact o1 h2
    · rw [head_of_pos (by omega), rim1]
      intro h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact o2 h2
  · intro i
    by_cases hi : i = r
    · subst hi
      have hg := G_root hS
      refine uG _ (by rw [hg]; rfl) ?_ ?_
      · rw [tail_of_neg (by omega), spoke1]; simp
      · rw [head_of_neg (by omega), spoke0]; simp
    · have hg := G_spoke (U := U) hi
      have hp : π i ≠ π r := fun h ↦ hi (π.injective h)
      rcases U_spoke hS hi with h | h <;> rw [h] at hg
      · refine uG _ (by rw [hg]; rfl) ?_ ?_
        · rw [tail_of_neg (by omega), spoke1]; simp
        · rw [head_of_neg (by omega), spoke0]; simp
      · refine uG _ (by rw [hg]; rfl) ?_ ?_
        · rw [tail_of_pos (by omega), spoke0]; simp [hi]
        · rw [head_of_pos (by omega), spoke1]; simp [hp]

end FStepA
end FrankPermutation
end GraphPuzzles
