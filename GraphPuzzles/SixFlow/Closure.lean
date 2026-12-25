module

public import GraphPuzzles.SixFlow.Tutte
public import GraphPuzzles.Graph.Boundary
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Seymour's 2-closure and the `ℤ₃`-flow

Seymour (*Nowhere-zero 6-flows*, JCTB 30 (1981) 130–135) builds the `ℤ₃` part of a `ℤ₂ × ℤ₃`-flow
by a closure process: starting from an even subgraph `S` (the support of the `ℤ₂` part), one
repeatedly adds a cycle that has at most two edges outside the current subgraph. If the process
reaches every edge, then going backwards through the steps one can choose, for each step, a
multiple of a `ℤ₃`-circulation of the added cycle that makes the (at most two) new edges nonzero:
a value in `ℤ₃` that avoids at most two forbidden values exists. The corrections made at earlier
steps live on the earlier subgraph, so they do not change the values on the new edges of the
later steps, which were fixed before.

We allow arbitrary even edge sets in the closure steps (a cycle is a special even set); every
even edge set carries a circulation by Tutte's lifting theorem with `n = 2`
(`exists_circulation`).

The output of this file is `exists_pairFlow_of_closable`: if `S` is even and the closure of `S`
is all of `E`, then `G` has a nowhere-zero `ℤ₂ × ℤ₃`-flow; and `exists_sixFlow_of_pairFlow`: such
a flow yields a nowhere-zero integer 6-flow (Chinese remainder theorem and Tutte's lifting theorem
with `n = 6`).
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Seymour's 2-closure: `Closable G S T` means that `T` is obtained from `S` by successively
adding even edge sets with at most two edges outside the current set. -/
inductive Closable (G : LoopMultigraph V E) (S : Finset E) : Finset E → Prop
  | base : Closable G S S
  | step {T D : Finset E} : Closable G S T → G.IsEvenEdgeSet D → (D \ T).card ≤ 2 →
      Closable G S (T ∪ D)

variable {G : LoopMultigraph V E}

theorem Closable.subset {S T : Finset E} (h : Closable G S T) : S ⊆ T := by
  induction h with
  | base => exact Finset.Subset.refl _
  | step _ _ _ ih => exact ih.trans Finset.subset_union_left

/-- Monotonicity: adding a set `C` to the start adds it to the end. -/
theorem Closable.union_right {S T : Finset E} (h : Closable G S T) (C : Finset E) :
    Closable G (S ∪ C) (T ∪ C) := by
  induction h with
  | base => exact Closable.base
  | @step T D _ hD hcard ih =>
    have := Closable.step ih hD (le_trans (Finset.card_le_card (by
      intro e he
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
      exact ⟨he.1, he.2.1⟩)) hcard)
    have heq : T ∪ C ∪ D = T ∪ D ∪ C := by
      ext e; simp only [Finset.mem_union]; tauto
    rwa [heq] at this

omit [Fintype E] [DecidableEq E] in
/-- In `ℤ₃`, at most two linear conditions `h e + x δ e ≠ 0` with `δ e` a unit can be met
simultaneously. -/
theorem exists_avoid_zmod3 (N : Finset E) (hN : N.card ≤ 2) (h δ : E → ZMod 3)
    (hδ : ∀ e ∈ N, δ e ≠ 0) : ∃ x : ZMod 3, ∀ e ∈ N, h e + x * δ e ≠ 0 := by
  let bad : Finset (ZMod 3) := N.image fun e ↦ -h e * (δ e)⁻¹
  have hcard : bad.card < (Finset.univ : Finset (ZMod 3)).card := by
    calc bad.card ≤ N.card := Finset.card_image_le
      _ ≤ 2 := hN
      _ < 3 := by norm_num
      _ = _ := by simp
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨x, fun e he hzero ↦ hx (Finset.mem_image.mpr ⟨e, he, ?_⟩)⟩
  have hu : δ e * (δ e)⁻¹ = 1 := mul_inv_cancel₀ (hδ e he)
  calc -h e * (δ e)⁻¹ = (x * δ e - (h e + x * δ e)) * (δ e)⁻¹ := by ring
    _ = x := by rw [hzero, sub_zero, mul_assoc, hu, mul_one]

/-- The backward construction of the `ℤ₃`-flow along a closure sequence. -/
theorem Closable.exists_zmod3 {S T : Finset E} (hc : Closable G S T) :
    ∀ h : E → ZMod 3, IsFlow G h → ∃ g : E → ZMod 3, IsFlow G g ∧ (∀ e ∉ T, g e = h e) ∧
      ∀ e ∈ T, e ∉ S → g e ≠ 0 := by
  induction hc with
  | base =>
    intro h hh
    exact ⟨h, hh, fun _ _ ↦ rfl, fun e he he' ↦ absurd he he'⟩
  | @step T D _ hD hcard ih =>
    intro h hh
    obtain ⟨d, hd, hdD, hdD'⟩ := exists_circulation (G := G) hD
    let δ : E → ZMod 3 := fun e ↦ (d e : ZMod 3)
    have hδ : IsFlow G δ := hd.map (Int.castAddHom (ZMod 3))
    have hδne : ∀ e ∈ D \ T, δ e ≠ 0 := by
      intro e he
      rcases hdD e (Finset.mem_sdiff.mp he).1 with h1 | h1 <;> simp [δ, h1]
    obtain ⟨x, hx⟩ := exists_avoid_zmod3 (D \ T) hcard h δ hδne
    let h' : E → ZMod 3 := h + x • δ
    have hh' : IsFlow G h' := hh.add (by
      intro v
      have := hδ v
      have hm := div_map (G := G) (DistribSMul.toAddMonoidHom (ZMod 3) x) δ v
      simp only [DistribSMul.toAddMonoidHom_apply, this, smul_zero] at hm
      exact hm)
    obtain ⟨g, hg, hgT, hgS⟩ := ih h' hh'
    refine ⟨g, hg, fun e he ↦ ?_, fun e he heS ↦ ?_⟩
    · simp only [Finset.mem_union, not_or] at he
      rw [hgT e he.1]
      simp [h', δ, hdD' e he.2]
    · by_cases heT : e ∈ T
      · exact hgS e heT heS
      · have heD : e ∈ D := by
          simp only [Finset.mem_union] at he
          tauto
        rw [hgT e heT]
        have := hx e (Finset.mem_sdiff.mpr ⟨heD, heT⟩)
        simpa [h', smul_eq_mul] using this

/-- The `ℤ₂`-indicator of an even edge set is a flow. -/
theorem isFlow_indicator_zmod2 {S : Finset E} (hS : G.IsEvenEdgeSet S) :
    IsFlow G (fun e ↦ if e ∈ S then (1 : ZMod 2) else 0) := by
  intro v
  have h := div_intCast (G := G) 2 (fun e ↦ if e ∈ S then (1 : ℤ) else 0) v
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (two_dvd_div_indicator hS v)
  rw [h2] at h
  simpa [apply_ite (fun z : ℤ ↦ (z : ZMod 2))] using h

/-- **Seymour's construction.** If the 2-closure of an even edge set is everything, the graph has
a nowhere-zero `ℤ₂ × ℤ₃`-flow. -/
theorem exists_pairFlow_of_closable {S : Finset E} (hS : G.IsEvenEdgeSet S)
    (hc : Closable G S Finset.univ) :
    ∃ F : E → ZMod 2 × ZMod 3, IsFlow G F ∧ ∀ e, F e ≠ 0 := by
  obtain ⟨g, hg, -, hgS⟩ := hc.exists_zmod3 0 isFlow_zero
  refine ⟨fun e ↦ (if e ∈ S then 1 else 0, g e), ?_, fun e he ↦ ?_⟩
  · intro v
    have h1 := div_map (G := G) (AddMonoidHom.fst (ZMod 2) (ZMod 3))
      (fun e ↦ ((if e ∈ S then 1 else 0 : ZMod 2), g e)) v
    have h2 := div_map (G := G) (AddMonoidHom.snd (ZMod 2) (ZMod 3))
      (fun e ↦ ((if e ∈ S then 1 else 0 : ZMod 2), g e)) v
    simp only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at h1 h2
    rw [isFlow_indicator_zmod2 hS v] at h1
    rw [hg v] at h2
    exact Prod.ext h1.symm h2.symm
  · have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases heS : e ∈ S
    · rw [ite_eq_left heS] at h1
      exact one_ne_zero h1
    · exact hgS e (Finset.mem_univ e) heS h2

/-- A nowhere-zero `ℤ₂ × ℤ₃`-flow gives a nowhere-zero integer 6-flow: combine the two parts by
the Chinese remainder theorem into an integer function with divergence divisible by `6`, and lift
it by Tutte's theorem with `n = 6`. -/
theorem exists_sixFlow_of_pairFlow {F : E → ZMod 2 × ZMod 3} (hF : IsFlow G F)
    (hnz : ∀ e, F e ≠ 0) : ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 6 := by
  let A : E → ℤ := fun e ↦ ((F e).1.val : ℤ)
  let B : E → ℤ := fun e ↦ ((F e).2.val : ℤ)
  have hA : ∀ v, ((2 : ℕ) : ℤ) ∣ div G A v := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← div_intCast]
    have : (fun e ↦ ((A e : ℤ) : ZMod 2)) = fun e ↦ (F e).1 := by
      funext e; simp [A]
    rw [this]
    have := div_map (G := G) (AddMonoidHom.fst (ZMod 2) (ZMod 3)) F v
    simp only [AddMonoidHom.coe_fst] at this
    rw [this, hF v]
    rfl
  have hB : ∀ v, ((3 : ℕ) : ℤ) ∣ div G B v := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← div_intCast]
    have : (fun e ↦ ((B e : ℤ) : ZMod 3)) = fun e ↦ (F e).2 := by
      funext e; simp [B]
    rw [this]
    have := div_map (G := G) (AddMonoidHom.snd (ZMod 2) (ZMod 3)) F v
    simp only [AddMonoidHom.coe_snd] at this
    rw [this, hF v]
    rfl
  let ψ : E → ℤ := fun e ↦ 3 * A e + 4 * B e
  have hψ : ∀ v, ((6 : ℕ) : ℤ) ∣ div G ψ v := by
    intro v
    have : ψ = (3 : ℤ) • A + (4 : ℤ) • B := by funext e; simp [ψ]
    rw [this, div_add, div_zsmul, div_zsmul, smul_eq_mul, smul_eq_mul]
    obtain ⟨k, hk⟩ := hA v
    obtain ⟨m, hm⟩ := hB v
    rw [hk, hm]
    exact ⟨k + 2 * m, by push_cast; ring⟩
  obtain ⟨φ, hφ, hmod⟩ := tutte_lift (G := G) 6 (by norm_num) ψ hψ
  refine ⟨φ, hφ, fun e ↦ ⟨?_, by exact_mod_cast (hmod e).2⟩⟩
  rw [abs_pos]
  intro h0
  apply hnz e
  have hm := (hmod e).1
  rw [h0] at hm
  unfold Int.ModEq at hm
  have hA1 : A e < 2 := by
    have := (F e).1.val_lt
    simp only [A]
    omega
  have hB1 : B e < 3 := by
    have := (F e).2.val_lt
    simp only [B]
    omega
  have hA0 : 0 ≤ A e := by simp only [A]; positivity
  have hB0 : 0 ≤ B e := by simp only [B]; positivity
  have hzero : A e = 0 ∧ B e = 0 := by
    simp only [ψ] at hm
    omega
  apply Prod.ext
  · have := hzero.1
    simp only [A, Nat.cast_eq_zero, ZMod.val_eq_zero] at this
    exact this
  · have := hzero.2
    simp only [B, Nat.cast_eq_zero, ZMod.val_eq_zero] at this
    exact this

end GraphPuzzles.SixFlow
